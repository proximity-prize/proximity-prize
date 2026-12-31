import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure ubf.Place53 (k r w a e G C v i b p T u:ℤ):Prop where
 basic:0<=r/\-i<=k/\2*w-r-6*i<=4*k
 lead:0<=a
 src:e=0\/e=1
 par:(r-e)%2=0
 low:0<=i/\0<=v/\i+v<=1
 three:v=1->a=1/\w+4<=2*k/\1<=r
 so:4*v-3*i+b<=2*k-w
 zero:G=0->Zero53 k r e w v i
 pos:0<G->i+v<=e/\2*C<=r+i
 far:0<G->G<=C->2*G-i<=r/\w<=r
 near:0<G->C<G->k=r-w->3*w<=2*r+3*i-4*v/\(v=1->2<=r)
 peak:16<=G->r<w->(a+2*G-w-r<=0\/r+i<w) ->
  w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2
 pay:Reserve53 k r w e v i a G p T u
theorem ubf.Place53.frame{k r w a e G C v i b p T u H c z L xT:ℤ}
  (q:Place53 k r w a e G C v i b p T u)
  (hH:16<=H)(h16:16∣H)(hg:H∣G)(hc:c=G-H*((G/H)%2))(cn:0<=c)
  (b0:0<=b)(bi:b<=i)(zn:0<=z)(ln: -H<=L)(xn: -2*H<=xT)(lim:a<=2*r+i+1):
  uba k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.lead,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,h16,q.pay,lim⟩
private theorem uBA8{i a h o y g G e C m k w r v b p T u:ℤ}
  (s:uuC i a h o y g G e C m k w r)(gn:0<=G)
  (vl:0<=v/\i+v<=1)
  (three:v=1->a=1/\w+4<=2*k/\1<=r)
  (so:4*v-3*i+b<=2*k-w)
  (z:G=0->v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=k))
  (pos:0<G->v=1->e=1)
  (nr:0<G->C<G->v=1->2<=r)
  (main:16<=G->r<w->a+2*G-w-r<=0->v=1->w<=2*r+i-4*v)
  (pay:Reserve53 k r w e v i a G p T u):Place53 k r w a e G C v i b p T u:=by
 have lo:=s.low
 refine⟨s.basic gn,s.lead,s.src,s.parity,⟨by lia,vl⟩,three,so,?_,?_,s.atFar,?_,?_,pay⟩
 ·intro eq
  obtain⟨l,gg,n⟩:=s.atZero eq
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
  have t:=s.atNear gp ce kw
  by_cases y:v=1
  ·have:=three y;lia
  lia
 intro hg hw cut
 have gp:0<G:=by lia
 have pg:C<G:=by
  by_contra! ge
  exact(not_le.mpr hw) (s.atFar gp ge).2
 have lf:a+2*G-w-r<=0:=by
  rcases cut with act|up
  ·exact act
  have hk:=(s.basic gn).2.1
  have eq:=s.pay
  have gg:=(s.cross gp).1 pg
  have tri:=s.triS
  clear*-hk up eq gg tri
  lia
 obtain⟨eq,h2,h5⟩:=s.atMain hg pg lf hw
 refine⟨eq,?_,h5⟩
 by_cases u:v=1
 ·exact main hg hw lf u
 lia
theorem free53{kind:TerminalSiteKind}{n:TerminalPointNumbers}{b p:ℤ}
  (pr:TerminalPointRows kind n)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b<=n.resultantDirection)
  (ticket:up7 kind n 0 0 p):
  Place53 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.leading n.finalSource n.secondNumerator n.crossPolynomial kind.threeCredit kind.lowAllowance b p 0 0:=by
 obtain⟨_,_,_,_,_,_,hi,hv,hv1,_⟩:=uod pr
 have oo (v:kind.threeCredit=1):n.finalSource=(if 0<n.secondNumerator then 1 else 0):=by
  apply pr.originY1
  cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at v ⊢
 apply uBA8 (uABY pr) pr.second_numerator_nonneg _ _ _ _ _ _ _ (ticket.free pr)
 ·by_cases v:kind.threeCredit=1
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
 rcases hcase with ⟨_,_,t,_⟩|bad
 ·exact t
 exact(not_lt.mpr lf bad.2.2.2.2.2.1).elim
theorem ukf.u2f{db dt d b p:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt d kind n)(pr:TerminalPointRows kind n)
  (b0:0<=b)(bi:b<=kind.lowAllowance)(bcz:kind=.zero->b=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b<=n.resultantDirection)
  (pn:0<=p)(ticket:up7 kind n db dt p):
  let k:=n.determinantRoot-2*db-dt
  let r:=2*n.terminalDenominator+n.finalSource-db-dt-d+d%2
  let w:=n.secondNumerator-n.firstDirection+db-d+d%2
  ∃a:ℤ,Place53 k r w a n.finalSource n.secondNumerator n.crossPolynomial
    kind.threeCredit kind.lowAllowance b p (2*d) (d%2) /\
   a-a%2+2*(2*d)-2*(d%2)<=n.leading-n.leading%2 /\
   n.leading-n.leading%2-dt<=a-a%2+2*(2*d)-2*(d%2) /\
   a<=2*r+kind.lowAllowance+1 /\
   (0<n.secondNumerator ->
    n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)=a+2*n.secondNumerator-w-r /\
    n.leading-(n.determinantRoot+2*(n.secondNumerator-n.firstDirection))=a-(k+2*w)):=by
 dsimp only
 have h:n.leading<=2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance+1:=by
  have:=pr.first_factor
  have:=pr.second_factor
  have:=pr.D_eq
  have:=pr.middle_lower
  have:=pr.cross_polynomial_nonneg
  have:=pr.first_source_simple
  lia
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·refine⟨n.leading,?_,by lia,by lia,by lia,by intro;constructor<;>lia⟩
  simpa using free53 pr so ticket
 ·obtain⟨dk,dr,dw,de⟩:=raw.paid pr
  have z:=raw.noG
  have bn:b=0:=by have:=raw.low;lia
  refine⟨0,?_,by have:=pr.leading_nonneg;lia,by lia,by lia,by intro g;lia⟩
  rw[dk,dr,dw,de,z,raw.low,raw.three,bn]
  simp only[sub_self,Int.zero_emod,add_zero,mul_zero]
  refine⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _=>⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,Reserve53.raw pn⟩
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
  apply uBA8 (raw.normalize pr) pr.second_numerator_nonneg (by omega) _
   (raw.so pr b bi bcz) _ _ _ _ (ticket.fixed pr raw)
  all_goals intros;lia
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
def Mode53.bare(m:Mode53)(b:ℤ):ℤ :=
 match m with
 | .g | .f=>min 0 b
 | _=>0
def Mode53.book(m:Mode53)(H G z b ν S:ℤ):Prop :=
 match m with
 | .g=>FifthJet.Trial.un2 (G/H) (z/H) b ν S
 | .f=>FifthJet.Trial.utW (G/H) (z/H) b ν S
 | .even=>False
 | _=>Info m.spec (G/H) b ν S z
theorem Mode53.book.info{m:Mode53}{H G z b ν S:ℤ}
  (a:m.book H G z b ν S)(mg:1<=G/H)(bp:0<=b)(np:0<=ν):
  ∃z0:ℤ,Info m.spec (G/H) b ν S z0:=by
 cases m with
 | g=>exact⟨_,uys mg bp np a⟩
 | f=>exact⟨_,uAG0 mg bp np a⟩
 | p|a=>exact⟨z,a⟩
 | even=>exact False.elim a
variable {m:Mode53}{H G z b h S L k r w a i t:ℤ}
theorem Mode53.book.zero(book:m.book H 0 z b (m.bare b) S)
  (hH:16<=H)(hz:0<=z)(hzdiv:H∣z)(hb:H*b=4*(z+t))(hl:b%2=0->0<=L)
  (hx:4∣b->0<=h)(pole:m=.p\/m=.a->b= -1 -> -1<=h):
  m.zero H t z L (H*h) (H*S):=by
 cases m with
 | g=>exact zero45 t hH hz hzdiv hb hl hx book
 | f=>exact uAYA t hH hz hzdiv hb hl hx book
 | p=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inl rfl)) book
 | a=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inr rfl)) book
 | even=>exact False.elim book
theorem Mode53.book.far(book:m.book H G z b (m.bare b) S)
  (hH:16<=H)(hb:H*b=4*(k-r+w))(mg:1<=G/H)
  (hx:G=H->0<b->b%4=1->0<=h)
  (neg:m=.f\/m=.g->k-r+w<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w):
  m.far H (k-r+w) G a k r w i (H*h) (H*S):=by
 cases m with
 | g=>
  refine⟨far45 hH hb mg book,?_,neg (.inr rfl)⟩
  intro eq one
  have eb:b=1:=mul_left_cancel₀ (show H≠0 by omega) (by rw[hb,one,mul_one])
  exact mul_nonneg (by omega) (hx eq (by omega) (by omega))
 | f=>exact⟨farP45 hH hb mg book,neg (.inl rfl)⟩
 | p|a=>exact farCost (K:=k) (w:=w) (r:=r) hH hb book
 | even=>exact False.elim book
private theorem uDK0(book:m.book H G z b (m.bare b) S)(hH:16<=H)(hb:H*b=4*t)
  (eq:G=H)(seven:7*H<=4*t):
  (4*t=7*H/\-(match m with | .g=>8 | .f=>9 | _=>6)*H<=H*S)\/8*H<=4*t:=by
 have bg:7<=b:=by by_contra! h';nlinarith only[hb,h',hH,seven]
 rcases eq_or_lt_of_le bg with b7|b8
 ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
  refine .inl ⟨by rw[<-b7] at hb;omega,?_⟩
  have val: -(match m with | .g=>8 | .f=>9 | _=>6)<=S:=by
   cases m with
   | g=>
    change FifthJet.Trial.un2 _ _ _ _ _ at book
    exact(book.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   | f=>
    change FifthJet.Trial.utW _ _ _ _ _ at book
    exact(book.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   | p=>exact(show Info Mode53.p.spec _ _ _ _ _ from book).m7 hp bg
   | a=>exact(show Info Mode53.a.spec _ _ _ _ _ from book).m7 hp bg
   | even=>exact False.elim book
  exact(mul_le_mul_of_nonneg_right val (show 0<=H by omega)).trans_eq (mul_comm _ _)
 exact .inr (by nlinarith only[hb,hH,show 8<=b by omega])
theorem Mode53.book.main(book:m.book H G z b (m.bare b) S)
  (hH:16<=H)(hb:H*b=4*t)(mg:1<=G/H)(ht:0<=t)
  (hL0:b%2=0->0<=L)(hh4:4∣b-> -1<=h)(hh1:G=H->0<b->b%4=1->0<=h):
  m.main H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 hh4
 have bt:0<=b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have z0:m.bare b=0:=by cases m<;>simp[Mode53.bare,min_eq_left bt]
 obtain⟨_,lp⟩:=(show m.book H G z b 0 S from z0 ▸ book).info mg bt le_rfl
 refine⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  by cases m<;>exact uDK0 book hH hb⟩
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
theorem u4U(hz:H∣z)(hb:H*b=4*(z+k-r+w)):H∣4*(k-r+w):=by
 obtain⟨s,rfl⟩:=hz
 exact⟨b-4*s,by linarith only[hb]⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def ubf.Line53.offset(d:Line53):ℤ:=if d.a<0 then 1 else 0
def ubf.Line53.atSite(d:Line53)(n:TerminalPointNumbers)
  (db dt δ b v i p c L xT yT:ℤ):ℤ :=
 d.val (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ) (n.leading-n.leading%2-d.offset*dt) n.secondNumerator
  c b v i p (2*δ) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)
theorem ubf.Line53.lift79{cr79:ℤ}{n:TerminalPointNumbers}{d:Line53}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)+cr79):
  0<=d.atSite n db dt δ b v i p c L xT yT+cr79:=by
 unfold Line53.atSite
 rw[Line53.price,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Line53.val at pr ⊢
 unfold Line53.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
theorem ubf.Line53.lift{n:TerminalPointNumbers}{d:Line53}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)):
  0<=d.atSite n db dt δ b v i p c L xT yT:=by
 unfold Line53.atSite
 rw[Line53.price,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Line53.val at pr ⊢
 unfold Line53.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
namespace ubf
def bonus79(b p T:ℤ):ℤ:=if 0<b/\0<p/\T=0 then 1 else 0
theorem bonus79_nn(b p T:ℤ):0<=bonus79 b p T:=by unfold bonus79;split<;>omega
theorem bonus79_disj{b p T:ℤ}(hT:0<=T):b<=0\/p<=0\/1<=T\/1<=bonus79 b p T:=by
 unfold bonus79;split<;>omega
structure Rules79 (m:Mode53)(P:ℤ)(d:Line53)(S:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0+S*bonus79 b p T
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.far H (k-r+w) G a k r w i xT yT ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+S*bonus79 b p T
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near m.spec G H a r w i L xT yT->0<=d.price k r e w a G c b v i p T u z L xT yT e+S*bonus79 b p T
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+S*bonus79 b p T
def ub79(m:Mode53)(P:ℤ)(d:Line53)(S:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\0<=S/\Rules79 m P d S
def ubq:FifthJet.Trial->Spec
 | .psi=>psiSpec
 | .aux=>auxSpec
 | .skip=>skipSpec
def ujE:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,false,0,0⟩
def urn(mode:FifthJet.Branch):Spec:=
 match mode with
 | .e=>eSpec
 | .d=>dSpec
 | .z=>ujE
def uAYv(mode:FifthJet.Branch)(H t z V:ℤ):Prop:=
 mode=.d->z=0->(4*t= -H->2*H<=V)/\(4*t= -2*H->4*H<=V)
def JLog72(mode:FifthJet.Branch)(H G L:ℤ):Prop:=
 mode=.z->G=H->(0<=L->2*H<=L)/\(4*H<=L->6*H<=L)
structure MixSp74 (sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C S:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->Mode53.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  Mode53.g.far H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near Mode53.g.spec G H a r w i L xT yT->Near (ubq sel) G H a r w i L xT yW ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->Mode53.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).rest*H<=yW)->(G=H->Main (ubq sel) H (k-r+w) L xT yW) ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
theorem uAUV{mode:FifthJet.Branch}{m b ν l y z:ℤ}
 (h:FifthJet.Local mode m b ν l y)(p:0<z->0<=y):
 Info (urn mode) m b ν y z:=by
 cases mode
 ·exact eInfo h p
 ·exact dInfo h p
 ·have hy:y=0:=h.1
  subst y
  constructor<;>simp [urn,ujE]
theorem uA0N{mode:FifthJet.Branch}{m b ν y z:ℤ}
 (h:Info (urn mode) m b ν y z):Info (urn mode) m b 0 y z:=by
 refine⟨h.floor,h.mult,h.plain,h.pole,h.left,h.right,?_,?_,?_,h.m0,h.m1,h.m2,h.m3,h.m4,h.m5,h.m6,h.m7,h.pos,?_,?_⟩
 all_goals intros;omega
theorem jLog72{mode:FifthJet.Branch}{H G b ν L J:ℤ}
 (hp:16<=H)(jet:FifthJet.Local mode (G/H) b ν (L/H) J):JLog72 mode H G L:=by
 intro hm eq
 subst mode G
 have ho:0<H:=by omega
 have e:=jet.2 (Int.ediv_self ho.ne')
 constructor
 ·intro h
  have a:=e.1 (Int.ediv_nonneg h ho.le)
  exact(Int.le_ediv_iff_mul_le ho).mp a
 ·intro h
  have a:=e.2 ((Int.le_ediv_iff_mul_le ho).mpr h)
  exact(Int.le_ediv_iff_mul_le ho).mp a
theorem uA0O{mode:FifthJet.Branch}{H b t z V:ℤ}(hp:16<=H)(hb:H*b=4*(z+t))
  (inf:Info (urn mode) (0/H) b 0 V z)
  (div:mode=.d->z=0->(V+2*b)%8=0):uAYv mode H t z (H*V):=by
 intro d e
 have lo:=inf.floor
 have md:=div d e
 rw[d] at lo
 simp only[urn,dSpec] at lo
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
structure RulesB72 (m:Mode53)(P:ℤ)(d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.price k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.far H (k-r+w) G a k r w i xT yT ->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near m.spec G H a r w i L xT yT->0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
def urj:Spec:=⟨-2,0,-2,-2,-2,-2,0,3,-2,-2,-2,-2,-1,1,-2,-2,-2,false,0,0⟩
theorem uBPZ{m b ν V z:ℤ}(h:FifthJet.Trial.Skip41 m b ν V) :
   Info urj m b ν V z:=by
 refine⟨?_,fun _ _=>h.1,h.2.1,?_,fun _ _=>h.1,fun _ _=>h.1,fun _ _ _=>h.1,
  fun a c g=>((h.2.2 a).2.2 c).1 g,fun a c g=>((h.2.2 a).2.2 c).2 g,
  fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,
  fun a=>(h.2.2 a).1,fun a=>(h.2.2 a).2.1,fun _ _=>⟨h.1,rfl⟩,
  fun _ _=>h.1,Or.inl rfl,?_,fun a c g=>((h.2.2 a).2.2 c).1 (by omega)⟩
 ·simpa [urj] using h.1
 ·intro _ _;simpa [urj] using h.1
 ·intro _ _ _;simpa [urj] using h.1
theorem uDyj{m b ν V z:ℤ}(h:FifthJet.Trial.Skip41 m b ν V) :
  Info urj m b 0 V z:=by
 apply uBPZ (show FifthJet.Trial.Skip41 m b 0 V from ?_)
 refine⟨h.1,h.2.1,fun a=>⟨(h.2.2 a).1,(h.2.2 a).2.1,?_⟩⟩
 intro _
 constructor<;>intro g<;>omega
structure JetRules73 (profile73:Spec)(mode:FifthJet.Branch)(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->Mode53.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero profile73 H (k-r+w) z L xT yJ->uAYv mode H (k-r+w) z yJ ->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0+C*yW+E*yJ
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  Mode53.g.far H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  profile73.low*H<=yJ ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near Mode53.g.spec G H a r w i L xT yT->Near (ubq sel) G H a r w i L xT yW ->
  Near profile73 G H a r w i L xT yJ->JLog72 mode H G L ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->Mode53.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).rest*H<=yW)->(G=H->Main (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->profile73.rest*H<=yJ)->(G=H->Main profile73 H (k-r+w) L xT yJ)->JLog72 mode H G L ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
abbrev uBRt(mode:FifthJet.Branch):=JetRules73 (urn mode) mode
abbrev uAos:=JetRules73 urj .e
structure JRulesB72 (mode:FifthJet.Branch)(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->Mode53.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero (urn mode) H (k-r+w) z L xT yJ->uAYv mode H (k-r+w) z yJ->H∣z ->
  (sel=.psi->z=0->4*(k-r+w)= -2*H -> -4*H<=yW) ->
  0<=d.price k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0+C*yW+E*yJ
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  Mode53.g.far H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  (urn mode).low*H<=yJ ->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near Mode53.g.spec G H a r w i L xT yT->Near (ubq sel) G H a r w i L xT yW ->
  Near (urn mode) G H a r w i L xT yJ->JLog72 mode H G L ->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->Mode53.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).rest*H<=yW)->(G=H->Main (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->(urn mode).rest*H<=yJ)->(G=H->Main (urn mode) H (k-r+w) L xT yJ)->JLog72 mode H G L ->
  (sel=.psi->mode=.d->G=H->4*(k-r+w)=3*H -> -3*H<=yW) ->
  0<=d.price k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
structure MixRules62 (sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  Zero53 k r e w v i->Mode53.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  Mode53.g.far H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  Near Mode53.g.spec G H a r w i L xT yT->Near (ubq sel) G H a r w i L xT yW ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->Mode53.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).rest*H<=yW)->(G=H->Main (ubq sel) H (k-r+w) L xT yW) ->
  (P=2048->H<=2048\/4096<=H) ->
  0<=d.price k r e w a G c b v i p T u z L xT yT e+C*yW
end ubf
theorem ubf.u0R{sel:FifthJet.Trial}{m b ν y z:ℤ}
 (h:FifthJet.Trial.upE sel m b ν y)
 (hp:sel=.psi->m=0->0<z->min 0 b<=y):
 Info (ubq sel) m b ν y z:=by
 cases sel
 ·exact psiInfo h (hp rfl)
 ·exact auxInfo h
 ·exact skipInfo h
theorem ubf.Line53.uAF6{n:TerminalPointNumbers}{d:Line53}
  {db dt δ b v i p c L xT yT a add:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)+add):
  0<=d.atSite n db dt δ b v i p c L xT yT+add:=by
 unfold Line53.atSite
 rw[Line53.price,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Line53.val at pr ⊢
 unfold Line53.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
theorem ukf.uCTW{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:FifthJet.Trial}{C W:ℤ}
  (hH:16<=H)(h16:16∣H)(pwr:H<=2048\/4096<=H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Mode53.g.book H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:MixRules62 sel P d C):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+C*(H*W):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.uAF6 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  rw[gz] at fr book aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) aux)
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_) (farCost hH ht aux)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq) (fun _=>pwr)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
open ucl (uhd)
theorem ukf.uCTX{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:FifthJet.Trial}{C W:ℤ}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Mode53.g.book H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator)
  {P:ℤ}{d:Line53}{u73:ℤ}(db0:0<=db)(dt0:0<=dt)(ds0:0<=δ)(lev:ubJ P H)(valid:MixSp74 sel P d C u73):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+C*(H*W)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply Line53.uAF6 ll le
 rw[<-add_assoc]
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 let sp:=uhd i v (2*n.terminalDenominator+n.finalSource) (G-n.firstDirection) G
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+u73*sp
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  have sz:sp=0:=by unfold sp uhd;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr book aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) aux)
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have sp0:0<=sp:=by unfold sp uhd;rw[if_neg gp.ne'];exact le_max_left _ _
 have sp1:2*r-w+2*i-4*v-δ%2<=sp:=by
  unfold sp uhd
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
  intro up ca
  refine valid.far sp0 sp1 fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_) (farCost hH ht aux)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near sp0 sp1 fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main sp0 sp1 fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
theorem ukf.uA32{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:FifthJet.Trial}{C W E J:ℤ}{mode:FifthJet.Branch}{profile73:Spec}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (eq73:mode=.d->profile73=urn mode)(pen73:profile73.penalty=0)
  (jet:Info profile73 (n.secondNumerator/H) b 0 J n.secondDenominator)
  (je:mode=.d->n.secondNumerator=0->n.secondDenominator=0->(J+2*b)%8=0)
  (jL:JLog72 mode H n.secondNumerator L)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Mode53.g.book H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator/\
    Info profile73 (n.secondNumerator/H) b ν J n.secondDenominator)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:JetRules73 profile73 mode sel P d C E):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply Line53.uAF6 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 rw[<- add_assoc]
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at jet
  rw[gz] at fr book aux jet ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) aux)
   (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) jet)
   (by
    by_cases ed:mode=.d
    ·rw [eq73 ed] at jet
     exact uA0O hH (by linarith only[bet]) jet (fun hm=>je hm gz)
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_) (farCost hH ht aux) (by
    have v:=farCost hH ht jet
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,jet1⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
   (nearCost hH hGdiv hs jet1 zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq) ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) jet eq) jL
 all_goals
  intro ge
  have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
 nlinarith only[jet.mult mt bt,hH]
theorem ukf.uCTV{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:FifthJet.Trial}{C W E J:ℤ}{mode:FifthJet.Branch}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (jet:Info (urn mode) (n.secondNumerator/H) b 0 J n.secondDenominator)
  (je:mode=.d->n.secondNumerator=0->n.secondDenominator=0->(J+2*b)%8=0)
  (negPsi73:sel=.psi->n.secondNumerator=0->n.secondDenominator=0->b= -2 -> -4<=W)
  (mainPsi73:sel=.psi->mode=.d->n.secondNumerator=H->b=3 -> -3<=W)
  (jL:JLog72 mode H n.secondNumerator L)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Mode53.g.book H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator/\
    Info (urn mode) (n.secondNumerator/H) b ν J n.secondDenominator)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:JRulesB72 mode sel P d C E):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance (cash+25*max (2*δ-2) 0) c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply Line53.uAF6 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 rw[<- add_assoc]
 change 0<=d.price k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at jet
  rw[gz] at fr book aux jet ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) aux)
   (zeroCost _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (pole gz) jet)
   (uA0O hH (by linarith only[bet]) jet (fun hm=>je hm gz)) hzdiv (by
    intro ps hz73 b73
    have g73:b= -2:=by
     apply mul_left_cancel₀ (show H≠0 by omega)
     linarith only[bet,hz73,b73]
    have w73:=negPsi73 ps gz hz73 g73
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_) (farCost hH ht aux) (by
    have v:=farCost hH ht jet
    cases mode<;>simp only[urn,eSpec,dSpec,ujE,zero_mul,add_zero] at v ⊢<;>exact v)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,jet1⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
   (nearCost hH hGdiv hs jet1 zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq) ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) jet eq) jL (by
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
 nlinarith only[jet.mult mt bt,hH]
theorem ukf.utj{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:Mode53}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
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
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:Rules53 m P d):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
theorem ukf.site79{c79:ℤ}{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:Mode53}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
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
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:Rules79 m P d c79):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+c79*bonus79 bc cash (2*δ):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.lift79 ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+c79*bonus79 bc cash (2*δ)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+c79*bonus79 bc cash (2*δ):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
theorem ukf.uA30{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:Mode53}
  (hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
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
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:Line53}(lev:ubJ P H)(valid:RulesB72 m P d):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance (cash+25*max (2*δ-2) 0) c L (H*h) (H*S):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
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
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.price k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>pole pm gz))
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
 have far:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.price k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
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
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
private theorem edge66{a h o y g G p m K w r:ℤ}
  (s:uuC 0 a h o y g G 0 p m K w r)
  (src:0<g->y=0)(gp:0<G)(hw:r<w)
  (we:w=2*G+a-r)(up:w<=2*r)(hi:4*G+4*r<5*w):a%4=0:=by
 have pg:p<G:=by
  by_contra! ge
  exact(not_le.mpr hw) (s.atFar gp ge).2
 have gg:=(s.cross gp).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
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
theorem ukf.even53{db dt δ bc cash:ℤ}{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:TerminalPointRows kind n)
  (bc0:0<=bc)(bci:bc<=kind.lowAllowance)(bcz:kind=.zero->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H c:ℤ}(hH:16<=H)(h16:16∣H)
  (hGdiv:H∣n.secondNumerator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  {P:ℤ}{d:Line53}(dz:d.z=0)(lev:ubJ P H)(valid:EvenRules53 P d)
  (src:0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c 0 0 0:=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply Line53.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have hd:H∣2*(k-r+w):=by rw[kt];exact km
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) 0 0 0:=
  pl.frame hH h16 hGdiv hc cn bc0 bci le_rfl (by omega) (by omega) lim
 suffices vv:0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) 0 0 0 0
   (if 0<G then e else 0) by
  simpa only [Line53.price,Line53.val,dz,zero_mul] using vv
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
 obtain⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) hw (.inr (lt_of_not_ge up))
 have edge:i=0->e=0->2*δ=0->4*G+4*r<5*w->a%4=0:=by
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
  have hh:=uABY pr
  change kind.lowAllowance=0 at il
  change n.finalSource=0 at yl
  rw[il,yl] at hh
  have a0:a=n.leading:=by clear*-aa free d0;lia
  rw[a0]
  apply edge66 hh (src gp yl) gp
  all_goals
   clear*-free d0 yl a0 hi hw up0 wq
   dsimp only[G,w,r] at *
   lia
 exact valid.main fr lev hd ⟨⟨hg,ie,hw,wq,w2,w5⟩,edge⟩
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Band53 (P:ℤ)(z y j c x:ℚ):Prop where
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
 rect32x77:P=32->y<=16384\/28672<=y\/64*j<=262144+17*y\/4*z+8192<=y
 mid128x77:P=128->y<=6144\/8192<=y\/2*j+2480<=y
 half1024x77:P=1024->6144<=y\/(j<=128/\c<=0)
 panel78:P=32->y<=21119\/29184<=y\/4*z+32768<=y\/64*j<=262144+17*y\/(y=4*z+8192/\9*j<=73727+y)\/(y=4*z+24576/\9*j<=73727+y)\/(y=4*z+16384/\j+15360<=y)\/(y=4*z+16384/\24*j+2049<=11*y)\/(y=4*z+16384/\7*j<=49151+y)
 panel81:P=32->y<=21119\/31744<=y\/4*z+32768<=y\/64*j<=262144+17*y\/(y=4*z+8192/\7*j<=57343+y)\/(y=4*z+24576/\7*j<=57343+y)\/(y=4*z+16384/\j+15360<=y)\/(y=4*z+16384/\24*j+2049<=11*y)\/(y=4*z+16384/\7*j<=49151+y)
 gridY80:P=128->y<=6144\/7680<=y\/y<=4*z+4096\/4*z+5120<=y\/j<=1899
 panel80:P=32->y<=21119\/31744<=y\/4*z+8192<=y\/64*j<=262144+17*y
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
 fine:128<=P->128*j<=524288+z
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
 uAA3:P=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*j<=17408+68*y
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
 shape78:P=128->y<=4608\/12032<=y\/1000*j<=899376+246*y-276*z\/(10752<=y/\4*z+4096<=y)\/(10240<=y/\4*z+8192<=y)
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
theorem Band53.shape73{P:ℤ}{z y j c x:ℚ}(a:Band53 P z y j c x)(h:P=128) :
 y<=4608\/12032<=y\/1000*j<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y):=by
 rcases a.shape78 h with h0|h1|h2|⟨h3,h4⟩|⟨h3,h4⟩
 ·exact .inl h0
 ·exact .inr (.inl h1)
 ·exact .inr (.inr (.inl h2))
 ·exact .inr (.inr (.inr ⟨by linarith only[h3,h4],h4⟩))
 ·exact .inr (.inr (.inr ⟨h3,by linarith only[h3,h4]⟩))
theorem Band53.narrow64x74{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)(he:P=64) :
 (y<=9856\/17280<=y\/(5*j<=17054+y/\1280*j<=4194304+266*y)) /\
  (y<=12416\/14976<=y\/8*j<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/y=4*z+8192):=
 (band.quad76 he).1
theorem Band53.upper16x74{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)
 (h:P=16):34368<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y):=
 (band.joint76x16k0 h).1.imp_left fun h=>le_trans (by norm_num:(34368:ℚ)<=65536) h
theorem Band53.uBOe{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)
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
theorem Band53.u8E{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)
 (hh:P=32):y<=7040\/32768<=y\/(20*j<=11*y/\(y<=15744\/128*j<=23082+66*y)):=by
 rcases band.price32x73 hh with low|high|⟨mj,rest⟩
 ·exact .inl low
 ·exact .inr (.inl high)
 refine .inr (.inr ⟨mj,?_⟩)
 rcases rest with small|tight
 ·exact .inl small
 by_cases small:y<=15744
 ·exact .inl small
 exact .inr (by linarith only[tight,small])
theorem Band53.uAho{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)
 (hh:P=32):y<=7040\/32768<=y\/20*j<=11*y:=by
 rcases band.u8E hh with a|a|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr a.1)
theorem Band53.ujm{P:ℤ}{z y j c x:ℚ}(band:Band53 P z y j c x)
 (hh:P=64):y<=2304\/32768<=y\/20*j<=11*y:=by
 rcases band.price64 hh with a|a|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr a.1)
def uwV(P:ℤ):Prop:=P=32\/P=64\/P=128\/P=256\/P=512\/P=1024\/P=2048
theorem Band53.cut32{z y j c x:ℚ}(band:Band53 32 z y j c x):
 y<=5504\/(5568<=y/\640*j<=2097152+261*y)\/20*j<=11*y\/32768<=y:=by
 rcases band.band66 rfl with h|h|h
 ·exact Or.inl h
 ·right;right
  rcases band.uAho rfl with a|a|a
  ·exfalso;linarith only[h,a]
  ·exact Or.inr a
  ·exact Or.inl a
 ·exact Or.inr (.inl h)
theorem uASd(j:ℕ)(H:ℤ)(eq:H=((2^j:ℕ):ℤ))(lo:32<=H):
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
theorem band53{H z y j c x:ℤ}(caps:ucG.Joint53 H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)
  (zn:0<=z)(mn:4*z+2*H<=y)(cc:4*c<=4*z+y)(xx:4*x<=8*z+y)
  (dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x) :
  Band53 (min H 2048) z y j c x:=by
 have hle:=min_le_left H 2048
 have mb:4*z+2*min H 2048<=y:=by lia
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast zn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast mb,by exact_mod_cast caps.direct,
  by exact_mod_cast cc,by exact_mod_cast xx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro hh
  exact_mod_cast caps.mid64x79 (by omega)
 ·intro hh
  exact_mod_cast caps.quadGap128x79 (by omega)
 ·intro hh
  exact_mod_cast caps.wide64x79 (by omega)
 ·intro hh
  exact_mod_cast caps.pair128x79 (by omega)
 ·intro hh
  exact_mod_cast caps.pair32x79 (by omega)
 ·intro hh n
  have divH:(2048:ℤ)∣H:=caps.topDiv79 (by omega)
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
  exact_mod_cast caps.rect64x79 (by omega)
 ·intro hh
  exact_mod_cast caps.cube6144x79 (by omega)
 ·intro hh
  exact_mod_cast caps.zero128x79 (by omega)
 ·intro hh k hk
  exact_mod_cast (caps.uv79x128 (by omega) k hk)
 ·intro hh k hk
  exact_mod_cast (caps.uv79x256 (by omega) k hk)
 ·intro hh k hk
  exact_mod_cast (caps.uv79x512 (by omega) k hk)
 ·intro hh
  exact_mod_cast (caps.contour32x77 (by omega))
 ·intro hh
  exact_mod_cast (caps.rect32x77 (by omega))
 ·intro hh
  exact_mod_cast (caps.mid128x77 (by omega))
 ·intro hh
  have eq:H=1024:=by omega
  have v:=caps.half1024x77 eq
  have w:=caps.p1024 eq
  have hc:6144<=y\/(j<=128/\c<=0):=by
   subst H
   clear*-mn cc dz dy dc v w
   omega
  exact_mod_cast hc
 ·intro hh
  exact_mod_cast (caps.panel78 (by omega))
 ·intro hh
  exact_mod_cast (caps.panel81 (by omega))
 ·intro hh
  exact_mod_cast (caps.gridY80 (by omega))
 ·intro hh
  exact_mod_cast (caps.panel80 (by omega))
 ·intro hh
  exact_mod_cast (caps.twin32 (by omega))
 ·intro hh
  exact_mod_cast (caps.joint64_76 (by omega))
 ·intro hh
  exact_mod_cast (caps.joint32_76 (by omega))
 ·intro hh
  exact_mod_cast (caps.joint256_76 (by omega)).1
 ·intro hh
  exact_mod_cast (caps.joint256_76 (by omega)).2.1
 ·intro hh
  exact_mod_cast (caps.joint256_76 (by omega)).2.2.1
 ·intro hh
  exact_mod_cast (caps.joint256_76 (by omega)).2.2.2
 ·intro hp
  exact_mod_cast caps.fine2048 (by omega)
 ·intro hp
  exact_mod_cast caps.fine512 (by omega)
 ·intro hp
  exact_mod_cast caps.fine256 (by omega)
 ·intro hp
  exact_mod_cast caps.fine (by omega)
 ·intro hp
  exact_mod_cast caps.band66 (by omega)
 ·intro hp
  exact_mod_cast caps.uAho (by omega)
 ·intro hp
  have v:=caps.refined64x76 (by omega)
  exact_mod_cast (show y<=9344\/32768<=y\/25*j<=13*y from by omega)
 ·intro hp
  exact_mod_cast caps.low6471 (by omega)
 ·intro hp
  have v:=caps.refined64x76 (by omega)
  exact_mod_cast (show y<=2304\/32768<=y\/(20*j<=11*y/\(y<=9344\/25*j<=13*y)/\2432<=y/\256*j<=9258+132*y) from by clear*-v;omega)
 ·intro hp
  have eq:H=64:=by omega
  have v:=caps.refined64x76 eq
  constructor
  ·exact_mod_cast (show y<=2304\/512*j<=18237+257*y from by clear*-v;omega)
  rw[eq] at dz
  exact_mod_cast (show z<=1280\/1344<=z from by clear*-dz;omega)
 ·intro hp
  have v:=caps.refined32x77 (by omega)
  exact_mod_cast (show y<=7040\/(256*j<=36793+129*y/\(y<=12288\/256*j<=33826+129*y)) from by clear*-v;omega)
 ·intro hp lo
  have eq:H=32:=by lia
  exact_mod_cast caps.rev32 eq (by exact_mod_cast lo)
 ·intro hp
  have eq:H=32:=by lia
  have h:=caps.p32 eq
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
  have h:=caps.p64 eq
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
  have h:=caps.p128 eq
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
  have h:=caps.p256 eq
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
  have h:=caps.p512 eq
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
  have h:=caps.p1024 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=2048/\j<=1/\z=0/\c<=0/\x<=0) \/
    (4096<=y):=by
   rcases h with h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  exact_mod_cast caps.pair1671 (by omega)
 ·intro hp
  exact_mod_cast caps.joint16 (by omega)
 ·intro hp
  have e:H=32:=by lia
  exact_mod_cast extra e
 ·intro hp
  exact_mod_cast caps.uAA3 (by omega)
 ·intro hp
  exact_mod_cast caps.medium68 (by omega)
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
  exact_mod_cast caps.envelope64 (by omega)
 ·intro hp
  exact_mod_cast caps.uBOe (by omega)
 ·intro hp
  exact_mod_cast caps.middle128 (by omega)
 ·intro hp
  exact_mod_cast caps.envelope128 (by omega)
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
  exact_mod_cast caps.pole256x73 (by omega) l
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
  have f:=caps.eleven73 hs
  have proof:(y=4096/\z=0/\c<=0/\j<=1)\/(8192<=y/\c<=0)\/10240<=y:=by lia
  exact_mod_cast proof
 ·intro hp
  exact_mod_cast caps.tight32x74 (by omega)
 ·intro hp
  exact_mod_cast caps.upper16x74 (by omega)
 ·intro hp
  exact_mod_cast caps.quad76 (by omega)
 ·intro hp
  exact_mod_cast caps.triple64x73 (by omega)
 ·intro hp
  exact_mod_cast caps.wedge73 (by omega)
 ·intro hp
  exact_mod_cast caps.shape78 (by omega)
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64 eq).1
  have w:y<=3072\/9472<=y\/65280*j<=2097152+32868*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64 eq).2.1
  have w:y<=8192\/9984<=y\/4*j<=8496+y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64 eq).2.2.1
  have w:y<=8192\/12288<=y\/4*j<=8656+y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64 eq).2.2.2
  have w:y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192):=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(caps.joint32 eq).1
  have w:y<=8832\/15808<=y\/128*j<=18946+67*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(caps.joint32 eq).2.1
  have w:y<=9472\/32768<=y\/7552*j<=2097152+3771*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(caps.joint32 eq).2.2
  have w:y<=20544\/25472<=y\/640*j<=4194304+138*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64v2 eq).1
  have w:y<=8192\/12288<=y\/128*j<=262144+33*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64v2 eq).2
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)):=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(caps.joint32v2 eq)
  have w:y<=20544\/26240<=y\/640*j<=4194304+138*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=512:=by lia
  have h:=(caps.joint512v3 eq).1
  have w:y<=3072\/5120<=y\/j<=267:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=512:=by lia
  have h:=(caps.joint512v3 eq).2
  have w:y<=3072\/5120<=y\/512<=z\/j<=256:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).1
  have w:z=0\/4864<=y\/512*j<=28735+127*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).2.1
  have w:y<=4096\/4864<=y\/512*j<=28735+127*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).2.2.1
  have w:y<=4096\/5376<=y\/512*j<=28735+134*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).2.2.2.1
  have w:y<=4096\/5888<=y\/512*j<=28735+141*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).2.2.2.2.1
  have w:y<=4096\/6400<=y\/j<=2080:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(caps.joint128v3 eq).2.2.2.2.2
  have w:z=0\/6656<=y\/512*j<=28735+148*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(caps.joint64v3 eq)
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192):=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=caps.joint32v4 eq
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
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
theorem uAXL(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<535573)
  (j:ℕ)(J e:K[X])(gd:A.secondG B=J^(2^j))(ed:B.den=e^(2^j))(sites:Finset L):
  let H:=((2^j:ℕ):ℤ)
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
  4*z+2*H<=y/\H∣z/\2*H∣y/\2*H∣∑ x∈sites,uf0 j J x:=by
 intro H z y
 have hj:=A.uAA8 B bn width j J e gd ed
 obtain⟨low,high,ld,_,split⟩:=uABM j hj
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
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
def ub6(m:Mode53)(P:ℤ)(d:Line53):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l /\
 if m=.even then d.z=0/\d.l=0/\EvenRules53 P d
 else Rules53 m P d
def Fee53(m:Mode53)(z y Δ S:ℚ):Prop:=
 match m with
 | .g=>4*S<=21*(8*z+(y-4*z))+12*max 0 Δ
 | .f=>4*S<=24*(8*z+(y-4*z))+8*max 0 Δ
 | .p=>2*S<=28*z+5*(y-4*z)+2*max 0 Δ
 | .a=>2*S<=36*z+5*(y-4*z)
 | .even=>S=0
def Line53.total(d:Line53)(P:ℤ)(db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*(a-d.offset*dt)+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def upH(m:Mode53)(P:ℤ)(db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S /\
  ∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem uAh1{m:Mode53}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P\/m=.even)
  (lev:ubJ P H)
  (d:Line53)(eligible:ub6 m P d)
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
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def u9U(m:Mode53)(P:ℤ)(d:Line53):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\RulesB72 m P d
def uARa(m:Mode53)(P:ℤ)(db dt back δ R z K U y low b v a boost:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x/\Fee53 m z y (8*z+2*K-4*U-4*R) S /\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z))) /\
  (∀ d:Line53,u9U m P d->0<=d.total P db dt (back+boost) δ R z K U y low b v a j c x S) /\
  ∀ d:Line53,ub6 m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem uARa.plain{m:Mode53}{P:ℤ}{db dt back δ R z K U y low b v a boost:ℚ}
 (w:uARa m P db dt back δ R z K U y low b v a boost):
 upH m P db dt back δ R z K U y low b v a:=by
 obtain⟨j,c,x,S,band,fee,_,_,old⟩:=w
 exact⟨j,c,x,S,band,fee,old⟩
theorem uCSu{m:Mode53}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:u9U m P d)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0<=d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:=mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def udV(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\MixRules62 sel P d C
def uiA(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C S74:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\MixSp74 sel P d C S74
def uAYy(sel:FifthJet.Trial)(z y Δ W:ℚ):Prop:=
 match sel with
 | .psi=>2*W<=28*z+5*(y-4*z)+2*max 0 Δ
 | .aux=>2*W<=36*z+5*(y-4*z)
 | .skip=>2*W<=0
def uAQt(mode:FifthJet.Branch)(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\uBRt mode sel P d C E
def u9u(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\uAos sel P d C E
def ule(mode:FifthJet.Branch)(sel:FifthJet.Trial)(P:ℤ)(d:Line53)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\JRulesB72 mode sel P d C E
def JFee72(mode:FifthJet.Branch)(z y J:ℚ):Prop:=
 match mode with
 | .e=>J<=8*z+2*y
 | .d=>J<=4*z+y
 | .z=>J<=0
def uBRu(P:ℤ)(sel:FifthJet.Trial)(db dt back δ R z K U y low b v a j c x S W:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch)(J:ℚ),(JFee72 mode z y J /\
    (mode≠.z->sel=.skip -> ∃ T:ℚ,4*T<=3*(4*z+y) /\
     ∀ (d:Line53)(C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*T)) /\
   ∀ (d:Line53)(C E:ℤ),uAQt mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def uAYw(P:ℤ)(mode:FifthJet.Branch)(sel:FifthJet.Trial)(z y j Δ S J W:ℚ):Prop:=
 ∃d:ℚ,2*(P:ℚ)<=d/\4*z+d<=y /\
  4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ /\ (mode=.e->J<=16*z+2*(y-4*z-d))/\(mode=.d->J<=8*z+(y-4*z-d)) /\
  (sel=.psi->2*W<=28*z+5*(y-4*z-d)+2*max 0 Δ) /\
  (P=64->Cuts72 z y j d) /\
  (P=128->y<=4608\/12032<=y\/1000*j<=899376+194*y-68*z+52*d \/
  (4096<=d/\10752<=y)\/(4096<=d/\10240<=y/\4*z+8192<=y)) /\
  (P=32->(y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720))->(704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y))\/7168<=d)
theorem uCQ4{H z y j d Δ S J W:ℤ}{mode:FifthJet.Branch}{sel:FifthJet.Trial}
 (ex:2*H<=d)(lo:4*z+d<=y)
 (cap:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (jet:J<=FifthJet.Price mode z (y-4*z-d))
 (bill:2*W<=sel.umu z (y-4*z-d) Δ)
 (ok64:min H 2048=64->ucG.umB.Cases z y j d)
 (ok:min H 2048=128->ucG.uxY.Shape z y j d)
 (ok32:min H 2048=32->(y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720))->(704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y))\/7168<=d):
 uAYw (min H 2048) mode sel z y j Δ S J W:=by
 refine⟨(d:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have hh:2*min H 2048<=d:=by omega
  exact_mod_cast hh
 ·exact_mod_cast lo
 ·exact_mod_cast cap
 ·intro he
  subst mode
  simp only[FifthJet.Price] at jet
  exact_mod_cast jet
 ·intro he
  subst mode
  simp only[FifthJet.Price] at jet
  exact_mod_cast jet
 ·intro he
  subst sel
  simp only[FifthJet.Trial.umu] at bill
  exact_mod_cast bill
 ·intro hp
  have t:=ok64 hp
  unfold ucG.umB.Cases at t
  unfold Cuts72
  exact_mod_cast t
 ·intro hp
  have e:=ok hp
  unfold ucG.uxY.Shape at e
  exact_mod_cast e
 ·intro hp
  have t:=ok32 hp
  exact_mod_cast t
def u1Y(P:ℤ)(sel:FifthJet.Trial)(db dt back δ R z K U y low b v a j c x S W orig:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch)(J:ℚ),(JFee72 mode z y J/\uAYw P mode sel z y j (8*z+2*K-4*U-4*R) S J W /\
     (mode≠.z->sel=.skip -> ∃ T:ℚ,4*T<=3*(4*z+y) /\
      ∀ (d:Line53)(C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt orig δ R z K U y low b v a j c x S+C*W+E*T)) /\
   ∀ (d:Line53)(C E:ℤ),ule mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def Grid326(z y j c:ℚ):Prop:=
 y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y=4*z+8192/\((y<=17920/\c<=2*z+256)\/192*j<=502400+67*y))\/(y=4*z+16384/\(j+12288<=y\/1920*j<=11788288+248*y\/(y=16384/\c<=2*z+256)))
def uADP(P:ℤ)(db dt back δ R z K U y low b v a:ℚ)(boost:ℚ:=0)(sp:ℚ:=0)(heavy:ℚ:=0):Prop:=
 ∃ (sel:FifthJet.Trial)(j c x S W:ℚ),Band53 P z y j c x/\Fee53 .g z y (8*z+2*K-4*U-4*R) S /\
  ((∀ d:Line53,ub6 .g P d->0<=d.total P db dt back δ R z K U y low b v a j c x S) /\
   (∀ (d:Line53)(c79:ℤ),ub79 .g P d c79->0<=d.total P db dt back δ R z K U y low b v a j c x S+c79*heavy)) /\
  uAYy sel z y (8*z+2*K-4*U-4*R) W /\
  ujI P sel z y j (8*z+2*K-4*U-4*R) S W /\
  u1Y P sel db dt (back+boost) δ R z K U y low b v a j c x S W back /\
  (uBRu P sel db dt back δ R z K U y low b v a j c x S W/\(P=32->Grid326 z y j c)) /\
  (∀ (d:Line53)(C S74:ℤ),uiA sel P d C S74->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp) /\
  ∀ (d:Line53)(C:ℤ),udV sel P d C->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W
theorem uCSx{sel:FifthJet.Trial}{C W:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:udV sel P d C)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uCSy{sel:FifthJet.Trial}{C W S74 sp:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:uiA sel P d C S74)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+S74*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+S74*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uCSv{sel:FifthJet.Trial}{C W E J:ℤ}{mode:FifthJet.Branch}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:uAQt mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uA3B{sel:FifthJet.Trial}{C W E J:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:u9u sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uCSw{sel:FifthJet.Trial}{C W E J:ℤ}{mode:FifthJet.Branch}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(eligible:ule mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem cast79{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:Line53)(u73 sp:ℤ)(hn:0<=d.n)(hb:0<=d.p)(hd:0<=d.l)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem uBTN{sel:FifthJet.Trial}{mode:FifthJet.Branch}{W J T73 sp heavy:ℤ}{H db dt back δ R z K U y low b v a j c x S k i p L lift paid:ℤ}(inc:paid<=back+lift)
  (caps:ucG.Joint53 H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)(dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x)
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-H)
  (fee:Fee53 .g z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ)(d:Line53),ubJ P H->ub6 .g P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sum79:∀(P:ℤ)(d:Line53)(c79:ℤ),ubJ P H->ub79 .g P d c79 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+c79*heavy)
  (fee2:uAYy sel z y (8*(z:ℚ)+2*K-4*U-4*R) W)
  (rebate:ujI (min H 2048) sel z y j (8*(z:ℚ)+2*K-4*U-4*R) S W)
  (feeJ:JFee72 mode z y J)
  (js73:uAYw (min H 2048) mode sel z y j (8*(z:ℚ)+2*K-4*U-4*R) S J W/\(min H 2048=32->Grid326 z y j c))
  (trialCap73:4*T73<=3*(4*z+y))
  (sumTrial73:mode≠.z->sel=.skip->∀(P:ℤ)(d:Line53)(C E:ℤ),ubJ P H->u9u sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*T73)
  (sumJ:∀(P:ℤ)(d:Line53)(C E:ℤ),ubJ P H->uAQt mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*J)
  (sumB:∀(P:ℤ)(d:Line53)(C E:ℤ),ubJ P H->ule mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j+C*W+E*J)
  (sum2:∀(P:ℤ)(d:Line53)(C:ℤ),ubJ P H->udV sel P d C ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W)
  (sumSp:∀(P:ℤ)(d:Line53)(C S74:ℤ),ubJ P H->uiA sel P d C S74 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+S74*sp):
  uADP (min H 2048) db dt back δ R z K U y low b v a lift sp heavy:=by
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have hh:=le_trans hl (neg_le_neg (min_le_left H 2048))
 have cnv:(↑(back+lift):ℚ)=(back:ℚ)+lift:=by push_cast<;>rfl
 refine⟨sel,j,c,x,S,W,band53 caps extra zn mn cc xx dz dy dc dx,fee,
  ⟨fun d ok=>uAh1 hk hi hp (.inl hh) lev d ok (sum _ d lev ok),
   fun d c79 ok=>cast79 hk hi hp hh lev d c79 heavy ok.1 ok.2.1 ok.2.2.1 (sum79 _ d c79 lev ok)⟩,fee2,rebate,
  ⟨mode,J,⟨feeJ,js73.1,fun em sk=>⟨T73,by exact_mod_cast trialCap73,
     fun d C E ok=>uA3B hk hi hp hh lev d ok (sumTrial73 em sk _ d C E lev ok)⟩⟩,fun d C E ok=>?_⟩,
  ⟨⟨mode,J,⟨feeJ,fun em sk=>⟨T73,by exact_mod_cast trialCap73,
     fun d C E ok=>uA3B hk hi hp hh lev d ok (sumTrial73 em sk _ d C E lev ok)⟩⟩,
   fun d C E ok=>uCSv hk hi hp hh lev d ok (sumJ _ d C E lev ok)⟩,js73.2⟩,
  fun d C S74 ok=>uCSy (sp:=sp) hk hi hp hh lev d ok (sumSp _ d C S74 lev ok),
  fun d C ok=>uCSx hk hi hp hh lev d ok (sum2 _ d C lev ok)⟩
 rw[<-cnv]
 exact uCSw hk hi inc hh lev d ok (sumB _ d C E lev ok)
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
def uAYj(db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 4*zDen+32<=degY/\((8*zDen+2*degK-4*degU-4*degR<=0 /\
  3130403323155584+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne<=2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow) \/
  (0<=8*zDen+2*degK-4*degU-4*degR /\
  3130403323155584-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne<=3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow))
def uAYs(P:ℤ)(db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (P=32->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back))) /\
 (P=64->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back))) /\
 (P=128->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back)))
