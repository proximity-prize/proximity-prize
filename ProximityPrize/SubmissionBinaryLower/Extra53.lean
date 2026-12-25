import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.sub (.mul 2 (.v 3)) (.sub (.v 4) (.v 5))) (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2))
private noncomputable def fz1:FQC.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.v 6)
private noncomputable def fz2:FQC.R:=.eq (.v 7) (.mul 2 (.v 3))
private noncomputable def fz3:FQC.R:=.eq (.v 6) (.sub (.add (.v 7) (.v 5)) (.v 4))
private noncomputable def fz4:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 17)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.v 15)) (.k 0)
private noncomputable def fz5:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 16)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.v 15))
private noncomputable def fz6:FQC.R:=.le (.v 16) (.v 17)
private noncomputable def fz7:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 17)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.v 15)) (.v 18)) (.k 0)
private noncomputable def fz8:FQC.R:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 16)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.v 15)) (.v 18))
private noncomputable def fz9:FQC.R:=.lt (.mul 4 (.add (.sub (.add (.v 4) (.sub (.sub (.v 0) (.mul 2 (.v 5))) (.v 6))) (.add (.sub (.sub (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 5)) (.v 6)) (.v 9)) (.v 10))) (.add (.sub (.add (.sub (.v 1) (.v 2)) (.v 5)) (.v 9)) (.v 10)))) (.v 3)
private noncomputable def fz10:FQC.R:=.eq (.v 3) (.mul 4 (.add (.sub (.add (.v 4) (.v 0)) (.add (.mul 2 (.v 7)) (.v 8))) (.sub (.v 1) (.v 2))))
private noncomputable def fz11:FQC.R:=.lt (.v 3) (.mul 4 (.add (.sub (.add (.v 4) (.sub (.sub (.v 0) (.mul 2 (.v 5))) (.v 6))) (.add (.sub (.sub (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 5)) (.v 6)) (.v 9)) (.v 10))) (.add (.sub (.add (.sub (.v 1) (.v 2)) (.v 5)) (.v 9)) (.v 10))))
private noncomputable def fz12:FQC.R:=.lt (.mul 4 (.add (.v 4) (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.v 3)
private noncomputable def fz13:FQC.R:=.eq (.v 3) (.mul 4 (.add (.sub (.add (.v 4) (.v 0)) (.v 1)) (.v 2)))
private noncomputable def fz14:FQC.R:=.lt (.v 3) (.mul 4 (.add (.v 4) (.add (.sub (.v 0) (.v 1)) (.v 2))))
private noncomputable def fz15:FQC.R:=.lt (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.v 3)
private noncomputable def fz16:FQC.R:=.eq (.v 4) (.k 0)
private noncomputable def fz17:FQC.R:=.lt (.v 3) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fz18:FQC.R:=.lt (.sub (.v 1) (.v 2)) (.v 0)
private noncomputable def fz19:FQC.R:=.eq (.k 0) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fz20:FQC.R:=.lt (.v 0) (.sub (.v 1) (.v 2))
private noncomputable def fz21:FQC.R:=.lt (.v 3) (.sub (.mul 4 (.v 1)) (.mul 2 (.add (.v 0) (.v 2))))
private noncomputable def fz22:FQC.R:=.le (.mul 2 (.v 4)) (.add (.v 0) (.v 2))
private noncomputable def fz23:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz24:FQC.R:=.le (.mul 4 (.sub (.add (.v 1) (.v 5)) (.v 4))) (.v 3)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3],[1,1,1,1]⟩]
private theorem fzk0:FQC.allOk 8 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz4,fz5,fz6],[1,1,1]⟩]
private theorem fzk1:FQC.allOk 18 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz7,fz8,fz6],[1,1,1]⟩]
private theorem fzk2:FQC.allOk 19 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz9,fz10],[1,1]⟩,⟨[fz11,fz10],[1,(-1)]⟩,⟨[fz9,fz10],[1,1]⟩,⟨[fz11,fz10],[1,(-1)]⟩]
private theorem fzk3:FQC.allOk 11 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz12,fz13],[1,1]⟩,⟨[fz14,fz13],[1,(-1)]⟩,⟨[fz12,fz13],[1,1]⟩,⟨[fz14,fz13],[1,(-1)]⟩,⟨[fz15,fz13,fz16],[1,1,4]⟩,⟨[fz17,fz13,fz16],[1,(-1),(-4)]⟩,⟨[fz12,fz13],[1,1]⟩,⟨[fz14,fz13],[1,(-1)]⟩,⟨[fz15,fz13,fz16],[1,1,4]⟩,⟨[fz17,fz13,fz16],[1,(-1),(-4)]⟩]
private theorem fzk4:FQC.allOk 5 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz18,fz19],[4,(-1)]⟩,⟨[fz20,fz19],[4,1]⟩,⟨[fz18,fz19],[4,(-1)]⟩,⟨[fz20,fz19],[4,1]⟩]
private theorem fzk5:FQC.allOk 3 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz21,fz22,fz23,fz24],[1,2,4,1]⟩,⟨[fz21,fz22,fz23,fz24],[1,2,4,1]⟩]
private theorem fzk6:FQC.allOk 6 fzc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure Point39.Place53 (k r w a e G C v i b p T u:ℤ):Prop where
 basic:0≤r ∧ -i≤k∧2*w-r-6*i≤4*k
 lead:0≤a
 src:e=0∨e=1
 par:(r-e)%2=0
 low:0≤ i∧0≤v∧i+v≤1
 three:v=1 → a=1∧w+4≤2*k∧1≤r
 so:4*v-3*i+b≤2*k-w
 zero:G=0 → Zero53 k r e w v i
 pos:0<G → i+v≤e∧2*C≤r+i
 far:0<G → G≤C → 2*G-i≤r∧w≤r
 near:0<G → C<G → k=r-w → 3*w≤2*r+3*i-4*v∧(v=1 → 2≤r)
 peak:16≤G → r<w → (a+2*G-w-r≤0∨r+i<w) →
  w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2
 pay:Reserve53 k r w e v i a G p T u
theorem Point39.Place53.frame {k r w a e G C v i b p T u H c z L xT:ℤ}
  (q:Place53 k r w a e G C v i b p T u)
  (hH:16≤H) (h16:16∣H) (hg:H∣G) (hc:c=G-H*((G/H)%2)) (cn:0≤c)
  (b0:0≤b) (bi:b≤ i) (zn:0≤z) (ln: -H≤L) (xn: -2*H≤xT) (lim:a≤2*r+i+1):
  Frame53 k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain ⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact ⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.lead,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,h16,q.pay,lim⟩
private theorem placeShape53 {i a h o y g G e C m k w r v b p T u:ℤ}
  (s:TShape47 i a h o y g G e C m k w r) (gn:0≤G)
  (vl:0≤v∧i+v≤1)
  (three:v=1 → a=1∧w+4≤2*k∧1≤r)
  (so:4*v-3*i+b≤2*k-w)
  (z:G=0 → v=1 → e=0∧2≤r∧w≤0∧(w<0 → 1-w≤k))
  (pos:0<G → v=1 → e=1)
  (nr:0<G → C<G → v=1 → 2≤r)
  (main:16≤G → r<w → a+2*G-w-r≤0 → v=1 → w≤2*r+i-4*v)
  (pay:Reserve53 k r w e v i a G p T u): Place53 k r w a e G C v i b p T u:=by
 have lo:=s.low
 refine ⟨s.basic gn,s.lead,s.src,s.parity,⟨by omega,vl⟩,three,so,?_,?_,s.atFar,?_,?_,pay⟩
 ·intro eq
  obtain ⟨l,gg,n⟩:=s.atZero eq
  exact ⟨s.zero eq,l,gg,n,z eq⟩
 ·intro gp
  have cc:=s.pay
  have f:=s.first
  have ep:=s.src
  have ei:=s.pos gp
  have ev:=pos gp
  clear * - vl cc f ep ei ev lo
  by_cases h:i=1
  ·have :=ei h;omega
  by_cases h:v=1
  ·have :=ev h;omega
  omega
 ·intro gp ce kw
  refine ⟨?_,nr gp ce⟩
  have t:=s.atNear gp ce kw
  by_cases y:v=1
  ·have :=three y;omega
  omega
 intro hg hw cut
 have gp:0<G:=by omega
 have pg:C<G:=by
  by_contra! ge
  exact (not_le.mpr hw) (s.atFar gp ge).2
 have lf:a+2*G-w-r≤0:=by
  rcases cut with act|up
  ·exact act
  have hk:=(s.basic gn).2.1
  have eq:=s.pay
  have gg:=(s.cross gp).1 pg
  have tri:=s.triS
  clear * - hk up eq gg tri
  omega
 obtain ⟨eq,h2,h5⟩:=s.atMain hg pg lf hw
 refine ⟨eq,?_,h5⟩
 by_cases u:v=1
 ·exact main hg hw lf u
 omega
private theorem free53 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b p:ℤ}
  (pr:TerminalPointRows kind n)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b≤n.resultantDirection)
  (ticket:Ticket53 kind n 0 0 p):
  Place53 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.leading n.finalSource n.secondNumerator n.crossPolynomial kind.threeCredit kind.lowAllowance b p 0 0:=by
 obtain ⟨_,_,_,_,_,_,hi,hv,hv1,_⟩:=wall1_basic pr
 have oo (v:kind.threeCredit=1):n.finalSource=(if 0<n.secondNumerator then 1 else 0):=by
  apply pr.originY1
  cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at v ⊢
 apply placeShape53 (plainShape52 pr) pr.second_numerator_nonneg _ _ _ _ _ _ _ (ticket.free pr)
 ·by_cases v:kind.threeCredit=1
  ·have :=(hv1 v).1;omega
  omega
 ·exact fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f8 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,so,pr.det_eq,pr.S_eq,trivial⟩
 ·intro eq v
  exact ⟨by simpa [eq] using oo v,(wall1_caseA_bounds pr eq).2.2.2.2.2 v⟩
 ·intro gp v
  simpa [gp] using oo v
 ·exact fun gp pg=>(wall1_caseB_lt pr gp pg).2.2.2.2
 intro hg hw lf _
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by omega) hw
 rcases hcase with ⟨_,_,t,_⟩|bad
 ·exact t
 exact (not_lt.mpr lf bad.2.2.2.2.2.1).elim
theorem TMove51.place53 {db dt d b p:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt d kind n) (pr:TerminalPointRows kind n)
  (b0:0≤b) (bi:b≤kind.lowAllowance) (bcz:kind=.zero → b=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b≤n.resultantDirection)
  (pn:0≤p) (ticket:Ticket53 kind n db dt p):
  let k:=n.determinantRoot-2*db-dt
  let r:=2*n.terminalDenominator+n.finalSource-db-dt-d+d%2
  let w:=n.secondNumerator-n.firstDirection+db-d+d%2
  ∃a:ℤ,Place53 k r w a n.finalSource n.secondNumerator n.crossPolynomial
    kind.threeCredit kind.lowAllowance b p (2*d) (d%2) ∧
   a-a%2+2*(2*d)-2*(d%2)≤n.leading-n.leading%2 ∧
   n.leading-n.leading%2-dt≤a-a%2+2*(2*d)-2*(d%2) ∧
   a≤2*r+kind.lowAllowance+1 ∧
   (0<n.secondNumerator →
    n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)=a+2*n.secondNumerator-w-r ∧
    n.leading-(n.determinantRoot+2*(n.secondNumerator-n.firstDirection))=a-(k+2*w)):=by
 dsimp only
 have h:n.leading≤2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance+1:=by
  have :=pr.first_factor
  have :=pr.second_factor
  have :=pr.D_eq
  have :=pr.middle_lower
  have :=pr.cross_polynomial_nonneg
  have :=pr.first_source_simple
  omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·refine ⟨n.leading,?_,by omega,by omega,by omega,by intro;constructor<;>omega⟩
  simpa using free53 pr so ticket
 ·obtain ⟨dk,dr,dw,de⟩:=raw.paid pr
  have z:=raw.noG
  have bn:b=0:=by have :=raw.low;omega
  refine ⟨0,?_,by have :=pr.leading_nonneg;omega,by omega,by omega,by intro g;omega⟩
  rw[dk,dr,dw,de,z,raw.low,raw.three,bn]
  simp only[sub_self,Int.zero_emod,add_zero,mul_zero]
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _=>⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,Reserve53.raw pn⟩
  all_goals intro z;omega
 ·refine ⟨n.leading-4*d+2*(d%2),?_,by omega,by have :=raw.pos;omega,by
   have :=raw.b
   have :=pr.first_factor
   have :=pr.second_factor
   have :=pr.D_eq
   have :=pr.cross_polynomial_nonneg
   have :=pr.first_source_simple
   omega,by intro;constructor<;>omega⟩
  rw[mul_zero,sub_zero,sub_zero,add_zero,show
   2*n.terminalDenominator+n.finalSource-2*d-d=2*n.terminalDenominator+n.finalSource-3*d by ring]
  have h:=raw.three
  have lo:=raw.normalize pr |>.low
  apply placeShape53 (raw.normalize pr) pr.second_numerator_nonneg (by omega) _
   (raw.so pr b bi bcz) _ _ _ _ (ticket.fixed pr raw)
  all_goals intros;omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
def Mode53.bare (m:Mode53) (b:ℤ):ℤ :=
 match m with
 | .g | .f => min 0 b
 | _ => 0
def Mode53.book (m:Mode53) (H G z b ν S:ℤ):Prop :=
 match m with
 | .g => FifthJet.Trial.Table45 (G/H) (z/H) b ν S
 | .f => FifthJet.Trial.TableC47 (G/H) (z/H) b ν S
 | .even => False
 | _ => Info m.spec (G/H) b ν S z
theorem Mode53.book.info {m:Mode53} {H G z b ν S:ℤ}
  (a:m.book H G z b ν S) (mg:1≤G/H) (bp:0≤b) (np:0≤ν):
  ∃z0:ℤ,Info m.spec (G/H) b ν S z0:=by
 cases m with
 | g=>exact ⟨_,gInfo45 mg bp np a⟩
 | f=>exact ⟨_,pInfo45 mg bp np a⟩
 | p|a=>exact ⟨z,a⟩
 | even=>exact False.elim a
variable {m:Mode53} {H G z b h S L k r w a i t:ℤ}
theorem Mode53.book.zero (book:m.book H 0 z b (m.bare b) S)
  (hH:16≤H) (hz:0≤z) (hzdiv:H∣z) (hb:H*b=4*(z+t)) (hl:b%2=0→0≤L)
  (hx:4∣b→0≤h) (pole:m=.p∨m=.a → b= -1 → -1≤h):
  m.zero H t z L (H*h) (H*S):= by
 cases m with
 | g=>exact zero45 t hH hz hzdiv hb hl hx book
 | f=>exact zeroP45 t hH hz hzdiv hb hl hx book
 | p=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inl rfl)) book
 | a=>exact zeroCost t hH hz hzdiv hb hl hx (pole (.inr rfl)) book
 | even=>exact False.elim book
theorem Mode53.book.far (book:m.book H G z b (m.bare b) S)
  (hH:16≤H) (hb:H*b=4*(k-r+w)) (mg:1≤G/H)
  (hx:G=H→0<b→b%4=1→0≤h)
  (neg:m=.f → k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w):
  m.far H (k-r+w) G a k r w i (H*h) (H*S):=by
 cases m with
 | g=>
  refine ⟨far45 hH hb mg book,?_⟩
  intro eq one
  have eb:b=1:=mul_left_cancel₀ (show H≠0 by omega) (by rw[hb,one,mul_one])
  exact mul_nonneg (by omega) (hx eq (by omega) (by omega))
 | f=>exact ⟨farP45 hH hb mg book,neg rfl⟩
 | p|a=>exact farCost (K:=k) (w:=w) (r:=r) hH hb book
 | even=>exact False.elim book
private theorem seven53 (book:m.book H G z b (m.bare b) S) (hH:16≤H) (hb:H*b=4*t)
  (eq:G=H) (seven:7*H≤4*t):
  (4*t=7*H ∧ -(match m with | .g=>8 | .f=>9 | _=>6)*H≤H*S)∨8*H≤4*t:=by
 have bg:7≤ b:=by by_contra! h';nlinarith only[hb,h',hH,seven]
 rcases eq_or_lt_of_le bg with b7|b8
 ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
  refine .inl ⟨by rw[←b7] at hb;omega,?_⟩
  have val: -(match m with | .g=>8 | .f=>9 | _=>6)≤S:=by
   cases m with
   | g=>
    change FifthJet.Trial.Table45 _ _ _ _ _ at book
    exact (book.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   | f=>
    change FifthJet.Trial.TableC47 _ _ _ _ _ at book
    exact (book.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   | p=> exact (show Info Mode53.p.spec _ _ _ _ _ from book).m7 hp bg
   | a=> exact (show Info Mode53.a.spec _ _ _ _ _ from book).m7 hp bg
   | even=>exact False.elim book
  exact (mul_le_mul_of_nonneg_right val (show 0≤H by omega)).trans_eq (mul_comm _ _)
 exact .inr (by nlinarith only[hb,hH,show 8≤b by omega])
theorem Mode53.book.main (book:m.book H G z b (m.bare b) S)
  (hH:16≤H) (hb:H*b=4*t) (mg:1≤G/H) (ht:0≤t)
  (hL0:b%2=0→0≤L) (hh4:4∣b→ -1≤h) (hh1:G=H→0<b→b%4=1→0≤h):
  m.main H t G L (H*h) (H*S):=by
 have tm:=costMainMult37 hH hb hL0 hh4
 have bt:0≤b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have z0:m.bare b=0:=by cases m<;>simp[Mode53.bare,min_eq_left bt]
 obtain ⟨_,lp⟩:=(show m.book H G z b 0 S from z0 ▸ book).info mg bt le_rfl
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  by cases m<;>exact seven53 book hH hb⟩
 intro ge
 have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
theorem fourD53 (hz:H∣z) (hb:H*b=4*(z+k-r+w)):H∣4*(k-r+w):=by
 obtain ⟨s,rfl⟩:=hz
 exact ⟨b-4*s,by linarith only[hb]⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def Point39.Line53.offset (d:Line53):ℤ:=if d.a<0 then 1 else 0
def Point39.Line53.atSite (d:Line53) (n:TerminalPointNumbers)
  (db dt δ b v i p c L xT yT:ℤ):ℤ :=
 d.val (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ) (n.leading-n.leading%2-d.offset*dt) n.secondNumerator
  c b v i p (2*δ) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)
theorem Point39.Line53.lift {n:TerminalPointNumbers} {d:Line53}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt≤a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)≤n.leading-n.leading%2)
  (pr:0≤d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)):
  0≤d.atSite n db dt δ b v i p c L xT yT:=by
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
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f18 ProximityPrize.SubmissionBinaryLower.fzk1 0 ⟨ζ,pr,(mul_le_mul_of_nonneg_left le (le_of_not_gt an)),trivial⟩
namespace Point39
def TSpec62 : FifthJet.Trial → Spec
 | .psi => psiSpec
 | .aux => auxSpec
 | .skip => skipSpec
structure MixRules62 (sel:FifthJet.Trial) (P:ℤ) (d:Line53) (C:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.g.zero H (k-r+w) z L xT yT →
  Zero (TSpec62 sel) H (k-r+w) z L xT yW →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 far:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.g.far H (k-r+w) G a k r w i xT yT →
  (TSpec62 sel).low*H+(TSpec62 sel).penalty*min 0 (4*(k-r+w))≤yW →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW
 near:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.g.spec G H a r w i L xT yT → Near (TSpec62 sel) G H a r w i L xT yW →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.g.main H (k-r+w) G L xT yT →
  (2*H≤G→(TSpec62 sel).rest*H≤yW) → (G=H → Main (TSpec62 sel) H (k-r+w) L xT yW) →
  0≤d.price k r e w a G c b v i p T u z L xT yT e+C*yW
end Point39
theorem Point39.infoMix62 {sel:FifthJet.Trial} {m b ν y z:ℤ}
 (h:FifthJet.Trial.Higher42 sel m b ν y)
 (hp:sel=.psi → m=0 → 0<z → min 0 b≤y):
 Info (TSpec62 sel) m b ν y z:=by
 cases sel
 ·exact psiInfo h (hp rfl)
 ·exact auxInfo h
 ·exact skipInfo h
theorem Point39.Line53.liftMix62 {n:TerminalPointNumbers} {d:Line53}
  {db dt δ b v i p c L xT yT a add:ℤ}
  (lo:n.leading-n.leading%2-dt≤a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)≤n.leading-n.leading%2)
  (pr:0≤d.price (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)+add):
  0≤d.atSite n db dt δ b v i p c L xT yT+add:=by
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
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f19 ProximityPrize.SubmissionBinaryLower.fzk2 0 ⟨ζ,pr,(mul_le_mul_of_nonneg_left le (le_of_not_gt an)),trivial⟩
theorem TMove51.localMix62 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H b L h c S:ℤ} {sel:FifthJet.Trial} {C W:ℤ}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:Mode53.g.book H n.secondNumerator n.secondDenominator b (Mode53.g.bare b) S)
  (pole:n.secondNumerator=0 → b= -1 → -1≤h)
  (aux:Info (TSpec62 sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧Mode53.g.book H n.secondNumerator n.secondDenominator b ν S∧
    Info (TSpec62 sel) (n.secondNumerator/H) b ν W n.secondDenominator)
  {P:ℤ} {d:Line53} (lev:Level53 P H) (valid:MixRules62 sel P d C):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S)+C*(H*W):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
 apply Line53.liftMix62 ll le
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
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk3 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk3 1 ⟨ζ,hb,trivial⟩)
 have hd:=fourD53 hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Mode53.g.book H G _ _ _ _ at book
  change Info _ (G/H) _ _ _ _ at aux
  rw[gz] at fr book aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 0 ⟨ζ,bet,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 1 ⟨ζ,bet,trivial⟩))
   hL0 (hh0 gz) (fun _=>pole gz)) (zeroCost _ hH zn hzdiv (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 2 ⟨ζ,bet,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 3 ⟨ζ,bet,trivial⟩)) hL0 (hh0 gz) (pole gz) aux)
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 4 ⟨ζ,bet,gz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 5 ⟨ζ,bet,gz,trivial⟩)
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W):=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (far_parity6438 (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 (fun h=>by cases h)) (farCost hH ht aux)
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(wall1_caseB_lt pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk5 0 ⟨ζ,ht,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk5 1 ⟨ζ,ht,trivial⟩)
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+i)≤H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)≤H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f6 ProximityPrize.SubmissionBinaryLower.fzk6 0 ⟨ζ,cp,pr.first_denominator_nonneg,nm,trivial⟩
  have xl: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H∨2*H≤G:=by
   rcases charge37 hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4) (nearCost hH hGdiv hs aux1 zero np mx ll xx xx4)
 by_cases wr:w≤r
 ·exact far wr (Or.inr (by clear * - near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0≤k-r+w:=by
  have hk: -i≤k:=pl.basic.2.1
  have il:i+v≤1:=pl.low.2.2
  have vn:0≤v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>mainCost hH ht ht0 hL0 hh4 (hh1 eq) aux eq)
 intro ge
 have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0≤b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
theorem TMove51.local53 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H b L h c S:ℤ} {m:Mode53}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:m.book H n.secondNumerator n.secondDenominator b (m.bare b) S)
  (pole:m=.p∨m=.a → n.secondNumerator=0 → b= -1 → -1≤h)
  (hn:m=.f → 0<n.secondNumerator →
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 →
   n.leading+2*n.secondNumerator≤n.determinantRoot+2*(n.secondNumerator-n.firstDirection) ∨
   n.secondNumerator+n.firstDenominator-n.crossPolynomial≤
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧m.book H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ} {d:Line53} (lev:Level53 P H) (valid:Rules53 m P d):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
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
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk3 2 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk3 3 ⟨ζ,hb,trivial⟩)
 have hd:=fourD53 hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.book H G _ _ _ _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (book.zero hH zn hzdiv (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 6 ⟨ζ,bet,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 7 ⟨ζ,bet,trivial⟩))
   hL0 (hh0 gz) (fun pm=>pole pm gz))
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 8 ⟨ζ,bet,gz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk4 9 ⟨ζ,bet,gz,trivial⟩)
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (far_parity6438 (K:=k) (r:=r) (w:=w) hH ht hL0)
   (book.far hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G≤n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial≤n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(wall1_caseB_lt pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk5 2 ⟨ζ,ht,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk5 3 ⟨ζ,ht,trivial⟩)
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+i)≤H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)≤H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f6 ProximityPrize.SubmissionBinaryLower.fzk6 1 ⟨ζ,cp,pr.first_denominator_nonneg,nm,trivial⟩
  have xl: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H∨2*H≤G:=by
   rcases charge37 hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w≤r
 ·exact far wr (Or.inr (by clear * - near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0≤k-r+w:=by
  have hk: -i≤k:=pl.basic.2.1
  have il:i+v≤1:=pl.low.2.2
  have vn:0≤v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (book.main hH ht mg ht0 hL0 hh4 hh1)
private theorem edge66 {a h o y g G p m K w r:ℤ}
  (s:TShape47 0 a h o y g G 0 p m K w r)
  (src:0<g → y=0) (gp:0<G) (hw:r<w)
  (we:w=2*G+a-r) (up:w≤2*r) (hi:4*G+4*r<5*w):a%4=0:=by
 have pg:p<G:=by
  by_contra! ge
  exact (not_le.mpr hw) (s.atFar gp ge).2
 have gg:=(s.cross gp).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
 have me:=s.factor
 have yo:=s.org
 have gn:=s.num
 have bound:w≤m:=by omega
 have zero:h=0:=by
  by_contra ne
  have tight:4*((max 0 (o+2*g-(m+1)/2-h-0)+1)/2)≤2*r-w:=by omega
  omega
 have gp0:0<g:=by omega
 have zy:=src gp0
 omega
theorem TMove51.even53 {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:TMove51 db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:Ticket53 kind n db dt cash)
  {H c:ℤ} (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  {P:ℤ} {d:Line53} (dz:d.z=0) (lev:Level53 P H) (valid:EvenRules53 P d)
  (src:0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c 0 0 0:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.place53 pr bc0 bci bcz so pn ticket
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
 obtain ⟨cn,hcases,_⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:Frame53 k r e w a H G c bc v i cash (2*δ) (δ%2) 0 0 0:=
  pl.frame hH h16 hGdiv hc cn bc0 bci le_rfl (by omega) (by omega) lim
 suffices vv:0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) 0 0 0 0
   (if 0<G then e else 0) by
  simpa only [Line53.price,Line53.val,dz,zero_mul] using vv
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  rw[gz] at fr ⊢
  rw[ite_eq_right (lt_irrefl _)]
  apply valid.zero fr lev hd st
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H
  obtain ⟨s,hs⟩:=hd
  rcases (show s=0∨1≤s∨s≤ -1 by omega) with hr|hr|hr
  ·left;rw[hr,mul_zero] at hs;omega
  ·right;left;nlinarith only[hs,hr,hH]
  right;right;nlinarith only[hs,hr,hH]
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have ie: i+v≤e:=(pl.pos gp).1
 rw[ite_eq_left gp]
 by_cases up:w≤r+i
 ·exact valid.small fr lev hd hg ie up
 have hw:r<w:=by have t:0≤ i:=pl.low.1;clear * - up t;omega
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) hw (.inr (lt_of_not_ge up))
 have edge:i=0 → e=0 → 2*δ=0 → 4*G+4*r<5*w → a%4=0:=by
  intro il yl tl hi
  have d0:δ=0:=by omega
  have free:db=0∧dt=0:=by
   rcases mv with mv|⟨_,_,raw⟩|⟨_,_,_,_,raw⟩
   ·exact ⟨mv.1,mv.2.1⟩
   ·exact (absurd raw.noG (ne_of_gt gp))
   ·have :=raw.pos;omega
  have aa:=(eq gp).2
  have vn:0≤v:=pl.low.2.1
  have up0:w≤2*r:=by clear * - w2 vn il;omega
  have hh:=plainShape52 pr
  change kind.lowAllowance=0 at il
  change n.finalSource=0 at yl
  rw[il,yl] at hh
  have a0:a=n.leading:=by clear * - aa free d0;omega
  rw[a0]
  apply edge66 hh (src gp yl) gp
  all_goals
   clear * - free d0 yl a0 hi hw up0 wq
   dsimp only[G,w,r] at *
   omega
 exact valid.main fr lev hd ⟨⟨hg,ie,hw,wq,w2,w5⟩,edge⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Band53 (P:ℤ) (z y j c x:ℚ):Prop where
 zn:0≤z
 fine2048:2048≤P→2048*j≤524288+z
 fine256:256≤P→256*j≤524288+z
 fine:128≤P→128*j≤524288+z
 band66:P=32→y≤5504 ∨ 7424<y ∨ (5568≤y∧640*j≤2097152+261*y)
 layer32:P=32→y≤7040 ∨ 32768≤y ∨ 20*j≤11*y
 sharp64:P=64→y≤9344 ∨ 32768≤y ∨ 25*j≤13*y
 layer64:P=64→y≤2560 ∨ 32768≤y ∨ 20*j≤11*y
 rev32:P=32→18624≤y→19200≤y ∨ 3*j≤16834+y
 mn:4*z+2*P≤y
 cap:j≤y
 cc:4*c≤4*z+y
 xx:4*x≤8*z+y
 p32:P=32→
  (64≤y∧y≤12736∧1152*j≤8388608+164*y) ∨
  (12800≤y∧y≤14016∧896*j≤6291456+149*y) ∨
  (14080≤y∧y≤15104∧640*j≤4194304+138*y∧z≤3744) ∨
  (15168≤y∧y≤15744∧384*j≤2097152+131*y∧z≤3904) ∨
  (15808≤y∧y≤18560∧3*j≤16819+y∧z≤4608) ∨
  (18624≤y)
 p64:P=64→
  (y=128∧z=0∧c≤0∧x≤0) ∨
  (y=256∧z=0∧c≤0) ∨
  (384≤y∧y≤3072∧z≤704) ∨
  (3200≤y∧y≤9344∧256*j≤8319+164*y) ∨
  (9472≤y∧y≤10880∧3*j≤8319+y) ∨
  (11008≤y)
 p128:P=128→
  (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
  (y=512∧j≤278∧z=0∧c≤0) ∨
  (y=768∧j≤278) ∨
  (1024≤y∧y≤3840∧2*j+160≤y) ∨
  (4096≤y∧y≤6144∧2*j+z≤y+120∧z≤1408) ∨
  (6400≤y)
 p256:P=256→
  (y=512∧j≤1∧z=0∧c≤0∧x≤0) ∨
  (y=1024∧j≤64∧z=0∧c≤0) ∨
  (y=1536∧j≤172) ∨
  (2048≤y∧y≤2560∧j≤266) ∨
  (3072≤y∧y≤3584∧j≤834) ∨
  (4096≤y∧y≤4608∧j≤1240) ∨
  (5120≤y)
 p512:P=512→
  (y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
  (y=2048∧j≤128∧z=0∧c≤0) ∨
  (y=3072∧j≤205) ∨
  (y=4096∧2*j+z≤2048∧z≤512) ∨
  (5120≤y)
 p1024:P=1024→
  (y=2048∧j≤1∧z=0∧c≤0∧x≤0) ∨
  (4096≤y)
 layer16:P=16→y≤18560 ∨ 31000≤y ∨ 4*j≤3*y
 joint16:P=16→31000≤y ∨ 320*j≤2097152+133*y ∧ (y≤17248 ∨ 576*j≤2097152+265*y)
 medium68:P=32→y≤2432 ∨ 7040<y ∨ (2496≤y ∧ y≤7040 ∧ 4*j≤3*y)
def Levels53 (P:ℤ):Prop:=P=32∨P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048

theorem Band53.over256 {P:ℤ} {z y j c x:ℚ}
 (band:Band53 P z y j c x) (level:Levels53 P) (big:256≤P):
 2*j≤y ∨ 4096≤y:=by
 have zn:=band.zn
 have mn:=band.mn
 unfold Levels53 at level
 rcases level with hp|hp|hp|hp|hp|hp|hp
 ·omega
 ·omega
 ·omega
 ·rcases band.p256 hp with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_⟩|a
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·exact Or.inr a
  ·right;linarith only[a]
 ·rcases band.p512 hp with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b⟩|⟨a,_⟩|a
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·right;linarith only[a]
  ·right;linarith only[a]
 ·rcases band.p1024 hp with ⟨a,b,_⟩|a
  ·left;linarith only[a,b]
  ·exact Or.inr a
 ·rw[hp] at mn
  norm_num at mn
  right;linarith only[zn,mn]
theorem Band53.over128 {P:ℤ} {z y j c x:ℚ}
 (band:Band53 P z y j c x) (level:Levels53 P) (hp:128≤P):
 2*j≤y+300 ∨ 6400≤y:=by
 have zn:=band.zn
 have mn:=band.mn
 have rg:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
 rcases rg with h128|big
 ·rcases band.p128 h128 with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b⟩|⟨_,_,b⟩|⟨_,_,b,_⟩|a
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[b]
  ·left;linarith only[b,zn]
  ·exact Or.inr a
 have f:=band.fine256 big
 have pp:256≤(P:ℚ):=by exact_mod_cast big
 left
 rcases band.over256 level big with h|h
 ·linarith only[h]
 ·linarith only[h,pp,mn,f]
theorem Band53.cut32 {z y j c x:ℚ} (band:Band53 32 z y j c x):
 y≤5504 ∨ (5568≤y ∧ 640*j≤2097152+261*y) ∨ 20*j≤11*y ∨ 32768≤y:=by
 rcases band.band66 rfl with h|h|h
 ·exact Or.inl h
 ·right;right
  rcases band.layer32 rfl with a|a|a
  ·exfalso;linarith only[h,a]
  ·exact Or.inr a
  ·exact Or.inl a
 ·exact Or.inr (.inl h)
theorem choose53 (j:ℕ) (H:ℤ) (eq:H=((2^j:ℕ):ℤ)) (lo:32≤H):
  Levels53 (min H 2048)∧Level53 (min H 2048) H∧min H 2048≤H:=by
 refine ⟨?_,?_,min_le_left _ _⟩
 ·unfold Levels53
  by_cases high:11≤j
  ·have a:(2:ℕ)^11≤2^j:=Nat.pow_le_pow_right (by decide) high
   omega
  have low:5≤j:=by
   by_contra h
   have a:(2:ℕ)^j≤2^4:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  have top:j≤10:=by omega
  interval_cases j<;>norm_num at eq<;>omega
 ·unfold Level53
  split<;>omega
theorem band53 {H z y j c x:ℤ} (caps:B6444Jet.Joint53 H z y j)
  (zn:0≤z) (mn:4*z+2*H≤y) (cc:4*c≤4*z+y) (xx:4*x≤8*z+y)
  (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x) :
  Band53 (min H 2048) z y j c x:=by
 have hle:=min_le_left H 2048
 have mb:4*z+2*min H 2048≤y:=by omega
 refine ⟨by exact_mod_cast zn,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast mb,by exact_mod_cast caps.direct,
  by exact_mod_cast cc,by exact_mod_cast xx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro hp
  exact_mod_cast caps.fine2048 (by omega)
 ·intro hp
  exact_mod_cast caps.fine256 (by omega)
 ·intro hp
  exact_mod_cast caps.fine (by omega)
 ·intro hp
  exact_mod_cast caps.band66 (by omega)
 ·intro hp
  exact_mod_cast caps.layer32 (by omega)
 ·intro hp
  have v:=caps.layer64 (by omega)
  exact_mod_cast (show y≤9344 ∨ 32768≤y ∨ 25*j≤13*y from by omega)
 ·intro hp
  have v:=caps.layer64 (by omega)
  exact_mod_cast (show y≤2560 ∨ 32768≤y ∨ 20*j≤11*y from by omega)
 ·intro hp lo
  have eq:H=32:=by omega
  exact_mod_cast caps.rev32 eq (by exact_mod_cast lo)
 ·intro hp
  have eq:H=32:=by omega
  have h:=caps.p32 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (64≤y∧y≤12736∧1152*j≤8388608+164*y) ∨
    (12800≤y∧y≤14016∧896*j≤6291456+149*y) ∨
    (14080≤y∧y≤15104∧640*j≤4194304+138*y∧z≤3744) ∨
    (15168≤y∧y≤15744∧384*j≤2097152+131*y∧z≤3904) ∨
    (15808≤y∧y≤18560∧3*j≤16819+y∧z≤4608) ∨
    (18624≤y):=by
   rcases h with h|h|h|h|h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=64:=by omega
  have h:=caps.p64 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=128∧z=0∧c≤0∧x≤0) ∨
    (y=256∧z=0∧c≤0) ∨
    (384≤y∧y≤3072∧z≤704) ∨
    (3200≤y∧y≤9344∧256*j≤8319+164*y) ∨
    (9472≤y∧y≤10880∧3*j≤8319+y) ∨
    (11008≤y):=by
   rcases h with h|h|h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=128:=by omega
  have h:=caps.p128 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (y=512∧j≤278∧z=0∧c≤0) ∨
    (y=768∧j≤278) ∨
    (1024≤y∧y≤3840∧2*j+160≤y) ∨
    (4096≤y∧y≤6144∧2*j+z≤y+120∧z≤1408) ∨
    (6400≤y):=by
   rcases h with h|h|h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=256:=by omega
  have h:=caps.p256 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=512∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (y=1024∧j≤64∧z=0∧c≤0) ∨
    (y=1536∧j≤172) ∨
    (2048≤y∧y≤2560∧j≤266) ∨
    (3072≤y∧y≤3584∧j≤834) ∨
    (4096≤y∧y≤4608∧j≤1240) ∨
    (5120≤y):=by
   rcases h with h|h|h|h|h|h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=512:=by omega
  have h:=caps.p512 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (y=2048∧j≤128∧z=0∧c≤0) ∨
    (y=3072∧j≤205) ∨
    (y=4096∧2*j+z≤2048∧z≤512) ∨
    (5120≤y):=by
   rcases h with h|h|h|h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=1024:=by omega
  have h:=caps.p1024 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=2048∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (4096≤y):=by
   rcases h with h|h<;>omega
  exact_mod_cast local53
 ·intro hp
  exact_mod_cast caps.layer16 (by omega)
 ·intro hp
  exact_mod_cast caps.joint16 (by omega)
 ·intro hp
  exact_mod_cast caps.medium68 (by omega)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem sourceParts53 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j)) (sites:Finset L):
  let H:=((2^j:ℕ):ℤ)
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
  4*z+2*H≤y∧H∣z∧2*H∣y∧2*H∣∑ x∈sites,terminalDerivativeCharge j J x:=by
 intro H z y
 have hj:=A.locator_height_le_6422 B bn width j J e gd ed
 obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
 have deg:=A.locator_degree_exact_6422 B j J e gd ed low high ld split
 have de:z=H*(e.natDegree:ℤ):=by unfold z H;rw[ed,natDegree_pow,Nat.cast_mul]
 have val:y=max (2*H+4*z) (4*H*((J+high*e).natDegree:ℤ)):=by
  unfold y z H
  rw[deg,pow_add]
  push_cast
  ring_nf
 refine ⟨?_,⟨_,de⟩,?_,?_⟩
 ·rw[val,add_comm]
  exact le_max_left _ _
 ·rw[val,de]
  rcases le_total (2*H+4*(H*(e.natDegree:ℤ))) (4*H*((J+high*e).natDegree:ℤ)) with le|le
  ·rw[max_eq_right le]
   exact ⟨2*((J+high*e).natDegree:ℤ),by ring⟩
  rw[max_eq_left le]
  exact ⟨1+2*(e.natDegree:ℤ),by ring⟩
 ·apply Finset.dvd_sum
  intro x _
  let m:ℤ:=(J.map (algebraMap K L)).rootMultiplicity x
  have dvd:2∣m-m%2:=by omega
  obtain ⟨k,hk⟩:=dvd
  change 2*H∣H*(m-m%2)
  exact ⟨k,by rw[hk];ring⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
def Eligible53 (m:Mode53) (P:ℤ) (d:Line53):Prop :=
 0≤d.n∧0≤d.p∧0≤d.l ∧
 if m=.even then d.z=0∧d.l=0∧EvenRules53 P d
 else Rules53 m P d
def Fee53 (m:Mode53) (z y Δ S:ℚ):Prop:=
 match m with
 | .g => 4*S≤21*(8*z+(y-4*z))+12*max 0 Δ
 | .f => 4*S≤24*(8*z+(y-4*z))+8*max 0 Δ
 | .p => 2*S≤28*z+5*(y-4*z)+2*max 0 Δ
 | .a => 2*S≤36*z+5*(y-4*z)
 | .even => S=0
def Line53.total (d:Line53) (P:ℤ) (db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*(a-d.offset*dt)+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def Witness53 (m:Mode53) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,Band53 P z y j c x∧Fee53 m z y (8*z+2*K-4*U-4*R) S ∧
  ∀ d:Line53,Eligible53 m P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S
theorem lineSum53 {m:Mode53} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P∨m=.even)
  (lev:Level53 P H)
  (d:Line53) (eligible:Eligible53 m P d)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0≤d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=by
  rcases hl with h|h
  ·exact mul_le_mul_of_nonneg_left h hd
  rw[if_pos h] at ok
  rw[ok.2.1,zero_mul,zero_mul]
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def MixEligible62 (sel:FifthJet.Trial) (P:ℤ) (d:Line53) (C:ℤ):Prop :=
 0≤d.n∧0≤d.p∧0≤d.l∧MixRules62 sel P d C
def MixFee62 (sel:FifthJet.Trial) (z y Δ W:ℚ):Prop:=
 match sel with
 | .psi => 2*W≤28*z+5*(y-4*z)+2*max 0 Δ
 | .aux => 2*W≤36*z+5*(y-4*z)
 | .skip => 2*W≤0
def MixWitness62 (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (sel:FifthJet.Trial) (j c x S W:ℚ),Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  ∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W
theorem lineSumMix62 {sel:FifthJet.Trial} {C W:ℤ} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -P)
  (lev:Level53 P H)
  (d:Line53) (eligible:MixEligible62 sel P d C)
  (sum:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W):
  0≤d.total P db dt back δ R z K U y low b v a j c x S+C*W:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L≤d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W:=by
  unfold Line53.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Line53.val at rat
 unfold Line53.total
 push_cast at rat
 rw[← hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem aggregateMix62 {sel:FifthJet.Trial} {W:ℤ} {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:B6444Jet.Joint53 H z y j) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H)
  (fee:Fee53 .g z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 .g P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (fee2:MixFee62 sel z y (8*(z:ℚ)+2*K-4*U-4*R) W)
  (sum2:∀(P:ℤ) (d:Line53) (C:ℤ),Level53 P H → MixEligible62 sel P d C →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W):
  MixWitness62 (min H 2048) db dt back δ R z K U y low b v a:=by
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 have hh:=le_trans hl (neg_le_neg (min_le_left H 2048))
 exact ⟨sel,j,c,x,S,W,band53 caps zn mn cc xx dz dy dc dx,fee,
  fun d ok=>lineSum53 hk hi hp (.inl hh) lev d ok (sum _ d lev ok),fee2,
  fun d C ok=>lineSumMix62 hk hi hp hh lev d ok (sum2 _ d C lev ok)⟩
theorem aggregate53 {m:Mode53} {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:B6444Jet.Joint53 H z y j) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H∨m=.even)
  (fee:Fee53 m z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),Level53 P H → Eligible53 m P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  Witness53 m (min H 2048) db dt back δ R z K U y low b v a:=by
 refine ⟨j,c,x,S,band53 caps zn mn cc xx dz dy dc dx,fee,?_⟩
 have lev:Level53 (min H 2048) H:=by unfold Level53;split<;>omega
 intro d eligible
 refine lineSum53 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
def Early53 (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 4*zDen+32≤degY∧((8*zDen+2*degK-4*degU-4*degR≤0 ∧
  3130403323155584+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow) ∨
  (0≤8*zDen+2*degK-4*degU-4*degR ∧
  3130403323155584-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow))
def Guard53 (P:ℤ) (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (P=32 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back))) ∧
 (P=64 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back))) ∧
 (P=128 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back)))
def Extra53 (db dt back δ degR zDen degK degU degY nLow nOne nThree a:ℚ):Prop:=
 (Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  MixWitness62 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∨
  (∃ (m:Mode53) (P:ℤ),m≠.even∧Levels53 P ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
   MixWitness62 P db dt back δ degR zDen degK degU degY nLow nOne nThree a) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree a)
