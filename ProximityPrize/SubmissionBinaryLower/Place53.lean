import ProximityPrize.SubmissionBinaryLower.Lane53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open Point39 B6407NativePlace
open B6401Params B6407Table4Common B6407TerminalResultant
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure Point39.Place53 (k r w a e G C v i b p T u:ℤ):Prop where
 basic : 0≤r ∧ -i≤k ∧ 2*w-r-6*i≤4*k
 lead : 0≤a
 src : e=0 ∨ e=1
 par : (r-e)%2=0
 low : 0≤ i ∧ 0≤v ∧ i+v≤1
 three : v=1 → a=1 ∧ w+4≤2*k ∧ 1≤r
 so : 4*v-3*i+b≤2*k-w
 zero : G=0 → Zero53 k r e w v i
 pos : 0<G → i+v≤e ∧ 2*C≤r+i
 far : 0<G → G≤C → 2*G-i≤r ∧ w≤r
 near : 0<G → C<G → k=r-w → 3*w≤2*r+3*i-4*v ∧ (v=1 → 2≤r)
 peak : 16≤G → r<w → (a+2*G-w-r≤0 ∨ r+i<w) →
  w=2*G+a-r ∧ w≤2*r+i-4*v ∧ 5*w≤4*G+4*r-2*e+5*i+2
 pay : Reserve53 k r w e v i a G p T u
theorem Point39.Place53.frame {k r w a e G C v i b p T u H c z L xT:ℤ}
  (q:Place53 k r w a e G C v i b p T u)
  (hH:16≤H) (h16:16∣H) (hg:H∣G) (hc:c=G-H*((G/H)%2)) (cn:0≤c)
  (b0:0≤b) (bi:b≤ i) (zn:0≤z) (ln: -H≤L) (xn: -2*H≤xT):
  Frame53 k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain ⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact ⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.lead,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,h16,q.pay⟩
private theorem placeShape53 {i a h o y g G e C m k w r v b p T u:ℤ}
  (s:TShape47 i a h o y g G e C m k w r) (gn:0≤G)
  (vl:0≤v ∧ i+v≤1)
  (three:v=1 → a=1 ∧ w+4≤2*k ∧ 1≤r)
  (so:4*v-3*i+b≤2*k-w)
  (z:G=0 → v=1 → e=0 ∧ 2≤r ∧ w≤0 ∧ (w<0 → 1-w≤k))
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
  cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at v ⊢
 apply placeShape53 (plainShape52 pr) pr.second_numerator_nonneg _ _ _ _ _ _ _ (ticket.free pr)
 ·by_cases v:kind.threeCredit=1
  ·have :=(hv1 v).1;omega
  omega
 ·exact fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩
 ·linarith only [so,pr.det_eq,pr.S_eq]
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
   (0<n.secondNumerator →
    n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)=a+2*n.secondNumerator-w-r ∧
    n.leading-(n.determinantRoot+2*(n.secondNumerator-n.firstDirection))=a-(k+2*w)):=by
 dsimp only
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·refine ⟨n.leading,?_,by omega,by intro;constructor <;> omega⟩
  simpa using free53 pr so ticket
 ·obtain ⟨dk,dr,dw,de⟩:=raw.paid pr
  have z:=raw.noG
  have bn:b=0:=by have :=raw.low;omega
  refine ⟨0,?_,by have :=pr.leading_nonneg;omega,by intro g;omega⟩
  rw [dk,dr,dw,de,z,raw.low,raw.three,bn]
  simp only [sub_self,Int.zero_emod,add_zero,mul_zero]
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _=>⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,Reserve53.raw pn⟩
  all_goals intro z;omega
 ·refine ⟨n.leading-4*d+2*(d%2),?_,by omega,by intro;constructor <;> omega⟩
  rw [mul_zero,sub_zero,sub_zero,add_zero,show
   2*n.terminalDenominator+n.finalSource-2*d-d=2*n.terminalDenominator+n.finalSource-3*d by ring]
  have h:=raw.three
  have lo:=raw.normalize pr |>.low
  apply placeShape53 (raw.normalize pr) pr.second_numerator_nonneg (by omega) _
   (raw.so pr b bi bcz) _ _ _ _ (ticket.fixed pr raw)
  all_goals intros;omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
