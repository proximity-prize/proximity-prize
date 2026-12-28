import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "jK" =>(algebraMap K L)
noncomputable section
def ukG (t:K[X]):ℕ:=
 50*(t.natDegree-(t.map jK).roots.toFinset.card)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
def u54 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]):Prop:=
 ∀ (cut pole T₀:K[X]),T₀≠0-> cut≠0-> pole≠0->
  (∀ data:A.TerminalData B r,um0 data cut pole T₀)->
  (let x:=terminalCoordinates A B r
   ubf.uiR .f 128 cut.natDegree pole.natDegree (ujD D cut pole) T₀.natDegree
    (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
    (x 8-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (x 23))
def u9Z {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]):Prop:=
 ufj (terminalCoordinates A B r)/\lossE (terminalCoordinates A B r)/\u54 A B r
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsLiftJetPrice73
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLiftJetPrice73
section ProofsAuxBudget70
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ubf
def whm:Spec:=⟨-4,0,-4,-2,-2,0,0,12,-4,-4,-4,2,4,-2,-4,-4,-2,false,4,2⟩
def uBN0 (H t G L xT yT:ℤ):Prop:=
 (2*H<=G-> whm.rest*H<= yT)/\
 (G=2*H-> 4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t)/\
 (G=3*H-> 4*t<=15*H\/(4*t=16*H/\0<=L∧-H<=xT)\/17*H<=4*t)/\
 (G=H-> Main whm H t L xT yT)/\
 (G=H-> 7*H<=4*t-> (4*t=7*H∧-6*H<=yT)\/8*H<=4*t)
structure wtI (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT-> ubJ P H-> H∣4*(k-r+w)->
  Zero53 k r e w v i-> Zero whm H (k-r+w) z L xT yT->
  0<=d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT-> ubJ P H-> H∣4*(k-r+w)->
  H<=G-> i+v<=e-> w<=r-> (2*G-i<=r\/2*G+a<=w+r)->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w))->
  whm.low*H+whm.penalty*min 0 (4*(k-r+w))<=yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT-> ubJ P H->
  H<=G-> i+v<=e-> k=r-w-> 3*w<=2*r+3*i-4*v-> (v=1-> 2<=r)-> 0<=L-> -H<=xT->
  Near whm G H a r w i L xT yT-> 0<=d.price k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT-> ubJ P H-> H∣4*(k-r+w)->
  High53 k r e w a H G b v i-> uBN0 H (k-r+w) G L xT yT->
  0<=d.price k r e w a G c b v i p T u z L xT yT e
theorem uDbM {H G z b t h L S:ℤ} (book:Info whm (G/H) b 0 S z)
  (hH:16<=H) (hb:H*b=4*t) (mg:1<=G/H) (ht:0<=t)
  (hL0:b%2=0->0<=L) (hh4:4∣b-> -1<=h) (hh1:G=H->0<b->b%4=1->0<=h):
  uBN0 H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 hh4
 have bt:0<=b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have lp:=book
 have seven (eq:G=H) (hi:7*H<=4*t):(4*t=7*H∧-6*H<=H*S)\/8*H<=4*t:=by
  have bg:7<=b:=by by_contra! h';nlinarith only[hb,h',hH,hi]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
   have bb:=lp.m7 hp bg
   change -4<=S at bb
   exact Or.inl ⟨by rw[<-b7] at hb;omega,by nlinarith only[bb,hH]⟩
  exact Or.inr (by nlinarith only[hb,hH,show 8<=b by omega])
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  seven⟩
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
end ubf
theorem ukf.uDMO {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero-> bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (pn:0<=cash) (ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}
  (hH:16<=H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h) (hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (book:Info whm (n.secondNumerator/H) b 0 S n.secondDenominator)
  (pole:n.secondNumerator=0-> b= -1-> -1<=h)
  (hnear:0<n.secondNumerator->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Info whm (n.secondNumerator/H) b ν S n.secondDenominator)
  {P:ℤ} {d:Line53} (lev:ubJ P H) (valid:wtI P d):
  0<=d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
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
 obtain ⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH h16 hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Info whm (G/H) b 0 S _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (zeroCost _ hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (pole gz) book)
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w<=r-> (2*G-i<=r\/2*G+a<=w+r)->
   0<=d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (farCost (K:=k) (w:=w) (r:=r) hH ht book)
 by_cases gc:G<=n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)-> _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain ⟨w3,v3⟩:=pl.near gp (lt_of_not_ge gc) kw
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
  have info:=extra
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.near fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (nearCost hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact far wr (Or.inr (by clear*-near;omega))
 obtain ⟨wq,w2,w5⟩:=pl.peak (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt near))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (uDbM book hH ht mg ht0 hL0 hh4 hh1)
end ProximityPrize.SubmissionBinaryLower.ube
end ProofsAuxBudget70
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem uDbN:wtI 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,un,l,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,F,E,d,O,f,P,g,_,S,j,_,_,_,_,_,_,_,x⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,whm] at cost
  rcases cost with ⟨A,B,C,m⟩|⟨A,B,C,m,o⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[D,O,d,E,I,U,Q,erz,A,B,C,m]
  ·linarith only[D,P,O,S,x,E,f,j,U,l,B,C,m,o]
  ·linarith only[D,F,g,O,d,E,I,U,Q,erz,A,B]
  ·linarith only[D,F,g,P,O,S,E,f,j,U,l,A,B,C]
  ·linarith only[D,F,g,O,d,E,I,j,U,l,erz,A,B]
  ·obtain K|K:=h.byR74 1
   ·linarith only[d,ez,kwz,A,K]
   ·rcases h.vCases with N|⟨N,B0,C0,D0,E0,s⟩
    ·rcases h.ucJ with ⟨R,J⟩|⟨R,J⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩|⟨R,J,V,W⟩
     ·linarith only[D,F,P,O,E,f,I,uk,A,B,C,K,N,R]
     ·obtain n|n:=step53 w 0
      ·linarith only[D,F,O,E,I,Q,A,B,C,K,N,n]
      ·linarith only[D,F,P,O,d,E,f,I,Q,A,B,C,n]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
     ·linarith only[D,F,P,S,E,I,Q,az,A,B,C,K,N,J]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
     linarith only[D,F,O,E,I,j,kz,A,B,C,K,N,s,ve]
  ·linarith only[D,F,g,P,O,S,x,E,j,l,kwz,A,B,C]
  ·linarith only[D,F,g,P,O,E,f,I,Q,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,o,U,V,uv,s,uk,ur,ue,yn,ya,ay,j,rb⟩,R,C,O,K,n,N,D,E,F,_,P,S,_,_,_,_,g,_,_,C0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[whm] at cost
  rcases ucN cost hp with ⟨B,I⟩|⟨B,I,J⟩|⟨B,I,J⟩|⟨B,I⟩
  ·rcases hf with A|A
   ·linarith only[R,O,F,E,N,P,C0,K,D,C,S,U,hg,I,A]
   ·linarith only[R,O,F,E,N,n,K,D,C,S,o,s,hg,B,I,A]
  ·rcases hf with A|A
   ·linarith only[R,O,F,E,N,P,K,D,C,S,U,hg,B,J,A]
   ·obtain d|d:=step53 r 17
    ·linarith only[R,O,F,E,n,P,g,D,C,V,hg,I,J,A,d]
    ·rcases h.bucket hg with Q|⟨Q,W⟩|⟨Q,W⟩|⟨Q,W⟩
     ·rcases h.vCases with f|⟨f,l,x,A0,B0,m⟩
      ·linarith only[R,O,F,E,N,g,K,D,C,V,J,A,d,Q,f]
      ·linarith only[R,O,F,E,N,K,D,C,S,hg,I,J,A,f,l,m]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,gr,B,J,Q,W]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,j,gr,B,J,Q]
     ·linarith only[O,F,E,N,P,K,D,C,S,U,gr,B,J,Q,W]
  ·rcases hf with A|A
   ·linarith only[R,F,E,N,P,K,D,C,V,her,B,I,J,A]
   ·linarith only[R,F,E,N,P,g,K,D,C,V,her,B,I,J,A]
  ·linarith only[O,F,E,N,P,K,D,C,V,j,gr,hw,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,un,n,S,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,W,B,_,C,A0,F,E,I,_,_,d,f,L0,_,V0,W0,D0,_,E0,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=V0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[whm,ubL,ubM] at eqn
   rcases eqn with ⟨Q,P⟩|⟨Q,P,U,j⟩|⟨Q,P,U,j⟩|⟨Q,P,U⟩
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,hL,hX,Q,P,A]
    ·linarith only[W,I,F,d,o,C,E,B,f,n,hg,hL,hX,Q,P,A]
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,Q,P,U,j,A]
    ·linarith only[W,I,F,d,o,C,E,B,f,n,hg,Q,P,U,j,A]
   ·rcases nu with A|A
    ·linarith only[W,I,F,A0,D0,C,E,B,f,n,hg,hk,Q,P,U,j,A]
    ·obtain R|R:=step53 e 0
     ·linarith only[W,F,d,C,E,B,S,hg,hk,Q,P,U,j,A,R]
     ·obtain D|D:=step53 k 1
      ·linarith only[A0,d,L0,E,hg,hk,Q,A,D]
      ·obtain J|J:=h.byR74 3
       ·linarith only[W,I,d,C,B,S,hg,hk,Q,P,U,j,A,D,J]
       ·rcases h.vCases with V|⟨V,N0,O0,P0,Q0,F0⟩
        ·linarith only[W,I,F,C,E,B,S,hk,O,P,U,j,J,V]
        ·have vr:=hv V
         obtain N|N:=step53 k 4
         ·linarith only[d,L0,E,hk,R,J,V,N]
         ·linarith only[W,I,F,C,B,f,hk,O,P,U,j,J,V,F0,N]
   ·rcases nu with A|A
    ·linarith only[W,I,F,d,C,E,B,f,s,av,hk,xmu,O,Q,P,U,A]
    ·rcases uca nuq with R|⟨R,g⟩
     ·linarith only[W,I,F,d,C,E,B,W0,f,av,hk,O,Q,P,U,A,R]
     ·obtain D|D:=step53 r 0
      ·linarith only[W,F,o,C,E,B,s,S,ie,O,Q,P,U,D]
      ·obtain J|J:=step53 e 0
       ·linarith only[W,F,d,C,E,B,S,hk,O,Q,P,U,D,J]
       ·obtain V|V:=step53 k 0
        ·obtain N|N:=step53 i 0
         ·linarith only[E0,hk,D,V,N]
         ·linarith only[W,I,d,C,E,B,f,n,hk,O,Q,P,U,D,N]
        ·rcases h.vCases with N|⟨N,R0,S0,T0,U0,G0⟩
         ·linarith only[W,I,F,C,B,S,hk,O,Q,P,U,D,V,N]
         ·have vr:=hv N
          obtain K|K:=h.byR74 0
          ·linarith only[I,vr,K]
          ·linarith only[W,I,F,C,E,B,f,hk,O,Q,P,U,N,G0,K]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[I,F,A0,C,E,B,f,un,av,l,hk,hL,lmu,xmu,O,y,A]
   ·rcases h.bucket hg with R|⟨R,g⟩|⟨R,g⟩|⟨R,g⟩
    ·clear*-O R;omega
    ·rcases uca nuq with D|⟨D,x⟩
     ·linarith only[I,F,d,o,C,E,B,S,lmu,xmu,O,y,A,g,D]
     ·obtain J|J:=step53 r 0
      ·linarith only[F,o,C,E,B,s,S,ie,xmu,O,y,A,g,D,J]
      ·obtain V|V:=step53 e 0
       ·linarith only[F,d,C,E,B,S,hk,xmu,O,y,A,g,D,J,V]
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·linarith only[E0,hk,J,N,K]
         ·linarith only[I,d,C,E,B,S,hk,xmu,O,y,A,g,D,J,K]
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·linarith only[I,F,C,B,S,hk,xmu,O,y,g,D,x,J,N,K]
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·linarith only[I,vr,m]
          ·linarith only[I,F,C,E,B,f,hk,xmu,O,y,A,g,D,K,B0,m]
    ·rcases uca nuq with D|⟨D,x⟩
     ·linarith only[I,F,d,C,E,B,S,l,hk,lmu,xmu,y,A,R,D]
     ·obtain J|J:=step53 r 0
      ·linarith only[F,o,C,E,B,s,S,l,ie,xmu,y,A,R,D,J]
      ·obtain V|V:=step53 e 0
       ·linarith only[F,d,C,E,B,S,l,hk,xmu,y,A,R,D,J,V]
       ·obtain N|N:=step53 k 0
        ·obtain K|K:=step53 i 0
         ·linarith only[E0,hk,J,N,K]
         ·linarith only[I,d,C,E,B,S,l,hk,xmu,y,A,R,D,J,K]
        ·rcases h.vCases with K|⟨K,H0,I0,J0,K0,B0⟩
         ·linarith only[I,F,C,B,S,l,hk,xmu,y,R,D,x,J,N,K]
         ·have vr:=hv K
          obtain m|m:=h.byR74 0
          ·linarith only[I,vr,m]
          ·linarith only[I,F,C,E,B,f,l,hk,xmu,y,R,D,x,K,B0,m]
    ·linarith only[I,F,C,E,B,s,S,l,hk,rv,lmu,xmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,j,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,V,I,g,P,W,F,N,_,S,f,C0,_,_,_,O,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,l⟩|⟨C,l⟩|⟨C,l⟩
  ·specialize one C
   simp only[Main,whm,ubL,ubM] at one
   rcases one with ⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,o⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[g,S,O,C0,W,hg,hw,high.eq,A]
   ·linarith only[g,S,O,C0,W,hg,hw,high.eq,A]
   ·linarith only[J,N,F,g,S,O,W,E,f,j,hg,hw,high.eq,A,B,D]
   ·linarith only[J,V,N,F,P,g,I,W,E,Q,hg,la,high.eq,A,B]
   ·linarith only[J,F,P,g,O,I,W,E,f,j,hg,high.eq,A,B,D,o]
   ·obtain K|K:=h.byR74 5
    ·linarith only[J,V,F,g,O,E,Q,hg,la,high.eq,A,B,D,K]
    ·rcases h.vCases with R|⟨R,U,m,n,s,x⟩
     ·linarith only[J,V,F,P,I,W,E,Q,C,A,B,D,K,R]
     ·linarith only[J,V,P,I,E,f,ie,high.eq,C,A,B,D,K,R,U,x]
   ·rcases h.vCases with K|⟨K,A0,F0,G0,H0,B0⟩
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,m,n⟩|⟨R,U,m,n⟩|⟨R,U,m,n,s⟩|⟨R,U,m,n,s⟩
     ·linarith only[J,N,F,P,O,I,E,av,lm,high.eq,C,A,B,D,K,R]
     ·obtain d|d:=step53 k 13
      ·linarith only[J,N,F,O,I,E,Q,lm,high.eq,C,A,B,D,K,d]
      ·linarith only[J,N,F,P,O,I,E,Q,high.eq,C,A,B,D,K,d]
     ·obtain d|d:=step53 k 13
      ·linarith only[J,N,F,O,I,E,Q,lm,high.eq,C,A,B,D,K,d]
      ·linarith only[J,N,F,P,O,I,E,Q,high.eq,C,A,B,D,K,d]
     ·linarith only[J,N,F,S,I,E,Q,lm,high.eq,C,A,B,D,K,U]
     ·linarith only[J,N,F,S,I,E,Q,lm,high.eq,C,A,B,D,K,U]
    ·linarith only[J,N,F,P,I,E,f,high.eq,high.w2,C,A,B,D,K,A0,B0]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[J,V,N,F,P,S,O,I,E,Q,lm,high.eq,C,A,B]
    ·linarith only[J,V,N,F,P,S,O,I,E,f,j,lm,high.eq,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,Q,lm,high.eq,C,l,y]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,cm,lm,high.eq,C,y]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,lm,high.eq,C,l,y]
theorem uDbO:wtI 16 ⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,whm] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[J,s,D,N,E,F,P,ezr,erz,A,B,Q]
  ·linarith only[J,s,D,E,F,P,ezr,erz,A,B,Q,V]
  ·linarith only[g,s,D,N,I,E,F,P,ezr,erz,A,B]
  ·linarith only[l,s,x,ya,D,I,E,F,U,P,ez,erz,ar,A,B,C]
  ·linarith only[m,s,x,ya,D,N,I,E,F,W,P,ezr,erz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,l,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,D,N,I,E,F,W,ez,kz,kwz,A,C,R]
  ·linarith only[l,m,D,I,E,F,U,W,P,ez,kwz,ar,A,B,C]
  ·linarith only[l,D,N,I,E,F,U,W,P,ez,erz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[whm] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,U,V,D,K,E,F,N,P,l,her,A,C]
   ·linarith only[ie,hg,W,d,V,D,K,E,F,N,P,R,l,her,A,C]
  ·rcases hf with C|C
   ·linarith only[ie,n,V,D,K,E,F,N,P,R,l,her,B,J,C]
   ·linarith only[ie,U,n,d,V,Q,D,K,E,F,N,R,her,B,J,C]
  ·linarith only[ie,n,s,V,D,E,F,N,g,R,gr,her,B,A,J]
  ·linarith only[ie,U,n,V,D,K,E,F,N,g,R,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[whm,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,N,C,D,J,E,U,V,B0,rv,lmu,K,B,A]
    ·linarith only[hk,hg,uv,ue,N,C,D,J,E,U,V,rv,lmu,K,B,A]
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,N,C,D,J,E,U,V,B0,lmu,K,B,O,A]
    ·linarith only[hk,hg,uv,ue,l,C,D,J,E,U,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[hk,hg,av,ue,l,C,D,J,E,U,V,B0,rv,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[hk,hg,W,d,N,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·linarith only[hk,hg,d,l,C,D,E,U,Q,lmu,K,O,A,I,S]
      ·linarith only[hk,hg,d,l,C,D,x,E,U,lmu,K,O,A,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,N,C,D,E,U,Q,lmu,K,O,A,P,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,ue,l,C,D,J,E,V,lmu,R,O,A,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,R,B,O,I,S,f,o,m]
          ·linarith only[hk,l,C,D,J,V,lmu,R,B,O,A,I,S,f,o,m]
         ·linarith only[hk,ue,N,D,J,E,V,lmu,R,O,A,I,S,f,o,s]
   ·linarith only[hk,ur,ue,N,C,D,J,E,V,A0,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[hk,hL,av,ue,N,C,D,J,E,U,V,B0,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·linarith only[hk,hL,uv,ur,ue,C,D,J,E,V,rv,lmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[hk,uv,ue,C,D,J,E,U,V,rv,lmu,y,A,P,g,I]
     ·linarith only[hk,ur,ue,C,D,J,E,V,rv,y,A,P,g,I,C0]
    ·linarith only[hk,uv,ur,ue,l,N,C,D,J,E,V,rv,lmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,whm,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[d,n,ur,cm,E,K,N,P0,P,hg,hw,la,A,B,x,high.eq]
   ·linarith only[d,n,ur,cm,E,V,K,N,P0,P,Q,hg,la,A,D,high.eq]
   ·linarith only[d,uv,ur,F,E,K,N,g,P,Q,hg,la,A,B,D,high.eq]
   ·linarith only[W,n,ur,cm,E,V,K,N,P0,P,hg,hw,la,A,B,high.eq]
   ·linarith only[uv,ur,F,E,K,N,g,P,hw,la,C,A,B,x,high.eq,high.w2]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,I,A0,Q,hg,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,N,g,P0,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,K,N,g,P,ie,C,A,D,R,f,C0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[uv,n,ue,F,E,K,N,I,C,A,B,D,R,high.eq,high.w2,high.w5]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,o,O,S,high.eq]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,o,O,S,high.eq]
     ·linarith only[d,n,F,E,K,N,P,C,A,B,D,j,O,high.eq,high.w2,high.w5]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,n,F,E,N,P,lm,C,A,B,D,j,O,f,high.eq,high.w2]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,I,Q,C,A,B,D,O,f,S,high.eq]
       ·linarith only[F,E,N,I,P,C,A,B,D,O,S,F0,G0,high.eq,high.w2,high.w5]
     ·linarith only[d,n,F,E,K,N,I,P,C,A,B,D,O,high.eq,high.w2,high.w5]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq,high.w2]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[d,cm,E,V,K,N,I,Q,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[uv,n,cm,E,V,K,N,I,P,hg,la,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[d,ur,E,V,K,N,P0,P,hw,la,C,m,y,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[uv,ur,cm,E,V,K,N,I,P,Q,hw,la,C,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[d,ur,cm,E,V,K,N,g,P,hw,la,m,y,high.eq,high.w2,high.w5]
theorem jr1:wtI 16 ⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,whm] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[K,D,N,E,F,P,ezr,erz,kwz,A,B,Q]
  ·linarith only[s,D,E,F,U,P,ezr,erz,kwz,A,B,Q,V]
  ·linarith only[g,o,D,N,I,E,F,P,ezr,erz,A,B]
  ·linarith only[m,s,x,ya,D,I,E,F,U,P,ez,erz,ar,A,B,C]
  ·linarith only[l,m,x,ya,D,N,I,E,F,W,P,ezr,erz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,l,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,l,x,ya,D,N,I,E,F,W,P,kz,ar,A,C,R]
  ·linarith only[l,s,x,ya,D,I,E,F,W,P,kz,kwz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,F,U,W,P,ez,kwz,ar,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[whm] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,n,o,V,D,K,E,F,N,R,l,her,A,C]
   ·linarith only[ie,n,d,s,V,Q,D,K,E,F,N,g,R,her,A,C]
  ·rcases hf with C|C
   ·linarith only[ie,n,o,V,Q,D,K,E,F,N,R,her,B,J,C]
   ·linarith only[ie,d,s,V,Q,D,K,E,F,N,g,R,her,A,J,C]
  ·linarith only[ie,n,s,Q,D,E,F,N,g,R,gr,her,B,A,J]
  ·linarith only[ie,n,s,V,D,K,E,F,N,g,R,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[whm,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,N,C,D,J,E,V,B0,n,lmu,K,B,A]
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,rv,lmu,K,B,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,W,uk,ur,l,C,D,J,E,V,B0,lmu,K,O,A]
    ·linarith only[ie,hk,hg,uv,ur,l,C,D,J,E,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,l,C,D,J,E,V,B0,n,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,ur,N,C,D,J,E,V,lmu,K,O,A,S]
       ·linarith only[ie,hk,hg,d,uk,l,C,D,J,E,V,lmu,K,O,A,P]
      ·linarith only[ie,hk,hg,d,uv,N,C,D,J,E,V,lmu,K,O,A,P]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,l,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,ue,l,C,D,J,E,V,lmu,R,O,A,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,K,O,A,I,S,f,o]
          ·linarith only[hk,ue,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o]
         ·linarith only[hk,ue,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,n,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,av,N,C,D,J,E,V,B0,n,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·linarith only[ie,hk,hL,uv,uk,C,D,J,E,V,rv,lmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,hL,d,uv,C,D,J,E,V,lmu,y,A,P,g,I]
     ·linarith only[ie,hk,ur,C,D,J,E,V,A0,rv,y,A,P,g,I]
    ·linarith only[ie,hk,ur,l,N,C,D,J,E,V,A0,rv,lmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,whm,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[n,uk,cm,E,N,g,P0,P,Q,hg,la,A,B,x,high.eq,high.w2]
   ·linarith only[d,cm,E,V,N,g,P0,A0,Q,hg,A,D,high.eq,high.w2,high.w5]
   ·linarith only[n,uk,cm,E,N,g,P0,P,A0,Q,hg,A,B,D,high.eq,high.w2]
   ·linarith only[d,cm,E,V,N,g,P0,Q,hg,la,A,B,high.eq,high.w2,high.w5]
   ·linarith only[n,ur,F,E,N,g,P0,P,Q,la,C,A,B,x,high.eq,high.w2]
   ·obtain R|R:=h.byR74 5
    ·linarith only[n,cm,E,V,l,g,P,A0,Q,hg,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,N,g,P0,ie,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,N,g,P,hg,ie,A,D,R,f,C0,K0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[n,F,E,K,N,P0,ie,lm,C,A,B,D,R,high.eq,high.w2]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,A,B,D,j,O,S,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,P,lm,C,A,B,D,O,S,high.eq,high.w2]
       ·linarith only[un,n,F,E,K,N,P,hg,lm,A,B,D,O,S,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,P0,ie,C,A,B,D,j,O,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,n,F,E,N,P,lm,C,A,B,D,j,O,f,high.eq,high.w2]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,Q,lm,C,A,B,D,j,O,f,S,high.eq]
       ·linarith only[F,E,N,P,la,C,A,B,D,j,O,S,F0,G0,high.eq,high.w2]
     ·linarith only[d,n,F,E,K,P0,P,C,A,B,D,j,O,high.eq,high.w2,high.w5]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq]
    ·linarith only[d,F,E,K,N,P0,ie,lm,C,A,B,D,j,high.eq]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[d,cm,E,V,K,N,P0,Q,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[d,n,cm,E,V,K,N,P0,P,hg,la,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[uk,ur,E,V,N,P0,P,Q,ie,hw,la,C,m,y,high.eq,high.w2]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[d,uk,cm,E,V,N,P0,P,Q,hw,la,C,y,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[n,uk,ur,cm,E,V,N,P0,P,Q,hw,la,m,y,high.eq,high.w2]
theorem jg0:wtI 16 ⟨325755738880,235527952000,-242941477504,79245342480,120315074000,-121470738752,-10267432880,0,56323390725,158153285792,6356124160,55023820560,-111430137180,32184794700,3718938270,0,8046198675⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,whm] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[s,D,N,E,F,U,P,ezr,erz,kwz,A,B,Q,h.pay.pos]
  ·linarith only[s,D,E,F,P,ezr,erz,kz,kwz,A,B,Q,V,h.pay.pos]
  ·linarith only[g,o,D,N,I,E,F,P,ezr,erz,A,B,h.pay.pos]
  ·linarith only[o,s,x,ya,rb,D,I,E,U,d,P,erz,ar,A,B,C,h.pay.pos]
  ·linarith only[m,s,x,ya,rb,D,N,I,E,U,P,erz,az,ar,A,B,h.pay.pos]
  ·obtain R|R:=h.byR74 1
   ·linarith only[K,m,D,N,I,E,W,P,ez,kz,kwz,A,C,R,h.pay.pos,h.pay.floor]
   ·linarith only[K,l,x,ya,rb,D,N,I,E,U,ez,kz,A,C,R,h.pay.pos,h.pay.floor]
  ·linarith only[K,l,s,rb,D,I,E,U,W,ez,kwz,A,B,C,h.pay.pos]
  ·linarith only[l,m,rb,D,N,I,E,P,f,ez,kz,kwz,A,B,h.pay.pos,h.pay.floor]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[whm] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[ie,hg,U,n,o,V,D,K,E,N,P,her,lf,A,C,h.pay.pos]
   ·linarith only[S,U,Q,D,K,E,N,g,R,j,l,her,B,A,C,h.pay.pos,h.pay.floor]
  ·rcases hf with C|C
   ·linarith only[ie,S,U,s,Q,D,K,E,N,g,her,lf,B,J,C,h.pay.pos]
   ·linarith only[U,V,Q,D,K,E,F,N,g,j,her,A,J,C,h.pay.pos,h.pay.floor]
  ·linarith only[ie,U,n,d,Q,D,E,F,R,ef,gr,her,B,A,J,h.pay.pos,h.pay.floor]
  ·linarith only[ie,hw,n,V,D,K,E,N,g,R,j,gr,her,B,A,h.pay.pos,h.pay.floor]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[whm,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,ur,N,C,D,E,V,B0,lmu,K,B,A,h.pay.pos,h.pay.floor]
    ·linarith only[ie,hk,hg,uv,ur,rb,N,C,D,E,Q,V,lmu,K,B,A,h.pay.pos]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,N,C,D,J,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
    ·linarith only[ie,hk,hg,uv,uk,rb,N,C,D,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,uk,ur,N,C,D,E,V,B0,lmu,K,O,A,h.pay.pos,h.pay.floor]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,av,N,C,D,E,Q,V,lmu,K,O,A,S,h.pay.pos,h.pay.floor]
       ·linarith only[ie,hk,hg,d,av,N,C,D,E,Q,V,lmu,K,O,A,P,h.pay.pos,h.pay.floor]
      ·linarith only[ie,hk,hg,d,N,C,D,E,B0,lmu,K,O,A,P,I,h.pay.pos,h.pay.floor]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,N,C,D,J,lmu,K,O,A,P,I,h.pay.pos]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,N,C,D,E,U,Q,V,lmu,K,O,A,S,h.pay.pos]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,d,N,C,D,J,E,B0,lmu,R,O,A,I,S,f,h.pay.pos,h.pay.floor]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,l,C,D,J,E,V,lmu,R,O,A,I,S,f,F0,o,h.pay.pos,h.pay.floor]
          ·linarith only[hk,l,C,D,J,E,V,lmu,R,O,A,I,S,f,F0,o,m,h.pay.floor]
         ·linarith only[hk,hg,N,D,E,V,lmu,K,O,A,I,S,f,F0,o,s,h.pay.pos,h.pay.floor]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,A0,rv,R,K,F,h.pay.pos]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,hg,av,uk,rb,N,C,D,E,V,B0,R,y,A,h.pay.pos,h.pay.floor]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·linarith only[ie,hk,hL,d,uv,ur,rb,C,D,E,A0,lmu,R,y,A,g,h.pay.pos]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,uv,ur,rb,C,D,E,V,A0,lmu,y,A,P,g,I,h.pay.pos]
     ·linarith only[ie,hk,ur,C,D,J,E,V,A0,rv,y,A,P,g,I,h.pay.pos]
    ·linarith only[ie,hk,hL,uv,ur,l,rb,C,D,E,V,A0,lmu,y,A,g,h.pay.pos]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,whm,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[n,uk,F,E,K,N,g,P,Q,hg,ie,A,B,x,high.eq,h.pay.pos,h.pay.floor]
   ·linarith only[d,uk,cm,E,V,K,l,g,P0,Q,hg,lb,A,D,high.eq,h.pay.pos,h.pay.floor]
   ·linarith only[n,uk,F,E,K,l,N,g,P0,P,Q,hg,A,B,D,high.eq,h.pay.pos]
   ·linarith only[d,uk,cm,E,V,g,P0,Q,hg,la,lb,A,B,high.eq,high.w2,h.pay.pos,h.pay.floor]
   ·linarith only[n,uk,F,E,K,g,P,Q,hg,ie,lb,A,B,x,high.eq,h.pay.pos,h.pay.floor]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,A0,Q,hg,la,A,D,R,high.eq,h.pay.pos]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,N,g,P0,la,C,A,D,R,O,high.eq,h.pay.pos]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f,h.pay.pos]
      ·linarith only[cm,E,V,K,N,g,P,hg,ie,A,D,R,f,C0,D0,high.eq,h.pay.pos]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[n,F,E,K,P0,Q,C,A,B,D,R,j,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[d,F,E,K,l,lm,C,A,B,D,j,s,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,P,lm,C,A,B,D,j,s,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[un,n,F,E,K,N,P,C,A,B,D,j,f,high.eq,high.w2,high.w5,h.pay.floor]
       ·linarith only[un,n,F,E,K,l,N,P,C,A,B,D,j,f,high.eq,high.w2,h.pay.floor]
     ·linarith only[d,n,F,E,K,P,lm,C,A,B,D,j,s,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,F,E,lm,C,A,B,D,j,s,O,f,high.eq,high.w2,high.w5,h.pay.pos]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,lm,C,A,B,D,j,s,O,S,high.eq,high.w2,high.w5]
       ·linarith only[F,E,N,P,C,A,B,D,s,O,S,F0,G0,high.eq,high.w2,high.w5,h.pay.floor]
     ·linarith only[d,F,E,K,lm,C,A,B,D,j,s,O,high.eq,high.w2,high.w5,h.pay.pos]
    ·linarith only[d,n,F,E,K,P,ie,lm,C,A,B,D,E0,high.eq,high.w2]
    ·linarith only[d,F,E,K,ie,lm,C,A,B,D,s,E0,high.eq,high.w2,high.w5,h.pay.pos]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[W,d,cm,E,V,K,P0,Q,lb,C,A,B,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
    ·linarith only[d,cm,E,V,K,P0,Q,la,C,B,ge8,high.eq,high.w2,high.w5,h.pay.pos,h.pay.floor]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[W,d,uv,uk,E,V,P0,Q,la,lb,C,m,y,high.eq,high.w2,h.pay.pos,h.limit]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[W,d,uk,E,V,g,P0,Q,ie,la,lb,C,m,y,high.eq,high.w5,h.pay.pos]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[d,uk,ur,cm,E,V,P0,P,ie,la,lb,m,y,high.eq,high.w2,high.w5,h.pay.pos]
theorem FoO:wtI 16 ⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,whm] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[g,D,N,E,U,P,ezr,erz,A,B,Q]
  ·linarith only[g,D,E,U,P,ezr,erz,A,B,Q,V]
  ·linarith only[g,m,D,N,I,E,F,d,P,erz,ar,A,B]
  ·linarith only[l,x,ya,ay,D,I,E,d,P,erz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,d,P,ez,erz,kz,ar,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[l,n,D,N,I,E,U,W,P,ez,kwz,A,C,R]
   ·linarith only[K,D,N,I,E,F,d,ez,kz,A,C,R]
  ·linarith only[l,m,D,I,E,F,W,P,ez,kz,kwz,ar,A,B,C]
  ·linarith only[l,x,ya,D,N,I,E,U,W,P,ez,kz,kwz,ar,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[whm] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[W,n,Q,D,K,E,N,g,P,R,j,l,her,A,C,h.limit]
   ·linarith only[ie,n,Q,D,K,E,F,N,g,R,j,her,B,A,C,h.limit]
  ·rcases hf with C|C
   ·linarith only[ie,W,n,Q,D,K,E,F,N,R,j,her,B,J,C,h.limit]
   ·linarith only[ie,n,Q,D,K,E,F,N,g,R,j,her,A,J,C,h.limit]
  ·linarith only[ie,n,Q,D,E,F,N,g,P,R,gr,her,B,A,J]
  ·linarith only[ie,n,V,D,K,E,F,N,g,R,j,gr,her,B,A,h.limit]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have:=h.q.hv;have:=A0;by_cases t:v=1<;>[have:=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[whm,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,av,ur,N,C,D,J,E,V,B0,rv,lmu,K,B,A]
    ·linarith only[ie,hk,hg,uv,av,N,C,D,J,E,V,rv,lmu,K,B,A,h.limit]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,B0,rv,lmu,K,O,A]
    ·linarith only[ie,hk,hg,un,uv,N,C,D,J,E,V,rv,lmu,K,O,A]
   ·rcases nu with A|A
    ·linarith only[ie,hk,hg,uv,ur,N,C,D,J,E,V,B0,rv,lmu,K,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[ie,hk,hg,d,uv,N,C,D,E,Q,V,lmu,K,O,A,S]
       ·linarith only[ie,hk,hg,d,N,C,D,E,Q,lmu,K,O,A,P,I]
      ·linarith only[ie,hk,hg,d,uv,N,C,D,E,V,lmu,K,O,A,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[ie,hk,hg,d,uv,N,C,D,J,E,V,lmu,K,O,A,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[hk,hg,d,uv,N,C,D,E,U,Q,V,lmu,K,O,A,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[hk,W,av,N,C,D,E,Q,V,lmu,R,O,A,I,S,f,h.limit]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,B,O,A,I,S,f,o]
          ·linarith only[hk,N,C,D,J,E,V,lmu,R,O,A,I,S,f,o,m]
         ·linarith only[hk,N,D,E,Q,V,lmu,R,O,A,I,S,f,G0,o,s]
   ·linarith only[ie,hk,ur,N,C,D,J,E,V,n,rv,R,K,F]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[ie,hk,hL,av,ur,N,C,D,J,E,V,B0,rv,lmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear*-R P;omega
    ·linarith only[ie,hk,hL,uv,av,C,D,J,E,V,rv,lmu,R,y,A,g,h.limit]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[ie,hk,uv,av,C,D,J,E,V,rv,lmu,y,A,P,g,I,h.limit]
     ·linarith only[ie,hk,ur,C,D,J,E,V,rv,y,A,P,g,I,C0]
    ·linarith only[ie,hk,uv,av,l,N,C,D,J,E,V,rv,lmu,y,A,g,h.limit]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,whm,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[uv,F,E,K,P0,P,Q,hg,ie,hw,la,A,B,x,high.eq,h.limit]
   ·linarith only[uv,cm,E,V,K,P0,P,Q,hg,ie,hw,la,A,D,high.eq,h.limit]
   ·linarith only[d,F,E,K,N,P0,Q,hg,ie,la,A,B,D,high.eq,high.w2]
   ·linarith only[uv,n,cm,E,V,K,P0,P,hg,ie,hw,la,A,B,high.eq,h.limit]
   ·linarith only[uv,n,F,E,K,P0,U,P,hg,hw,la,A,B,x,high.eq,h.limit]
   ·obtain R|R:=h.byR74 5
    ·linarith only[d,cm,E,V,l,Q,hg,ie,la,A,D,R,high.eq]
    ·obtain O|O:=step53 k 10
     ·linarith only[d,cm,E,V,K,g,P0,ie,la,C,A,D,R,O,high.eq]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[d,cm,E,V,K,N,P0,C,A,D,R,O,f]
      ·linarith only[cm,E,V,K,N,g,P,ie,C,A,D,R,f,C0,D0,high.eq]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[uv,n,F,E,K,N,ie,lm,C,A,B,D,R,high.eq,high.w2]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[d,F,E,K,l,N,ie,C,A,B,D,j,O,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,N,P,ie,C,A,B,D,j,S,high.eq,high.w2]
      ·obtain S|S:=step53 k 13
       ·linarith only[d,n,F,E,K,P0,P,ie,C,A,B,D,j,O,high.eq,high.w2]
       ·linarith only[d,n,F,E,K,P0,P,ie,C,A,B,D,j,O,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,P0,ie,C,A,B,D,j,O,high.eq,high.w2]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[d,F,E,N,ie,C,A,B,D,j,O,f,high.w2,high.w5]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[d,F,E,N,Q,C,A,B,D,j,o,O,S,high.eq,high.w5]
       ·linarith only[F,E,N,g,P,C,A,B,D,j,O,S,F0,G0,high.eq,high.w2]
     ·linarith only[d,F,E,K,N,g,ie,C,A,B,D,j,O,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,o,high.eq,high.w2]
    ·linarith only[d,F,E,K,N,ie,lm,C,A,B,D,j,o,high.eq,high.w2]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[uv,n,cm,E,V,K,P0,P,ie,la,C,A,B,high.eq,high.w2,high.w5]
    ·linarith only[uv,n,cm,E,V,K,P0,P,ie,la,C,B,ge8,high.eq,high.w2,high.w5]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[uv,n,E,V,K,N,P0,P,ie,la,C,m,y,high.eq,high.w5,h.limit]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[uv,E,V,K,N,P0,P,ie,hw,la,C,m,y,high.eq,high.w2,h.limit]
  ·have y:=rest (by omega)
   simp only[whm,ubL,ubM] at y
   linarith only[uv,cm,E,V,K,g,P0,P,ie,hw,la,m,y,high.eq,high.w2,h.limit]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsAuxBill70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open FifthJet
noncomputable def uAZX:Line53:=⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩
noncomputable def uAZY:Line53:=⟨1484949120,774731456,-733509312,261316896,344888736,-606205632,-20892960,0,147444129,469936704,0,161997888,-345570684,84253788,23202330,0,21063447⟩
noncomputable def zCW:Line53:=⟨11042778240,9240748160,-8749038912,3007137696,4223508000,-4374519456,-304092576,0,1884740445,6486560800,0,1959707712,-4084132236,1076994540,213287154,0,269248635⟩
noncomputable def xms:Line53:=⟨325755738880,235527952000,-242941477504,79245342480,120315074000,-121470738752,-10267432880,0,56323390725,158153285792,6356124160,55023820560,-111430137180,32184794700,3718938270,0,8046198675⟩
noncomputable def jkk:Line53:=⟨144064,50304,-212352,53088,53088,-68928,-15840,0,21777,124800,0,18624,-46908,12444,2394,0,3111⟩
noncomputable def zbI (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 4*zDen+32<=degY/\degY<=4500/\
 0<=11042778240*(nLow-nOne)+9240748160*nOne-8749038912*nThree+3007137696*(degK/2-2*db-dt)+4223508000*(degU-db-dt-δ)-4374519456*degY
   -304092576*(524288+zDen-degR+db-δ)+1884740445*(zDen+degY/4)-4084132236*(524288+zDen)+1076994540*zDen
   +213287154*(-16)+269248635*(6*zDen+3*degY/2)+6486560800*degY+1959707712*(2*δ)+0*back/\
 0<=144064*(nLow-nOne)+50304*nOne-212352*nThree+53088*(degK/2-2*db-dt)+53088*(degU-db-dt-δ)-68928*degY
   -15840*(524288+zDen-degR+db-δ)+21777*(zDen+degY/4)-46908*(524288+zDen)+12444*zDen
   +2394*(-16)+3111*(6*zDen+3*degY/2)+124800*degY+18624*(2*δ)+0*back/\
 0<=325755738880*(nLow-nOne)+235527952000*nOne-242941477504*nThree+79245342480*(degK/2-2*db-dt)+120315074000*(degU-db-dt-δ)-121470738752*degY
   -10267432880*(524288+zDen-degR+db-δ)+56323390725*(zDen+degY/4)-111430137180*(524288+zDen)+32184794700*zDen
   +3718938270*(-16)+8046198675*(6*zDen+3*degY/2)+158153285792*degY+55023820560*(2*δ)+6356124160*back
theorem qSf {db dt δ R z K U y low b v a j c x S k i p L back:ℤ}
 (cc:4*c<=4*z+y) (hk:2*k=K) (hi:i<=low) (hl:L<= -16)
 (fee:2*S<=3*(4*z+y)) (hj:j<=y) (b0:4*z+32<=y) (sm:y<=4500) (bp:p<=back)
 (sumT:0<=zCW.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-zCW.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j) (sumF:0<=jkk.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-jkk.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j) (sumN:0<=xms.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-xms.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 zbI db dt back δ R z K U y low b v:=by
 norm_num[zCW,jkk,xms,Line53.val,Line53.offset] at sumT sumF sumN
 have rat (x y:ℤ) (h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace fee:=rat _ _ fee
 replace hj:=rat _ _ hj
 replace bp:=rat _ _ bp
 replace sumT:=rat _ _ sumT
 replace sumF:=rat _ _ sumF
 replace sumN:=rat _ _ sumN
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 refine ⟨by exact_mod_cast b0,by exact_mod_cast sm,?_,?_,?_⟩
 ·linarith only[cc,hk,hi,hl,fee,hj,sumT]
 ·linarith only[cc,hk,hi,hl,fee,hj,sumF]
 ·linarith only[cc,hk,hi,hl,fee,hj,bp,sumN]
def wcc (x:ℕ->ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ucl.uAZH x z db dt back δ boost\/zbI db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
theorem uApW {m b ν y z:ℤ} (hr:Trial.Local .aux m b ν y)
 (mr:2<=m->0<ν->2*ν-2<=y) (nr:m=1->b=0->3<=ν->4<=y):
 Info whm m b ν y z:=by
 simp only[Trial.Local] at hr
 constructor<;>try simp[whm]
 all_goals grind
theorem uDbP {db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c<=4*z+y) (xx:4*x<=8*z+y)
 (hk:2*k=K) (hi:i<=low) (hl:L<= -16) (db0:0<=db) (dt0:0<=dt) (del:0<=δ)
 (fee:2*S<=3*(4*z+y))
 (hj:j<=y) (band:32255<=y\/320*j<=2097152+133*y) (pair:17248<=y\/y<=2000\/100*j<=51200+53*y)
 (sumHigh:0<=uAZX.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZX.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (sumJ:0<=uAZY.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZY.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (sumT:0<=zCW.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-zCW.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 u7d R z K U y low b v:=by
 norm_num[uAZX,uAZY,zCW,Line53.val,Line53.offset] at sumHigh sumJ sumT
 unfold u7d
 have rat (x y:ℤ) (h:x<=y):(x:ℚ)<=y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace xx:=rat _ _ xx
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace db0:=rat _ _ db0
 replace dt0:=rat _ _ dt0
 replace del:=rat _ _ del
 replace fee:=rat _ _ fee
 replace sumHigh:=rat _ _ sumHigh
 replace sumJ:=rat _ _ sumJ
 replace sumT:=rat _ _ sumT
 replace hj:=rat _ _ hj
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 rcases band with high|cap
 ·refine Or.inl ⟨by exact_mod_cast high,?_⟩
  linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumHigh]
 ·have band74:(17248:ℚ)<=y\/(y:ℚ)<=2000\/100*(j:ℚ)<=51200+53*(y:ℚ):=by
   exact_mod_cast pair
  refine Or.inr ⟨(j:ℚ),hj,by exact_mod_cast cap,band74,?_,?_⟩
  ·linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumJ]
  ·linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumT]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsAuxBill70
section ProofsPEMoveD48
section UnitPointHigh1663
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
theorem ubf.uD0i:ValidED47 16 3 (um9 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear*-hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear*-hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e<=6\/8<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,hi,hv0,so,vw2,A,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,E,I⟩|⟨C,D,E,I⟩|⟨C,D,E⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with B|⟨B,N⟩|⟨B,N⟩|⟨B,N,R⟩
  ·specialize ht B
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E⟩|⟨A,D⟩|⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E,_⟩|⟨A,D⟩
   ·linarith
   ·linarith
   ·rcases (show w<=16\/17<=w from by omega) with gap0|gap0
    ·linarith only[B,gap0,ha,hw,hwr]
    ·linarith only[b0,B,gap0,hc,he1u,hv0,hvi,so,A,D,E]
   ·obtain C|C:=ubS hp (by decide) 6
    ·linarith
    ·obtain F|F:=step53 K 8
     ·linarith
     ·rcases (show w<=17\/18<=w from by omega) with gap0|gap0
      ·linarith only[b0,ext,B,gap0,hL,ha,hc,hi,hwr,ie,A,D]
      ·linarith only[b0,F,ext,B,gap0,hL,hc,hi,hwr,so,A,D]
   ·obtain C|C:=ubS hp (by decide) 5
    ·linarith
    ·obtain F|F:=step53 i 0
     ·obtain I|I:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain C|C:=step53 r 10
    ·linarith
    ·obtain F|F:=step53 w 21
     ·obtain I|I:=ubS hp (by decide) 5
      ·obtain J|J:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with J|⟨J,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain I|I:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain J|J:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 B A with ⟨eq7,y7⟩|ge8
    ·rcases vcase with C|⟨C,P,Q,V⟩
     ·rcases (show w<=21\/22<=w from by omega) with gap0|gap0
      ·linarith only[C,B,gap0,hL,ha,hc,he1u,hi,hwr,A,y7]
      ·linarith only[C,B,gap0,hL,hc,he0,hi,hwr,hy3,A,y7]
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 B with ⟨C,_⟩|⟨C,P,Q⟩|C
   ·linarith
   ·linarith
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith
theorem ubf.uD0o:ValidED47 16 3 (um9 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i<=K+w:=by
   clear*-hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e<=1:=by clear*-hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e<=2\/4<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,A,C]
  ·linarith
  ·rcases (show r-e<=6\/8<=r-e from by clear*-hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,vw2,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear*-C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v<=e:=by
   clear*-hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,E⟩|⟨C,E,D,I⟩|⟨C,E,D,I⟩|⟨C,E,D⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases (show v<=0\/1<=v from by omega) with gap0|gap0
    ·rcases (show w<=0\/1<=w from by omega) with gap1|gap1
     ·linarith only[B,gap0,gap1,hc,hi,hkw,hre,C,D]
     ·rcases (show i<=0\/1<= i from by omega) with gap2|gap2
      ·rcases (show r<=1\/2<=r from by omega) with gap3|gap3
       ·linarith only[gap1,gap2,gap3,hs3,hv0]
       ·linarith only[b0,B,gap0,gap3,hc,he1u,hi,hs3,so,C,D]
      ·linarith only[b0,B,gap0,gap2,hc,he1u,hir,hs3,so,C,D]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
     rcases (show r-e<=0\/2<=r-e from by clear*-hp;omega) with gap1|gap1
     ·linarith only[gap0,gap1,he1u,hrv]
     ·linarith only[b0,B,gap1,hc,he1u,hi,hs3,ie,so,C,D]
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear*-range;omega
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0\/(v=1/\a=1/\w+4<=2*K/\1<=r):=by
   clear*-hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with A|⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩
  ·specialize ht A
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F⟩|⟨D,E⟩|⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F,_⟩|⟨D,E⟩
   ·linarith
   ·linarith
   ·linarith
   ·obtain B|B:=ubS hp (by decide) 6
    ·linarith
    ·obtain I|I:=step53 K 8
     ·linarith
     ·linarith
   ·obtain B|B:=ubS hp (by decide) 5
    ·linarith
    ·obtain I|I:=step53 i 0
     ·obtain J|J:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain B|B:=step53 r 10
    ·linarith
    ·obtain I|I:=step53 w 21
     ·obtain J|J:=ubS hp (by decide) 5
      ·obtain N|N:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with N|⟨N,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain J|J:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain N|N:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 A D with ⟨eq7,y7⟩|ge8
    ·rcases vcase with B|⟨B,O,Q,V⟩
     ·linarith
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt2 A with mCase|⟨mCase,mZero⟩|mCase
   ·linarith only[b0,ext,A,C,hL,he1u,hv0,hvi,hwr,mCase,so,y]
   ·linarith only[b0,ext,A,C,he1u,hv0,hvi,hwr,mCase,mZero,so,y]
   ·rcases (show v<=0\/1<=v from by omega) with gap0|gap0
    ·rcases (show r-e<=20\/22<=r-e from by clear*-hp;omega) with gap1|gap1
     ·linarith only[A,C,gap1,h2r,hL,ha,he1u,hv0,hy,mCase,y]
     ·linarith only[A,C,gap0,gap1,h5,hL,he1u,hi,mCase,y]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
     linarith only[A,C,gap0,hL,he1u,hi,hwr,hy,mCase,va64,y]
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 A with ⟨B,_⟩|⟨B,O,Q⟩|B
   ·linarith
   ·rcases (show r-e<=30\/32<=r-e from by clear*-hp;omega) with gap0|gap0
    ·linarith only[A,gap0,ha,he1u,hv0,hvi,hy3]
    ·rcases (show v<=0\/1<=v from by omega) with gap1|gap1
     ·rcases (show w<=64\/65<=w from by omega) with gap2|gap2
      ·linarith only[B,O,A,C,gap0,gap1,gap2,hi,y]
      ·linarith only[b0,B,O,A,C,gap0,gap2,he1u,hv0,so,y]
     ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap1;omega)
      linarith only[B,O,A,C,gap1,he1u,hi,hwr,hy,va64,y]
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases (show v<=0\/1<=v from by omega) with gap0|gap0
   ·linarith only[b0,ext,A,C,gap0,hL,ha,he1u,hi,hwr,hy3,y]
   ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear*-hi hvi gap0;omega)
    linarith only[b0,A,C,gap0,h2r,hL,he1u,hi,hy,so,va64,y]
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPointHigh1663
section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTr {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:uwW db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (a0:ℤ) (ra:Rate47 a0) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<= Q) (val:ValidD50 t a0 (um9 a0) P Q)
  (plus:0<= P.A/\0<= P.B/\P.C+4*Q<= P.B) (bcz:kind=.zero->bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G->K-r+w<0->n.leading+2*G<= K+2*w\/G+n.firstDenominator-n.crossPolynomial<= K-r+w)->
  H∣G->H∣n.secondDenominator->
  c=G-H*((G/H) % 2)->
  H*b=4*(n.secondDenominator+K-r+w)->
  -H<=Λ->(b % 2=0->0<=Λ)->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b-> -1<=h)->
  (G=H->0<b->b % 4=1->0<=h)->
  (G=0->b= -1-> -1<= h)->
  uzt a0 (G/H) n.secondDenominator b 0 S->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)/\
    uzt a0 (G/H) n.secondDenominator b ν S)->
  ∀ρ:ℤ,0<=ρ->8*(K-2*db-dt)-4*(w+db)-34-31*δ<=ρ->
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt<=3*ρ->
  0<=P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0< G->K₀-r₀+w₀<0->n.leading+2*G<= K₀+2*w₀\/2*G+r₀-δ<=2*K₀+2*w₀:=by
   intro gp neg
   rcases hfar gp neg with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial<=r₀+δ:=by
    unfold r₀ δ
    linarith only[pr.D_eq,pr.uiX,pr.second_factor]
   linarith only[low,h,pr.first_denominator_nonneg]
  exact ubf.uBTu pr j hj b Λ h c t bc V a0 ra S P pzero Q qp val range bc0 bci so hsp neg hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn ⟨qh,fun _ rise =>by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc<=δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at fresh hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16<= H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H<= H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=uAne a0 (0-0+0) ra hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hhneg g0) fresh
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=um9 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0\/e=1:=pr.second_source_simple
 have hi:δ=0\/δ=1:=sh.low
 have hi':0<=δ:=by omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have v1:v=1->False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=>(v1 h).elim,fun _=>by have par:=sh.parity;clear*-par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc<=2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAne a0 (K-r+w) ra hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=>(v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have mg:1<= G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1->e=1:=fun h=>(v1 h).elim
 have far:w<= r->(2*G-δ<= r\/2*G+a<= w+r)->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0->a+2*G<= K+2*w\/2*G+r-δ<=2*K+2*w:=by
   intro neg
   have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.pay,sh.first,pr.first_denominator_nonneg]
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py neg
   (uAuu ra hH (by linarith only[hb,zz]) fresh)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uATD ra mg (by omega) two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=>(v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear*-hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w<=2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uATD ra mg bt fresh
  have m2:2*H<= G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven
  have bg:7<= b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=uBFt ra fresh hp b7.symm
   exact .inl ⟨by rw[<-b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8<= b by omega])
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveD48
end ProofsPEMoveD48
end
