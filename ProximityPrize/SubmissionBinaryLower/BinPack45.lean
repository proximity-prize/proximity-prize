import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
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
def solo70:Spec:=⟨-4,0,-4,-2,-2,0,0,12,-4,-4,-4,2,4,-2,-4,-4,-2,false,4,2⟩
def uBN0 (H t G L xT yT:ℤ): Prop :=
 (2*H≤G → solo70.rest*H≤ yT) ∧
 (G=2*H → 4*t≤9*H∨(4*t=10*H∧0≤L)∨11*H≤4*t) ∧
 (G=3*H → 4*t≤15*H∨(4*t=16*H∧0≤L ∧ -H≤xT)∨17*H≤4*t) ∧
 (G=H → Main solo70 H t L xT yT) ∧
 (G=H → 7*H≤4*t → (4*t=7*H ∧ -6*H≤yT)∨8*H≤4*t)
structure SoloRules70 (P:ℤ) (d:Line53):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Zero solo70 H (k-r+w) z L xT yT →
  0≤d.price k r e w a 0 c b v i p T u z L xT yT 0
 far:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  solo70.low*H+solo70.penalty*min 0 (4*(k-r+w))≤yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e
 near:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT → ubJ P H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near solo70 G H a r w i L xT yT → 0≤d.price k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT → ubJ P H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → uBN0 H (k-r+w) G L xT yT →
  0≤d.price k r e w a G c b v i p T u z L xT yT e

theorem uDbM {H G z b t h L S:ℤ} (book:Info solo70 (G/H) b 0 S z)
  (hH:16≤H) (hb:H*b=4*t) (mg:1≤G/H) (ht:0≤t)
  (hL0:b%2=0→0≤L) (hh4:4∣b→ -1≤h) (hh1:G=H→0<b→b%4=1→0≤h):
  uBN0 H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 hh4
 have bt:0≤b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have lp:=book
 have seven (eq:G=H) (hi:7*H≤4*t):(4*t=7*H∧ -6*H≤H*S)∨8*H≤4*t:=by
  have bg:7≤b:=by by_contra! h';nlinarith only[hb,h',hH,hi]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
   have bb:=lp.m7 hp bg
   change -4≤S at bb
   exact Or.inl ⟨by rw[←b7] at hb;omega,by nlinarith only[bb,hH]⟩
  exact Or.inr (by nlinarith only[hb,hH,show 8≤b by omega])
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>mainCost hH hb ht hL0 hh4 (hh1 e) lp e,
  seven⟩
 intro ge
 have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]

end ubf
theorem ukf.uDMO {db dt δ bc cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n) (pr:TerminalPointRows kind n)
  (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (pn:0≤cash) (ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}
  (hH:16≤H) (h16:16∣H)
  (hGdiv:H∣n.secondNumerator) (hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H≤L) (hL0:b%2=0→0≤L) (hh: -2≤h) (hh0:n.secondNumerator=0→4∣b→0≤h)
  (hh4:4∣b→ -1≤h) (hh1:n.secondNumerator=H→0<b→b%4=1→0≤h)
  (book:Info solo70 (n.secondNumerator/H) b 0 S n.secondDenominator)
  (pole:n.secondNumerator=0 → b= -1 → -1≤h)
  (hnear:0<n.secondNumerator →
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) →
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ν:ℤ,0<ν ∧
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν%2)≤L∧ν-2≤h∧(4≤ν→3≤h)∧Info solo70 (n.secondNumerator/H) b ν S n.secondDenominator)
  {P:ℤ} {d:Line53} (lev:ubJ P H) (valid:SoloRules70 P d):
  0≤d.atSite n db dt δ bc kind.threeCredit kind.lowAllowance cash c L (H*h) (H*S):=by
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
 change 0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change Info solo70 (G/H) b 0 S _ at book
  rw[gz] at fr book ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (zeroCost _ hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (pole gz) book)
 have hg:H≤G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1≤G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie: i+v≤e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial≤r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have far:w≤r → (2*G-i≤r∨2*G+a≤w+r) →
   0≤d.price k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.far fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (farCost (K:=k) (w:=w) (r:=r) hH ht book)
 by_cases gc:G≤n.crossPolynomial
 ·exact far (pl.far gp gc).2 (Or.inl (pl.far gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases near:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) → _ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ near) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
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
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  have info:=extra
  have hs:G=H∨2*H≤G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear * - q hH<;>omega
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
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (uDbM book hH ht mg ht0 hL0 hh4 hh1)

end ProximityPrize.SubmissionBinaryLower.ube
end ProofsAuxBudget70
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem uDbN:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨U,un,l,Q,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,F,E,d,O,f,P,g,_,S,j,_,_,_,_,_,_,_,x⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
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
  simp only[solo70] at cost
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=V0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[solo70,ubL,ubM] at eqn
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
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[I,F,A0,C,E,B,f,un,av,l,hk,hL,lmu,xmu,O,y,A]
   ·rcases h.bucket hg with R|⟨R,g⟩|⟨R,g⟩|⟨R,g⟩
    ·clear * - O R;omega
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,l⟩|⟨C,l⟩|⟨C,l⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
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
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,Q,lm,high.eq,C,l,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,cm,lm,high.eq,C,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,N,F,P,S,O,I,W,E,f,j,lm,high.eq,C,l,y]
theorem uDbO:SoloRules70 16 ⟨1308672,654336,-619520,228152,283848,-512000,-21704,0,116395,369664,0,131072,-287328,67387,20448,1556,16739⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨J,g,j,K,l,m,n,o,s,x,ya,ay,cm,rb⟩,D,N,I,E,S,F,U,W,O,_,d,P,_,_,_,_,_,_,_,f⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·linarith only[D,F,E,N,P,J,K,ezr,erz,A,B,C,Q]
  ·linarith only[D,F,E,P,J,K,ezr,erz,A,B,C,Q,V]
  ·linarith only[D,I,O,F,S,E,N,P,J,ezr,erz,A,B]
  ·linarith only[D,I,O,F,S,E,P,J,ezr,erz,A,B,C]
  ·linarith only[D,I,O,F,S,E,N,P,J,ezr,erz,A,B]
  ·obtain R|R:=h.byR74 1
   ·linarith only[S,ez,kwz,A,R]
   ·linarith only[D,I,F,f,E,U,N,K,ez,kz,B,C,R]
  ·linarith only[D,I,O,W,F,E,U,K,ez,kwz,A,B,C]
  ·linarith only[D,I,O,W,F,d,E,U,N,K,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨m,W,S,U,n,d,o,s,x,yn,ya,ay,V,rb⟩,Q,D,K,E,f,F,N,O,I,g,P,R,_,_,_,_,j,_,_,l⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,J⟩|⟨B,A,J⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[Q,K,I,O,F,P,l,E,N,D,R,S,hg,A,C]
   ·linarith only[Q,K,I,O,F,P,j,E,N,D,R,S,hg,B,A,C]
  ·rcases hf with C|C
   ·linarith only[Q,K,I,O,F,P,E,N,D,R,S,hg,B,J,C]
   ·linarith only[Q,K,I,O,F,f,E,N,D,R,W,d,hg,A,J,C]
  ·linarith only[I,g,F,P,E,N,D,U,V,gr,her,B,A,J]
  ·linarith only[K,I,O,F,P,E,D,U,V,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,un,W,d,uv,av,uk,ur,ue,yn,ya,ay,l,rb⟩,N,C,_,D,x,J,E,U,_,_,Q,V,J0,_,A0,_,B0,_,_,n⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=A0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[solo70,ubL,ubM] at eqn
   rcases eqn with ⟨K,B⟩|⟨K,B,F,O⟩|⟨K,B,F,O⟩|⟨K,B,F⟩
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,hL,hX,K,B,A]
    ·linarith only[N,U,J,Q,n,D,E,C,V,W,hg,hL,hX,K,B,A]
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,K,B,F,O,A]
    ·linarith only[N,U,J,Q,D,E,C,V,W,hg,hk,K,B,F,O,A]
   ·rcases nu with A|A
    ·linarith only[N,U,J,Q,B0,D,E,C,V,W,hg,hk,K,B,F,O,A]
    ·obtain P|P:=step53 k 2
     ·obtain I|I:=step53 r 7
      ·obtain S|S:=step53 k 1
       ·linarith only[N,U,x,Q,E,C,d,hg,hk,K,B,F,O,A,S]
       ·linarith only[N,U,Q,D,C,d,hg,hk,K,B,F,O,A,I,S]
      ·linarith only[N,U,x,Q,E,C,V,W,hk,R,B,F,O,P,I]
     ·obtain I|I:=step53 e 0
      ·linarith only[N,J,D,C,d,hg,ie,hk,K,B,F,O,A,P,I]
      ·obtain S|S:=h.byR74 3
       ·linarith only[N,U,Q,D,C,d,hg,hk,K,B,F,O,A,P,S]
       ·rcases h.vCases with f|⟨f,F0,G0,H0,I0,o⟩
        ·linarith only[N,J,D,E,C,d,R,B,F,O,P,I,S,f]
        ·have vr:=hv f
         obtain s|s:=step53 z 2
         ·obtain m|m:=step53 k 4
          ·linarith only[Q,J0,E,hk,I,S,f,m]
          ·linarith only[N,J,D,C,V,hk,R,B,F,O,I,S,f,o,m]
         ·linarith only[N,J,D,E,V,hk,R,B,F,O,I,S,f,o,s]
   ·linarith only[N,J,D,E,C,j,d,ie,hk,rv,R,K,B,F]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[U,J,x,D,E,C,V,un,av,l,hk,hL,lmu,xmu,R,y,A]
   ·rcases h.bucket hg with P|⟨P,g⟩|⟨P,g⟩|⟨P,g⟩
    ·clear * - R P;omega
    ·linarith only[J,Q,A0,n,D,E,C,j,d,lmu,xmu,R,y,A,g]
    ·rcases uca nuq with I|⟨I,C0⟩
     ·linarith only[U,J,Q,n,D,E,C,V,W,l,lmu,xmu,y,A,P,I]
     ·linarith only[J,D,E,C,j,d,l,hk,rv,xmu,y,A,P,I,C0]
    ·linarith only[J,Q,A0,n,D,E,C,V,j,W,l,lmu,xmu,y,A,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,W,d,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩,F,E,V,K,l,N,g,I,J,P0,U,P,A0,_,_,_,Q,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
  ·specialize one C
   simp only[Main,solo70,ubL,ubM] at one
   rcases one with ⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D⟩|⟨A,B⟩|⟨A,B,D,x⟩|⟨A,B,D⟩|⟨A,B,D,_⟩|⟨A,B⟩
   ·linarith only[l,U,Q,A0,g,hg,hw,high.eq,A]
   ·linarith only[l,U,Q,A0,g,hg,hw,high.eq,A]
   ·linarith only[F,J,I,l,U,Q,g,E,P,W,hg,hw,high.eq,A,B,D]
   ·linarith only[F,V,J,I,N,U,Q,K,g,E,P,W,hg,high.eq,A,B]
   ·linarith only[F,I,N,U,Q,K,g,E,P,W,hg,high.eq,A,B,D,x]
   ·obtain R|R:=h.byR74 5
    ·linarith only[F,V,I,l,Q,E,d,hg,la,high.eq,A,B,D,R]
    ·obtain O|O:=step53 k 10
     ·linarith only[F,V,l,A0,g,E,P,W,ie,C,A,B,D,R,O]
     ·rcases h.vCases with f|⟨f,C0,J0,K0,L0,D0⟩
      ·linarith only[F,V,P0,N,K,E,d,C,A,B,D,R,O,f]
      ·linarith only[F,V,N,K,E,P,ie,high.eq,C,A,B,D,R,C0,D0]
   ·rcases h.ubv high with ⟨R,j⟩|⟨R,j,o,s⟩|⟨R,j,o,s⟩|⟨R,j,o,s,E0⟩|⟨R,j,o,s,E0⟩
    ·linarith only[F,J,I,N,K,E,uv,n,lm,high.eq,high.w2,C,A,B,D,R]
    ·obtain O|O:=h.byR74 5
     ·obtain f|f:=step53 p 34
      ·obtain S|S:=step53 k 13
       ·linarith only[F,J,I,l,K,E,d,lm,high.eq,high.w2,C,A,B,D,S]
       ·linarith only[F,J,I,N,K,E,P,un,n,hg,high.eq,A,B,D,O,S]
      ·obtain S|S:=step53 k 13
       ·linarith only[F,J,I,l,K,E,d,lm,high.eq,high.w2,C,A,B,D,S]
       ·linarith only[F,J,I,N,K,E,P,un,n,hg,high.eq,A,B,D,O,S]
     ·linarith only[F,J,I,N,K,E,d,lm,high.eq,high.w2,C,A,B,D,O]
    ·obtain O|O:=step53 b 0
     ·obtain f|f:=step53 k 13
      ·linarith only[F,J,I,Q,E,P,W,ie,lm,high.eq,C,A,B,D,O,f]
      ·rcases h.vCases with S|⟨S,F0,M0,N0,O0,G0⟩
       ·linarith only[F,J,I,N,Q,E,d,high.eq,C,A,B,D,O,f,S]
       ·linarith only[F,J,I,N,E,P,high.eq,high.w2,C,A,B,D,O,S,F0,G0]
     ·linarith only[F,J,I,U,Q,K,E,d,lm,high.eq,C,A,B,D,O]
    ·linarith only[F,J,N,K,E,d,ie,lm,high.eq,high.w2,C,A,B,D,j]
    ·linarith only[F,J,N,K,E,d,ie,lm,high.eq,high.w2,C,A,B,D,j]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[F,V,J,I,N,U,K,E,P,n,lm,high.eq,high.w2,C,A,B]
    ·linarith only[F,V,J,I,N,U,Q,K,E,P,W,lm,high.eq,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,lm,high.eq,C,m,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,cm,lm,high.eq,C,y]
  ·have y:=rest (by omega)
   simp only[solo70,ubL,ubM] at y
   linarith only[V,J,I,N,U,Q,K,g,E,P,W,lm,high.eq,C,m,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section UnitLocalE32At32x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWn:EvenRules53 32 ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D;rcases h.ucJ with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,D,I];obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,D,F];obtain J|J:=h.byR74 0;linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,l,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,D,l,J];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,D,l,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,D,l,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,D,F];obtain F|F:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,l,a3,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,l,F];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,D,l,a3];linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain D|D:=ubV hb0 (by decide) 2
  ·obtain I|I:=step53 w 38;obtain F|F:=ubV hb0 (by decide) 1;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,F];linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,I,F];rcases h.ueM high.toHigh53 with ⟨F,a7⟩|F|⟨F,a7,c3,c1⟩|⟨F,a7,c3,c1⟩;obtain J|J:=h.byT74 0;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,high.eq,D,F,J];linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,D,I,J];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;obtain N|N:=step53 e 0;linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,D,I,F,J,N];linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,D,I,N];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,D,J,a0];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,D,J];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[ay,a7,J];obtain N|N:=h.byR74 13;linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,D,a7,J,N];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,D,N,V];linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,D,N,V];linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,D,c3]
  ·rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
   ·rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩
    ·rcases h.ueM high.toHigh53 with ⟨J,a0⟩|J|⟨J,a0,b3,b7⟩|⟨J,a0,b3,b7⟩
     ·obtain N|N:=ubS (ubj a) (by decide) 1;obtain V|V:=h.byR74 11;obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,D,I,a0,N,W];obtain a1|a1:=step53 w 43;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,a0,W,a1];linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,I,F,a0,V,W,a1];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,D,I,F,a0,N,V];obtain V|V:=step53 T 10;obtain W|W:=h.byT74 2;obtain a1|a1:=h.byR74 11;linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,D,I,F,a0,N,W,a1];obtain a5|a5:=step53 k 26;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,a1,a5];linarith only[h.q.hc,h.q.he.1,h.bi,um,ay,ie,high.eq,high.w5,D,I,F,a0,W,a5];linarith only[un,V,W];obtain W|W:=h.byR74 11;linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,D,I,F,N,V,W];obtain a1|a1:=h.byT74 2;linarith only[um,V,a1];obtain a5|a5:=step53 p 4;obtain a6|a6:=step53 a 5;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,D,I,a0,N,W,a5,a6];obtain b4|b4:=ubS (ubj a) (by decide) 2;linarith only[ay,a6,b4];obtain b2|b2:=step53 r 24;linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,W,a6,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,D,I,F,a1,b4,b2,b5];linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,a1,a5,b5];obtain a6|a6:=step53 k 26;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,D,I,W,a6];obtain b4|b4:=step53 p 6;obtain b2|b2:=step53 w 45;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,D,I,W,a1,b4,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a5,a6,b2,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,D,I,F,a1,b5];obtain b2|b2:=step53 w 45;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,F,N,W,a1,a6,b4,b2];obtain b5|b5:=h.byR74 12;linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,I,F,a1,a6,b4,b2,b5];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,D,I,F,a1,b4,b5]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;obtain V|V:=step53 p 7;obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,D,I,J,a2,W];linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,I,F,J,a2,V,W];obtain W|W:=step53 k 26;linarith only[h.q.hc,h.q.hv.1,h.bi,un,yn,ie,lm,high.eq,D,I,J,a2,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,I,F,J,a2,W];obtain V|V:=h.byR74 10;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,D,I,b6,V];obtain W|W:=step53 p 79;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,D,I,J,b6,V,W];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,D,I,F,a2,V,W];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,D,I,F,J,a2,b6];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2];linarith only[h.q.hv.1,ie,lm,high.eq,J,a2]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b3,b7,a2];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,D,I,a0,b3,b6]
     ·rcases h.ubv high.toHigh53 with ⟨N,a2⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6,d3⟩|⟨N,a2,b9,b6,d3⟩;linarith only[J,N];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,a0,b7,a2,b9];obtain V|V:=ubS (ubj a) (by decide) 4;obtain W|W:=step53 k 27;obtain a1|a1:=ubS (ubj a) (by decide) 3;obtain a5|a5:=step53 b 0;obtain a6|a6:=step53 i 0;obtain b4|b4:=h.byR74 11;obtain b2|b2:=step53 a 2;obtain b5|b5:=ubS (ubj a) (by decide) 0;linarith only[ay,a0,b5];obtain d1|d1:=step53 r 22;linarith only[hg,lm,F,a0,a2,a6,d1];linarith only[high.eq,D,I,W,b2,d1];obtain b5|b5:=step53 p 54;linarith only[h.q.he.2,lm,high.w5,D,I,F,b7,a6,b4,b5];linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,D,I,F,a5,a6,b4,b2,b5];linarith only[high.w5,D,I,F,a2,W,a6,b4];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];obtain a5|a5:=step53 b 0;obtain a6|a6:=step53 i 0;linarith only[ya,high.eq,high.w5,D,I,F,a2,W,a1,a6];linarith only[h.q.he.2,F,a2,a6];linarith only[h.q.he.2,h.bi,F,a2,a5];obtain a1|a1:=step53 e 0;linarith only[h.q.hi,F,a2,a1];obtain a5|a5:=h.byR74 12;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,I,F,b7,W,a1,a5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,D,I,F,b7,V,a1,a5];obtain W|W:=step53 k 27;linarith only[h.q.he.2,ya,high.eq,high.w5,D,I,F,a2,V,W];obtain a1|a1:=step53 e 0;linarith only[h.q.hi,F,a2,a1];obtain a5|a5:=step53 p 12;obtain a6|a6:=step53 w 47;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,F,V,W,a1,a5,a6];obtain b4|b4:=ubS (ubj a) (by decide) 5;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,a6,b4];obtain b2|b2:=h.byR74 13;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b4,b2];obtain b5|b5:=ubS (ubj a) (by decide) 6;linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,D,I,F,a1,a5,b2,b5];obtain d1|d1:=step53 b 0;obtain d7|d7:=step53 i 0;linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,D,I,F,a1,b5,d1,d7];linarith only[h.q.he.2,F,a2,d7];linarith only[h.q.he.2,h.bi,F,a2,d1];obtain a6|a6:=step53 r 26;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,V,a6];obtain b4|b4:=step53 w 47;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,F,V,W,a1,a5,a6,b4];obtain b2|b2:=ubS (ubj a) (by decide) 5;linarith only[h.q.he.2,ay,high.eq,high.w5,I,F,a2,b4,b2];obtain b5|b5:=h.byR74 13;linarith only[h.q.he.2,ya,hg,high.eq,high.w5,F,a2,b2,b5];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,D,I,F,a1,a5,b5];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,D,I,F,b6]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,high.w2,D,I,F,a7]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,I,l]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalE32At32x65



section UnitLocalP64At512x65
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWx:Rules53 .p 512 ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,S,o,c6⟩|⟨Q,S,o,c6,d4⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,Q,S,o,c6]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,Q,S,o,c6,d4]
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,Q,D]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,Q,S,B]
   ·rcases h.ucJ with ⟨I,l⟩|⟨I,l⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩|⟨I,l,a9,a3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,Q,S,D,l]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,Q,S,a3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,Q,S,I,a9,a3]
    ·obtain F|F:=step53 p 2459
     ·rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩
      ·rcases h.neg hz with N|⟨N,a2⟩;obtain V|V:=step53 a 3;linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,Q,S,I,a3,F,J,N,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,Q,S,I,a3,J,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,Q,S,a3,J,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,Q,S,a3,F,J,a0,d2,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,Q,S,a3,F]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,Q,S,a3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,Q,S,o]
  ·rcases h.noGPay with D|⟨D,B⟩|D;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,Q,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,Q,S,B];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,Q,S,D]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,Q,S,o]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,Q,S,o]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,S⟩|⟨Q,S,o⟩|⟨Q,S,o⟩|⟨Q,S⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,Q,S,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,S,o];rcases hf with D|D;linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,Q,S,o,D];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;rcases h.bucket hg with F|⟨F,a7⟩|⟨F,a7⟩|⟨F,a7⟩;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;obtain N|N:=step53 k 256;linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,Q,S,o,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,Q,S,o,I,F,J,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,Q,S,o,D,I,a0,b3];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,Q,S,o,D,F,a7];obtain F|F:=step53 r 513;linarith only[hg,Q,D,l,a3,F];rcases h.bucket hg with J|⟨J,a0⟩|⟨J,a0⟩|⟨J,a0⟩;obtain N|N:=h.byR74 256;linarith only[h.q.he.2,F,N];linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,I,c0,J,N];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,Q,S,o,D,I,l,c0,J,a0];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,Q,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,O,U,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,O,U,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,O,U,j,b1,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,O,U,j,b1,D]
   ·rcases h.vCases with D|⟨D,B,s,a8,c2,d5⟩
    ·obtain I|I:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hk,K,O,U,j,D,I];rcases h.uCases with F|⟨F,a7,c3,c1,c9⟩;obtain J|J:=step53 i 0;obtain N|N:=step53 k 0;linarith only[h.q.hv.1,h.b0,h.so,I,J,N];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,K,O,U,j,D,I,F,N];linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,K,O,U,j,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,K,O,U,j,D,F,a7]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;linarith only[h.q.he.2,vr,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,K,O,U,j,D,d5,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,K,y,D];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j⟩|⟨O,U⟩|⟨O,U,j,b1⟩|⟨O,U,j⟩|⟨O,U,j,_⟩|⟨O,U⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,O]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=step53 r 511;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,I];obtain F|F:=h.byR74 255;linarith only[h.q.he.2,I,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,O,F];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,O,s]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,O,U]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=h.byR74 204;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,b1,D,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,K,O,U,j,b1,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,b1,B,s]
   ·rcases h.uCases with D|⟨D,B,s,a8,c2⟩;obtain I|I:=step53 r 358;obtain F|F:=h.byR74 178;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,O,F];linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,O,I,F];rcases h.vCases with F|⟨F,a7,c3,c1,c9,d0⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,O,U,j,D,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,O,U,j,D,F,a7];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,O,U,j,B,s]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,O,U,j]
   ·rcases se K O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,B⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8⟩|⟨D,B,s,a8,c2⟩|⟨D,B,s,a8,c2⟩;rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;obtain F|F:=h.byT74 95;rcases h.uCases with J|⟨J,a0,b3,b7,c7⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,K,O,U,B,F,J];obtain N|N:=step53 r 342;linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,b3,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,K,O,U,B,I,N];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,K,O,U,F];linarith only[D,c5];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,K,O,U,D,s,a8];rcases h.vCases with I|⟨I,l,a9,a3,c5,c0⟩;obtain F|F:=step53 r 341;linarith only[h.q.he.2,h.q.ha,hg,lm,B,I,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,K,O,U,D,a8,I,F];linarith only[h.q.he.2,h.q.hi,high.w2,s,I,l];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,K,O,U,D,B,s,a8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,U,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,B⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D,B];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,B,s⟩|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,K,a4,y,D];rcases h.uCases with I|⟨I,l,a9,a3,c5⟩;obtain F|F:=h.byR74 511;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,K,F];rcases h.vCases with J|⟨J,a0,b3,b7,c7,d2⟩;rcases h.ueM high with ⟨N,a2⟩|N|⟨N,a2,b9,b6⟩|⟨N,a2,b9,b6⟩;obtain V|V:=h.byT74 0;linarith only[I,N,V];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,K,a4,y,D,B,s,I,F,J,V];rcases h.ubv high with ⟨V,b8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8⟩|⟨V,b8,c4,c8,d6⟩|⟨V,b8,c4,c8,d6⟩;linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,K,a4,y,D,B,s,I,F,J,N,V];obtain W|W:=step53 r 1024;linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,K,a4,y,D,B,s,I,F,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,N,W];obtain W|W:=step53 k 1024;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,F,N,b8,W];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,W];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hv.1,ie,lm,high.eq,N,b8];linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,b9];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[ay,a2,V];obtain W|W:=step53 k 1024;obtain a1|a1:=step53 i 0;linarith only[h.q.hv.1,h.b0,h.so,high.eq,K,D,a2,W,a1];linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,K,a4,y,D,B,s,I,F,J,a1];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,K,a4,y,D,B,s,I,J,a2,W];obtain N|N:=h.byR74 512;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,K,J,a0,N];linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,K,a4,y,D,B,s,I,J,a0,N];obtain F|F:=h.byR74 512;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,K,a9,F];linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,K,a4,y,D,B,s,I,l,F];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalP64At512x65
end
section
section ProofsLocalWide71PriceProofE3263x105r0
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD1i:EvenRules53 32 ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,l,um,I,m,n,o,ur,ue,R,ya,M,cm,s⟩,C,_,_,D,P,g,K,_,_,z,L,F,_,E,j,_,_,A0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A
  ·rcases h.ucJ with ⟨O,B⟩|⟨O,B⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩|⟨O,B,J,S⟩
   ·obtain N|N:=h.byT74 0;linarith only[C,L,D,K,E,m,n,o,M,ez,A,O,N];linarith only[C,P,L,j,D,K,E,W,l,R,A,N]
   ·obtain N|N:=step53 k (-1)
    ·linarith only[C,P,L,j,K,E,F,I,R,ez,A,N]
    ·rcases h.vCases with Q|⟨Q,d,t,x,y,f⟩
     ·obtain U|U:=step53 r 0;linarith only[C,g,D,E,F,W,I,R,A,N,Q,U];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[C,D,E,F,I,M,ez,erz,A,B,Q,U,V];linarith only[C,D,K,E,F,I,M,ez,A,B,N,Q,V]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
      linarith only[C,g,D,E,F,R,A,B,Q,d,f,ve,vr]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
   ·linarith only[C,P,L,D,K,E,F,I,M,ez,A,B,J]
  ·linarith only[C,z,L,D,F,A0,I,M,s,erz,az,hz.hw,A]
  ·linarith only[C,P,L,D,K,E,F,I,R,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨P,W,x,S,y,d,f,z,g,D,ya,j,cm,rb⟩,E,_,_,K,R,V,F,O,_,_,L,M,o,I,_,_,_,_,s,t⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain J|J:=ubV hb0 (by decide) 0;obtain N|N:=step53 w 1;rcases h.vCases with A|⟨A,l,U,m,n,Q⟩;obtain B|B:=step53 k (-1);obtain C|C:=ubV hb0 (by decide) (-1);linarith only[E,O,L,t,K,F,I,M,f,D,hg,A,C];linarith only[R,s,P,ie,N,B,C];obtain C|C:=step53 b 0;linarith only[E,V,F,I,M,P,g,D,hg,hw,A,B,C];linarith only[E,K,I,P,W,S,D,hg,ie,N,A,B,C];obtain B|B:=step53 w (-1);linarith only[E,O,L,K,F,I,M,D,hg,A,U,Q,B];linarith only[E,O,L,K,F,I,M,D,hg,J,A,Q,B];obtain A|A:=h.byR74 0;linarith only[O,R,L,o,F,J,N,A];linarith only[E,R,L,K,F,I,M,S,D,hg,ie,J,A];linarith only[E,O,V,L,K,F,I,M,d,D,j,hg,hw,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,x,um,g,uv,av,uk,ur,ue,t,s,O,cm,rb⟩,d,_,_,M,D,z,L,R,_,N0,C,f,o,j,_,_,D0,E1,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.ubv high.toHigh53 with ⟨m,J⟩|⟨m,J,A0,y⟩|⟨m,J,A0,y⟩|⟨m,J,A0,y,R0⟩|⟨m,J,A0,y,R0⟩
  ·rcases h.uCases with N|⟨N,Q0,B0,S0,T0⟩
   ·obtain A|A:=h.byT74 0;linarith only[m,N,A];obtain K|K:=step53 r 21;obtain B|B:=ubV hb0 (by decide) 2;linarith only[D,C,D0,o,L,hg,high.eq,K,B];linarith only[R,D,C,D0,M,x,t,cm,hg,high.w2,J,A,K,B];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=h.byR74 10;linarith only[R,K,F];obtain I|I:=ubS (ubj a) (by decide) 1;obtain P|P:=step53 k 21;obtain S|S:=ubV hb0 (by decide) 2;linarith only[d,D,C,M,L,j,x,t,hg,ie,la,high.eq,A,S];linarith only[D,C,ie,high.w5,B,F,P,S];obtain S|S:=step53 r 22;obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[D0,hg,high.eq,P,S,Q];linarith only[d,M,x,O,ie,lm,high.eq,J,A,B,E,F,S,Q];obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,x,O,high.eq,J,A,B,E,I,P,Q];linarith only[d,R,M,x,O,high.eq,high.w5,J,A,B,E,I,S,Q];obtain P|P:=step53 k 21;obtain S|S:=h.byR74 11;obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[R,D,C,o,L,s,hg,high.eq,I,S,Q];linarith only[D,C,ie,high.w5,B,F,P,Q];obtain Q|Q:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,j,x,s,hg,high.eq,A,I,Q];linarith only[D,C,ie,high.w5,B,P,S,Q];rcases h.cash67 with S|⟨S,M0⟩;clear * - m S;omega;obtain Q|Q:=step53 r 23;obtain U|U:=ubV hb0 (by decide) 2;linarith only[s,hg,high.eq,I,P,Q,U];linarith only[d,C,M,x,s,ie,lm,high.w5,A,B,E,I,M0,U];obtain U|U:=h.byR74 11;linarith only[R,Q,U];obtain W|W:=step53 w 46;obtain n|n:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,L,x,O,high.eq,A,B,E,P,M0,n];linarith only[d,M,x,O,ie,high.eq,high.w5,A,B,E,M0,U,W,n];obtain n|n:=step53 k 22;obtain F0|F0:=step53 r 25;linarith only[D,C,ie,high.w5,B,W,F0];obtain G0|G0:=h.byR74 12;linarith only[R,F0,G0];linarith only[d,D,C,L,j,x,O,ie,high.eq,A,B,W,n,G0];obtain F0|F0:=step53 r 25;linarith only[D,C,ie,high.w5,B,W,F0];obtain G0|G0:=h.byR74 12;linarith only[R,F0,G0];obtain O0|O0:=ubV hb0 (by decide) 2;linarith only[d,R,M,L,x,O,high.eq,A,B,E,M0,W,n,O0];linarith only[d,C,M,x,O,ie,high.eq,high.w5,A,B,E,M0,G0,O0];clear * - m I0;omega;linarith only[D,C,M,L,j,x,t,ie,lm,la,high.eq,A,B,l];obtain E|E:=h.byR74 31;linarith only[R,D,C,D0,lm,B,E];linarith only[C,M,L,j,x,O,ie,lm,high.eq,high.w2,A,B,l,E];linarith only[D,C,M,L,j,x,t,cm,ie,lm,la,high.eq,A,l]
   ·rcases h.cash67 with A|⟨A,V⟩;clear * - m A;omega;obtain K|K:=step53 r 22;linarith only[D,C,hg,ie,lm,B0,K];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;obtain E|E:=ubS (ubj a) (by decide) 1;obtain F|F:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,O,hg,high.eq,m,N,B0,V,F];linarith only[d,R,z,M,uv,O,high.eq,m,J,N,K,B,E,F];obtain F|F:=step53 k 21;obtain I|I:=h.byR74 11;obtain P|P:=ubV hb0 (by decide) 2;linarith only[R,D,C,o,L,s,hg,high.eq,E,I,P];linarith only[D,C,ie,high.w5,K,B,F,P];obtain P|P:=ubV hb0 (by decide) 2;linarith only[d,R,D,C,M,L,s,hg,high.eq,m,N,V,E,P];linarith only[D,C,ie,high.w5,B,F,I,P];obtain I|I:=step53 r 23;obtain P|P:=ubV hb0 (by decide) 2;linarith only[hg,high.eq,B0,F,I,P];linarith only[d,C,M,uv,ie,lm,high.eq,m,N,V,B,E,I,P];obtain P|P:=h.byR74 11;linarith only[R,I,P];obtain S|S:=step53 w 46;obtain Q|Q:=step53 r 24;obtain U|U:=step53 k 22;obtain W|W:=ubV hb0 (by decide) 2;linarith only[s,hg,high.eq,E,F,Q,W];linarith only[I,S,U,W];obtain W|W:=ubV hb0 (by decide) 2;linarith only[hg,high.eq,B0,Q,U,W];linarith only[d,M,uv,O,ie,high.eq,high.w5,m,J,N,B,P,Q,W];obtain U|U:=ubV hb0 (by decide) 2;linarith only[d,R,z,M,L,uv,O,high.eq,m,N,V,B,F,U];linarith only[d,z,M,uv,O,high.eq,high.w5,m,N,V,B,S,Q,U];obtain Q|Q:=step53 k 22;obtain U|U:=step53 r 25;linarith only[D,C,ie,high.w5,B,S,U];obtain W|W:=h.byR74 12;linarith only[R,U,W];linarith only[d,D,C,L,O,ie,high.eq,m,N,V,B,S,Q,W];obtain U|U:=step53 r 25;linarith only[D,C,ie,high.w5,B,S,U];obtain W|W:=h.byR74 12;linarith only[R,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[d,R,M,L,uv,O,high.eq,m,N,V,B,S,Q,n];linarith only[d,C,M,uv,O,ie,high.eq,high.w5,m,N,V,B,W,n];linarith only[D,C,M,L,O,ie,lm,high.eq,m,N,B0,V,B,l];obtain E|E:=step53 w 129;linarith only[R,D,C,M,L,O,high.eq,m,N,B0,V,B,l,E];obtain F|F:=step53 p 3;obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.w5,B0,E,I];linarith only[D,C,M,L,O,ie,high.eq,N,V,B,l,E,F,I];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.w5,B0,E,I];linarith only[R,D,C,M,L,O,high.eq,high.w5,m,N,V,B,l,I];linarith only[D,C,M,L,O,cm,ie,lm,high.eq,m,N,B0,V,l]
  ·obtain N|N:=ubV hb0 (by decide) 2;obtain A|A:=h.byR74 12;linarith only[R,D,C,D0,j,f,g,t,cm,hg,la,high.eq,N,A];rcases h.bucket hg with K|⟨K,P0⟩|⟨K,P0⟩|⟨K,P0⟩;linarith only[d,D,C,M,L,j,f,g,O,ie,high.eq,N,A,K];linarith only[D,C,L,j,f,g,t,ie,la,hw,high.eq,N,K,P0];linarith only[D,C,D0,o,L,hw,high.eq,N,K];linarith only[D,C,D0,o,L,hw,high.eq,N,K];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=step53 p 53;linarith only[d,D,C,M,f,g,t,ie,high.eq,A0,y,N,A,K];linarith only[d,D,C,M,f,g,t,ie,high.eq,high.w2,A0,N,A,K];linarith only[C,M,L,j,f,g,t,ie,la,high.eq,J,A0,A,V];obtain K|K:=h.byR74 31;linarith only[R,D,C,D0,lm,A,K];obtain B|B:=ubS (ubj a) (by decide) 0;rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 64;linarith only[D,M,j,f,g,t,ie,lm,la,high.w2,A,V,K,F];obtain I|I:=ubV hb0 (by decide) 7;linarith only[D,C,M,L,j,f,g,t,ie,la,high.eq,A,V,I];linarith only[R,z,M,j,f,g,O,high.eq,A,V,B,E,F,I];linarith only[R,C,M,L,j,f,t,high.eq,high.w2,A,V,E,C0,J0];obtain E|E:=step53 k 63;linarith only[R,D,C,M,L,j,f,g,s,high.eq,A,V,B,E];rcases h.vCases with F|⟨F,U0,Z0,A1,B1,C1⟩;linarith only[R,M,j,f,g,high.eq,J,A0,A,V,K,B,E,F];linarith only[s,B,U0];linarith only[C,M,L,j,f,g,t,cm,ie,la,high.eq,J,A0,V]
  ·rcases h.vCases with N|⟨N,Q0,B0,S0,T0,D1⟩;obtain A|A:=step53 b 0;obtain K|K:=h.byR74 10;linarith only[R,D0,hg,lm,J,N,K];rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩;obtain E|E:=step53 a 2;obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[z,O,high.eq,J,A0,N,K,B,F];obtain I|I:=ubV hb0 (by decide) 2;linarith only[R,z,D,o,L,hg,high.eq,A0,E,I];linarith only[d,z,f,g,high.eq,J,y,N,A,K,B,E,F,I];obtain F|F:=ubV hb0 (by decide) 2;linarith only[d,R,z,D,L,f,E1,g,O,hg,high.eq,A0,A,F];linarith only[d,z,f,g,O,lm,high.eq,high.w5,J,y,N,A,B,F];linarith only[z,L,j,f,g,t,lm,la,high.eq,J,N,A,B,l];linarith only[z,L,j,f,g,t,lm,la,high.eq,J,N,A,B,l];linarith only[z,L,j,f,g,t,cm,lm,la,high.eq,J,N,A,l];linarith only[R,M,J,N,A];linarith only[R,z,high.w2,A0,N,Q0]
  ·obtain N|N:=h.byR74 10;linarith only[D,C,hg,ie,lm,high.eq,J,N];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=ubS (ubj a) (by decide) 1;rcases h.vCases with B|⟨B,l,V0,W0,X0,Y0⟩;obtain E|E:=step53 k 21;obtain F|F:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,O,hg,ie,high.eq,J,K,F];linarith only[D,C,ie,high.w5,N,A,E,F];obtain F|F:=step53 r 22;linarith only[D,hg,ie,lm,high.eq,J,N,F];obtain I|I:=h.byR74 11;linarith only[O,high.eq,J,A,K,F,I];linarith only[N0,O,high.eq,J,A,K,I];linarith only[ie,high.w2,J,B,l];obtain B|B:=step53 k 21;obtain E|E:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,B,E];linarith only[D,C,ie,high.w5,N,A,B,E];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 23;obtain I|I:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,F,I];linarith only[d,C,M,f,g,s,ie,lm,high.w5,y,A,K,E,I];obtain I|I:=h.byR74 11;linarith only[R,F,I];obtain P|P:=step53 w 46;obtain S|S:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,P,S];linarith only[d,M,f,g,O,ie,high.eq,high.w5,y,A,E,I,P,S];obtain S|S:=step53 k 22;obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubS (ubj a) (by decide) 4;linarith only[D,o,L,O,ie,high.eq,A,P,S,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,S,n];linarith only[D,C,ie,high.w5,A,S,U,n];obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubV hb0 (by decide) 2;linarith only[d,D,C,o,L,f,g,O,hg,ie,high.eq,J,y,W];linarith only[d,C,M,f,g,O,ie,high.eq,high.w5,y,A,E,U,W];linarith only[s,K,C0];linarith only[D,C,M,L,j,f,g,O,ie,lm,high.eq,J,A,V];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[D,O,ie,lm,high.eq,J,K];obtain B|B:=step53 k 63;linarith only[D,C,o,L,s,ie,high.eq,J,A,K,B];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 w 129;linarith only[M,L,j,f,g,s,ie,high.eq,J,A,V,K,E,F];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.eq,A,F,I];obtain P|P:=h.byR74 32;linarith only[R,I,P];linarith only[C,M,L,j,f,g,O,ie,high.eq,high.w5,A,V,E,P];linarith only[ie,high.w2,J,E,C0];linarith only[D,C,M,L,j,f,g,O,cm,ie,lm,high.eq,J,V]
  ·obtain N|N:=h.byR74 10;linarith only[D,C,hg,ie,lm,high.eq,J,N];rcases h.bucket hg with A|⟨A,V⟩|⟨A,V⟩|⟨A,V⟩;obtain K|K:=ubS (ubj a) (by decide) 1;rcases h.vCases with B|⟨B,l,V0,W0,X0,Y0⟩;obtain E|E:=step53 k 21;obtain F|F:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,O,hg,ie,high.eq,J,K,F];linarith only[D,C,ie,high.w5,N,A,E,F];obtain F|F:=step53 r 22;linarith only[D,hg,ie,lm,high.eq,J,N,F];obtain I|I:=h.byR74 11;linarith only[O,high.eq,J,A,K,F,I];linarith only[N0,O,high.eq,J,A,K,I];linarith only[ie,high.w2,J,B,l];obtain B|B:=step53 k 21;obtain E|E:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,B,E];linarith only[D,C,ie,high.w5,N,A,B,E];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 r 23;obtain I|I:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,F,I];linarith only[d,C,M,f,g,s,ie,lm,high.w5,y,A,K,E,I];obtain I|I:=h.byR74 11;linarith only[R,F,I];obtain P|P:=step53 w 46;obtain S|S:=ubV hb0 (by decide) 2;linarith only[N0,hg,high.eq,J,B,P,S];linarith only[d,M,f,g,O,ie,high.eq,high.w5,y,A,E,I,P,S];obtain S|S:=step53 k 22;obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubS (ubj a) (by decide) 4;linarith only[D,o,L,O,ie,high.eq,A,P,S,U,W];obtain n|n:=ubV hb0 (by decide) 2;linarith only[D,C,o,L,hg,ie,high.eq,J,S,n];linarith only[D,C,ie,high.w5,A,S,U,n];obtain Q|Q:=step53 r 25;linarith only[D,C,ie,high.w5,A,P,Q];obtain U|U:=h.byR74 12;linarith only[R,Q,U];obtain W|W:=ubV hb0 (by decide) 2;linarith only[d,D,C,o,L,f,g,O,hg,ie,high.eq,J,y,W];linarith only[d,C,M,f,g,O,ie,high.eq,high.w5,y,A,E,U,W];linarith only[s,K,C0];linarith only[R,D,M,L,j,f,g,O,ie,lm,high.eq,J,A,V];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[D,O,ie,lm,high.eq,J,K];obtain B|B:=step53 k 63;linarith only[D,C,o,L,s,ie,high.eq,J,A,K,B];rcases h.vCases with E|⟨E,C0,K0,L0,I0,J0⟩;obtain F|F:=step53 w 129;linarith only[M,L,j,f,g,s,ie,high.eq,J,A,V,K,E,F];obtain I|I:=step53 r 65;linarith only[D,C,ie,lm,high.eq,A,F,I];obtain P|P:=h.byR74 32;linarith only[R,I,P];linarith only[C,M,L,j,f,g,O,ie,high.eq,high.w5,A,V,E,P];linarith only[ie,high.w2,J,E,C0];linarith only[D,C,M,L,j,f,g,O,cm,ie,lm,high.eq,J,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalWide71PriceProofE3263x105r0

section ProofsPriceNativeE32x69
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSj:EvenRules53 32 ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,E,g,F,N,j,l,m,R,B,n,o,s,t⟩,C,_,_,K,V,D,M,L,_,_,_,W,_,_,d,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=step53 k 2
  ·rcases h.vCases with A|⟨A,S,O,P,U,Q⟩
   ·obtain J|J:=step53 k 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,D,V,d,M,E,F,R,B,hg,hw,J]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,M,E,F,B,hg,hw,A,J]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,W,B,hg,I,A,O,P,Q]
  ·obtain A|A:=h.byR74 0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,E,F,N,B,hg,hw,I,A]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[C,L,D,K,M,E,F,N,B,hg,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,f,um,L,uv,av,uk,ur,ue,U,ya,Q,cm,rb⟩,E,_,_,M,P,K,R,V,_,o,t,N,j,_,_,_,x,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain W|W:=h.byR74 10
  ·obtain C|C:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,t,x,j,R,hg,high.eq,W,C]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,x,M,f,L,U,cm,hg,lm,high.w2,W,C]
  ·rcases h.bucket hg with C|⟨C,m⟩|⟨C,m⟩|⟨C,m⟩
   ·rcases h.ueM high.toHigh53 with ⟨S,O⟩|S|⟨S,O,g,F0⟩|⟨S,O,g,F0⟩
    ·rcases h.uCases with I|⟨I,B0,y,G0,H0⟩
     ·obtain F|F:=h.byT74 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,I,F]
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,f,U,hg,la,high.eq,F,A]
       ·rcases h.vCases with B|⟨B,P0,Q0,R0,I0,S0⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,Q,lm,high.eq,W,C,F,A,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,I0]
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,M,R,um,Q,hg,high.eq,S,y,F]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,uv,Q,lm,high.eq,C,S,I,y,F]
    ·obtain I|I:=step53 k 21
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·obtain A|A:=h.byR74 12
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,P,j,R,f,L,U,hg,la,high.eq,F,A]
       ·obtain B|B:=step53 a 0
        ·obtain J|J:=ubV hb0 (by decide) 1
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,x,j,R,f,L,U,hg,la,hw,high.eq,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,L,av,U,high.eq,C,A,B,J]
        ·obtain J|J:=step53 k 19
         ·obtain D|D:=step53 r 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,j,R,hg,ie,high.eq,A,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,R,f,L,U,la,high.eq,C,S,J,D]
         ·rcases h.vCases with D|⟨D,T0,U0,J0,V0,K0⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,f,L,U,high.eq,C,S,F,A,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,N,U,ie,la,high.eq,C,S,A,D,J0,K0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,high.w5,W,C,S,I,F]
     ·rcases h.vCases with F|⟨F,d,n,s,C0,D0⟩
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,f,L,U,high.eq,C,S,I,F,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,f,L,U,high.eq,W,C,S,F,A]
      ·obtain A|A:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,N,U,high.eq,C,S,I,F,D0,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,U,ie,high.eq,W,C,S,F,D0,A]
    ·obtain I|I:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,I]
     ·obtain F|F:=ubV hb0 (by decide) 2
      ·obtain A|A:=step53 k 19
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,P,j,R,N,L,hg,high.eq,O,I,F,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,R,N,L,hg,high.eq,O,I,F,A]
      ·rcases h.ubv high.toHigh53 with ⟨A,l⟩|⟨A,l,z,A0⟩|⟨A,l,z,A0⟩|⟨A,l,z,A0,L0⟩|⟨A,l,z,A0,L0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,A]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,F,l]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,F,l]
       ·obtain B|B:=step53 k 26
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,C,O,g,F,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,l,B]
       ·obtain B|B:=step53 k 26
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,ie,high.eq,C,O,g,F,B]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,ie,high.eq,C,O,g,I,l,B]
    ·rcases h.vCases with I|⟨I,B0,y,G0,H0,W0⟩
     ·rcases h.ubv high.toHigh53 with ⟨F,d⟩|⟨F,d,n,s⟩|⟨F,d,n,s⟩|⟨F,d,n,s,C0⟩|⟨F,d,n,s,C0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[S,F]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=step53 w 43
        ·obtain J|J:=step53 k 21
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,P,j,R,hg,high.eq,W,g,B,J]
         ·obtain D|D:=ubV hb0 (by decide) 2
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,K,j,R,hg,high.eq,g,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,M,N,L,hg,high.eq,O,I,A,B,D]
        ·obtain J|J:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,N,L,Q,hg,high.eq,g,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,C,I,d,n,B,J]
      ·obtain A|A:=step53 a 2
       ·obtain B|B:=ubS (ubj a) (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,B]
        ·obtain J|J:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[V,K,P,j,R,hg,high.eq,g,A,J]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,high.eq,W,C,I,d,A,B,J]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,V,K,P,j,R,N,L,Q,hg,high.eq,g,B]
        ·obtain J|J:=step53 p 58
         ·obtain D|D:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,d,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,high.w5,W,C,I,B,D]
         ·obtain D|D:=step53 e 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,I,d,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,K,M,N,L,Q,high.eq,high.w5,W,C,I,B,D]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,t,j,R,N,L,Q,hg,ie,high.eq,d,B]
        ·obtain J|J:=h.byR74 11
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,Q,ie,lm,high.eq,W,C,I,B,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,lm,high.eq,C,O,I,d,A,J,D]
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,t,ie,high.w5,C,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,N,L,Q,high.eq,high.w5,C,I,J,D]
      ·obtain A|A:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[Q,O,A]
       ·obtain B|B:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,P,t,j,R,N,L,Q,hg,ie,high.eq,d,B]
        ·obtain J|J:=h.byR74 11
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,Q,ie,lm,high.eq,W,C,I,B,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,M,N,L,lm,high.eq,C,O,I,d,A,J,D]
         ·obtain D|D:=step53 k 26
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[P,t,ie,high.w5,C,B,J,D]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[E,o,K,M,N,L,Q,high.eq,high.w5,C,I,J,D]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[O,B0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,x,M,R,f,L,U,lm,la,high.eq,high.w2,C,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,x,M,R,f,L,U,lm,la,high.eq,high.w2,C,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[K,P,M,R,f,L,U,cm,lm,la,high.eq,high.w2,m]


end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPriceNativeE32x69
end
section
section ProofsJoinPayP64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRf:Rules53 .p 64 ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,S,um,F,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,I,W,E,U,f,O,A0,g,F0,l,P,_,_,m,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,J⟩|⟨A,B,C,J,s⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨N,K⟩|⟨N,K⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩|⟨N,K,Q,d⟩
   ·linarith only[D,E,O,I,o,S,ez,ezr,erz,A,B,C,J,N]
   ·obtain V|V:=step53 r 0
    ·obtain R|R:=step53 k (-1);linarith only[D,F0,U,m,O,I,P,F,ez,A,B,C,J,R];linarith only[D,f,E,I,P,o,S,ezr,A,B,C,J,V,R]
    ·rcases h.vCases with R|⟨R,t,C0,D0,E0,x⟩
     ·obtain n|n:=ubS (ubj a) (by decide) 0;linarith only[D,E,I,P,F,ay,ez,erz,A,B,C,J,K,V,R,n];obtain j|j:=step53 e 0;linarith only[D,l,E,O,I,P,F,A,B,C,J,V,R,j];linarith only[D,U,E,I,P,F,ez,erz,A,B,C,J,V,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
      linarith only[D,f,E,I,P,A,B,C,J,K,R,t,x,ve,vr]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
   ·linarith only[D,E,O,I,P,F,ez,ezr,erz,A,B,C,J,K,Q]
  ·linarith only[D,U,E,O,S,F,ez,ezr,erz,A,B,C,J,s]
  ·linarith only[D,W,g,U,l,m,E,I,S,F,ez,erz,A,B]
  ·linarith only[D,W,g,U,l,m,E,S,F,ez,erz,A,B,C]
  ·linarith only[D,W,g,U,l,m,E,I,S,F,ez,erz,A,B]
  ·linarith only[D,W,A0,f,E,O,I,S,F,ez,kwz,A,B,C]
  ·linarith only[D,W,g,A0,f,E,O,S,F,ez,kwz,A,B,C]
  ·obtain N|N:=h.byR74 15;linarith only[U,ez,kwz,A,N];linarith only[D,W,g,f,E,O,I,S,F,ez,kz,A,B,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,P,U,j,l,m,n,o,s,F,t⟩,_,I,Q,J,V,R,O,_,K,_,S,_,_,_,_,_,W,_,_,d⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,N⟩|⟨B,A,N⟩|⟨B,A⟩;rcases hf with C|C;linarith only[Q,K,S,d,J,O,I,D,E,P,F,hg,ie,A,C];linarith only[Q,K,V,S,W,J,O,I,D,E,F,hg,ie,B,A,C];linarith only[Q,K,R,J,O,I,D,E,P,F,ie,gr,her,A,N];rcases hf with C|C;linarith only[K,S,J,O,I,D,E,P,F,hg,ie,B,A,N,C];linarith only[K,R,J,O,I,D,E,U,F,hg,ie,ef,B,A,N,C];linarith only[Q,K,R,J,I,D,E,P,F,ie,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,D,f,E,g,j,l,m,n,o,s,t,U,x⟩,N,F,_,I,R,_,J,_,_,W,O,_,_,_,d,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,Q⟩|⟨B,C,K,Q⟩|⟨B,C,K⟩;rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,hL,hX,B,C,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,hL,hX,B,C,A];rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,B,C,K,Q,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,B,C,K,Q,A];rcases nu with A|A;linarith only[N,R,O,S,I,J,F,D,E,hg,ie,hk,B,C,K,Q,A];linarith only[N,O,I,J,F,D,E,hg,ie,hk,hs,B,C,K,Q,A];linarith only[N,W,R,I,J,F,D,E,ie,hs,rv,P,B,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[R,O,S,I,J,F,D,E,U,ie,hk,hL,hX,xmu,P,y,A];linarith only[d,I,J,F,V,D,E,U,ie,hs,rv,lmu,xmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,F,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,O,D,P,E,N,x,d,B0,Q,g,j,t,K0,_,_,_,C0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,l⟩|⟨B,l⟩|⟨B,l⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,V,F0⟩|⟨A,C,V⟩|⟨A,C,V⟩|⟨A,C⟩|⟨A,C,V,F0⟩|⟨A,C,V⟩|⟨A,C,V,_⟩|⟨A,C⟩
   ·linarith only[N,j,C0,K0,d,hg,hw,high.eq,A]
   ·linarith only[N,j,C0,K0,d,hg,hw,high.eq,A]
   ·linarith only[O,Q,B0,N,d,D,U,F,hg,ie,la,hw,high.eq,A,C,V]
   ·linarith only[O,P,Q,g,N,E,d,D,U,F,hg,ie,la,high.eq,A,C]
   ·obtain I|I:=h.byR74 25;linarith only[O,B0,N,E,D,U,F,hg,ie,la,high.eq,A,C,V,F0,I];linarith only[O,g,x,E,d,D,U,F,ie,B,A,C,V,F0,I]
   ·obtain I|I:=h.byR74 22;linarith only[O,P,N,E,d,D,U,F,hg,ie,la,high.eq,A,C,V,I];linarith only[O,P,g,x,E,d,D,U,F,ie,B,A,C,V,I]
   ·linarith only[O,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,A,C,V]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨I,J⟩|⟨I,J,m,G0⟩|⟨I,J,m,G0⟩|⟨I,J,m,G0,M0⟩|⟨I,J,m,G0,M0⟩;linarith only[O,P,Q,j,K0,E,D,uv,ie,high.w2,high.w5,B,A,C,I];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=h.byR74 20;linarith only[B0,N,j,C0,hg,lm,R];obtain W|W:=step53 r 42;linarith only[C0,hg,high.eq,J,R,W];obtain S|S:=h.byR74 21;linarith only[O,P,Q,E,D,t,F,high.eq,B,A,C,J,m,K,W,S];linarith only[O,P,Q,g,x,E,D,t,F,high.eq,B,A,C,J,K,S];linarith only[O,P,Q,j,E,D,t,ie,high.eq,high.w2,B,A,C,K,n,A0];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=step53 b 0;linarith only[O,P,Q,x,C0,D,t,F,lm,high.eq,B,A,C,J,K,R];linarith only[B0,E,J,K,R];linarith only[B0,x,high.w2,m,K,n];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[N,ay,ie,lm,high.eq,J,R];obtain W|W:=step53 k 68;linarith only[N,j,ie,lm,high.eq,B,A,W];obtain S|S:=h.byR74 21;linarith only[hg,high.eq,eq7,J,W,S];obtain f|f:=step53 k 69;obtain o|o:=ubS (ubj a) (by decide) 1;linarith only[N,ay,ie,lm,high.eq,B,A,S,f,o];obtain s|s:=step53 r 44;linarith only[N,ya,hg,ie,lm,S,o,s];linarith only[O,P,Q,E,D,t,F,ie,high.w5,B,A,C,K,f,s];linarith only[O,P,Q,g,x,E,D,t,F,hg,high.eq,C,eq7,J,K,f];linarith only[ie,high.w2,J,K,n];rcases h.vCases with K|⟨K,n,H0,I0,J0,A0⟩;obtain R|R:=ubS (ubj a) (by decide) 0;linarith only[N,ay,ie,lm,high.eq,J,R];obtain W|W:=step53 k 68;linarith only[N,j,ie,lm,high.eq,B,A,W];obtain S|S:=h.byR74 21;linarith only[hg,high.eq,eq7,J,W,S];obtain f|f:=step53 k 69;obtain o|o:=ubS (ubj a) (by decide) 1;linarith only[N,ay,ie,lm,high.eq,B,A,S,f,o];obtain s|s:=step53 r 44;linarith only[N,ya,hg,ie,lm,S,o,s];linarith only[O,P,Q,E,D,t,F,ie,high.w5,B,A,C,K,f,s];linarith only[O,P,Q,g,x,E,D,t,F,hg,high.eq,C,eq7,J,K,f];linarith only[ie,high.w2,J,K,n]
    ·linarith only[O,P,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,C,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,Q,g,N,E,d,D,U,F,ie,la,high.eq,high.w2,B,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with I|⟨I,J,m⟩|I;linarith only[P,Q,g,N,E,d,D,U,F,ie,la,high.eq,B,l,y,I];linarith only[g,N,E,d,D,U,F,ie,la,high.eq,B,l,y,I,J,m];linarith only[P,Q,j,E,D,U,F,uv,ie,high.w2,high.w5,B,l,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,Q,g,N,E,d,D,U,F,cm,ie,la,high.eq,high.w2,l,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayP64x72



section ProofsJoinPayE64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRd:EvenRules53 64 ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with A|A|A;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,A];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,A];linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ut,ez,kwz,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,C,um,L,P,av,g,ur,j,yn,ya,ay,cm,rb⟩,E,_,_,I,Q,K,N,F,_,_,S,R,_,_,_,_,_,_,C0,D0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain O|O:=step53 k 2;rcases h.vCases with M|⟨M,l,U,V,m,n⟩;obtain J|J:=step53 k 0;obtain B|B:=ubV hb0 (by decide) (-1);linarith only[E,F,K,D0,I,N,C,L,hg,M,B];obtain A|A:=step53 b 0;linarith only[E,Q,C0,N,C,L,j,hg,J,B,A];obtain D|D:=ubV hb0 (by decide) 0;linarith only[E,F,I,N,f,C,L,hg,M,A,D];linarith only[Q,S,hw,J,D];obtain B|B:=h.byR74 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,hg,M,J,B,A];linarith only[Q,S,hw,O,A];obtain A|A:=step53 k 1;linarith only[E,F,K,Q,I,N,C,L,hg,B,A];obtain D|D:=h.byR74 1;linarith only[E,F,K,I,C,L,hg,hw,M,A,D];linarith only[E,F,K,Q,I,N,C,L,hg,O,D];obtain J|J:=ubV hb0 (by decide) 0;obtain B|B:=step53 w (-1);obtain A|A:=step53 k 1;obtain D|D:=ubV hb0 (by decide) (-1);linarith only[E,F,K,I,N,R,C,g,hg,M,D];linarith only[U,V,A,D];linarith only[E,F,K,I,R,C,hg,M,U,B,A];obtain A|A:=h.byR74 0;linarith only[F,V,J,B,A];linarith only[E,F,K,I,N,R,C,hg,O,M,A];linarith only[S,hw,O,M,J];obtain M|M:=h.byR74 0;obtain J|J:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,P,hg,O,M,J];linarith only[E,F,K,I,C,L,P,hg,hw,M,J];obtain J|J:=step53 k 3;rcases h.vCases with B|⟨B,o,s,W,t,x⟩;linarith only[E,F,K,I,N,C,L,hg,hw,O,B];obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,R,C,hg,O,B,W,A];linarith only[S,hw,J,B,A];obtain B|B:=h.byR74 1;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,F,K,I,C,L,P,hg,J,B,A];linarith only[E,F,K,I,C,L,P,hg,hw,B,A];obtain A|A:=step53 k 4;rcases h.vCases with D|⟨D,y,z,d,A0,B0⟩;linarith only[E,F,K,I,N,C,L,hg,hw,J,D];linarith only[E,F,K,I,R,C,hg,B,A,D,d];obtain D|D:=h.byR74 2;linarith only[E,F,K,I,C,L,P,hg,hw,A,D];linarith only[E,F,K,I,N,C,L,P,hg,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,D,um,m,uv,av,uk,ur,ue,yn,n,j,z,rb⟩,R,_,_,K,Q,S,g,F,_,K0,W,M,L0,_,_,_,E0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with B|⟨B,s,M0,N0,O0,P0⟩
  ·obtain L|L:=ubV hb0 (by decide) 2
   ·obtain A|A:=h.byR74 25;linarith only[F,Q,E0,K,D,m,z,hg,la,high.eq,L,A];linarith only[F,S,K,g,D,m,z,hg,B,L,A]
   ·rcases h.bucket hg with A|⟨A,d⟩|⟨A,d⟩|⟨A,d⟩
    ·rcases h.ubv high.toHigh53 with ⟨f,U⟩|⟨f,U,o,t⟩|⟨f,U,o,t⟩|⟨f,U,o,t,H0⟩|⟨f,U,o,t,H0⟩
     ·linarith only[R,F,S,K,D,lm,high.eq,high.w5,B,L,A,f]
     ·obtain O|O:=h.byR74 20;linarith only[F,Q,W,E0,hg,lm,O];linarith only[R,E0,K,M,D,lm,high.eq,B,L,A,o,O]
     ·rcases h.ueM high.toHigh53 with ⟨O,A0⟩|O|⟨O,A0,F0,B0⟩|⟨O,A0,F0,B0⟩;clear * - f O;omega;obtain E|E:=step53 k 53;linarith only[F,lm,high.eq,B,L,A,U,E];linarith only[R,F,S,K,M,D,lm,high.eq,B,A,O,E];linarith only[R,S,K,M,D,high.eq,B,L,A,U,A0,F0];obtain E|E:=h.byR74 21;linarith only[F,hg,lm,B,U,A0,E];obtain N|N:=step53 p 152;obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[j,high.eq,high.w5,B,L,A,U,B0,E,N,V];obtain P|P:=step53 k 53;linarith only[F,high.w5,B,L,A,U,E,P];obtain I|I:=h.byR74 22;linarith only[R,F,K,M,D,high.eq,high.w5,B,A,B0,N,P,I];obtain J|J:=ubS (ubj a) (by decide) 3;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,I,J];obtain C|C:=step53 b 0;obtain x|x:=step53 k 54;linarith only[R,M,D,n,high.eq,high.w5,B,L,A,U,J,C,x];linarith only[R,F,S,M,D,high.w5,B,L,A,C,x];linarith only[F,K,B,U,C];obtain V|V:=ubS (ubj a) (by decide) 1;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,E,V];obtain P|P:=step53 k 53;linarith only[F,high.w5,B,L,A,U,E,P];obtain I|I:=h.byR74 22;obtain J|J:=step53 p 156;obtain C|C:=step53 a 4;linarith only[F,high.eq,B,A,U,B0,E,P,J,C];linarith only[F,hg,high.eq,high.w5,B,U,I,C];obtain C|C:=step53 w 87;linarith only[R,F,S,K,M,D,hg,B,E,P,C];linarith only[F,high.w5,B,A,U,I,C];obtain J|J:=ubS (ubj a) (by decide) 3;linarith only[R,S,K,M,D,j,high.eq,B,L,A,U,I,J];obtain C|C:=step53 b 0;obtain x|x:=step53 k 54;linarith only[R,M,D,n,high.eq,high.w5,B,L,A,U,J,C,x];linarith only[R,F,S,M,D,high.w5,B,L,A,C,x];linarith only[F,K,B,U,C]
     ·obtain O|O:=ubS (ubj a) (by decide) 1;obtain E|E:=h.byR74 21;linarith only[Q,W,hg,ie,lm,high.eq,U,E];obtain N|N:=step53 k 53;linarith only[Q,j,ie,lm,high.eq,L,A,O,E,N];linarith only[R,S,K,M,D,j,lm,high.eq,B,A,O,E,N];obtain E|E:=h.byR74 21;linarith only[F,Q,W,n,hg,lm,O,E];obtain N|N:=step53 k 52;linarith only[Q,W,ie,high.w5,L,A,E,N];obtain V|V:=step53 a 4;obtain P|P:=step53 r 44;linarith only[Q,n,hg,ie,lm,O,E,P];linarith only[R,S,K,M,D,high.eq,B,L,A,U,V,P];obtain P|P:=step53 p 377;obtain I|I:=step53 b 0;linarith only[R,Q,M,D,ie,high.eq,high.w5,L,A,t,V,P,I];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[Q,K,j,ie,high.eq,A,t,E,N,P,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C];obtain I|I:=step53 b 0;obtain J|J:=h.byR74 22;linarith only[R,M,D,hg,high.eq,high.w5,B,o,N,V,I,J];obtain C|C:=step53 w 88;linarith only[R,K0,S,M,D,hg,B,L,I,J,C];linarith only[R,S,M,D,high.w5,B,L,A,o,I,C];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[R,K,M,D,j,ie,high.eq,B,A,E,N,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C]
     ·obtain O|O:=ubS (ubj a) (by decide) 1;obtain E|E:=h.byR74 21;linarith only[Q,W,hg,ie,lm,high.eq,U,E];obtain N|N:=step53 k 53;linarith only[Q,j,ie,lm,high.eq,L,A,O,E,N];linarith only[R,S,K,M,D,j,lm,high.eq,B,A,O,E,N];obtain E|E:=h.byR74 21;linarith only[F,Q,W,n,hg,lm,O,E];obtain N|N:=step53 k 52;linarith only[Q,W,ie,high.w5,L,A,E,N];obtain V|V:=step53 a 4;obtain P|P:=step53 r 44;linarith only[Q,n,hg,ie,lm,O,E,P];linarith only[R,S,K,M,D,high.eq,B,L,A,U,V,P];obtain P|P:=step53 p 377;obtain I|I:=step53 b 0;linarith only[R,Q,M,D,ie,high.eq,high.w5,L,A,t,V,P,I];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[Q,K,j,ie,high.eq,A,t,E,N,P,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C];obtain I|I:=step53 b 0;obtain J|J:=h.byR74 22;linarith only[R,M,D,hg,high.eq,high.w5,B,o,N,V,I,J];obtain C|C:=step53 w 88;linarith only[R,K0,S,M,D,hg,B,L,I,J,C];linarith only[R,S,M,D,high.w5,B,L,A,o,I,C];obtain J|J:=h.byR74 22;obtain C|C:=ubS (ubj a) (by decide) 2;linarith only[R,K,M,D,j,ie,high.eq,B,A,E,N,I,C];linarith only[F,Q,W,n,hg,high.eq,high.w5,J,C];obtain C|C:=step53 k 53;linarith only[Q,W,ie,high.w5,L,A,J,C];linarith only[R,F,K,M,D,high.w5,B,L,A,I,C]
    ·linarith only[F,S,K,g,D,m,lm,la,high.eq,B,A,d]
    ·obtain f|f:=step53 w 256;obtain O|O:=h.byR74 63;linarith only[F,Q,W,E0,lm,A,O];obtain E|E:=ubV hb0 (by decide) 7;linarith only[F,S,Q,K,g,D,m,la,high.eq,A,d,E];linarith only[S,K,g,D,m,B,A,d,f,O,E];obtain O|O:=step53 k 128;rcases h.ueM high.toHigh53 with ⟨E,l⟩|E|⟨E,l,G0,I0⟩|⟨E,l,G0,I0⟩;linarith only[F,K,g,D,lm,high.eq,B,A,d,f,O,E];linarith only[Q,W,ie,lm,high.eq,A,f,E];linarith only[F,K,g,M,D,high.eq,B,A,d,f,l,G0];rcases h.ubv high.toHigh53 with ⟨N,y⟩|⟨N,y,C0,D0⟩|⟨N,y,C0,D0⟩|⟨N,y,C0,D0,J0⟩|⟨N,y,C0,D0,J0⟩;clear * - E N;omega;linarith only[F,K,g,M,D,high.eq,B,A,d,f,l,C0];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 b 0;linarith only[F,Q,g,M,D,lm,A,d,f,O,l,P];linarith only[F,K,B,y,P];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 r 128;linarith only[Q,W,ie,lm,A,l,P];obtain I|I:=step53 w 257;linarith only[Q,L0,g,ie,high.eq,A,O,y,P,I];obtain J|J:=step53 r 129;linarith only[Q,W,ie,lm,high.eq,A,I,J];linarith only[F,Q,W,g,M,D,A,d,O,I,J];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[j,l,V];obtain P|P:=step53 r 128;linarith only[Q,W,ie,lm,A,l,P];obtain I|I:=step53 w 257;linarith only[Q,L0,g,ie,high.eq,A,O,y,P,I];obtain J|J:=step53 r 129;linarith only[Q,W,ie,lm,high.eq,A,I,J];linarith only[F,Q,W,g,M,D,A,d,O,I,J];obtain E|E:=step53 r 130;obtain N|N:=h.byR74 64;linarith only[F,K,D,m,lm,high.eq,B,A,d,f,O,N];linarith only[S,K,D,m,high.w5,B,A,d,O,E,N];obtain N|N:=step53 w 258;linarith only[F,S,K,D,m,B,A,d,O,E,N];linarith only[F,S,K,g,D,m,high.w5,B,A,d,N]
    ·linarith only[F,S,K,g,D,m,z,lm,la,high.eq,B,d]
  ·obtain L|L:=ubV hb0 (by decide) 2;obtain A|A:=step53 w 76;linarith only[F,S,K,g,M,D,z,hg,high.eq,B,s,A];linarith only[F,S,K,g,M,D,z,high.eq,B,s,L,A];rcases h.bucket hg with A|⟨A,d⟩|⟨A,d⟩|⟨A,d⟩;linarith only[R,F,S,K,M,D,high.eq,high.w2,B,s,L,A];linarith only[F,S,K,g,M,D,high.eq,high.w2,B,s,A,d];obtain f|f:=h.byR74 64;linarith only[F,W,high.eq,high.w2,B,s,A,f];linarith only[S,K,g,M,D,ie,high.eq,B,s,A,d,f];linarith only[F,S,K,g,M,D,z,high.eq,high.w2,B,s,d]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayE64x72

section ProofsJoinPayF64x72
section

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRe:Rules53 .f 64 ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨t,d,um,D,uv,av,x,ur,ue,yn,ya,ay,cm,rb⟩,A,B,O,C,o,l,R,V,_,E0,W,E,_,_,L0,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨F,K⟩|⟨F,K⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩|⟨F,K,S,g⟩
   ·linarith only[A,C,R,B,t,d,ez,ezr,erz,t0,l0,y0,F]
   ·obtain P|P:=step53 r 0
    ·obtain I|I:=step53 k (-1);linarith only[A,E0,o,L0,R,B,E,D,ez,t0,l0,y0,I];linarith only[A,l,C,B,E,t,d,ezr,t0,l0,y0,P,I]
    ·rcases h.vCases with I|⟨I,m,F0,G0,H0,B0⟩
     ·obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[A,C,B,E,D,ay,ez,erz,t0,l0,y0,K,P,I,J];obtain Q|Q:=step53 e 0;linarith only[A,W,C,R,B,E,D,t0,l0,y0,P,I,Q];linarith only[A,C,B,E,D,ez,erz,t0,l0,y0,P,I,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[A,l,C,B,E,t0,l0,y0,K,I,m,B0,ve,vr]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
   ·linarith only[A,W,C,B,E,D,ez,ezr,erz,t0,l0,y0,K,S]
  ·linarith only[A,O,E0,o,W,C,B,d,D,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   obtain F|F:=h.byR74 7
   ·linarith only[o,ez,kwz,tf,F]
   ·obtain P|P:=ubV hb0 (by decide) (-2)
    ·linarith only[A,O,V,C,B,d,D,x,ez,kz,kwz,y0,P]
    ·rcases h.neg hz with I|⟨I,m⟩
     ·rcases h.vCases with J|⟨J,I0,J0,C0,K0,D0⟩
      ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩|⟨Q,N,U,j⟩;linarith only[A,O,V,C,R,B,x,ez,y0,F,P,J,Q];obtain s|s:=ubS (ubj a) (by decide) 0;linarith only[A,O,C,R,B,E,D,ay,ez,y0,F,P,J,N,s];obtain n|n:=step53 w 0;linarith only[A,O,l,C,R,B,E,D,y0,F,P,J,n];linarith only[A,O,V,o,C,R,B,E,D,ez,tf,y0,n];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U];linarith only[A,O,V,C,R,B,E,D,ez,tf,y0,J,N,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
       linarith only[A,O,l,C,B,E,tf,y0,I,J,C0,D0,ve]
     ·linarith only[A,O,l,C,B,d,D,ez,tf,y0,F,I,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,D,d,E,P,R,g,j,l,m,n,o,F,s⟩,_,I,J,K,S,U,N,_,_,_,O,_,_,_,_,_,V,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with Q|Q;rcases more (by omega) with A|A;linarith only[J,S,O,K,N,I,D,E,R,F,hg,ie,B,Q,A];linarith only[J,O,K,N,I,D,E,P,F,hg,ie,C,B,A];rcases more (by omega) with A|A;linarith only[J,O,V,K,N,I,D,E,R,F,hg,ie,C,B,A];linarith only[J,O,K,N,I,D,E,P,F,hg,ie,C,B,A];linarith only[J,U,K,N,I,D,E,P,F,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨o,B,t,C,V,W,x,ur,ue,yn,ya,ay,j,rb⟩,P,D,_,E,U,s,F,m,_,n,Q,_,_,_,_,_,g,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,J⟩|⟨I,J,d,R⟩|⟨I,J,d,R⟩|⟨I,J,d⟩;rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,hL,I,J,A];linarith only[P,Q,E,F,D,B,C,V,hg,ie,hk,hL,I,J,A];rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,I,J,R,A];linarith only[P,Q,E,F,D,B,C,V,hg,ie,hk,I,J,R,A];rcases nu with A|A;linarith only[P,Q,g,E,F,D,B,C,W,hg,ie,hk,I,J,R,A];obtain K|K:=h.byR74 15;obtain N|N:=step53 w 21;linarith only[P,m,Q,E,D,B,C,hg,hk,I,J,R,A,K,N];linarith only[m,U,Q,hs,K,N];linarith only[P,s,E,F,D,B,C,V,ie,hk,O,J,R,K];linarith only[P,n,U,E,F,D,B,C,ie,hk,rv,O,I,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[m,g,E,F,D,o,B,C,W,j,ie,hk,lmu,O,y,A];rcases uca nuq with K|⟨K,l⟩;linarith only[Q,E,F,D,B,C,V,j,ie,hk,lmu,O,y,A,K];rcases h.bucket hg with N|⟨N,S⟩|⟨N,S⟩|⟨N,S⟩;clear * - O N;omega;linarith only[n,U,E,F,D,B,C,ie,hk,rv,O,y,K,l,S];linarith only[n,U,E,F,D,B,C,ie,hk,rv,y,K,l,N,S];linarith only[U,E,F,D,o,B,C,j,ie,hk,rv,y,A,K,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,S,um,I,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,D,d,F,R,x,W,B0,_,o,Q,j,G0,_,_,_,l,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,m⟩|⟨B,m⟩|⟨B,m⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,E,A0⟩|⟨A,C,E⟩|⟨A,C,E⟩|⟨A,C⟩|⟨A,C,E,A0⟩|⟨A,C,E⟩|⟨A,C,E,_⟩|⟨A,C⟩
   ·linarith only[R,Q,l,G0,W,hg,hw,high.eq,A]
   ·linarith only[R,Q,l,G0,W,hg,hw,high.eq,A]
   ·linarith only[J,R,Q,W,D,S,I,hg,ie,la,hw,high.eq,A,C,E]
   ·linarith only[J,d,Q,F,W,D,S,I,s,hg,ie,la,high.eq,A,C]
   ·linarith only[J,Q,F,W,D,S,I,s,hg,ie,la,high.eq,A,C,A0]
   ·obtain K|K:=h.byR74 22;obtain U|U:=step53 k 41;linarith only[J,d,R,F,W,D,S,I,hg,ie,la,high.eq,A,E,U];linarith only[J,d,B0,F,D,S,I,s,hg,la,high.eq,A,E,K,U];linarith only[J,d,x,Q,F,W,D,S,I,ie,B,A,E,K]
   ·rcases h.vCases with K|⟨K,D0,H0,I0,J0,E0⟩;rcases h.ubv high with ⟨U,N⟩|⟨U,N,n,t⟩|⟨U,N,n,t⟩|⟨U,N,n,t,F0⟩|⟨U,N,n,t,F0⟩;linarith only[J,Q,F,D,s,ie,lm,high.eq,high.w2,B,A,C,E,K,U];obtain O|O:=h.byR74 20;linarith only[B0,R,Q,l,hg,lm,O];obtain P|P:=step53 r 42;linarith only[l,hg,high.eq,N,O,P];obtain V|V:=step53 p 185;obtain g|g:=h.byR74 21;linarith only[J,F,D,j,I,high.eq,B,A,C,E,K,N,n,P,g];linarith only[J,o,x,F,D,j,I,high.eq,B,A,C,E,K,N,g];obtain g|g:=h.byR74 21;linarith only[J,F,D,j,I,high.eq,B,A,C,E,K,N,n,P,g];linarith only[J,o,x,F,D,j,I,high.eq,B,A,C,E,K,N,g];obtain O|O:=step53 b 0;linarith only[J,x,l,D,j,I,lm,high.eq,B,A,C,E,K,N,O];linarith only[B0,F,K,N,O];obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[R,ay,ie,lm,high.eq,N,O];obtain P|P:=step53 k 52;linarith only[R,Q,ie,lm,high.eq,B,A,P];obtain V|V:=h.byR74 21;linarith only[hg,high.eq,A,N,P,V];linarith only[J,o,F,D,j,I,ie,lm,high.eq,B,A,C,E,K,V];obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[R,ay,ie,lm,high.eq,N,O];obtain P|P:=step53 k 52;linarith only[R,Q,ie,lm,high.eq,B,A,P];obtain V|V:=h.byR74 21;linarith only[hg,high.eq,A,N,P,V];linarith only[J,o,F,D,j,I,ie,lm,high.eq,B,A,C,E,K,V];linarith only[J,Q,F,D,j,ie,high.eq,high.w2,B,A,C,E,K,D0,E0]
   ·rcases se B A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,d,Q,F,D,S,I,ie,lm,high.eq,high.w2,high.w5,B,A,y7]
    ·linarith only[J,d,Q,F,D,S,I,ie,lm,high.eq,high.w2,high.w5,B,C,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,R,l,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,R,l,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[d,o,R,F,W,D,S,I,ie,la,high.eq,high.w2,B,m,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end ProofsJoinPayF64x72
end
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.AP73
open FQ
noncomputable section
def jNi:Int:=127837386
def jNj:Int:=2040720540
def jNk:Int:=1870270692
def jNl:Int:=1155987840
def jNm:Int:=87883040
def jNn:Int:=6768850160
def jNo:Int:=376047240
def jNp:Int:=167718600
def jNq:Int:=890921312
def jNs:Int:=2746020
def jNt:Int:=489213708
def jNu:Int:=343676004
def jNv:Int:=703166747
def jNw:Int:=40367016
def jNx:Int:=656154806
def jNy:Int:=1172523152
def jNz:Int:=2034266284
def jO0:Int:=1974664956
def jO1:Int:=7074096564
def jO2:Int:=11913540390
def jO3:Int:=1768524141
def jO4:Int:=86364759
def jO5:Int:=522506770
def jO6:Int:=259028470
def jO7:Int:=1040563710
def jO8:Int:=819331170
def jO9:Int:=411842940
def jOA:Int:=250327815
def jOB:Int:=11244511140
def jOC:Int:=222632008
def jOD:Int:=1170755580
def jOE:Int:=16294008048
def jOF:Int:=692148801
def jOG:Int:=592549572
def jOH:Int:=132540264
def jOI:Int:=51578149
def jOJ:Int:=45684619
def jOK:Int:=6765315
def jOL:Int:=22088377
def jOO:Int:=407407491
def jOP:Int:=5728788958
def jOR:Int:=397620792
def jOS:Int:=502589433
def jOT:Int:=154734447
def jOU:Int:=137053857
def jOV:Int:=20295945
def jOW:Int:=66265131
def jOX:Int:=2018605704
def jOY:Int:=3258901980
def jOZ:Int:=10093028520
def jOa:Int:=1497439140
def jOb:Int:=224438308
def jOc:Int:=197269422
def jOd:Int:=339974293
def jOf:Int:=25779071
def jOg:Int:=231816822
def jOh:Int:=154674426
def jOi:Int:=1113960
def jOj:Int:=351328374
def jOk:Int:=9271672047
def jOl:Int:=648503008
def jOm:Int:=416204068
def jOn:Int:=-292652864
def jOo:Int:=30887802
def jOp:Int:=30000000040
def jOq:Int:=30000000000
def jOr:Int:=96048986
def jOs:Int:=73661612
def jOt:Int:=11954076
def jOu:Int:=52063626
def jOv:Int:=4992535900
def jP4:Int:=620978162
def jP5:Int:=1501575780
def jP6:Int:=91536420
def jP7:Int:=9979203720
def jP8:Int:=1659324000
def jP9:Int:=3465505152
def jPA:Int:=576361980
def jPB:Int:=442310472
def jPC:Int:=147223188
def jPD:Int:=1873141632
def jPE:Int:=71822760
def jPF:Int:=312170268
def jPG:Int:=144090495
def jPH:Int:=468285408
def jPI:Int:=17955690
def jPJ:Int:=110577618
def jPK:Int:=78042567
def jPL:Int:=240150825
def jPM:Int:=184296030
def jPN:Int:=1936756173
def jPO:Int:=780475680
def jPP:Int:=1211648335
def jPQ:Int:=29926150
def jPR:Int:=130070945
def jPS:Int:=6024586752
def jPT:Int:=3306886200
def jPU:Int:=12220561732
def jPV:Int:=20309770664
def jPW:Int:=2336692620
def jPX:Int:=525611640
def jPY:Int:=2678044440
def jPZ:Int:=4447848798
def jPa:Int:=536023737
def jPb:Int:=390620949
def jPc:Int:=988410844
def jPl:Int:=2313609852
def jPm:Int:=492278044
def jPn:Int:=2153026472
def jPo:Int:=504063540
def jPp:Int:=8080607616
def jPq:Int:=4438698936
def jPr:Int:=4289300763
def jPs:Int:=544555262
def jPt:Int:=65814835
def jPu:Int:=1620023028
def jPv:Int:=4860069084
def jPw:Int:=753210520
def jPx:Int:=2538512888
def jPy:Int:=1532331382
def jPz:Int:=1720206759
def jQ0:Int:=1077242907
def jQ1:Int:=235883646
def jQ2:Int:=3064662764
def jQ3:Int:=104803528
def jQ4:Int:=3896788220
def jQ5:Int:=5099860393
def jRw:Int:=70080619
def jRx:Int:=124639455
def jRy:Int:=1550793664
def jRz:Int:=4652380992
def jS0:Int:=2017608176
def jS1:Int:=15669396080
def jS2:Int:=1669873800
def jS3:Int:=82405550940
def jS4:Int:=55454091
def jS5:Int:=980128819
def jS6:Int:=418485405
def jS7:Int:=32756540
def jS8:Int:=159706860
def jS9:Int:=1695696840
def jSA:Int:=1251964170
def jSB:Int:=2994389572
def jSC:Int:=1431671430
def jSD:Int:=143167143
def jSE:Int:=15970686
def jSF:Int:=2036566101
def jSG:Int:=963102278
def jSH:Int:=15747540
def jSI:Int:=81114018
def jSJ:Int:=13214758
def jSK:Int:=90034762
def jSL:Int:=68641656
def jSN:Int:=159655249
def jSY:Int:=260892369
def jSZ:Int:=14396256
def jSa:Int:=396828881
def jSb:Int:=11996880
def jSc:Int:=82429581
def jSd:Int:=80968150
def jSe:Int:=62744611
def jSf:Int:=894040
def jSg:Int:=52558944
def jSh:Int:=25639517
def jSi:Int:=124931685
def jSj:Int:=999453480
def jSk:Int:=4382528768
def jSl:Int:=2195880060
def jSm:Int:=366692600
def jSn:Int:=816332620
def jSo:Int:=-308905305
def jSp:Int:=5404640564
def jSq:Int:=166575580
def jSs:Int:=111886904
def jSw:Int:=1053627413
def jTc:Int:=57068678
def jTd:Int:=380749055
def jTe:Int:=13182456
def jTf:Int:=173398176
def jTg:Int:=56407086
def jTh:Int:=3089245732
def jTi:Int:=883226749
def jTo:Int:=1636792608
def jTp:Int:=3117201292
def jTq:Int:=55429383
def jTr:Int:=59987247
def jTs:Int:=29017543
def jTt:Int:=14766804
def jTu:Int:=177201648
def jTv:Int:=2337900969
def jTw:Int:=938551076
def jTx:Int:=11716660388
def jTy:Int:=4971998306
def jTz:Int:=8379426596
def jU0:Int:=163866234
def jU1:Int:=82368588
def jU2:Int:=50065563
def jU3:Int:=655464936
def jU4:Int:=329474352
def jU5:Int:=200262252
def jU6:Int:=284703417
def jU7:Int:=82239797
def jU8:Int:=5184923234
def jU9:Int:=680335747
def jUF:Int:=1121600550
def jUG:Int:=422298150
def jUH:Int:=931865924
def jUI:Int:=206312596
def jUJ:Int:=182738476
def jUK:Int:=530161056
def jUL:Int:=27061260
def jUM:Int:=88353508
def jUN:Int:=10123128568
def jUO:Int:=9012868970
def jUP:Int:=1533397476
def jUQ:Int:=127783123
def jUR:Int:=54315033
def jUS:Int:=25043150
def jUT:Int:=24957319
def jUU:Int:=1072534468
def jUW:Int:=510385408
def jUX:Int:=69930504
def jUY:Int:=-272202695
def jUZ:Int:=157884084
def jUc:Int:=1511860456
def jUd:Int:=755930228
def jUe:Int:=997920372
def jUf:Int:=523635860
def jUh:Int:=2755075080
def jUi:Int:=231600084
def jUj:Int:=11889161080
def jUk:Int:=300315156
def jUl:Int:=6659442144
def jUm:Int:=49074396
def jUn:Int:=969318668
def jUo:Int:=3023146056
def jUp:Int:=75153462
def jUq:Int:=3152645115
def jUr:Int:=2938355541
def jUs:Int:=542254360
def jUt:Int:=962838623
def jUu:Int:=3471623153
def jUv:Int:=47180442
def jUw:Int:=4876016
def jUx:Int:=9664837
def jUy:Int:=34221813
def jV0:Int:=6169626272
def jV1:Int:=168021180
def jV2:Int:=38041666
def jV3:Int:=1266006835
def jV4:Int:=448088084
def jV5:Int:=950640704
def jV6:Int:=150636894
def jV7:Int:=1025091460
def jV8:Int:=890987660
def jV9:Int:=2674439980
def jVA:Int:=4715555760
def jVB:Int:=136761360
def jVC:Int:=445706660
def jVD:Int:=26282194
def jVE:Int:=3824440592
def jVF:Int:=10831495432
def jVG:Int:=786278820
def jVH:Int:=67398320
def jVI:Int:=1572052920
def jVL:Int:=865518765
def jVM:Int:=2958104999
def jVN:Int:=587884905
def jVO:Int:=128579985
def jVP:Int:=661112745
def jVQ:Int:=88336103
def jVR:Int:=173103753
def jXU:Int:=41546485
def jXV:Int:=901337136
def jXW:Int:=6712584279
def jXX:Int:=131026160
def jXY:Int:=500785668
def jXZ:Int:=780135472
def jXa:Int:=445924518
def jXb:Int:=4685656794
def jXc:Int:=5323562
def jXd:Int:=47722381
def jXe:Int:=56523228
def jXf:Int:=5658857642
def jXg:Int:=505958328
def jXh:Int:=98269620
def jXi:Int:=800978226
def jXj:Int:=557821060
def jXk:Int:=238624690
def jXl:Int:=469511840
def jXm:Int:=52491800
def jXn:Int:=35401441
def jXo:Int:=3245734401
def jXp:Int:=179721786
def jXq:Int:=481728141
def jXr:Int:=269990063
def jXs:Int:=1307581203
def jY0:Int:=74608290
def jY1:Int:=1083961724
def jY2:Int:=242904450
def jY3:Int:=164859162
def jY4:Int:=330023340
def jY5:Int:=2598991481
def jY6:Int:=-10449550776
def jY7:Int:=1088837356
def jY8:Int:=-5251733585
def jY9:Int:=6839512360
def jYA:Int:=-161912799
def jYB:Int:=6780615824
def jYC:Int:=3975911967
def jYD:Int:=338764992
def jYJ:Int:=5902735640
def jYL:Int:=1534097616
def jYv:Int:=114137356
def jYw:Int:=654220420
def jYx:Int:=1962661260
def jYy:Int:=-251634205
def jYz:Int:=387615046
def jZ0:Int:=1254246732
def jZ1:Int:=-492780433
def jZ2:Int:=492780433
def jZJ:Int:=272798768
def jZK:Int:=457670
def jZL:Int:=81535618
def jZM:Int:=57279334
def jZN:Int:=499506600
def jZO:Int:=1143507896
def jZP:Int:=1498519800
def jZQ:Int:=404256984
def jZR:Int:=170172713
def jZS:Int:=2356917652
def jZT:Int:=386177652
def jZU:Int:=484404192
def jZV:Int:=313382412
def jZW:Int:=456801456
def jZX:Int:=348210516
def jZY:Int:=70459407
def jZZ:Int:=38066788
def jZa:Int:=352126230
def jZb:Int:=690957747
def jZc:Int:=1796433465
def jZd:Int:=359923482
def jZe:Int:=3446882022
def jZf:Int:=6612369699
def jZg:Int:=8787495291
def jZh:Int:=514814970
def jZi:Int:=345459036
def jZj:Int:=1696797657
def jZk:Int:=1727295180
def jZl:Int:=1647371760
def jZm:Int:=1001311260
def jZn:Int:=562225557
def jZp:Int:=458992810
def jZs:Int:=12663452274
def jZu:Int:=4395071103
def jZv:Int:=448854007
def ja6:Int:=11457313916
def jaG:Int:=2418271604
def jaH:Int:=7254814812
def jaI:Int:=117639363
def jaJ:Int:=392973237
def jaK:Int:=114820527
def jaL:Int:=49875564
def jaM:Int:=3412272228
def jaN:Int:=676397028
def jaO:Int:=548619192
def jaP:Int:=1393793640
def jaQ:Int:=41861203512
def jaR:Int:=61775604
def jaS:Int:=309752688
def jaT:Int:=1644167498
def jaU:Int:=1690992570
def jaV:Int:=1371547980
def jaW:Int:=5389869292
def jaX:Int:=10322506604
def jaY:Int:=104653008780
def jaZ:Int:=789420420
def jaa:Int:=1181990010
def jab:Int:=8220837490
def jac:Int:=154439010
def jad:Int:=774381720
def jae:Int:=568925350
def jaf:Int:=192860968
def jag:Int:=154876344
def jah:Int:=31542762156
def jaj:Int:=4535581368
def jan:Int:=25050605
def jao:Int:=5777537692
def jat:Int:=1249504569
def jau:Int:=150157578
def jav:Int:=254763434
def jaw:Int:=187876634
def jax:Int:=1925677246
def jay:Int:=866376288
def jaz:Int:=726989001
def jb0:Int:=1443960480
def jb1:Int:=312382619
def jb2:Int:=501023080
def jb3:Int:=65695959
def jb4:Int:=467338524
def jb5:Int:=655237704
def jb6:Int:=4581905916
def jb7:Int:=4114567392
def jb8:Int:=7636509860
def jbA:Int:=1192633168
def jbB:Int:=1683205950
def jbC:Int:=396340163
def jbF:Int:=790916652
def jbH:Int:=139808920
def jbI:Int:=395458326
def jbJ:Int:=-2572087996
def jbK:Int:=246170448
def jbL:Int:=753156390
def jbM:Int:=13486604484
def jbN:Int:=3075274380
def jbO:Int:=8023319940
def jbP:Int:=14795663120
def jbQ:Int:=410284080
def jbR:Int:=2672962980
def jbS:Int:=1337119980
def jbT:Int:=39313941
def jbU:Int:=1576931640
def jbV:Int:=692913252
def jbW:Int:=2188758296
def jbX:Int:=3692452448
def jbY:Int:=6858574296
def jbZ:Int:=5400076760
def jba:Int:=5415747716
def jbb:Int:=115402502
def jbc:Int:=17143998
def jbd:Int:=88148366
def jbe:Int:=131004410
def jbh:Int:=524017640
def jbi:Int:=1720281693
def jbj:Int:=78602646
def jbk:Int:=25715997
def jbl:Int:=132222549
def je3:Int:=-2687998377
def je4:Int:=830929700
def je5:Int:=226092912
def je6:Int:=190889524
def je7:Int:=21294248
def je8:Int:=6023430348
def je9:Int:=1115961080
def jeA:Int:=447643046
def jeB:Int:=1429717454
def jeC:Int:=2342828397
def jeD:Int:=610238469
def jeE:Int:=669385272
def jeF:Int:=819907482
def jeG:Int:=417738480
def jeH:Int:=2459722446
def jeI:Int:=286277059
def jeJ:Int:=167346318
def jeK:Int:=140853552
def jeL:Int:=5525487056
def jeM:Int:=2070032338
def jeN:Int:=1515546794
def jeO:Int:=2453499278
def jeP:Int:=4143105044
def jeQ:Int:=3052055400
def jeR:Int:=-2746611873
def jeS:Int:=5028177084
def jeT:Int:=1888908432
def jeX:Int:=1077182673
def jeY:Int:=335188464
def jeZ:Int:=205924968
def jea:Int:=270104286
def jeb:Int:=39644274
def jec:Int:=243342054
def jed:Int:=1664159811
def jf0:Int:=192647041
def jf1:Int:=554996395
def jf2:Int:=1618390929
def jf3:Int:=777194019
def jf4:Int:=165011670
def jf5:Int:=2498633700
def jf6:Int:=839978136
def jf7:Int:=3266512068
def jf8:Int:=504316716
def jf9:Int:=905521193
def jfA:Int:=52461058
def jfB:Int:=32625470
def jfC:Int:=209424966
def jfD:Int:=419989068
def jfE:Int:=34904144
def jfF:Int:=10947793
def jfG:Int:=533716996
def jfI:Int:=411020985
def jfM:Int:=822041970
def jfN:Int:=1894648686
def jfT:Int:=167830356
def jfU:Int:=3256663080
def jfV:Int:=14270552460
def jfW:Int:=1327503420
def jfX:Int:=829676640
def jfY:Int:=1085554360
def jfZ:Int:=4756850820
def jfa:Int:=442501140
def jfb:Int:=276558880
def jg3:Int:=1141373560
def jg4:Int:=1724347928
def jg5:Int:=559062000
def jg6:Int:=764203839
def jg7:Int:=94789353
def jg8:Int:=606797076
def jg9:Int:=163093527
def jgA:Int:=1216765272
def jgB:Int:=83859300
def jgC:Int:=101132796
def jgD:Int:=901876896
def jgE:Int:=1571230340
def jgP:Int:=24975330
def jgQ:Int:=-863346249
def jgR:Int:=360000
def jgS:Int:=13730100
def jgT:Int:=22272958500
def jgU:Int:=29899108116
def jgV:Int:=11139962432
def jgW:Int:=18760285684
def jgX:Int:=9869554320
def jgY:Int:=1718380020
def jgZ:Int:=7548841161
def jga:Int:=8695164136
def jgb:Int:=1036296626
def jgc:Int:=179961741
def jgd:Int:=665152596
def jge:Int:=522315774
def jgf:Int:=2109500241
def jgg:Int:=923167476
def jgh:Int:=3010778836
def jgi:Int:=1121435972
def jgj:Int:=3668750662
def jgk:Int:=783760155
def jgl:Int:=4675861950
def jgm:Int:=94901139
def jgo:Int:=3277324680
def jgp:Int:=1174667204
def jgq:Int:=164479594
def jgu:Int:=13659444564
def jgv:Int:=246145700
def jgw:Int:=12539700
def jgx:Int:=281532100
def jhE:Int:=100387700
def jhJ:Int:=636993140
def jhL:Int:=861879471
def jhN:Int:=470557452
def jhO:Int:=156852484
def jhP:Int:=168328731
def jhQ:Int:=24937782
def jhR:Int:=20699998956
def jhS:Int:=336657462
def jhT:Int:=270058218
def jhU:Int:=38636137
def jhV:Int:=65856389
def jhW:Int:=2827453044
def jhX:Int:=197339105
def jhY:Int:=20930601756
def jhZ:Int:=1706136114
def jha:Int:=338198514
def jhb:Int:=274309596
def jhc:Int:=540000000720
def jhd:Int:=1728881748
def jhe:Int:=1325909016
def jhf:Int:=446762268
def jhg:Int:=540000000000
def jhh:Int:=215173368
def jhi:Int:=937145268
def jhj:Int:=1625627832
def jhk:Int:=541875944
def jhv:Int:=2424961280
def jhx:Int:=583747973
def jhy:Int:=500525260
def jhz:Int:=7872373980
def ji1:Int:=7693469823
def ji2:Int:=135563590
def ji3:Int:=1261058046
def ji4:Int:=1539448468
def ji5:Int:=1134377150
def ji6:Int:=784806270
def ji8:Int:=313922508
def ji9:Int:=1917538162
def jiA:Int:=311559016
def jiB:Int:=7134122934
def jiC:Int:=849247956
def jiD:Int:=87768288
def jiE:Int:=2114814744
def jiF:Int:=62489216754
def jiG:Int:=173967066
def jiH:Int:=615992634
def jiK:Int:=279617840
def jiL:Int:=3283257040
def jiM:Int:=2592535092
def jiO:Int:=262187544
def jiP:Int:=777398284
def jiQ:Int:=3213114477
def jiR:Int:=643021999
def jiS:Int:=1479566312
def jiT:Int:=9799448540
def jia:Int:=753184470
def jib:Int:=-2654174547
def jic:Int:=884724849
def jid:Int:=10129094884
def jie:Int:=3252024700
def jif:Int:=6002745970
def jig:Int:=168382102
def jih:Int:=196833603
def jii:Int:=470307924
def jmF:Int:=6052824528
def jmG:Int:=10088040880
def jmH:Int:=895999459
def jmI:Int:=8821159371
def jmJ:Int:=337863939
def jmK:Int:=529048823
def jmL:Int:=2687998377
def jmM:Int:=1742582072
def jmN:Int:=111596108
def jmO:Int:=2858097274
def jmP:Int:=307407939
def jmQ:Int:=250572601
def jmR:Int:=2579200114
def jmS:Int:=2201179668
def jmT:Int:=2829428821
def jmU:Int:=2243372633
def jmV:Int:=1289600057
def jmW:Int:=1467453112
def jmX:Int:=286349628
def jmY:Int:=563414208
def jmZ:Int:=62990160
def jma:Int:=5396542188
def jmb:Int:=-1374642318
def jmc:Int:=270707581
def jmd:Int:=20297023
def jme:Int:=406825646
def jmf:Int:=492598052
def jmg:Int:=17342213076
def jmh:Int:=11883122382
def jmi:Int:=12319467636
def jmj:Int:=1608233088
def jmk:Int:=-47724938
def jml:Int:=4335553269
def jmm:Int:=552072147
def jmn:Int:=121782138
def jmo:Int:=913780828
def jmp:Int:=3524686083
def jmq:Int:=775955632
def jmr:Int:=1669429200
def jms:Int:=2458048736
def jmt:Int:=1980764764
def jmu:Int:=290724676
def jmv:Int:=20103178216
def jmx:Int:=6887555724
def jmy:Int:=1721888931
def jnX:Int:=831858830
def jnY:Int:=59686632
def jnZ:Int:=375922960
def jna:Int:=354857109
def jnb:Int:=61254552
def jnc:Int:=1792566501
def jnd:Int:=4636031256
def jne:Int:=1190486643
def jnf:Int:=939807400
def jng:Int:=23993760
def jnh:Int:=469903700
def jni:Int:=20939660
def jnj:Int:=3423842992
def jnk:Int:=187929480
def jnl:Int:=153429128
def jnm:Int:=565004008
def jnn:Int:=139643140
def jno:Int:=1867912490
def jnp:Int:=994661830
def jnq:Int:=8098632870
def jnr:Int:=180372506
def jns:Int:=431774455
def jnt:Int:=322257508
def jnu:Int:=3982389252
def jnv:Int:=12612065540
def jnw:Int:=489799572
def jnx:Int:=171479937
def jny:Int:=3918581541
def jnz:Int:=435397949
def jo0:Int:=84052786
def jo1:Int:=18110423860
def jo2:Int:=5444186780
def jo3:Int:=647651196
def jo4:Int:=2401726482
def jo9:Int:=529028968
def joA:Int:=2168388688
def joB:Int:=1263099124
def joF:Int:=1678303560
def joI:Int:=83915178
def joJ:Int:=330968108
def joK:Int:=323404224
def joM:Int:=506700418
def joN:Int:=1731142516
def joO:Int:=415052321
def joP:Int:=9482646717
def jpa:Int:=511349544
def jpb:Int:=708269541
def jpc:Int:=2691833744
def jpd:Int:=6122161620
def jpe:Int:=5610812076
def jpf:Int:=1180449235
def jpg:Int:=5122427340
def jph:Int:=862173964
def jpi:Int:=3061080810
def jpj:Int:=1015327524
def jpk:Int:=811176848
def jpn:Int:=1971121732
def jq4:Int:=136399384
def jq5:Int:=40767809
def jq6:Int:=28639667
def jq7:Int:=2446068540
def jq8:Int:=8183963040
def jq9:Int:=363839649
def jqA:Int:=838760129
def jqB:Int:=2727987680
def jqC:Int:=-10065121548
def jqD:Int:=391696015
def jqE:Int:=684133353
def jqF:Int:=265802472
def jqG:Int:=3206549442
def jqH:Int:=2869855404
def jqI:Int:=2509931922
def jqJ:Int:=3592866930
def jqK:Int:=-242202096
def jqL:Int:=1515557282
def jqM:Int:=1487939910
def jqN:Int:=1128016428
def jqO:Int:=126656896
def jqP:Int:=101743832
def jqQ:Int:=4472314274
def jqR:Int:=184293184
def jqS:Int:=235036809
def jqT:Int:=110283828
def jqU:Int:=16210584
def jqV:Int:=88349726
def jqW:Int:=502728080
def jqX:Int:=81593331
def jqY:Int:=17085056148
def jqZ:Int:=2869900048
def jqa:Int:=35149981164
def jqb:Int:=36786454548
def jqc:Int:=455830052
def jqd:Int:=2847509358
def jqe:Int:=2635756152
def jqf:Int:=276853912
def jqg:Int:=4110760044
def jqh:Int:=10875672116
def jqi:Int:=3487566882
def jqk:Int:=34579145
def jqm:Int:=21356320185
def jqn:Int:=8901460668
def jqo:Int:=2863828856
def jqp:Int:=5050637362
def jqq:Int:=3896551625
def jqr:Int:=509061284
def jr1:Int:=18317271234
def jr4:Int:=1132373400
def jr5:Int:=-214563575
def jrB:Int:=2644700
def jrC:Int:=670119244
def jrD:Int:=2969868452
def jrE:Int:=1110259598
def jrX:Int:=336434284
def jrY:Int:=-843625827
def jrZ:Int:=536267234
def jra:Int:=6663956848
def jrb:Int:=168217142
def jrc:Int:=25781247852
def jrd:Int:=12091358020
def jre:Int:=7756915239
def jri:Int:=779199684
def jrm:Int:=1182278376
def jrn:Int:=2042829504
def jro:Int:=789077688
def jrp:Int:=1359897172
def jrq:Int:=1098458540
def jrr:Int:=762297216
def jrs:Int:=1038932912
def jrt:Int:=918564216
def jru:Int:=549229270
def jrv:Int:=381148608
def jrw:Int:=59477094
def jrx:Int:=92703177
def jry:Int:=10349999478
def jrz:Int:=135029109
def js0:Int:=185406354
def js1:Int:=352918089
def js2:Int:=2019944772
def js3:Int:=3025451916
def js4:Int:=124199993736
def js5:Int:=299253384
def js6:Int:=1620349308
def js7:Int:=1240975984
def js8:Int:=664485992
def js9:Int:=77337213
def jsA:Int:=1328971984
def jsB:Int:=1117887218
def jsC:Int:=1626781070
def jsD:Int:=175426760
def jsE:Int:=4385669
def jsF:Int:=78942042
def jsG:Int:=324251504
def jsH:Int:=208102034
def jsI:Int:=8533880250
def jsJ:Int:=15145716636
def jsK:Int:=15908659818
def jsL:Int:=12424175718
def jsM:Int:=8530680570
def jsN:Int:=18543344094
def jsO:Int:=169099257
def jsP:Int:=137154798
def jsQ:Int:=10465300878
def jsR:Int:=15443901
def jsS:Int:=77438172
def jsT:Int:=1993109109
def jsU:Int:=17061361140
def jsV:Int:=17067760500
def jsW:Int:=30291433272
def jsX:Int:=10779738584
def jsY:Int:=20645013208
def jsZ:Int:=209306017560
def jsa:Int:=1578840840
def jsb:Int:=2363980020
def jsc:Int:=16441674980
def jsd:Int:=2743095960
def jse:Int:=308878020
def jsf:Int:=1548763440
def jsg:Int:=2529469054
def jsj:Int:=3986948948
def jsr:Int:=150303630
def jsv:Int:=150000000200
def jsw:Int:=1781767098
def jsx:Int:=10403753140
def jsy:Int:=3871672474
def jsz:Int:=3995773104
def jt0:Int:=150000000000
def jt1:Int:=250506050
def jt2:Int:=9773310796
def jt3:Int:=4525005022
def jt4:Int:=2499009138
def jt5:Int:=480244930
def jt6:Int:=59770380
def jt7:Int:=260318130
def jt8:Int:=5197080872
def jt9:Int:=812813916
def jtA:Int:=25026263
def jtB:Int:=332640124
def jtC:Int:=9153642
def jtD:Int:=275507508
def jtE:Int:=165932400
def jtG:Int:=2624124660
def jtH:Int:=1376781696
def jtI:Int:=82534011780
def jtJ:Int:=15518630296
def jtK:Int:=18884718212
def jtM:Int:=1570907580
def jtO:Int:=-6016585097
def jtP:Int:=1511573028
def jtQ:Int:=755786509
def jtR:Int:=919419907
def jtS:Int:=1628871679
def jtT:Int:=1259644190
def jtU:Int:=5775841920
def jtV:Int:=12610580460
def jtW:Int:=3677679628
def jtX:Int:=6515486716
def jtY:Int:=7992396672
def jtZ:Int:=3121902720
def jta:Int:=4846593340
def jtb:Int:=5038576760
def jtc:Int:=960603300
def jtd:Int:=119704600
def jte:Int:=520283780
def jtf:Int:=-270458708
def jtg:Int:=36805797
def jth:Int:=260420344
def jti:Int:=2008195584
def jtj:Int:=1046408360
def jtk:Int:=784742270
def jtl:Int:=756699220
def jtp:Int:=86275173540
def jtq:Int:=30751826616
def jtr:Int:=29708605248
def jts:Int:=25346521608
def jtt:Int:=35582790384
def jtu:Int:=1135048830
def jtv:Int:=43137586770
def jtw:Int:=15375913308
def jtx:Int:=6110280866
def jty:Int:=10154885332
def jtz:Int:=8040356055
def ju0:Int:=5859314235
def ju1:Int:=1168346310
def ju2:Int:=262805820
def ju3:Int:=1339022220
def ju4:Int:=117489708
def ju5:Int:=78036671
def ju6:Int:=370180110
def ju7:Int:=4320891820
def ju8:Int:=-469548502
def ju9:Int:=131819442
def juB:Int:=598229904
def juC:Int:=-423234006
def juD:Int:=336042360
def juE:Int:=1286043998
def juF:Int:=644109496
def juG:Int:=8488000368
def juH:Int:=1845164628
def juI:Int:=1603777788
def juJ:Int:=117598320
def juK:Int:=4813991964
def juL:Int:=802271988
def juM:Int:=-6105550687
def juN:Int:=739783159
def juO:Int:=235777788
def juP:Int:=22477674140
def juQ:Int:=11255791992
def juR:Int:=8145940016
def juS:Int:=4480880840
def juT:Int:=-11438135368
def juU:Int:=7073333640
def juV:Int:=33716511210
def juW:Int:=16883687988
def juX:Int:=4011659970
def juY:Int:=6721321260
def juZ:Int:=2916950720
def jua:Int:=1537637190
def jub:Int:=205142040
def juc:Int:=668559990
def jud:Int:=1574776919
def jue:Int:=788401820
def juf:Int:=6504049400
def jug:Int:=8776603584
def juh:Int:=28892574720
def jui:Int:=10460284672
def juj:Int:=8317071832
def juk:Int:=376605260
def jul:Int:=14446287360
def jum:Int:=5064547442
def jun:Int:=1846226224
def juo:Int:=3429287148
def jup:Int:=2867011265
def juq:Int:=1795404845
def jur:Int:=262821940
def jus:Int:=393139410
def jut:Int:=2700038380
def juu:Int:=289162630
def juv:Int:=152975800
def juy:Int:=230805004
def juz:Int:=134796640
def jv0:Int:=34287996
def jv1:Int:=176296732
def jv2:Int:=21602348730
def jv3:Int:=7659808677
def jv4:Int:=7565798331
def jv5:Int:=6302932566
def jv6:Int:=2021949600
def jv7:Int:=86409394920
def jv8:Int:=30639234708
def jv9:Int:=11832419996
def jvA:Int:=20399441572
def jvB:Int:=16500939780
def jvC:Int:=11449476720
def jvD:Int:=2351539620
def jvE:Int:=15587152880
def jvF:Int:=13762253544
def jvG:Int:=514319940
def jvH:Int:=2644450980
def jvI:Int:=1650093978
def jvJ:Int:=1144947672
def jvK:Int:=176672206
def jvL:Int:=101097480
def xA5:Int:=866912762
def xA6:Int:=5708721300
def xA7:Int:=4919573220
def xA8:Int:=837203280
def xA9:Int:=4034314740
def xAA:Int:=2687031140
def xAB:Int:=1180404896
def xAC:Int:=7834698040
def xAD:Int:=7003768340
def xAE:Int:=7753968320
def xAF:Int:=786636060
def xAG:Int:=947189464
def xAH:Int:=11761545828
def xAI:Int:=35284637484
def xAJ:Int:=23561086728
def xAK:Int:=25293180444
def xAL:Int:=2446296132
def xAM:Int:=-111324920
def xAN:Int:=37018031028
def xAO:Int:=336206730
def xAP:Int:=6462375772
def xAQ:Int:=14092475036
def xAR:Int:=55798054
def xAS:Int:=3123771196
def xAT:Int:=2473189394
def xAU:Int:=2021126464
def xAV:Int:=1357228314
def xAW:Int:=585419653
def xAX:Int:=1003905058
def xAY:Int:=223192216
def xAZ:Int:=4658984264
def xAa:Int:=17609437344
def xAb:Int:=11790590718
def xAc:Int:=12610070454
def xAd:Int:=41190288780
def xAe:Int:=1278774822
def xAf:Int:=435645518
def xAg:Int:=3904713995
def xAh:Int:=111396928
def xAi:Int:=2889306834
def xAj:Int:=222793856
def xAk:Int:=4497118490
def xAl:Int:=1370260928
def xAm:Int:=1926912564
def xAn:Int:=18838135812
def xAo:Int:=167095392
def xAp:Int:=18122261742
def xAq:Int:=539165358
def xAr:Int:=71587407
def xAs:Int:=3374041318
def xAt:Int:=3874989054
def xAu:Int:=736706426
def xAv:Int:=1510116432
def xAw:Int:=16510236776
def xAx:Int:=14725728380
def xB4:Int:=7550677320
def xB5:Int:=7138827384
def xBk:Int:=40836368
def xBl:Int:=442203253
def xBm:Int:=273752075
def xBn:Int:=32243816
def xBo:Int:=4991152980
def xBp:Int:=601010721
def xBq:Int:=971420420
def xBr:Int:=2913402940
def xBs:Int:=1175032370
def xBt:Int:=74380656
def xBu:Int:=462571398
def xBv:Int:=698271871
def xBw:Int:=166927629
def xBx:Int:=404598227
def xBy:Int:=274765270
def xBz:Int:=460287384
def xC0:Int:=1695012024
def xC1:Int:=418929420
def xC2:Int:=6659956740
def xC3:Int:=824295810
def xC4:Int:=121452225
def xC5:Int:=69422033
def xC6:Int:=731872754
def xC7:Int:=495870460
def xC8:Int:=617899391
def xC9:Int:=374623889
def xCA:Int:=1650116700
def xCB:Int:=-1717888410
def xCC:Int:=825058350
def xCD:Int:=960770484
def xCE:Int:=1230493900
def xCF:Int:=972658052
def xCG:Int:=13059048712
def xCH:Int:=4713285004
def xCI:Int:=8456987192
def xCJ:Int:=3783619662
def xCK:Int:=3293820090
def xCL:Int:=70895271
def xCM:Int:=3072170228
def xCN:Int:=14115208
def xCO:Int:=433551061
def xCP:Int:=8267228380
def xCQ:Int:=1693824960
def xCR:Int:=169382496
def xCS:Int:=9055211930
def xCT:Int:=8214684070
def xCU:Int:=720251276
def xCV:Int:=1942953588
def xCW:Int:=1036554967
def xCX:Int:=161912799
def xCY:Int:=1325303989
def xCf:Int:=155439568
def xCg:Int:=117634408
def xCh:Int:=2304876156
def xCi:Int:=276678405
def xCj:Int:=2951367820
def xCk:Int:=3796993893
def xCl:Int:=116579676
def xCm:Int:=396771726
def xCn:Int:=88225806
def xCv:Int:=8919253010
def xCw:Int:=8301046420
def xCx:Int:=2423063166
def xCz:Int:=485106336
def xEJ:Int:=170449848
def xEK:Int:=4081441080
def xEL:Int:=171206034
def xEM:Int:=10203602700
def xEN:Int:=9351353460
def xEO:Int:=342412068
def xEP:Int:=288996960
def xEQ:Int:=213062310
def xER:Int:=21970760
def xES:Int:=142671695
def xET:Int:=94011810
def xEU:Int:=1692212540
def xEV:Int:=2090411220
def xEW:Int:=404531384
def xEX:Int:=108729018
def xEY:Int:=63192902
def xEZ:Int:=67421864
def xEa:Int:=1296658996
def xEc:Int:=27953100
def xEd:Int:=82737355
def xEe:Int:=2672763936
end
end ProximityPrize.SubmissionBinaryLower.AP73
end
section
section ProofsEvenSpan70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChS:EvenRules53 128 ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d1x0,d1x2,d1x3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain d0x0|d0x0:=h.byR74 42
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d0x0,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d0x0,d1x0]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.ueM high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·obtain d3x0|d3x0:=h.byT74 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,d2x0,d3x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 1
       ·obtain d6x0|d6x0:=h.byR74 43
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,av,lm,high.eq,high.w5,d1x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
       ·obtain d6x0|d6x0:=h.byR74 43
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ya,ie,lm,high.w5,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·obtain d7x0|d7x0:=step53 k 106
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.w5,d1x0,d2x0,d3x0,d4x0,d7x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,d3x0,d4x0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 p 802
           ·obtain d10x0|d10x0:=step53 k 106
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d5x0,d6x1,d8x0,d9x0,d10x0]
           ·obtain d10x0|d10x0:=step53 k 106
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d4x0,d7x0,d10x0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,d1x0,d3x0,d5x0,d8x0,d10x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,ya,lm,high.w5,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d4x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,d3x0,d4x0,d5x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,un,high.w5,d1x0,d3x0,d5x0,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,d1x0,d3x0,d4x0,d5x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,d1x0,d3x0,d4x0,d5x0,d11x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x4]
    ·obtain d3x0|d3x0:=step53 k 85
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d3x0,d4x0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d2x0,d3x0,d4x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,d0x0,d1x0,d2x0,d4x0,d5x0]
    ·obtain d3x0|d3x0:=ubS (ubj a) (by decide) 0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x1,d4x0]
      ·rcases h.ubv high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d4x0,d5x1]
       ·obtain d6x0|d6x0:=step53 k 106
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
       ·obtain d6x0|d6x0:=step53 k 106
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d1x0,d2x1,d2x2,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d3x0,d5x1,d6x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.ubv high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=step53 w 171
        ·obtain d7x0|d7x0:=step53 k 85
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,d0x0,d2x2,d6x0,d7x0]
         ·obtain d8x0|d8x0:=ubV hb0 (by decide) 2
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,d2x2,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,d2x1,d3x0,d6x0,d8x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d1x0,d3x0,d4x1,d4x2,d6x0,d7x0]
      ·obtain d5x0|d5x0:=step53 a 2
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d6x0]
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,d2x2,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d4x1,d5x0,d7x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,d2x2,d6x0]
        ·obtain d7x0|d7x0:=step53 a 3
         ·obtain d8x0|d8x0:=step53 p 378
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
          ·obtain d9x0|d9x0:=step53 e 0
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d3x0,d4x1,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d3x0,d6x0,d7x0,d9x0]
         ·obtain d8x0|d8x0:=ubS (ubj a) (by decide) 1
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d7x0,d8x0]
          ·obtain d9x0|d9x0:=h.byR74 43
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,d3x0,d4x1,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x1,d6x0,d9x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d5x0]
       ·obtain d6x0|d6x0:=ubV hb0 (by decide) 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,d4x1,d6x0]
        ·obtain d7x0|d7x0:=ubS (ubj a) (by decide) 1
         ·obtain d8x0|d8x0:=h.byR74 43
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x0,d1x0,d6x0,d7x0,d9x0]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,d1x0,d2x1,d3x0,d4x1,d8x0,d9x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,d1x0,d2x2,d7x0,d8x0]
         ·obtain d8x0|d8x0:=h.byR74 43
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d1x0,d3x0,d6x0,d7x0,d8x0]
          ·obtain d9x0|d9x0:=step53 k 106
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d6x0,d8x0,d9x0]
           ·obtain d10x0|d10x0:=h.byR74 44
            ·obtain d11x0|d11x0:=step53 w 173
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,d3x0,d6x0,d8x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d4x2,d9x0,d10x0,d11x0]
            ·obtain d11x0|d11x0:=step53 k 107
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d3x0,d6x0,d10x0,d11x0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,d1x0,d3x0,d6x0,d11x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x1,d3x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,d1x1]
theorem uChT:EvenRules53 512 ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain d0x0|d0x0:=step53 k 2
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·obtain d2x0|d2x0:=step53 k 0
    ·obtain d3x0|d3x0:=step53 i 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) (-1)
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,hg,d2x0,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hg,hw,d1x0,d3x0]
    ·obtain d3x0|d3x0:=h.byR74 0
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d1x0,d4x0]
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·obtain d3x0|d3x0:=step53 w (-1)
     ·obtain d4x0|d4x0:=step53 k 1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d1x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·obtain d1x0|d1x0:=h.byR74 0
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d1x0,d2x0]
   ·obtain d2x0|d2x0:=step53 k 3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d3x0]
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·obtain d3x0|d3x0:=h.byR74 1
     ·obtain d4x0|d4x0:=ubV hb0 (by decide) 0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d3x0,d4x0]
     ·obtain d4x0|d4x0:=step53 k 4
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d4x0,d5x0,d5x3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d4x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·obtain d1x0|d1x0:=h.byR74 170
   ·obtain d2x0|d2x0:=ubV hb0 (by decide) 2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·obtain d3x0|d3x0:=ubV hb0 (by decide) 2
     ·obtain d4x0|d4x0:=h.byR74 204
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,d3x0,d4x0]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,ay,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·obtain d6x0|d6x0:=step53 a 2
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,high.eq,d3x0,d6x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·obtain d3x0|d3x0:=step53 r 1024
     ·rcases h.ubv high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·obtain d5x0|d5x0:=h.byR74 511
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,un,ie,lm,la,high.w2,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·obtain d5x0|d5x0:=step53 i 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,un,lm,la,high.w2,d2x0,d2x1,d3x0,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,h.so,h.pay.pole.1,un,la,high.eq,d0x0,d2x0,d2x1,d4x1,d5x0]
      ·obtain d5x0|d5x0:=h.byR74 511
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d2x0,d4x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,d0x0,d3x0,d4x1,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d4x1]
     ·rcases h.ueM high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·obtain d5x0|d5x0:=h.byT74 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,av,high.eq,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0]
       ·obtain d6x0|d6x0:=ubS (ubj a) (by decide) 0
        ·obtain d7x0|d7x0:=ubV hb0 (by decide) 7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,la,high.eq,d2x0,d2x1,d5x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d6x0,d7x0]
        ·obtain d7x0|d7x0:=step53 k 1024
         ·obtain d8x0|d8x0:=step53 i 0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ya,high.eq,d2x0,d2x1,d5x0,d6x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d5x0,d8x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,high.w5,d0x0,d2x0,d2x1,d5x0,d7x0]
      ·obtain d5x0|d5x0:=ubV hb0 (by decide) 7
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,d0x0,d2x0,d2x1,d4x1,d4x2]
      ·obtain d5x0|d5x0:=ubS (ubj a) (by decide) 0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d4x1,d5x0]
       ·obtain d6x0|d6x0:=step53 k 1024
        ·obtain d7x0|d7x0:=step53 i 0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,d2x0,d4x1,d4x2,d6x0,d7x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d7x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·obtain d1x0|d1x0:=ubV hb0 (by decide) 2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsEvenSpan70
end
