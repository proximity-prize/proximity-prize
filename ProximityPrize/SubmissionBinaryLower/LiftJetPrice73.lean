import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLiftJetPrice73
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option autoImplicit false
end ProximityPrize.SubmissionBinaryLower.ube.MY
end ProofsLiftJetPrice73
section ProofsAuxBudget70
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2700000
set_option maxRecDepth 7400
open MY ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace MY
def BDr:Spec:=⟨-4,0,-4,-2,-2,0,0,12,-4,-4,-4,2,4,-2,-4,-4,-2,false,4,2⟩
def M5P (H t G L xT yT:ℤ):Prop:=
 (2*H<=G ->BDr.ADd*H<=yT)/\
 (G=2*H ->4*t<=9*H\/(4*t=10*H/\0<=L)\/11*H<=4*t)/\
 (G=3*H ->4*t<=15*H\/(4*t=16*H/\0<=L/\ -H<=xT)\/17*H<=4*t)/\
 (G=H ->Main BDr H t L xT yT)/\
 (G=H ->7*H<=4*t ->(4*t=7*H/\ -6*H<=yT)\/8*H<=4*t)
structure FDb (P:ℤ) (d:Ka):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->Zero BDr H (k-r+w) z L xT yT ->
  0<=d.X7 k r e w a 0 c b v i p T u z L xT yT 0
 X4:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  BDr.low*H+BDr.penalty*min 0 (4*(k-r+w))<=yT ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH BDr G H a r w i L xT yT ->0<=d.X7 k r e w a G c b v i p T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->M5P H (k-r+w) G L xT yT ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e
theorem Sxj {H G z b t h L S:ℤ} (Afc:Info BDr (G/H) b 0 S z)
  (hH:16<=H) (hb:H*b=4*t) (mg:1<=G/H) (ht:0<=t)
  (hL0:b%2=0->0<=L) (SX:4∣b-> -1<=h) (mZ:G=H->0<b→b%4=1->0<=h):
  M5P H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 SX
 have bt:0<=b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have lp:=Afc
 have Bhp (eq:G=H) (hi:7*H<=4*t):(4*t=7*H/\ -6*H<=H*S)\/8*H<=4*t:=by
  have bg:7<=b:=by by_contra! h';nlinarith only[hb,h',hH,hi]
  rcases eq_or_lt_of_le bg with b7|b8
  .have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
   have bb:=lp.m7 hp bg
   change -4<=S at bb
   exact Or.inl ⟨by rw[<-b7] at hb;omega,by nlinarith only[bb,hH]⟩
  exact Or.inr (by nlinarith only[hb,hH,show 8<=b by omega])
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>Cp0 hH hb ht hL0 SX (mZ e) lp e,
  Bhp⟩
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
end MY
theorem ukf.uDMO {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ}
  (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:Info BDr (n.Np/H) b 0 S n.kU)
  (Qw:n.Np=0 ->b= -1 -> -1<=h)
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\Info BDr (n.Np/H) b ν S n.kU)
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:FDb P d):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c L (H*h) (H*S):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn AOE
 apply Ka.lift ll le
 let G:=n.Np
 let e:=n.RE
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 let k:=n.tE-2*db-dt
 let r:=2*n.Xq+n.RE-db-dt-δ+δ%2
 let w:=n.Np-n.W4+db-δ+δ%2
 have kt:k-r+w=n.tE-(2*n.Xq+n.RE)+(G-n.W4):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.kU+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U Ab2 bet
 have zn:=pr.BFv
 obtain ⟨cn,BVB,_⟩:=unj H G c hH pr.Awx AQT hc
 have fr:uba k r e w a H G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h):=
  pl.frame hH YF AQT hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change Info BDr (G/H) b 0 S _ at Afc
  rw[gz] at fr Afc ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (DnE _ hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (Qw gz) Afc)
 have hg:H<=G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have gz:n.kU=0:=by
  rcases pr.A3N with t|t
  .exact (gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.ABa<=r+i:=(pl.pos gp).2
 obtain ⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have X4:w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h) (H*S) e:=by
  intro up ca
  refine valid.X4 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (EHN (K:=k) (w:=w) (r:=r) hH ht Afc)
 by_cases gc:G<=n.ABa
 .exact X4 (pl.X4 gp gc).2 (Or.inl (pl.X4 gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases Wu:0<a+2*G-w-r
 .have nq:=A8T gp
  change n.leading+2*G-(G-n.W4)-(2*n.Xq+n.RE)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.W4)-(2*n.Xq+n.RE) ->_ at nq
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ Wu) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain ⟨w3,v3⟩:=pl.Wu gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.W4)-(2*n.Xq+n.RE))
    (G+n.AOs-n.ABa)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.AOs-n.ABa) with hq|hq
   .rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.AmB,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,SX (by rw[zero];exact dvd_zero 4)]
  have info:=extra
  have hs:G=H\/2*H<=G:=by
   rcases upk hH AQT hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (by clear * - Wu;omega))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Sxj Afc hH ht mg ht0 hL0 SX mZ)
end ProximityPrize.SubmissionBinaryLower.ube
end ProofsAuxBudget70
