import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open MY ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
theorem ukf.uA33 {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ} {m:ALz}
  (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:m.Afc H n.Np n.kU b (m.CEB b) S)
  (Qw:m=.p\/m=.a ->n.Np=0 ->b= -1 -> -1<=h)
  (hn:m=.f\/m=.g ->0<n.Np ->
   n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)<0 ->
   n.leading+2*n.Np<=n.tE+2*(n.Np-n.W4) \/
   n.Np+n.AOs-n.ABa<=
    n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4))
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.Afc H n.Np n.kU b ν S)
  {P:ℤ} {d:Ka} {u73:ℤ} (db0:0<=db) (dt0:0<=dt) (ds0:0<=δ) (OA:ubJ P H) (valid:Aub m P d u73):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c L (H*h) (H*S)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.Xq+n.RE) (n.Np-n.W4) n.Np:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn AOE
 apply Ka.uAF6 ll le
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
 let sp:=uhd i v (2*n.Xq+n.RE) (G-n.W4) G
 change 0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)+u73*sp
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change m.Afc H G _ _ _ _ at Afc
  have sz:sp=0:=by unfold sp uhd;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr Afc ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun pm=>Qw pm gz))
 have hg:H<=G:=by clear * - ge hH;omega
 have gp:0<G:=by omega
 have sp0:0<=sp:=by unfold sp uhd;rw[if_neg gp.ne'];exact le_max_left _ _
 have sp1:2*r-w+2*i-4*v-δ%2<=sp:=by
  unfold sp uhd
  rw[if_neg gp.ne']
  apply le_trans _ (le_max_right _ _)
  unfold r w
  linarith only[db0,dt0,ds0]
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
   0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h) (H*S) e+u73*sp:=by
  intro up ca
  refine valid.X4 sp0 sp1 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (Afc.X4 hH ht mg mZ ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  .left
   change n.leading-(n.tE+2*(G-n.W4))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.tE+2*(G-n.W4) at h1
   linarith only[h1,eq2]
  right
  change G+n.AOs-n.ABa<=n.tE-
   (2*n.Xq+n.RE)+(G-n.W4) at h1
  linarith only[h1,kt,cp,pr.AmB]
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
  obtain ⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH AQT hc hg with q|q|q|q<;>clear * - q hH<;>omega
  exact valid.Wu sp0 sp1 fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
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
 exact valid.main sp0 sp1 fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
end ProximityPrize.SubmissionBinaryLower.ube
