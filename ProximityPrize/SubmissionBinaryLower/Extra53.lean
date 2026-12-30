import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.WallMass12868
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OC" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open MY ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure MY.Place53 (k r w a e G C v i b p T u:ℤ):Prop where
 basic:0<=r/\ -i<=k/\2*w-r-6*i<=4*k
 ADK:0<=a
 src:e=0\/e=1
 par:(r-e)%2=0
 low:0<=i/\0<=v/\i+v<=1
 three:v=1 ->a=1/\w+4<=2*k/\1<=r
 so:4*v-3*i+b<=2*k-w
 zero:G=0 ->Ccs k r e w v i
 pos:0<G ->i+v<=e/\2*C<=r+i
 X4:0<G ->G<=C ->2*G-i<=r/\w<=r
 Wu:0<G ->C<G ->k=r-w ->3*w<=2*r+3*i-4*v/\(v=1 ->2<=r)
 AY9:16<=G ->r<w ->(a+2*G-w-r<=0\/r+i<w) ->
  w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2
 KX:EWD k r w e v i a G p T u
theorem MY.Place53.frame {k r w a e G C v i b p T u H c z L xT:ℤ}
  (q:Place53 k r w a e G C v i b p T u)
  (hH:16<=H) (YF:16∣H) (hg:H∣G) (hc:c=G-H*((G/H)%2)) (cn:0<=c)
  (b0:0<=b) (bi:b<=i) (zn:0<=z) (ln: -H<=L) (xn: -2*H<=xT) (lim:a<=2*r+i+1):
  uba k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain ⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact ⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.ADK,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,YF,q.KX,lim⟩
private theorem K6 {i a h o y g G e C m k w r v b p T u:ℤ}
  (s:uuC i a h o y g G e C m k w r) (gn:0<=G)
  (vl:0<=v/\i+v<=1)
  (three:v=1 ->a=1/\w+4<=2*k/\1<=r)
  (so:4*v-3*i+b<=2*k-w)
  (z:G=0 ->v=1 ->e=0/\2<=r/\w<=0/\(w<0 ->1-w<=k))
  (pos:0<G ->v=1 ->e=1)
  (nr:0<G ->C<G ->v=1 ->2<=r)
  (main:16<=G ->r<w ->a+2*G-w-r<=0 ->v=1 ->w<=2*r+i-4*v)
  (KX:EWD k r w e v i a G p T u):Place53 k r w a e G C v i b p T u:=by
 have lo:=s.low
 refine ⟨s.basic gn,s.ADK,s.src,s.AE6,⟨by lia,vl⟩,three,so,?_,?_,s.DFc,?_,?_,KX⟩
 .intro eq
  obtain ⟨l,gg,n⟩:=s.CWt eq
  exact ⟨s.zero eq,l,gg,n,z eq⟩
 .intro gp
  have cc:=s.KX
  have f:=s.first
  have ep:=s.src
  have ei:=s.pos gp
  have ev:=pos gp
  clear * - vl cc f ep ei ev lo
  by_cases h:i=1
  .have:=ei h;lia
  by_cases h:v=1
  .have:=ev h;lia
  lia
 .intro gp ce kw
  refine ⟨?_,nr gp ce⟩
  have t:=s.D1q gp ce kw
  by_cases y:v=1
  .have:=three y;lia
  lia
 intro hg hw MG
 have gp:0<G:=by lia
 have pg:C<G:=by
  by_contra! ge
  exact (not_le.mpr hw) (s.DFc gp ge).2
 have lf:a+2*G-w-r<=0:=by
  rcases MG with act|up
  .exact act
  have hk:=(s.basic gn).2.1
  have eq:=s.KX
  have gg:=(s.AFX gp).1 pg
  have tri:=s.MpL
  clear * - hk up eq gg tri
  lia
 obtain ⟨eq,h2,h5⟩:=s.EYD hg pg lf hw
 refine ⟨eq,?_,h5⟩
 by_cases u:v=1
 .exact main hg hw lf u
 lia
theorem IlF {kind:ZR} {n:lI} {b p:ℤ}
  (pr:AIk kind n)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b<=n.Akp)
  (AOE:up7 kind n 0 0 p):
  Place53 n.tE (2*n.Xq+n.RE) (n.Np-n.W4)
   n.leading n.RE n.Np n.ABa kind.threeCredit kind.lowAllowance b p 0 0:=by
 obtain ⟨_,_,_,_,_,_,hi,hv,hv1,_⟩:=uod pr
 have oo (v:kind.threeCredit=1):n.RE=(if 0<n.Np then 1 else 0):=by
  apply pr.BO2
  cases kind<;>simp[ZR.threeCredit,ZR.isNode] at v ⊢
 apply K6 (GAN pr) pr.Awx _ _ _ _ _ _ _ (AOE.free pr)
 .by_cases v:kind.threeCredit=1
  .have:=(hv1 v).1;lia
  lia
 .exact fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩
 .linarith only[so,pr.det_eq,pr.BTx]
 .intro eq v
  exact ⟨by simpa [eq] using oo v,(ul6 pr eq).2.2.2.2.2 v⟩
 .intro gp v
  simpa [gp] using oo v
 .exact fun gp pg=>(ukb pr gp pg).2.2.2.2
 intro hg hw lf _
 obtain ⟨_,_,_,_,ATR⟩:=uwK pr (by omega) hw
 rcases ATR with ⟨_,_,t,_⟩|KG
 .exact t
 exact (not_lt.mpr lf KG.2.2.2.2.2.1).elim
theorem ukf.u2f {db dt d b p:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt d kind n) (pr:AIk kind n)
  (b0:0<=b) (bi:b<=kind.lowAllowance) (bcz:kind=.zero ->b=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+b<=n.Akp)
  (pn:0<=p) (AOE:up7 kind n db dt p):
  let k:=n.tE-2*db-dt
  let r:=2*n.Xq+n.RE-db-dt-d+d%2
  let w:=n.Np-n.W4+db-d+d%2
  ∃a:ℤ,Place53 k r w a n.RE n.Np n.ABa
    kind.threeCredit kind.lowAllowance b p (2*d) (d%2)/\
   a-a%2+2*(2*d)-2*(d%2)<=n.leading-n.leading%2/\
   n.leading-n.leading%2-dt<=a-a%2+2*(2*d)-2*(d%2)/\
   a<=2*r+kind.lowAllowance+1/\
   (0<n.Np ->
    n.leading+2*n.Np-(n.Np-n.W4)-
     (2*n.Xq+n.RE)=a+2*n.Np-w-r/\
    n.leading-(n.tE+2*(n.Np-n.W4))=a-(k+2*w)):=by
 dsimp only
 have h:n.leading<=2*(2*n.Xq+n.RE)+kind.lowAllowance+1:=by
  have:=pr.A0I
  have:=pr.Zd
  have:=pr.AmH
  have:=pr.Avg
  have:=pr.A1b
  have:=pr.A1c
  lia
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .refine ⟨n.leading,?_,by lia,by lia,by lia,by intro;constructor<;>lia⟩
  simpa using IlF pr so AOE
 .obtain ⟨dk,dr,dw,de⟩:=raw.RA pr
  have z:=raw.noG
  have bn:b=0:=by have:=raw.low;lia
  refine ⟨0,?_,by have:=pr.BL8;lia,by lia,by lia,by intro g;lia⟩
  rw[dk,dr,dw,de,z,raw.low,raw.three,bn]
  simp only[sub_self,Int.zero_emod,add_zero,mul_zero]
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _=>⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,EWD.raw pn⟩
  all_goals intro z;lia
 .refine ⟨n.leading-4*d+2*(d%2),?_,by lia,by have:=raw.pos;lia,by
   have:=raw.b
   have:=pr.A0I
   have:=pr.Zd
   have:=pr.AmH
   have:=pr.A1b
   have:=pr.A1c
   lia,by intro;constructor<;>lia⟩
  rw[mul_zero,sub_zero,sub_zero,add_zero,show
   2*n.Xq+n.RE-2*d-d=2*n.Xq+n.RE-3*d by ring]
  have h:=raw.three
  have lo:=raw.normalize pr |>.low
  apply K6 (raw.normalize pr) pr.Awx (by omega) _
   (raw.so pr b bi bcz) _ _ _ _ (AOE.fixed pr raw)
  all_goals intros;lia
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
open ubQ
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
def ALz.CEB (m:ALz) (b:ℤ):ℤ:=
 match m with
 | .g | .f=>min 0 b
 | _=>0
def ALz.Afc (m:ALz) (H G z b ν S:ℤ):Prop:=
 match m with
 | .g=>FifthJet.ABt.un2 (G/H) (z/H) b ν S
 | .f=>FifthJet.ABt.utW (G/H) (z/H) b ν S
 | .even=>False
 | _=>Info m.spec (G/H) b ν S z
theorem ALz.Afc.info {m:ALz} {H G z b ν S:ℤ}
  (a:m.Afc H G z b ν S) (mg:1<=G/H) (bp:0<=b) (np:0<=ν):
  ∃z0:ℤ,Info m.spec (G/H) b ν S z0:=by
 cases m with
 | g=>exact ⟨_,uys mg bp np a⟩
 | f=>exact ⟨_,G2t mg bp np a⟩
 | p|a=>exact ⟨z,a⟩
 | even=>exact False.elim a
variable {m:ALz} {H G z b h S L k r w a i t:ℤ}
theorem ALz.Afc.zero (Afc:m.Afc H 0 z b (m.CEB b) S)
  (hH:16<=H) (hz:0<=z) (Ab2:H∣z) (hb:H*b=4*(z+t)) (hl:b%2=0->0<=L)
  (hx:4∣b->0<=h) (Qw:m=.p\/m=.a ->b= -1 -> -1<=h):
  m.zero H t z L (H*h) (H*S):=by
 cases m with
 | g=>exact FIk t hH hz Ab2 hb hl hx Afc
 | f=>exact IEL t hH hz Ab2 hb hl hx Afc
 | p=>exact DnE t hH hz Ab2 hb hl hx (Qw (.inl rfl)) Afc
 | a=>exact DnE t hH hz Ab2 hb hl hx (Qw (.inr rfl)) Afc
 | even=>exact False.elim Afc
theorem ALz.Afc.X4 (Afc:m.Afc H G z b (m.CEB b) S)
  (hH:16<=H) (hb:H*b=4*(k-r+w)) (mg:1<=G/H)
  (hx:G=H->0<b→b%4=1->0<=h)
  (neg:m=.f\/m=.g ->k-r+w<0 ->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w):
  m.X4 H (k-r+w) G a k r w i (H*h) (H*S):=by
 cases m with
 | g=>
  refine ⟨Gbt hH hb mg Afc,?_,neg (.inr rfl)⟩
  intro eq one
  have eb:b=1:=mul_left_cancel₀ (show H≠0 by omega) (by rw[hb,one,mul_one])
  exact mul_nonneg (by omega) (hx eq (by omega) (by omega))
 | f=>exact ⟨Ik8 hH hb mg Afc,neg (.inl rfl)⟩
 | p|a=>exact EHN (K:=k) (w:=w) (r:=r) hH hb Afc
 | even=>exact False.elim Afc
private theorem LI (Afc:m.Afc H G z b (m.CEB b) S) (hH:16<=H) (hb:H*b=4*t)
  (eq:G=H) (Bhp:7*H<=4*t):
  (4*t=7*H/\ -(match m with | .g=>8 | .f=>9 | _=>6)*H<=H*S)\/8*H<=4*t:=by
 have bg:7<=b:=by by_contra! h';nlinarith only[hb,h',hH,Bhp]
 rcases eq_or_lt_of_le bg with b7|b8
 .have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
  refine .inl ⟨by rw[<-b7] at hb;omega,?_⟩
  have val: -(match m with | .g=>8 | .f=>9 | _=>6)<=S:=by
   cases m with
   | g=>
    change FifthJet.ABt.un2 _ _ _ _ _ at Afc
    exact (Afc.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   | f=>
    change FifthJet.ABt.utW _ _ _ _ _ at Afc
    exact (Afc.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   | p=>exact (show Info ALz.p.spec _ _ _ _ _ from Afc).m7 hp bg
   | a=>exact (show Info ALz.a.spec _ _ _ _ _ from Afc).m7 hp bg
   | even=>exact False.elim Afc
  exact (mul_le_mul_of_nonneg_right val (show 0<=H by omega)).trans_eq (mul_comm _ _)
 exact .inr (by nlinarith only[hb,hH,show 8<=b by omega])
theorem ALz.Afc.main (Afc:m.Afc H G z b (m.CEB b) S)
  (hH:16<=H) (hb:H*b=4*t) (mg:1<=G/H) (ht:0<=t)
  (hL0:b%2=0->0<=L) (SX:4∣b-> -1<=h) (mZ:G=H->0<b→b%4=1->0<=h):
  m.main H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 SX
 have bt:0<=b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have z0:m.CEB b=0:=by cases m<;>simp[ALz.CEB,min_eq_left bt]
 obtain ⟨_,lp⟩:=(show m.Afc H G z b 0 S from z0 ▸ Afc).info mg bt le_rfl
 refine ⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>Cp0 hH hb ht hL0 SX (mZ e) lp e,
  by cases m<;>exact LI Afc hH hb⟩
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
theorem u4U (hz:H∣z) (hb:H*b=4*(z+k-r+w)):H∣4*(k-r+w):=by
 obtain ⟨s,rfl⟩:=hz
 exact ⟨b-4*s,by linarith only[hb]⟩
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open MY ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def MY.Ka.offset (d:Ka):ℤ:=if d.a<0 then 1 else 0
def MY.Ka.AGx (d:Ka) (n:lI)
  (db dt δ b v i p c L xT yT:ℤ):ℤ:=
 d.val (n.tE-2*db-dt) (2*n.Xq+n.RE-db-dt-δ)
  n.RE (n.Np-n.W4+db-δ) (n.leading-n.leading%2-d.offset*dt) n.Np
  c b v i p (2*δ) n.kU L xT yT (if 0<n.Np then n.RE else 0)
theorem MY.Ka.lift {n:lI} {d:Ka}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.X7 (n.tE-2*db-dt) (2*n.Xq+n.RE-db-dt-δ+δ%2)
  n.RE (n.Np-n.W4+db-δ+δ%2) a n.Np
  c b v i p (2*δ) (δ%2) n.kU L xT yT (if 0<n.Np then n.RE else 0)):
  0<=d.AGx n db dt δ b v i p c L xT yT:=by
 unfold Ka.AGx
 rw[Ka.X7,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Ka.val at pr ⊢
 unfold Ka.offset
 split
 .rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 .rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
namespace MY
def ubq:FifthJet.ABt ->Spec
 | .WV=>Cxp
 | .aux=>DPf
 | .skip=>C6M
def ujE:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,false,0,0⟩
def urn (mode:FifthJet.Branch):Spec:=
 match mode with
 | .e=>FJz
 | .d=>Etj
 | .z=>ujE
def JiR (mode:FifthJet.Branch) (H t z V:ℤ):Prop:=
 mode=.d ->z=0 ->(4*t= -H ->2*H<=V)/\ (4*t= -2*H ->4*H<=V)
def FHI (mode:FifthJet.Branch) (H G L:ℤ):Prop:=
 mode=.z ->G=H ->(0<=L ->2*H<=L)/\(4*H<=L ->6*H<=L)
structure Igh (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C S:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->ALz.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.X7 k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 X4:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  ALz.g.X4 H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH ALz.g.spec G H a r w i L xT yT ->BHH (ubq sel) G H a r w i L xT yW ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp ->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->ALz.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).ADd*H<=yW) ->(G=H ->Main (ubq sel) H (k-r+w) L xT yW) ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
theorem IB3 {mode:FifthJet.Branch} {m b ν l y z:ℤ}
 (h:FifthJet.Local mode m b ν l y) (p:0<z->0<=y):
 Info (urn mode) m b ν y z:=by
 cases mode
 .exact O84 h p
 .exact O8g h p
 .have hy:y=0:=h.1
  subst y
  constructor<;>simp [urn,ujE]
theorem MpV {mode:FifthJet.Branch} {m b ν y z:ℤ}
 (h:Info (urn mode) m b ν y z):Info (urn mode) m b 0 y z:=by
 refine ⟨h.floor,h.mult,h.plain,h.Qw,h.left,h.right,?_,?_,?_,h.m0,h.m1,h.m2,h.m3,h.m4,h.m5,h.m6,h.m7,h.pos,?_,?_⟩
 all_goals intros;omega
theorem LXZ {mode:FifthJet.Branch} {H G b ν L J:ℤ}
 (hp:16<=H) (oI:FifthJet.Local mode (G/H) b ν (L/H) J):FHI mode H G L:=by
 intro hm eq
 subst mode G
 have ho:0<H:=by omega
 have e:=oI.2 (Int.ediv_self ho.ne')
 constructor
 .intro h
  have a:=e.1 (Int.ediv_nonneg h ho.le)
  exact (Int.le_ediv_iff_mul_le ho).mp a
 .intro h
  have a:=e.2 ((Int.le_ediv_iff_mul_le ho).mpr h)
  exact (Int.le_ediv_iff_mul_le ho).mp a
theorem MpW {mode:FifthJet.Branch} {H b t z V:ℤ} (hp:16<=H) (hb:H*b=4*(z+t))
  (inf:Info (urn mode) (0/H) b 0 V z)
  (div:mode=.d ->z=0 ->(V+2*b)%8=0):JiR mode H t z (H*V):=by
 intro d e
 have lo:=inf.floor
 have md:=div d e
 rw[d] at lo
 simp only[urn,Etj] at lo
 rw[e,zero_add] at hb
 have ne:H≠0:=by omega
 constructor
 .intro q
  have bb:b= -1:=mul_left_cancel₀ ne (by rw[hb,q,mul_neg_one])
  rw[mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by omega) (by omega)
 .intro q
  have bb:b= -2:=mul_left_cancel₀ ne (by rw[hb,q];ring)
  rw[mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by omega) (by omega)
structure CWY (m:ALz) (P:ℤ) (d:Ka):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->m.zero H (k-r+w) z L xT yT ->
  0<=d.X7 k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0
 X4:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.X4 H (k-r+w) G a k r w i xT yT ->
  0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH m.spec G H a r w i L xT yT ->0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->m.main H (k-r+w) G L xT yT ->
  0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
def urj:Spec:=⟨-2,0,-2,-2,-2,-2,0,3,-2,-2,-2,-2,-1,1,-2,-2,-2,false,0,0⟩
theorem M6d {m b ν V z:ℤ} (h:FifthJet.ABt.D1k m b ν V):
    Info urj m b ν V z:=by
 refine ⟨?_,fun _ _=>h.1,h.2.1,?_,fun _ _=>h.1,fun _ _=>h.1,fun _ _ _=>h.1,
   fun a c g=>((h.2.2 a).2.2 c).1 g,fun a c g=>((h.2.2 a).2.2 c).2 g,
   fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,
   fun a=>(h.2.2 a).1,fun a=>(h.2.2 a).2.1,fun _ _=>⟨h.1,rfl⟩,
   fun _ _=>h.1,Or.inl rfl,?_,fun a c g=>((h.2.2 a).2.2 c).1 (by omega)⟩
 .simpa [urj] using h.1
 .intro _ _;simpa [urj] using h.1
 .intro _ _ _;simpa [urj] using h.1
theorem S7d {m b ν V z:ℤ} (h:FifthJet.ABt.D1k m b ν V):
    Info urj m b 0 V z:=by
 apply M6d (show FifthJet.ABt.D1k m b 0 V from ?_)
 refine ⟨h.1,h.2.1,fun a=>⟨(h.2.2 a).1,(h.2.2 a).2.1,?_⟩⟩
 intro _
 constructor<;>intro g<;>omega
structure Ibg (DZj:Spec) (mode:FifthJet.Branch) (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->ALz.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero DZj H (k-r+w) z L xT yJ ->JiR mode H (k-r+w) z yJ ->
  0<=d.X7 k r e w a 0 c b v i p T u z L xT yT 0+C*yW+E*yJ
 X4:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  ALz.g.X4 H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  DZj.low*H<=yJ ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH ALz.g.spec G H a r w i L xT yT ->BHH (ubq sel) G H a r w i L xT yW ->
  BHH DZj G H a r w i L xT yJ ->FHI mode H G L ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->ALz.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).ADd*H<=yW) ->(G=H ->Main (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->DZj.ADd*H<=yJ) ->(G=H ->Main DZj H (k-r+w) L xT yJ) ->FHI mode H G L ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
abbrev Rgs (mode:FifthJet.Branch):=Ibg (urn mode) mode
abbrev Ctv:=Ibg urj .e
structure ARb (mode:FifthJet.Branch) (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->ALz.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero (urn mode) H (k-r+w) z L xT yJ ->JiR mode H (k-r+w) z yJ ->H∣z ->
  (sel=.WV ->z=0 ->4*(k-r+w)= -2*H -> -4*H<=yW) ->
  0<=d.X7 k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0+C*yW+E*yJ
 X4:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  ALz.g.X4 H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  (urn mode).low*H<=yJ ->
  0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH ALz.g.spec G H a r w i L xT yT ->BHH (ubq sel) G H a r w i L xT yW ->
  BHH (urn mode) G H a r w i L xT yJ ->FHI mode H G L ->
  0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->ALz.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).ADd*H<=yW) ->(G=H ->Main (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->(urn mode).ADd*H<=yJ) ->(G=H ->Main (urn mode) H (k-r+w) L xT yJ) ->FHI mode H G L ->
  (sel=.WV ->mode=.d ->G=H ->4*(k-r+w)=3*H -> -3*H<=yW) ->
  0<=d.X7 k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
structure ANP (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  Ccs k r e w v i ->ALz.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.X7 k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 X4:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  H<=G ->i+v<=e ->w<=r ->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  ALz.g.X4 H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW
 Wu:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->
  H<=G ->i+v<=e ->k=r-w ->3*w<=2*r+3*i-4*v ->(v=1 ->2<=r) ->0<=L -> -H<=xT ->
  BHH ALz.g.spec G H a r w i L xT yT ->BHH (ubq sel) G H a r w i L xT yW ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT ->ubJ P H ->H∣4*(k-r+w) ->
  B1H k r e w a H G b v i ->ALz.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).ADd*H<=yW) ->(G=H ->Main (ubq sel) H (k-r+w) L xT yW) ->
  (P=2048->H<=2048\/4096<=H) ->
  0<=d.X7 k r e w a G c b v i p T u z L xT yT e+C*yW
end MY
theorem MY.u0R {sel:FifthJet.ABt} {m b ν y z:ℤ}
 (h:FifthJet.ABt.upE sel m b ν y)
 (hp:sel=.WV ->m=0 ->0<z ->min 0 b<=y):
 Info (ubq sel) m b ν y z:=by
 cases sel
 .exact FnY h (hp rfl)
 .exact HWl h
 .exact Dm9 h
theorem MY.Ka.uAF6 {n:lI} {d:Ka}
  {db dt δ b v i p c L xT yT a add:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.X7 (n.tE-2*db-dt) (2*n.Xq+n.RE-db-dt-δ+δ%2)
  n.RE (n.Np-n.W4+db-δ+δ%2) a n.Np
  c b v i p (2*δ) (δ%2) n.kU L xT yT (if 0<n.Np then n.RE else 0)+add):
  0<=d.AGx n db dt δ b v i p c L xT yT+add:=by
 unfold Ka.AGx
 rw[Ka.X7,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold Ka.val at pr ⊢
 unfold Ka.offset
 split
 .rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 .rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
theorem ukf.uCTW {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (hn:0<n.Np ->
   n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)<0 ->
   n.leading+2*n.Np<=n.tE+2*(n.Np-n.W4) \/
   n.Np+n.AOs-n.ABa<=
    n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4))
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ} {sel:FifthJet.ABt} {C W:ℤ}
  (hH:16<=H) (YF:16∣H) (pwr:H<=2048\/4096<=H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:ALz.g.Afc H n.Np n.kU b (ALz.g.CEB b) S)
  (Qw:n.Np=0 ->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.Np/H) b 0 W n.kU)
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\ALz.g.Afc H n.Np n.kU b ν S/\
    Info (ubq sel) (n.Np/H) b ν W n.kU)
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:ANP sel P d C):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c L (H*h) (H*S)+C*(H*W):=by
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
 change 0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change ALz.g.Afc H G _ _ _ _ at Afc
  change Info _ (G/H) _ _ _ _ at aux
  rw[gz] at fr Afc aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun _=>Qw gz)) (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) aux)
 have hg:H<=G:=OD ge hH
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
   0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h) (H*S) e+C*(H*W):=by
  intro up ca
  refine valid.X4 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (Afc.X4 hH ht mg mZ ?_) (EHN hH ht aux)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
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
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ Wu) ps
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
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4) (CG4 hH AQT hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
  ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) aux eq) (fun _=>pwr)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
open ucl (uhd)
theorem ukf.uCTX {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (hn:0<n.Np ->
   n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)<0 ->
   n.leading+2*n.Np<=n.tE+2*(n.Np-n.W4) \/
   n.Np+n.AOs-n.ABa<=
    n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4))
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ} {sel:FifthJet.ABt} {C W:ℤ}
  (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:ALz.g.Afc H n.Np n.kU b (ALz.g.CEB b) S)
  (Qw:n.Np=0 ->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.Np/H) b 0 W n.kU)
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\ALz.g.Afc H n.Np n.kU b ν S/\
    Info (ubq sel) (n.Np/H) b ν W n.kU)
  {P:ℤ} {d:Ka} {u73:ℤ} (db0:0<=db) (dt0:0<=dt) (ds0:0<=δ) (OA:ubJ P H) (valid:Igh sel P d C u73):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c L (H*h) (H*S)+C*(H*W)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.Xq+n.RE) (n.Np-n.W4) n.Np:=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn AOE
 rw[add_assoc]
 apply Ka.uAF6 ll le
 rw[<-add_assoc]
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
  (H*S) (if 0<G then e else 0)+C*(H*W)+u73*sp
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change ALz.g.Afc H G _ _ _ _ at Afc
  change Info _ (G/H) _ _ _ _ at aux
  have sz:sp=0:=by unfold sp uhd;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr Afc aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun _=>Qw gz)) (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) aux)
 have hg:H<=G:=OD ge hH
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
   0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h) (H*S) e+C*(H*W)+u73*uhd kind.lowAllowance kind.threeCredit (2*n.Xq+n.RE) (n.Np-n.W4) n.Np:=by
  intro up ca
  refine valid.X4 sp0 sp1 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (Afc.X4 hH ht mg mZ ?_) (EHN hH ht aux)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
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
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ Wu) ps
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
   (CG4 hH AQT hs info zero np mx ll xx xx4) (CG4 hH AQT hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main sp0 sp1 fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
  ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) aux eq)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
theorem ukf.uA32 {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (hn:0<n.Np ->
   n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)<0 ->
   n.leading+2*n.Np<=n.tE+2*(n.Np-n.W4) \/
   n.Np+n.AOs-n.ABa<=
    n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4))
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ} {sel:FifthJet.ABt} {C W E J:ℤ} {mode:FifthJet.Branch} {DZj:Spec}
  (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:ALz.g.Afc H n.Np n.kU b (ALz.g.CEB b) S)
  (Qw:n.Np=0 ->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.Np/H) b 0 W n.kU)
  (MDm:mode=.d->DZj=urn mode) (L5:DZj.penalty=0)
  (oI:Info DZj (n.Np/H) b 0 J n.kU)
  (je:mode=.d ->n.Np=0 ->n.kU=0 ->(J+2*b)%8=0)
  (jL:FHI mode H n.Np L)
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\ALz.g.Afc H n.Np n.kU b ν S/\
    Info (ubq sel) (n.Np/H) b ν W n.kU/\
    Info DZj (n.Np/H) b ν J n.kU)
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:Ibg DZj mode sel P d C E):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn AOE
 rw[add_assoc]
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
 rw[<-add_assoc]
 change 0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change ALz.g.Afc H G _ _ _ _ at Afc
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at oI
  rw[gz] at fr Afc aux oI ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun _=>Qw gz)) (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) aux)
   (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) oI)
   (by
    by_cases ed:mode=.d
    .rw [MDm ed] at oI
     exact MpW hH (by linarith only[bet]) oI (fun hm=>je hm gz)
    exact fun hx=>(ed hx).elim)
 have hg:H<=G:=OD ge hH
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
   0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) n.kU L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.X4 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (Afc.X4 hH ht mg mZ ?_) (EHN hH ht aux) (by
    have v:=EHN hH ht oI
    simpa only [L5,zero_mul,add_zero] using v)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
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
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,DUI⟩:=nq (eq1.symm ▸ Wu) ps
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
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4) (CG4 hH AQT hs aux1 zero np mx ll xx xx4)
   (CG4 hH AQT hs DUI zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
  ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) aux eq) ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) oI eq) jL
 all_goals
  intro ge
  have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
 nlinarith only[oI.mult mt bt,hH]
theorem ukf.uCTV {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (hn:0<n.Np ->
   n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)<0 ->
   n.leading+2*n.Np<=n.tE+2*(n.Np-n.W4) \/
   n.Np+n.AOs-n.ABa<=
    n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4))
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H b L h c S:ℤ} {sel:FifthJet.ABt} {C W E J:ℤ} {mode:FifthJet.Branch}
  (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np) (Ab2:H∣n.kU)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (hb:H*b=4*(n.kU+n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  (hL: -H<=L) (hL0:b%2=0->0<=L) (hh: -2<=h) (Tj:n.Np=0->4∣b->0<=h)
  (SX:4∣b-> -1<=h) (mZ:n.Np=H->0<b→b%4=1->0<=h)
  (Afc:ALz.g.Afc H n.Np n.kU b (ALz.g.CEB b) S)
  (Qw:n.Np=0 ->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.Np/H) b 0 W n.kU)
  (oI:Info (urn mode) (n.Np/H) b 0 J n.kU)
  (je:mode=.d ->n.Np=0 ->n.kU=0 ->(J+2*b)%8=0)
  (K8:sel=.WV ->n.Np=0 ->n.kU=0 ->b= -2 -> -4<=W)
  (K7:sel=.WV ->mode=.d ->n.Np=H ->b=3 -> -3<=W)
  (jL:FHI mode H n.Np L)
  (A8T:0<n.Np ->
   0<n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE) ->
   0<n.Np+n.AOs-n.ABa ->
   b=0/\∃ν:ℤ,0<ν/\
    4*min (n.leading+2*n.Np-(n.Np-n.W4)-(2*n.Xq+n.RE))
     (n.Np+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\ALz.g.Afc H n.Np n.kU b ν S/\
    Info (ubq sel) (n.Np/H) b ν W n.kU/\
    Info (urn mode) (n.Np/H) b ν J n.kU)
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:ARb mode sel P d C E):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance (O7+25*max (2*δ-2) 0) c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain ⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn AOE
 rw[add_assoc]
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
 rw[<-add_assoc]
 change 0<=d.X7 k r e w a G c bc v i (O7+25*max (2*δ-2) 0) (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change ALz.g.Afc H G _ _ _ _ at Afc
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at oI
  rw[gz] at fr Afc aux oI ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun _=>Qw gz)) (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) aux)
   (DnE _ hH zn Ab2 (by linarith only[bet]) hL0 (Tj gz) (Qw gz) oI)
   (MpW hH (by linarith only[bet]) oI (fun hm=>je hm gz)) Ab2 (by
    intro ps B6l b73
    have g73:b= -2:=by
     apply mul_left_cancel₀ (show H≠0 by omega)
     linarith only[bet,B6l,b73]
    have K2:=K8 ps gz B6l g73
    nlinarith only[K2,hH])
 have hg:H<=G:=OD ge hH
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
   0<=d.X7 k r e w a G c bc v i (O7+25*max (2*δ-2) 0) (2*δ) (δ%2) n.kU L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.X4 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (Afc.X4 hH ht mg mZ ?_) (EHN hH ht aux) (by
    have v:=EHN hH ht oI
    cases mode<;>simp only [urn,FJz,Etj,ujE,zero_mul,add_zero] at v ⊢<;>exact v)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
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
  obtain ⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,DUI⟩:=nq (eq1.symm ▸ Wu) ps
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
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4) (CG4 hH AQT hs aux1 zero np mx ll xx xx4)
   (CG4 hH AQT hs DUI zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 refine valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
  ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) aux eq) ?_ (fun eq=>Cp0 hH ht ht0 hL0 SX (mZ eq) oI eq) jL (by
    intro ps md gh b73
    have g73:b=3:=by
     apply mul_left_cancel₀ (show H≠0 by omega)
     linarith only[ht,b73]
    have K2:=K7 ps md gh g73
    nlinarith only[K2,hH])
 all_goals
  intro ge
  have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
 nlinarith only[oI.mult mt bt,hH]
theorem ukf.utj {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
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
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:vG m P d):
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
  change m.Afc H G _ _ _ _ at Afc
  rw[gz] at fr Afc ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun pm=>Qw pm gz))
 have hg:H<=G:=OD ge hH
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
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
theorem ukf.uA30 {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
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
  {P:ℤ} {d:Ka} (OA:ubJ P H) (valid:CWY m P d):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance (O7+25*max (2*δ-2) 0) c L (H*h) (H*S):=by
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
 change 0<=d.X7 k r e w a G c bc v i (O7+25*max (2*δ-2) 0) (2*δ) (δ%2) n.kU L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  change m.Afc H G _ _ _ _ at Afc
  rw[gz] at fr Afc ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr OA hd st (Afc.zero hH zn Ab2 (by linarith only[bet])
   hL0 (Tj gz) (fun pm=>Qw pm gz))
 have hg:H<=G:=OD ge hH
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
   0<=d.X7 k r e w a G c bc v i (O7+25*max (2*δ-2) 0) (2*δ) (δ%2) n.kU L (H*h) (H*S) e:=by
  intro up ca
  refine valid.X4 fr OA hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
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
  exact valid.Wu fr OA hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (CG4 hH AQT hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 .exact X4 wr (Or.inr (OC Wu))
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt Wu))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear * - hk il vn wr
  omega
 exact valid.main fr OA hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (Afc.main hH ht mg ht0 hL0 SX mZ)
private theorem Kj {a h o y g G p m K w r:ℤ}
  (s:uuC 0 a h o y g G 0 p m K w r)
  (src:0<g ->y=0) (gp:0<G) (hw:r<w)
  (we:w=2*G+a-r) (up:w<=2*r) (hi:4*G+4*r<5*w):a%4=0:=by
 have pg:p<G:=by
  by_contra! ge
  exact (not_le.mpr hw) (s.DFc gp ge).2
 have gg:=(s.AFX gp).1 pg
 have ur:=s.KX
 have sh:=s.shift
 have he:=s.mid
 have mp:=s.GYw
 have par:=s.AE6
 have me:=s.factor
 have yo:=s.org
 have gn:=s.num
 have bound:w<=m:=by lia
 have zero:h=0:=by
  by_contra ne
  have AD1:4*((max 0 (o+2*g-(m+1)/2-h-0)+1)/2)<=2*r-w:=by lia
  lia
 have LP:0<g:=by lia
 have zy:=src LP
 lia
theorem ukf.even53 {db dt δ bc O7:ℤ} {kind:ZR} {n:lI}
  (mv:ukf db dt δ kind n) (pr:AIk kind n)
  (bc0:0<=bc) (bci:bc<=kind.lowAllowance) (bcz:kind=.zero ->bc=0)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (pn:0<=O7) (AOE:up7 kind n db dt O7)
  {H c:ℤ} (hH:16<=H) (YF:16∣H)
  (AQT:H∣n.Np)
  (hc:c=n.Np-H*((n.Np/H)%2))
  (km:H∣2*(n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4)))
  {P:ℤ} {d:Ka} (dz:d.z=0) (OA:ubJ P H) (valid:ALa P d)
  (src:0<n.Np ->n.RE=0 ->0<n.Ajb ->n.AUI=0):
  0<=d.AGx n db dt δ bc kind.threeCredit kind.lowAllowance O7 c 0 0 0:=by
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
 have hd:H∣2*(k-r+w):=by rw[kt];exact km
 obtain ⟨cn,BVB,_⟩:=unj H G c hH pr.Awx AQT hc
 have fr:uba k r e w a H G c bc v i O7 (2*δ) (δ%2) 0 0 0:=
  pl.frame hH YF AQT hc cn bc0 bci le_rfl (by omega) (by omega) lim
 suffices vv:0<=d.X7 k r e w a G c bc v i O7 (2*δ) (δ%2) 0 0 0 0
   (if 0<G then e else 0) by
  simpa only [Ka.X7,Ka.val,dz,zero_mul] using vv
 rcases BVB with gz|ge
 .change G=0 at gz
  have st:=pl.zero gz
  rw[gz] at fr ⊢
  rw[ite_eq_right (lt_irrefl _)]
  apply valid.zero fr OA hd st
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<= -H
  obtain ⟨s,hs⟩:=hd
  rcases (show s=0\/1<=s\/s<= -1 by omega) with hr|hr|hr
  .left;rw[hr,mul_zero] at hs;lia
  .right;left;nlinarith only[hs,hr,hH]
  right;right;nlinarith only[hs,hr,hH]
 have hg:H<=G:=by clear * - ge hH;lia
 have gp:0<G:=by lia
 have ie:i+v<=e:=(pl.pos gp).1
 rw[ite_eq_left gp]
 by_cases up:w<=r+i
 .exact valid.small fr OA hd hg ie up
 have hw:r<w:=by have t:0<= i:=pl.low.1;clear * - up t;lia
 obtain ⟨wq,w2,w5⟩:=pl.AY9 (hH.trans hg) hw (.inr (lt_of_not_ge up))
 have A5B:i=0 ->e=0 ->2*δ=0 ->4*G+4*r<5*w ->a%4=0:=by
  intro il yl tl hi
  have d0:δ=0:=by lia
  have free:db=0/\dt=0:=by
   rcases mv with mv|⟨_,_,raw⟩|⟨_,_,_,_,raw⟩
   .exact ⟨mv.1,mv.2.1⟩
   .exact (absurd raw.noG (ne_of_gt gp))
   .have:=raw.pos;lia
  have aa:=(eq gp).2
  have vn:0<=v:=pl.low.2.1
  have LR:w<=2*r:=by clear * - w2 vn il;lia
  have hh:=GAN pr
  change kind.lowAllowance=0 at il
  change n.RE=0 at yl
  rw[il,yl] at hh
  have a0:a=n.leading:=by clear * - aa free d0;lia
  rw[a0]
  apply Kj hh (src gp yl) gp
  all_goals
   clear * - free d0 yl a0 hi hw LR wq
   dsimp only[G,w,r] at*
   lia
 exact valid.main fr OA hd ⟨⟨hg,ie,hw,wq,w2,w5⟩,A5B⟩
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure ACL (P:ℤ) (z y j c x:ℚ):Prop where
 HaQ:P=32->y<=4*z+8064 \/4*z+8320<=y \/y=4*z+8192
 Iii:P=16->y<=17247 \/576*j<=2097152+265*y
 It1:P=128->y<=4*z+256 \/y<=3584 \/(y<=5632/\ 4096<=y) \/6144<=y
 HSN:P=32->y<=16384 \/28672<=y \/64*j<=262144+17*y \/(y=4*z+16384/\ 1152*j<=7340032+173*y) \/(23296<=y/\ 7*j<=49151+y) \/(y=4*z+16384/\ j+15360<=y) \/(y=4*z+24576/\ 9*j<=73727+y) \/(y=4*z+8192/\ y<=23167/\ 1408*j<=10260480+183*y) \/(y=4*z+8192/\ 23168<=y/\ 1152*j<=8241152+164*y)
 Cw4:P=32->y<=16384 \/28672<=y \/64*j<=262144+17*y \/4*z+8192<=y
 HTh:P=128->y<=6144 \/8192<=y \/2*j+2480<=y
 HSa:P=1024->6144<=y \/(j<=267/\ c<=0)
 Ha5:P=32->y<=18688 \/23936<=y \/64*j<=262144+17*y \/1152*j<=8388608+164*y
 LFq:P=64->4*z+16384<=y\/1408*j<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*j<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 OUE:P=32->4*z+4096<=y\/704*j<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*j<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 ORz:P=256->(z=0\/1536<y\/j<=148)
 LFO:P=256->(z=0\/2560<y\/1023*j<=30783+93*y)
 OR3:P=256->(z=0\/3584<y\/1023*j<=30783+108*y)
 LFP:P=256->(z=0\/4608<y\/1023*j<=30783+123*y)
 zn:0<=z
 AyG:2048<=P->2048*j<=524288+z
 AWJ:512<=P->512*j<=524288+z
 Azf:256<=P->256*j<=524288+z
 ABP:128<=P->128*j<=524288+z
 FHa:P=32->y<=5504 \/7424<y \/(5568<=y/\640*j<=2097152+261*y)
 EV5:P=32->y<=7040 \/32768<=y \/(20*j<=11*y/\ (y<=15744 \/128*j<=24576+65*y))
 TGd:P=64->y<=9344 \/32768<=y \/25*j<=13*y
 FnR:P=64->2304<y \/2*j<=y+8 \/(768<=y/\ 256*j<=8768+129*y)
 HXP:P=64->y<=2304 \/32768<=y \/(20*j<=11*y/\ (y<=9344 \/25*j<=13*y)/\ 2432<=y/\ 256*j<=9258+132*y)
 IcV:P=64->(y<=2304 \/512*j<=18237+257*y)/\ (z<=1280 \/1344<=z)
 HTI:P=32->y<=7040 \/(256*j<=36793+129*y/\ (y<=12288 \/256*j<=33826+129*y))
 LqN:P=32->18624<=y->19200<=y \/3*j<=16834+y
 mn:4*z+2*P<=y
 Kw:j<=y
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
 BKU:P=128->
  (y=256/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=512/\j<=278/\z=0/\c<=0) \/
  (y=768/\j<=278) \/
  (1024<=y/\y<=3840/\2*j+160<=y) \/
  (4096<=y/\y<=6144/\2*j+z<=y+120/\z<=1408) \/
  (6400<=y)
 Ctp:P=256->
  (y=512/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=1024/\j<=64/\z=0/\c<=0) \/
  (y=1536/\j<=172) \/
  (2048<=y/\y<=2560/\j<=266) \/
  (3072<=y/\y<=3584/\j<=698) \/
  (4096<=y/\y<=4608/\j<=698) \/
  (5120<=y)
 CZx:P=512->
  (y=1024/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=2048/\j<=128/\z=0/\c<=0) \/
  (y=3072/\j<=205) \/
  (y=4096/\2*j+z<=2048/\z<=512) \/
  (5120<=y)
 DcC:P=1024->
  (y=2048/\j<=1/\z=0/\c<=0/\x<=0) \/
  (4096<=y)
 EXF:P=16->(32767<=y \/320*j<=2097152+133*y/\ (y<=17248 \/576*j<=2097152+265*y))/\ (13520<=y \/448*j<=2097152+199*y)
 GWq:P=16->31000<=y \/320*j<=2097152+133*y/\ (y<=12032 \/576*j<=2097152+265*y)
 Epr:P=32->y=2048->z=0->j<=1800\/c<=0
 Dth:P=32->y<=1408 \/7104<=y \/(y=2048/\ z=0) \/128*j<=17408+68*y
 Fl5:P=32->y<=2432 \/7040<y \/(2496<=y/\ y<=7040/\ 4*j<=3*y)
 IbS:P=2048→c<=0 \/10240<=y
 Iby:P=64->y<=3072 \/(y<=9344/\ 256*j<=9258+132*y) \/(9472<=y/\ 255*j<=12867+128*y) \/14336<=y
 unp:P=128->y<=512 \/(y=768/\z=128/\j<=161) \/(y=1024/\z<=128/\j<=210) \/(y=1280/\z=256/\j<=249) \/(y=1536/\z<=256/\j<=316) \/(y=1792/\z=384/\j<=350) \/(y=2048/\z<=384/\j<=550/\4*j+z<=2200) \/(2304<=y/\2*j+1370<=y/\(y<=3840\/2*j+1460<=y)) \/7936<=y
 GTm:P=128->y<=6144 \/8192<=y \/(6400<=y/\ 2*j+2000<=y)
 CWP:P=128->(y=512->j<=64)/\ (y<=768 \/4096<=y \/512*j<=28735+148*y \/(z=0/\ ((y=1536/\j<=532) \/(y=2048/\j<=834) \/(y=2560/\j<=560) \/(y=3072/\j<=1048) \/(y=3584/\j<=596))))/\ (y<=3840 \/5*j<=2*y+400 \/8704<=y)
 CWc:P=64->2*c+128<=y/\ 4*x+384<=3*y
 CLy:P=32->2*c+64<=y/\ 4*x+192<=3*y
 AKC:0<P->2*c+2*P<=y
 GTB:P=256->y<=5120->z=0 \/1024*j<=30783+139*y
 OXh:P=128->y=1024→c<=256
 GUX:P=2048->(y=4096/\z=0/\c<=0/\j<=1) \/(8192<=y/\c<=0) \/10240<=y
 FlL:P=32->y<=20928 \/32768<=y \/(7552*j<=2097152+3771*y/\ (25088<=y \/640*j<=4194304+138*y))
 Iau:P=16->36000<=y \/320*j<=2097152+133*y/\ (y<=17248 \/576*j<=2097152+265*y)
 EsA:P=64->((y<=9856 \/17280<=y \/(5*j<=17054+y/\ 1280*j<=4194304+266*y))/\
  (y<=12416 \/14976<=y \/8*j<=17312+2*y \/((y=4*z+2048 \/y=4*z+4096)/\ 7*j<=25794+y) \/y=4*z+8192))/\
  (3840*j<=6291456+813*y \/(y=4*z+4096/\ (y=4096 \/8192<=y/\ (3072*j<=4194304+786*y \/29184<=y))) \/(4*z+8192<=y/\ (2816*j<=4194304+790*y \/17408<=y)))/\
  (5888*j<=4194304+1838*y \/y<=2048 \/(y=4*z+2048/\ (6400<=y \/(y=6144/\ j<=2790))) \/(y=4*z+4096/\ (y<=5376 \/5632<=y)) \/(4352+4*z<=y/\ (3840*j<=6291456+813*y \/16384+4*z<=y \/
   (y=4*z+8192/\ (y<=9216 \/15872<=y \/2816*j+105984<=4194304+790*y)))))
 BmI:P=64->3*j<=4550+y
 FG8:P=128->y<=6144 \/512*j<=28735+176*y \/8448<=y
 EHT:P=128->y<=4608 \/12032<=y \/1000*j<=899376+246*y-276*z \/(10240<=y/\ 4*z+4096<=y)
 LWY:P=64->y<=3072\/9472<=y\/65280*j<=2097152+32868*y
 Ikw:P=64->y<=8192\/9984<=y\/4*j<=8496+y
 LWZ:P=64->y<=8192\/12288<=y\/4*j<=8656+y
 Oyx:P=64->y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192)
 LWa:P=32->y<=8832\/15808<=y\/128*j<=18946+67*y
 Ikx:P=32->y<=9472\/32768<=y\/7552*j<=2097152+3771*y
 LWb:P=32->y<=20544\/25472<=y\/640*j<=4194304+138*y
 Iky:P=64->y<=8192\/12288<=y\/128*j<=262144+33*y
 Oyy:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192))
 Ikz:P=32->y<=20544\/26240<=y\/640*j<=4194304+138*y
 Ih4:P=512->y<=3072\/5120<=y\/j<=267
 TGX:P=512->y<=3072\/5120<=y\/512<=z\/j<=256
 LRS:P=128->z=0\/4864<=y\/512*j<=28735+127*y
 Or9:P=128->y<=4096\/4864<=y\/512*j<=28735+127*y
 LRT:P=128->y<=4096\/5376<=y\/512*j<=28735+134*y
 Ih5:P=128->y<=4096\/5888<=y\/512*j<=28735+141*y
 Ih6:P=128->y<=4096\/6400<=y\/j<=2080
 Ih7:P=128->z=0\/6656<=y\/512*j<=28735+148*y
 LRU:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192)
 IeK:P=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*j<=10373120+183*y)\/(21120<=y/\100*j<=245000+37*y)\/(y=4*z+16384/\j<=y-15360)\/(y=4*z+1024/\896*j<=6291456+149*y)
theorem ACL.narrow64x74 {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x) (he:P=64):
 (y<=9856 \/17280<=y \/(5*j<=17054+y/\ 1280*j<=4194304+266*y))/\
  (y<=12416 \/14976<=y \/8*j<=17312+2*y \/((y=4*z+2048 \/y=4*z+4096)/\ 7*j<=25794+y) \/y=4*z+8192):=
 (LN.EsA he).1
theorem ACL.GTL {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x)
 (h:P=16):34368<=y \/320*j<=2097152+133*y/\ (y<=17248 \/576*j<=2097152+265*y):=
 (LN.Iau h).imp_left fun h=>le_trans (by norm_num:(34368:ℚ)<=36000) h
theorem ACL.JtY {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x)
 (h:P=128):y<=512 \/(y=768/\z=128/\j<=161) \/(y=1024/\z<=128/\j<=210) \/(y=1280/\z=256/\j<=249) \/(y=1536/\z<=256/\j<=316) \/(y=1792/\z=384/\j<=350) \/(y=2048/\z<=384/\j<=550) \/(2304<=y/\2*j+1370<=y/\(y<=3840\/2*j+1460<=y)) \/7936<=y:=by
 rcases LN.unp h with a|a|a|a|a|a|⟨r,t,w,_⟩|a|a
 .exact .inl a
 .exact .inr (.inl a)
 .exact .inr (.inr (.inl a))
 .exact .inr (.inr (.inr (.inl a)))
 .exact .inr (.inr (.inr (.inr (.inl a))))
 .exact .inr (.inr (.inr (.inr (.inr (.inl a)))))
 .exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,t,w⟩))))))
 .exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
 .exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))
theorem ACL.u8E {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x)
 (hh:P=32):y<=7040 \/32768<=y \/(20*j<=11*y/\ (y<=15744 \/128*j<=23082+66*y)):=by
 rcases LN.EV5 hh with low|high|⟨mj,ADd⟩
 .exact .inl low
 .exact .inr (.inl high)
 refine .inr (.inr ⟨mj,?_⟩)
 rcases ADd with small|AD1
 .exact .inl small
 by_cases small:y<=15744
 .exact .inl small
 exact .inr (by linarith only[AD1,small])
theorem ACL.uAho {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x)
 (hh:P=32):y<=7040 \/32768<=y \/20*j<=11*y:=by
 rcases LN.u8E hh with a|a|a
 .exact .inl a
 .exact .inr (.inl a)
 .exact .inr (.inr a.1)
theorem ACL.ujm {P:ℤ} {z y j c x:ℚ} (LN:ACL P z y j c x)
 (hh:P=64):y<=2304 \/32768<=y \/20*j<=11*y:=by
 rcases LN.HXP hh with a|a|a
 .exact .inl a
 .exact .inr (.inl a)
 .exact .inr (.inr a.1)
def uwV (P:ℤ):Prop:=P=32\/P=64\/P=128\/P=256\/P=512\/P=1024\/P=2048
theorem ACL.cut32 {z y j c x:ℚ} (LN:ACL 32 z y j c x):
 y<=5504 \/(5568<=y/\ 640*j<=2097152+261*y) \/20*j<=11*y \/32768<=y:=by
 rcases LN.FHa rfl with h|h|h
 .exact Or.inl h
 .right;right
  rcases LN.uAho rfl with a|a|a
  .exfalso;linarith only[h,a]
  .exact Or.inr a
  .exact Or.inl a
 .exact Or.inr (.inl h)
theorem IAz (j:ℕ) (H:ℤ) (eq:H=((2^j:ℕ):ℤ)) (lo:32<=H):
  uwV (min H 2048)/\ubJ (min H 2048) H/\min H 2048<=H:=by
 refine ⟨?_,?_,min_le_left _ _⟩
 .unfold uwV
  by_cases high:11<=j
  .have a:(2:ℕ)^11<=2^j:=Nat.pow_le_pow_right (by decide) high
   omega
  have low:5<=j:=by
   by_contra h
   have a:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  have top:j<=10:=by omega
  interval_cases j<;>norm_num at eq<;>omega
 .unfold ubJ
  split<;>omega
theorem Ikn {H z y j c x:ℤ} (Aa9:ucG.FGJ H z y j) (extra:H=32->y=2048->z=0->j<=1800\/c<=0)
  (zn:0<=z) (mn:4*z+2*H<=y) (cc:4*c<=4*z+y) (xx:4*x<=8*z+y)
  (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x):
  ACL (min H 2048) z y j c x:=by
 have hle:=min_le_left H 2048
 have mb:4*z+2*min H 2048<=y:=by lia
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast zn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast mb,by exact_mod_cast Aa9.direct,
  by exact_mod_cast cc,by exact_mod_cast xx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .intro hh
  exact_mod_cast Aa9.HaQ (by omega)
 .intro hh
  exact_mod_cast Aa9.Iii (by omega)
 .intro hh
  exact_mod_cast Aa9.It1 (by omega)
 .intro hh
  exact_mod_cast (Aa9.HSN (by omega))
 .intro hh
  exact_mod_cast (Aa9.Cw4 (by omega))
 .intro hh
  exact_mod_cast (Aa9.HTh (by omega))
 .intro hh
  have eq:H=1024:=by omega
  have v:=Aa9.HSa eq
  have w:=Aa9.DcC eq
  have hc:6144<=y \/(j<=267/\ c<=0):=by
   subst H
   clear * - mn cc dz dy dc v w
   omega
  exact_mod_cast hc
 .intro hh
  exact_mod_cast (Aa9.Ha5 (by omega))
 .intro hh
  exact_mod_cast (Aa9.IcC (by omega))
 .intro hh
  exact_mod_cast (Aa9.IcB (by omega))
 .intro hh
  exact_mod_cast (Aa9.Fkg (by omega)).1
 .intro hh
  exact_mod_cast (Aa9.Fkg (by omega)).2.1
 .intro hh
  exact_mod_cast (Aa9.Fkg (by omega)).2.2.1
 .intro hh
  exact_mod_cast (Aa9.Fkg (by omega)).2.2.2
 .intro hp
  exact_mod_cast Aa9.AyG (by omega)
 .intro hp
  exact_mod_cast Aa9.AWJ (by omega)
 .intro hp
  exact_mod_cast Aa9.Azf (by omega)
 .intro hp
  exact_mod_cast Aa9.ABP (by omega)
 .intro hp
  exact_mod_cast Aa9.FHa (by omega)
 .intro hp
  exact_mod_cast Aa9.uAho (by omega)
 .intro hp
  have v:=Aa9.GSE (by omega)
  exact_mod_cast (show y<=9344 \/32768<=y \/25*j<=13*y from by omega)
 .intro hp
  exact_mod_cast Aa9.FnR (by omega)
 .intro hp
  have v:=Aa9.GSE (by omega)
  exact_mod_cast (show y<=2304 \/32768<=y \/(20*j<=11*y/\ (y<=9344 \/25*j<=13*y)/\ 2432<=y/\ 256*j<=9258+132*y) from OC v)
 .intro hp
  have eq:H=64:=by omega
  have v:=Aa9.GSE eq
  constructor
  .exact_mod_cast (show y<=2304 \/512*j<=18237+257*y from OC v)
  rw[eq] at dz
  exact_mod_cast (show z<=1280 \/1344<=z from OC dz)
 .intro hp
  have v:=Aa9.LFs (by omega)
  exact_mod_cast (show y<=7040 \/(256*j<=36793+129*y/\ (y<=12288 \/256*j<=33826+129*y)) from OC v)
 .intro hp lo
  have eq:H=32:=by lia
  exact_mod_cast Aa9.LqN eq (by exact_mod_cast lo)
 .intro hp
  have eq:H=32:=by lia
  have h:=Aa9.p32 eq
  clear * - h eq mn cc xx dz dy dc dx zn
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
 .intro hp
  have eq:H=64:=by lia
  have h:=Aa9.p64 eq
  clear * - h eq mn cc xx dz dy dc dx zn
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
 .intro hp
  have eq:H=128:=by lia
  have h:=Aa9.BKU eq
  clear * - h eq mn cc xx dz dy dc dx zn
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
 .intro hp
  have eq:H=256:=by lia
  have h:=Aa9.Ctp eq
  clear * - h eq mn cc xx dz dy dc dx zn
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
 .intro hp
  have eq:H=512:=by lia
  have h:=Aa9.CZx eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=1024/\j<=1/\z=0/\c<=0/\x<=0) \/
    (y=2048/\j<=128/\z=0/\c<=0) \/
    (y=3072/\j<=205) \/
    (y=4096/\2*j+z<=2048/\z<=512) \/
    (5120<=y):=by
   rcases h with h|h|h|h|h<;>lia
  exact_mod_cast utj
 .intro hp
  have eq:H=1024:=by lia
  have h:=Aa9.DcC eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=2048/\j<=1/\z=0/\c<=0/\x<=0) \/
    (4096<=y):=by
   rcases h with h|h<;>lia
  exact_mod_cast utj
 .intro hp
  exact_mod_cast Aa9.EXF (by omega)
 .intro hp
  exact_mod_cast Aa9.GWq (by omega)
 .intro hp
  have e:H=32:=by lia
  exact_mod_cast extra e
 .intro hp
  exact_mod_cast Aa9.Dth (by omega)
 .intro hp
  exact_mod_cast Aa9.Fl5 (by omega)
 .intro hp
  have h:2048<=H:=by lia
  have K9:c<=0 \/10240<=y:=by
   obtain le|pos:=le_or_gt c 0
   .exact .inl le
   have c0:=Int.le_of_dvd pos dc
   right
   lia
  exact_mod_cast K9
 .intro hp
  exact_mod_cast Aa9.Iby (by omega)
 .intro hp
  exact_mod_cast Aa9.JtY (by omega)
 .intro hp
  exact_mod_cast Aa9.GTm (by omega)
 .intro hp
  exact_mod_cast Aa9.CWP (by omega)
 .intro hp
  have heq:H=64:=by lia
  subst H
  have both:2*c+128<=y/\ 4*x+384<=3*y:=by
   clear * - mn cc xx dz dy dc dx
   obtain ⟨az,az0⟩:=dz
   obtain ⟨ay,ay0⟩:=dy
   obtain ⟨ac,ac0⟩:=dc
   obtain ⟨ax,ax0⟩:=dx
   lia
  exact_mod_cast both
 .intro hp
  have heq:H=32:=by lia
  subst H
  have both:2*c+64<=y/\ 4*x+192<=3*y:=by
   clear * - mn cc xx dz dy dc dx
   obtain ⟨az,az0⟩:=dz
   obtain ⟨ay,ay0⟩:=dy
   obtain ⟨ac,ac0⟩:=dc
   obtain ⟨ax,ax0⟩:=dx
   lia
  exact_mod_cast both
 .intro hp
  have L7:2*H∣y-2*c:=dvd_sub dy (dvd_mul_of_dvd_right dc _)
  have Lg:2*H<=y-2*c:=Int.le_of_dvd (by omega) L7
  exact_mod_cast (show 2*c+2*min H 2048<=y by omega)
 .intro hp lim73
  have l:y<=5120:=by exact_mod_cast lim73
  exact_mod_cast Aa9.GTB (by omega) l
 .intro hp hpY
  have hm:H=128:=by lia
  have hl:y=1024:=by exact_mod_cast hpY
  rw[hm] at dc
  obtain ⟨u,hu⟩:=dc
  exact_mod_cast (show c<=256 by omega)
 .intro hp
  have hs:2048<=H:=by lia
  have pos:c<=0 \/10240<=y:=by
   obtain h|h:=le_or_gt c 0
   .exact .inl h
   have low:=Int.le_of_dvd h dc
   right;lia
  have f:=Aa9.GUX hs
  have proof:(y=4096/\z=0/\c<=0/\j<=1) \/(8192<=y/\c<=0) \/10240<=y:=by lia
  exact_mod_cast proof
 .intro hp
  exact_mod_cast Aa9.FlL (by omega)
 .intro hp
  exact_mod_cast Aa9.GTL (by omega)
 .intro hp
  exact_mod_cast Aa9.EsA (by omega)
 .intro hp
  exact_mod_cast Aa9.BmI (by omega)
 .intro hp
  exact_mod_cast Aa9.FG8 (by omega)
 .intro hp
  exact_mod_cast Aa9.EHT (by omega)
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.HXF eq).1
  have w:y<=3072\/9472<=y\/65280*j<=2097152+32868*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.HXF eq).2.1
  have w:y<=8192\/9984<=y\/4*j<=8496+y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.HXF eq).2.2.1
  have w:y<=8192\/12288<=y\/4*j<=8656+y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.HXF eq).2.2.2
  have w:y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192):=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=32:=by lia
  have h:=(Aa9.Iig eq).1
  have w:y<=8832\/15808<=y\/128*j<=18946+67*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=32:=by lia
  have h:=(Aa9.Iig eq).2.1
  have w:y<=9472\/32768<=y\/7552*j<=2097152+3771*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=32:=by lia
  have h:=(Aa9.Iig eq).2.2
  have w:y<=20544\/25472<=y\/640*j<=4194304+138*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.LIq eq).1
  have w:y<=8192\/12288<=y\/128*j<=262144+33*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.LIq eq).2
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)):=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=32:=by lia
  have h:=(Aa9.Oi4 eq)
  have w:y<=20544\/26240<=y\/640*j<=4194304+138*y:=by
   clear * - h dy eq
   subst H
   obtain ⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=512:=by lia
  have h:=(Aa9.LHS eq).1
  have w:y<=3072\/5120<=y\/j<=267:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=512:=by lia
  have h:=(Aa9.LHS eq).2
  have w:y<=3072\/5120<=y\/512<=z\/j<=256:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).1
  have w:z=0\/4864<=y\/512*j<=28735+127*y:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).2.1
  have w:y<=4096\/4864<=y\/512*j<=28735+127*y:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).2.2.1
  have w:y<=4096\/5376<=y\/512*j<=28735+134*y:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).2.2.2.1
  have w:y<=4096\/5888<=y\/512*j<=28735+141*y:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).2.2.2.2.1
  have w:y<=4096\/6400<=y\/j<=2080:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=128:=by lia
  have h:=(Aa9.FDx eq).2.2.2.2.2
  have w:z=0\/6656<=y\/512*j<=28735+148*y:=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=64:=by lia
  have h:=(Aa9.Oi6 eq)
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192):=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 .intro hp
  have eq:H=32:=by lia
  have h:=Aa9.Oi5 eq
  have w:y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*j<=10373120+183*y)\/(21120<=y/\100*j<=245000+37*y)\/(y=4*z+16384/\j<=y-15360)\/(y=4*z+1024/\896*j<=6291456+149*y):=by
   clear * - h dy dz eq
   subst H
   obtain ⟨d,dd⟩:=dy
   obtain ⟨b,db⟩:=dz
   omega
  exact_mod_cast w
end ProximityPrize.SubmissionBinaryLower.ube.MY
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem IDs (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (bn:D.gj 1≠0) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (j:ℕ) (J e:K[X]) (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j)) (ON:Finset L):
  let H:=((2^j:ℕ):ℤ)
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(ACN (C A.eta) B.num B.den).natDegree
  4*z+2*H<=y/\H∣z/\2*H∣y/\2*H∣∑ x∈ON,uf0 j J x:=by
 intro H z y
 have hj:=A.EOb B bn width j J e gd ed
 obtain ⟨low,high,ld,_,split⟩:=EOd j hj
 have deg:=A.u0d B j J e gd ed low high ld split
 have de:z=H*(e.natDegree:ℤ):=by unfold z H;rw[ed,natDegree_pow,Nat.cast_mul]
 have val:y=max (2*H+4*z) (4*H*((J+high*e).natDegree:ℤ)):=by
  unfold y z H
  rw[deg,pow_add]
  push_cast
  ring_nf
 refine ⟨?_,⟨_,de⟩,?_,?_⟩
 .rw[val,add_comm]
  exact le_max_left _ _
 .rw[val,de]
  rcases le_total (2*H+4*(H*(e.natDegree:ℤ))) (4*H*((J+high*e).natDegree:ℤ)) with le|le
  .rw[max_eq_right le]
   exact ⟨2*((J+high*e).natDegree:ℤ),by ring⟩
  rw[max_eq_left le]
  exact ⟨1+2*(e.natDegree:ℤ),by ring⟩
 .apply Finset.dvd_sum
  intro x _
  let m:ℤ:=(J.map (algebraMap K L)).rootMultiplicity x
  have dvd:2∣m-m%2:=by omega
  obtain ⟨k,hk⟩:=dvd
  change 2*H∣H*(m-m%2)
  exact ⟨k,by rw[hk];ring⟩
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
def TE (m:ALz) (P:ℤ) (d:Ka):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\
 if m=.even then d.z=0/\d.l=0/\ALa P d
 else vG m P d
def CXC (m:ALz) (z y Δ S:ℚ):Prop:=
 match m with
 | .g=>4*S<=21*(8*z+(y-4*z))+12*max 0 Δ
 | .f=>4*S<=24*(8*z+(y-4*z))+8*max 0 Δ
 | .p=>2*S<=28*z+5*(y-4*z)+2*max 0 Δ
 | .a=>2*S<=36*z+5*(y-4*z)
 | .even=>S=0
def Ka.total (d:Ka) (P:ℤ) (db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*(a-d.offset*dt)+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def upH (m:ALz) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,ACL P z y j c x/\CXC m z y (8*z+2*K-4*U-4*R) S/\
  ∀ d:Ka,TE m P d ->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem Jog {m:ALz} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P\/m=.even)
  (OA:ubJ P H)
  (d:Ka) (eligible:TE m P d)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0<=d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  rcases hl with h|h
  .exact mul_le_mul_of_nonneg_left h hd
  rw[if_pos h] at ok
  rw[ok.2.1,zero_mul,zero_mul]
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def u9U (m:ALz) (P:ℤ) (d:Ka):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\CWY m P d
def Jh4 (m:ALz) (P:ℤ) (db dt back δ R z K U y low b v a Ov:ℚ):Prop:=
 ∃j c x S:ℚ,ACL P z y j c x/\CXC m z y (8*z+2*K-4*U-4*R) S/\
  (m=.f ->4*S+48*P<=24*(8*z+(y-4*z)))/\
  (∀ d:Ka,u9U m P d ->0<=d.total P db dt (back+Ov) δ R z K U y low b v a j c x S)/\
  ∀ d:Ka,TE m P d ->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem Jh4.plain {m:ALz} {P:ℤ} {db dt back δ R z K U y low b v a Ov:ℚ}
 (w:Jh4 m P db dt back δ R z K U y low b v a Ov):
 upH m P db dt back δ R z K U y low b v a:=by
 obtain ⟨j,c,x,S,LN,MO,_,_,yL⟩:=w
 exact ⟨j,c,x,S,LN,MO,yL⟩
theorem SOT {m:ALz} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:u9U m P d)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0<=d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:=mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def udV (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\ANP sel P d C
def uiA (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C S74:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\Igh sel P d C S74
def JiU (sel:FifthJet.ABt) (z y Δ W:ℚ):Prop:=
 match sel with
 | .WV=>2*W<=28*z+5*(y-4*z)+2*max 0 Δ
 | .aux=>2*W<=36*z+5*(y-4*z)
 | .skip=>2*W<=0
def H9i (mode:FifthJet.Branch) (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\Rgs mode sel P d C E
def u9u (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\Ctv sel P d C E
def ule (mode:FifthJet.Branch) (sel:FifthJet.ABt) (P:ℤ) (d:Ka) (C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\ARb mode sel P d C E
def HX9 (mode:FifthJet.Branch) (z y J:ℚ):Prop:=
 match mode with
 | .e=>J<=8*z+2*y
 | .d=>J<=4*z+y
 | .z=>J<=0
def Rgt (P:ℤ) (sel:FifthJet.ABt) (db dt back δ R z K U y low b v a j c x S W:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch) (J:ℚ),(HX9 mode z y J/\
    (mode≠.z ->sel=.skip ->∃ T:ℚ,4*T<=3*(4*z+y)/\
     ∀ (d:Ka) (C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*T))/\
   ∀ (d:Ka) (C E:ℤ),H9i mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def JiS (P:ℤ) (mode:FifthJet.Branch) (sel:FifthJet.ABt) (z y j Δ S J W:ℚ):Prop:=
 ∃d:ℚ,2*(P:ℚ)<=d/\ 4*z+d<=y/\
  4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ/\ (mode=.e->J<=16*z+2*(y-4*z-d))/\ (mode=.d->J<=8*z+(y-4*z-d))/\
  (sel=.WV->2*W<=28*z+5*(y-4*z-d)+2*max 0 Δ)/\
  (P=64->ErJ z y j d)/\
  (P=128->y<=4608 \/12032<=y \/1000*j<=899376+194*y-68*z+52*d \/
  (4096<=d/\ 10752<=y) \/(4096<=d/\ 10240<=y/\ 4*z+8192<=y))/\
  (P=32->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y \/6144<=d)
theorem SM3 {H z y j d Δ S J W:ℤ} {mode:FifthJet.Branch} {sel:FifthJet.ABt}
 (ex:2*H<=d) (lo:4*z+d<=y)
 (Kw:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (oI:J<=FifthJet.CyG mode z (y-4*z-d))
 (AAO:2*W<=sel.umu z (y-4*z-d) Δ)
 (LC:min H 2048=64->ucG.umB.Cases z y j d)
 (ok:min H 2048=128->ucG.uxY.Shape z y j d)
 (L9:min H 2048=32->y=4*z+8192->16384<y->y<28672->64*j<=262144+17*y \/6144<=d):
 JiS (min H 2048) mode sel z y j Δ S J W:=by
 refine ⟨(d:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .have hh:2*min H 2048<=d:=by omega
  exact_mod_cast hh
 .exact_mod_cast lo
 .exact_mod_cast Kw
 .intro he
  subst mode
  simp only [FifthJet.CyG] at oI
  exact_mod_cast oI
 .intro he
  subst mode
  simp only [FifthJet.CyG] at oI
  exact_mod_cast oI
 .intro he
  subst sel
  simp only [FifthJet.ABt.umu] at AAO
  exact_mod_cast AAO
 .intro hp
  have t:=LC hp
  unfold ucG.umB.Cases at t
  unfold ErJ
  exact_mod_cast t
 .intro hp
  have e:=ok hp
  unfold ucG.uxY.Shape at e
  exact_mod_cast e
 .intro hp
  have t:=L9 hp
  exact_mod_cast t
def u1Y (P:ℤ) (sel:FifthJet.ABt) (db dt back δ R z K U y low b v a j c x S W CJg:ℚ):Prop:=
 ∃ (mode:FifthJet.Branch) (J:ℚ),(HX9 mode z y J/\ JiS P mode sel z y j (8*z+2*K-4*U-4*R) S J W/\
     (mode≠.z ->sel=.skip ->∃ T:ℚ,4*T<=3*(4*z+y)/\
      ∀ (d:Ka) (C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt CJg δ R z K U y low b v a j c x S+C*W+E*T))/\
   ∀ (d:Ka) (C E:ℤ),ule mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def Jhv (P:ℤ) (db dt back δ R z K U y low b v a:ℚ) (Ov:ℚ:=0) (sp:ℚ:=0):Prop:=
 ∃ (sel:FifthJet.ABt) (j c x S W:ℚ),ACL P z y j c x/\CXC .g z y (8*z+2*K-4*U-4*R) S/\
  (∀ d:Ka,TE .g P d ->0<=d.total P db dt back δ R z K U y low b v a j c x S)/\
  JiU sel z y (8*z+2*K-4*U-4*R) W/\
  ujI P sel z y j (8*z+2*K-4*U-4*R) S W/\
  u1Y P sel db dt (back+Ov) δ R z K U y low b v a j c x S W back/\
  Rgt P sel db dt back δ R z K U y low b v a j c x S W/\
  (∀ (d:Ka) (C S74:ℤ),uiA sel P d C S74 ->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp)/\
  ∀ (d:Ka) (C:ℤ),udV sel P d C ->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W
theorem SOW {sel:FifthJet.ABt} {C W:ℤ} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:udV sel P d C)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem SOX {sel:FifthJet.ABt} {C W S74 sp:ℤ} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:uiA sel P d C S74)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+S74*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+S74*sp:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem SOU {sel:FifthJet.ABt} {C W E J:ℤ} {mode:FifthJet.Branch} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:H9i mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem Mp0 {sel:FifthJet.ABt} {C W E J:ℤ} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:u9u sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem SOV {sel:FifthJet.ABt} {C W E J:ℤ} {mode:FifthJet.Branch} {P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -P)
  (OA:ubJ P H)
  (d:Ka) (eligible:ule mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain ⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold Ka.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold Ka.val at rat
 unfold Ka.total
 push_cast at rat
 rw[<-hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem Rh4 {sel:FifthJet.ABt} {mode:FifthJet.Branch} {W J T73 sp:ℤ} {H db dt back δ R z K U y low b v a j c x S k i p L lift RA:ℤ} (inc:RA<=back+lift)
  (Aa9:ucG.FGJ H z y j) (extra:H=32->y=2048->z=0->j<=1800\/c<=0) (zn:0<=z) (mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y) (xx:4*x<=8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i<=low) (hp:p<=back) (hl:L<= -H)
  (MO:CXC .g z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Ka),ubJ P H ->TE .g P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (L6:JiU sel z y (8*(z:ℚ)+2*K-4*U-4*R) W)
  (AD0:ujI (min H 2048) sel z y j (8*(z:ℚ)+2*K-4*U-4*R) S W)
  (K5:HX9 mode z y J)
  (L8:JiS (min H 2048) mode sel z y j (8*(z:ℚ)+2*K-4*U-4*R) S J W)
  (K4:4*T73<=3*(4*z+y))
  (K3:mode≠.z->sel=.skip->∀(P:ℤ) (d:Ka) (C E:ℤ),ubJ P H ->u9u sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*T73)
  (F8w:∀(P:ℤ) (d:Ka) (C E:ℤ),ubJ P H ->H9i mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*J)
  (JgV:∀(P:ℤ) (d:Ka) (C E:ℤ),ubJ P H ->ule mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i RA (2*δ) z L x S j+C*W+E*J)
  (EOZ:∀(P:ℤ) (d:Ka) (C:ℤ),ubJ P H ->udV sel P d C ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W)
  (Iyj:∀(P:ℤ) (d:Ka) (C S74:ℤ),ubJ P H ->uiA sel P d C S74 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+S74*sp):
  Jhv (min H 2048) db dt back δ R z K U y low b v a lift sp:=by
 have OA:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have hh:=le_trans hl (neg_le_neg (min_le_left H 2048))
 have LL:(↑(back+lift):ℚ)=(back:ℚ)+lift:=by push_cast<;>rfl
 refine ⟨sel,j,c,x,S,W,Ikn Aa9 extra zn mn cc xx dz dy dc dx,MO,
  fun d ok=>Jog hk hi hp (.inl hh) OA d ok (sum _ d OA ok),L6,AD0,
  ⟨mode,J,⟨K5,L8,fun em sk=>⟨T73,by exact_mod_cast K4,
     fun d C E ok=>Mp0 hk hi hp hh OA d ok (K3 em sk _ d C E OA ok)⟩⟩,fun d C E ok=>?_⟩,
  ⟨mode,J,⟨K5,fun em sk=>⟨T73,by exact_mod_cast K4,
     fun d C E ok=>Mp0 hk hi hp hh OA d ok (K3 em sk _ d C E OA ok)⟩⟩,
   fun d C E ok=>SOU hk hi hp hh OA d ok (F8w _ d C E OA ok)⟩,
  fun d C S74 ok=>SOX (sp:=sp) hk hi hp hh OA d ok (Iyj _ d C S74 OA ok),
  fun d C ok=>SOW hk hi hp hh OA d ok (EOZ _ d C OA ok)⟩
 rw[<-LL]
 exact SOV hk hi inc hh OA d ok (JgV _ d C E OA ok)
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
def MsQ (db dt back δ AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop:=
 4*lU+32<=mY/\((8*lU+2*AE7-4*AEq-4*AEy<=0/\
  3130403323155584+2085270080*lU+2465798898*mY+12322240000*ADw+12778571368*AJi<=2086998720*(AE7-4*db-2*dt)+5934425140*(AEq-db-dt)+2911212888*(AEy-db)+25792000000*AHD) \/
  (0<=8*lU+2*AE7-4*AEq-4*AEy/\
  3130403323155584-1735708000*lU+2465798898*mY+12322240000*ADw+12778571368*AJi<=3042243240*(AE7-4*db-2*dt)+4023936100*(AEq-db-dt)+1000723848*(AEy-db)+25792000000*AHD))
def MsR (P:ℤ) (db dt back δ AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop:=
 (P=32 ->((8*lU+2*AE7-4*AEq-4*AEy<=0 ->
  967160957345536+397070560*lU+2965391547*mY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*ADw+154057772*AJi<=685954954*AE7+1954137816*AEq+809048932*AEy+4000002048*AHD+17890284*back)/\
  (0<=8*lU+2*AE7-4*AEq-4*AEy ->
  967160957345536-1221866144*lU+2965391547*mY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*ADw+154057772*AJi<=1090689130*AE7+1144669464*AEq-419420*AEy+4000002048*AHD+17890284*back)))/\
 (P=64 ->((8*lU+2*AE7-4*AEq-4*AEy<=0 ->
  406219801698944+152509744*lU+1219448469*mY+2278511324*db+1314132100*dt+439962756*δ+1652782300*ADw+554502292*AJi<=282280080*AE7+809711860*AEq+339679144*AEy+2000001024*AHD+7517490*back)/\
  (0<=8*lU+2*AE7-4*AEq-4*AEy ->
  406219801698944-528291584*lU+1219448469*mY+2278511324*db+1314132100*dt+439962756*δ+1652782300*ADw+554502292*AJi<=452480412*AE7+469311196*AEq-721520*AEy+2000001024*AHD+7517490*back)))/\
 (P=128 ->((8*lU+2*AE7-4*AEq-4*AEy<=0 ->
  819739617974784+340692436*lU+2447370217*mY+4557541784*db+2630532372*dt+884334496*δ+3308613096*ADw+1123731568*AJi<=568298260*AE7+1614476876*AEq+669871868*AEy+4000002048*AHD+15067628*back)/\
  (0<=8*lU+2*AE7-4*AEq-4*AEy ->
  819739617974784-987934508*lU+2447370217*mY+4557541784*db+2630532372*dt+884334496*δ+3308613096*ADw+1123731568*AJi<=900454996*AE7+950163404*AEq+5558396*AEy+4000002048*AHD+15067628*back)))
