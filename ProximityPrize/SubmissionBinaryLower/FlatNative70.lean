import ProximityPrize.SubmissionBinaryLower.SqC10
import ProximityPrize.SubmissionBinaryLower.FlatRows80
import ProximityPrize.SubmissionBinaryLower.FlatLocalB78
import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
import ProximityPrize.SubmissionBinaryLower.P6Bill74x12
set_option Elab.async false
set_option linter.all false
private def _sR (a k:Nat):Nat:=Nat.shiftRight a k
private def iY (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS (a b d1 c d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 b)) (Nat.shiftLeft d2 c)
private def sD (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
namespace fMe
def W5:=0x148281e16a40e31261a54ed38a5e089360b2c768d0ee68aeb3c9
def W6:=0x218db9139d03cc88a6c044e5585
def WY:=0x66c4ed40f3b401951208718930d2a769ca2f9b07eb59f7859f10475589
def WZ:=0x81e3f016a61a41254ed38730018a5545f360b2cdd03fc399e25bd93dd03ced02040314468be6c1658a6cca88a47e1c6785f0
def W7:=0x3b410308d00c9752092a752a6f6a7a9b07f959f6c59fbd85f4dc266fef22fba2cae1fd5
def W0:=0x15d020481ca9c1cdbc68be6c1659048ed06358967ea91d579378d
def W8:=0xcac5349c5c032812487841c61260d293b47285f33058b38267c411cab1346840784d480e309306949da38cac5179cd003533058b383b9a2b9679358
def W9:=0x4078de026a60d204949da3871800628aa85f33058b3740fd8719e264cc734513040402346899842b5ecab1f4b39884a584291bc3c67e01f86625e1468856988826a4072938c2440600b51534ba660b1639a38267a46f135a
def _h8:=0x530c31a079908408c6904953b4e297cd80162cb1da3bdf17f1716789
def _h9:=0x1da0818468064ae904953a953b0530cd83ef2cfb42cfff09e9ba4ef950aef748e1fd5
def _ha:=0x294255215d03cc84204634824a9da714bced26c1f5967c0b20167d24574d89
def _hb:=0x95465339752501941248f08718930d2a769ca2f9b05d27859f10475589
def _hc:=0x9486463975252c708120732701969ca2f9b05c541218d7a59faa475589
def _hd:=0xd8481e10231a41254f07f482f7cb3ea53360768058e0b3fb07fa924f37e6d20a0785a9038c4986953b4e297ad48164d81da342cfd213cb6260a0fdb08c88a702d481d29d03c61121b8584
def WV:=0x11ba38b908ca4e02a40884d5a3942f9982c5860ccd023a0e133f062bd398be19918dd1cd020440720930b74a20a03c26a4071849834a4ed1c5178112660b1639a343b9a2b967926a
def W1:=0x2d481ca9c62440c02d4a9045a728be6c1658ed1b53e3859f5c15c7e35bd903ca702d481cc9c6365d4ed149a8be6c00b1659c167f3c2f89c4ea
def _hg:=0x9a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d93f9cd144c08040884d4c0cc2ea
def _hh:=0x24cd0ad311109c20e309101802d4547346b251a2660f6558fbcc667ea85726e26378d
def _hi:=0x4078de021a409293b47040600b51550bce6933058b3740fd0719ff30cc6c99a15a9673108de0202409293b470e68a26a17ccc1ecab1f016406785f0
def _hj:=0x587d9877c552e2c7e97f34e3f68184fb1e2bae973b2361877c55262c1697f3871fda0625de2bae9753d1286194b40c132535124732a0e385285cc27f0a9585061609b18735a7daf9cf49c314b1c2b52f9c582a0ef8aa763cefb51e4f0ca1d7c6ac3d6be711dc2bd6611ec2c43c076b196635d8562d6b18b6a7ccc17da0513f6fed0312ec79a48c7ac755de2d815b53e690e3f6818976312f59847b0b1050c3296818264a6a20d4d995871c294376372d6c6a70aa9856e149b012618ec29358decb5b18fc4c630b72652fb4927f914942941c70b00f2139857226b4b5b16c04abb0a4d63efb6a52734cc709d3892605b2e5ad8c73a63185b2c25e333ad110431c2c311613426b2d6cca70ae455b217b852a68
def _hk:=0x89a07e31bda939a7638544c24a3caf34ac70b56c85ee16a
def _hl:=0x41f7642cb5224197d09e94e38588fdb8136c5b024a901c70ae88fdb6daec062a47686297c1c7c93ce23f6ef6077b329c2dcf68d6cddd62a4e2129c7e7bd11fa4c0380336c344b508f691454c70af8e88fdb098138c4df522d82b383138e14a843d912452a7e7088c16e2f3a43185e2c2a30abb1182dc5e970c232855852641e6fd3e4c82f0a4cf21398526b4c0740d9066149b342cf0a4ce5250d888c9c6cdf292821a538f62c1479d895d22e9584644cda488690e38572660cc44d4c234cc1c70ae0cff51be54198e15a225fb78ea49599838e15f97507831161291c2b91074a8da2f2d2076385662484
def W2:=0x1a9e970a380924380cda01a3ecf3343d11508feb1ee5721b34bea438f507c25dae49f90e6636c0af93b04cd42bcece198af8a5ecf3343cd1597a0ba2da499da232c6f6a7ecf26c14
end fMe
open fMe
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
-- AG_BIN6_FASTPEEL73_V3_FILE
private abbrev sI {α:Type}:= @Lean.RArray.branch α
private abbrev CA {α:Type}:= @Lean.RArray.leaf α
private abbrev jB:= Int.Internal.Linear.Expr.add
private abbrev SE:= Int.Internal.Linear.Expr.sub
private abbrev GZ:= Int.Internal.Linear.Expr.neg
private abbrev _qm:= Int.Internal.Linear.Expr.mulL
private abbrev mB:= Int.Internal.Linear.Expr.num
private abbrev _qv:= Int.Internal.Linear.Expr.var
private abbrev kG (q:ℤ) (i:Nat):Int.Internal.Linear.Expr:= .mulL q (.var i)
private abbrev _qd (i:Nat):Int.Internal.Linear.Expr:= .neg (.var i)
private abbrev Db:= ProximityPrize.SubmissionBinaryLower.tW.jE.alt
private abbrev _qp:= ProximityPrize.SubmissionBinaryLower.tW.jE.both
private abbrev lN (e:Int.Internal.Linear.Expr):ProximityPrize.SubmissionBinaryLower.tW.jE:= .le (.num 0) e
private abbrev UA (e:Int.Internal.Linear.Expr):Lean.RArray ProximityPrize.SubmissionBinaryLower.tW.jE:= .leaf (.le (.num 0) e)
namespace fMf
abbrev Wab:= ProximityPrize.SubmissionBinaryLower.tW.jE.le
abbrev Wac:= ProximityPrize.SubmissionBinaryLower.tW.jE.lt
abbrev Wq:=_qv 0
abbrev Wz:=_qv 1
abbrev Wx:=_qv 2
abbrev Wr:=_qv 3
abbrev Wc:=_qv 4
abbrev Wk:=_qv 5
abbrev Wf:=_qv 6
abbrev WB:=_qv 7
abbrev WK:=_qv 8
abbrev Wn:=_qv 9
abbrev Wa:=_qv 10
abbrev We:=_qv 11
abbrev WE:=_qv 12
abbrev Wj:=_qv 13
abbrev WJ:=_qv 14
abbrev Wv:=_qv 15
abbrev WA:=_qv 16
abbrev WN:=_qv 17
abbrev Ww:=_qv 18
abbrev WR:=_qv 19
abbrev WQ:=_qv 20
abbrev WS:=_qv 21
abbrev Waa:=_qv 22
abbrev WU:=_qv 23
abbrev WX:=_qv 24
abbrev W3:=_qv 25
abbrev Wy:=_qd 0
abbrev Wi:=_qd 1
abbrev Wp:=_qd 2
abbrev Wt:=_qd 3
abbrev Wh:=_qd 4
abbrev Wu:=_qd 5
abbrev Wm:=_qd 6
abbrev WD:=_qd 7
abbrev WM:=_qd 8
abbrev Wg:=_qd 9
abbrev Wb:=_qd 10
abbrev Wd:=_qd 11
abbrev WF:=_qd 12
abbrev Wl:=_qd 13
abbrev WO:=_qd 14
abbrev Ws:=_qd 15
abbrev WG:=_qd 16
abbrev WH:=_qd 17
abbrev Wo:=_qd 18
abbrev WL:=_qd 19
abbrev WC:=_qd 20
abbrev WI:=_qd 21
abbrev WW:=_qd 22
abbrev WP:=_qd 23
abbrev WT:=_qd 24
abbrev W4:=_qd 25
end fMf
open fMf
open Hv
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] jF
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
lemma iis {D:kA} (S:pX D) (bn:D.gj 1≠0)
    (p q:K[X]) (qn:q≠0)
    (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
    (On:Hj (St D)≠0) (qd:q.derivative=0)
    (R T:E) (W:R≠0) (norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
      (ji jF)^3*R^4+(ji jF)^4*T^4)
    (x:L):
    let a:=ord x (ext (ji (D.gj 2)))
    let r:=ord x (ext R)
    let o:=ord x (ext (Hj (St D)))
    let Q:=ord x (ext (ji q))
    a+2*r< -1->Q-a-2*r≤4*o+4*r+7:=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let M:=ext (ji jF)
 let O:=ext (Hj (St D))
 let U:=ext (St D)
 have i:a≠0:=abo (nz _ D.GV)
 have H:b≠0:=abo (nz _ bn)
 have n:M≠0:=abo Mn
 have j:Q≠0:=abo (nz _ qn)
 have N:rationalDerivative Q=0:=by unfold Q;rw[uh8,ufU,qd,map_zero,map_zero]
 have ud:rationalDerivative U=O^2:=by unfold U O;rw[uh8,←map_pow];rfl
 have Ue:U=a*b/M:=by unfold U St a b M;rw[map_div₀,map_mul,map_mul]
 obtain⟨γ,γ4,g⟩:=u0r S p q p2 q2 R T norm
 have F:γ≠0:=by
  intro z;apply ue4.2.1;rw[←γ4,z,zero_pow (by decide)]
 let f:=ext (ji (C γ))*ext R
 have m:f≠0:=mul_ne_zero (abo (nz _ (C_ne_zero.mpr F))) (abo W)
 have zo:ord x f=ord x (ext R):=by
  unfold f;rw[sC x (abo (nz _ (C_ne_zero.mpr F))) (abo W),uiZ,zero_add]
 have l:Q*v+P=M*(a*f^2):=by
  simpa only[Q,v,P,M,a,f,map_add,map_mul,map_pow,mul_assoc] using congrArg ext g
 have J:ord x M≤1:=by
  have md:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
   unfold M;rw[uh8,ufU,ue4.1]
  have h:=ugV x n (md.symm ▸ abo (nz _ (C_ne_zero.mpr ue4.2.1)))
  rw[md,uiZ] at h
  clear*-h;omega
 have p0:0≤ord x P:=by unfold P;rw[LD];positivity
 have b0:0≤ord x b:=by unfold b;rw[LD];positivity
 change ord x a+2*ord x (ext R)< -1->ord x Q-ord x a-2*ord x (ext R)≤4*ord x O+4*ord x (ext R)+7
 intro h
 have jn:=mul_ne_zero i (pow_ne_zero 2 m)
 have jo:ord x (a*f^2)=ord x a+2*ord x (ext R):=by
  rw[sC x i (pow_ne_zero 2 m),tI x m,zo];rfl
 obtain⟨vn,V⟩:=hVa x j n jn l (.inr (by rw[jo];clear*-J p0 h;omega))
 rw[jo] at V
 have tq:0≤ord x (Q^2*v):=umt S 2 1 q q2 x
 rw[sC x (pow_ne_zero _ j) vn,tI x j] at tq
 have c:0≤ord x (rationalDerivative (b*v)):=u1m S 1 x
 let w:=(M*f)^2/Q
 have wf:rationalDerivative w=0:=by unfold w;rw[uv7 _ _ j,uhJ,N];ring
 have t:b*v=U*w+b*P/Q:=by
  have e:Q*v=M*(a*f^2)+P:=by rw[←l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[Ue,show v=(M*(a*f^2)+P)/Q from (eq_div_iff j).mpr ((mul_comm _ _).trans e)]
  unfold w
  field_simp
  <;>ring
 rw[t,ufR,TA,ud,wf,mul_zero,add_zero] at c
 have wn:=div_ne_zero (pow_ne_zero 2 (mul_ne_zero n m)) j
 have on:O≠0:=abo On
 have y:O^2*w≠0:=mul_ne_zero (pow_ne_zero 2 on) wn
 have mo:ord x (O^2*w)=2*ord x O+2*(ord x M+ord x (ext R))-ord x Q:=by
  unfold w
  rw[sC x (pow_ne_zero 2 on) wn,tI x on,Xq x (pow_ne_zero 2 (mul_ne_zero n m)) j,
   tI x (mul_ne_zero n m),sC x n m,zo]
  push_cast;ring
 by_contra s
 have A:ord x (O^2*w)<0:=by clear*-mo s tq V J;omega
 by_cases d:rationalDerivative (b*P/Q)=0
 ·rw[d,add_zero] at c
  exact(not_lt.mpr c) A
 have B:P≠0:=fun z=>d (by rw[z,mul_zero,zero_div,umm])
 have pv:0≤ord x (P^2*v):=umt S 2 0 p p2 x
 rw[sC x (pow_ne_zero _ B) vn,tI x B] at pv
 have u:=ugV x (div_ne_zero (mul_ne_zero H B) j) d
 rw[Xq x (mul_ne_zero H B) j,sC x H B] at u
 have k:ord x (O^2*w)<ord x (rationalDerivative (b*P/Q)):=by
  clear*-mo s V J pv u b0;omega
 rw[(uiJ x y d k).2] at c
 exact(not_lt.mpr c) A

lemma hN9 {D:kA} (f:D.gj 1≠0)
   (c:Hj (St D)≠0)
   (j:rationalDerivative (Hj (St D))=0)
   (x:L):0≤ord x (ext (Hj (St D))) ∧
    ord x (ext (ji (D.gj 2)))≤2*ord x (ext (Hj (St D)))+2:=by
 have g:=nz _ (mul_ne_zero D.GV f)
 have d:St D≠0:=div_ne_zero g Mn
 -- The amW has only simple zeros. Differentiation can remove
 -- one further copy of a zero of the leading coefficient.
 have m:=LD x (D.gj 2)
 have h:ord x (ext (ji (D.gj 2)))-1≤ord x (ext (St D)):=by
  rw[St,map_div₀,Xq x (abo g) (abo Mn),
   map_mul,map_mul,sC x (abo (nz _ D.GV)) (abo (nz _ f)),
   LD,LD]
  by_cases b:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x b];omega
  rw[usX x b];omega
 have e:rationalDerivative (ext (St D))=(ext (Hj (St D)))^2:=by
  rw[uh8,←map_pow];rfl
 have k:=ugV x (abo d) (e.symm ▸ pow_ne_zero 2 (abo c))
 rw[e,tI x (abo c)] at k
 have l:=adL x c j
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
private lemma izc (a p r l:ℤ) (b:0≤a) (d:l=0\/l=1) (e:-3*l≤p)
   (c:2*max 0 (-(a+2*r))≤a-a%2+2*l):a%2≤ r+p-(r+p)%2+4*l+a:=by omega

lemma i8l (d:Data) (D:kA) (c:∀x:L,Data.Site d x (TN D x) (Fb D x))
    (N:d.a=ji (D.gj 2)) (A:rationalDerivative d.k=0)
    {H:E} (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (y:H≠0)
    (r:4*(jO d.P+4*((D.n0+D.n1:ℕ):ℤ)+jO d.a) +
        max (jO H-jO d.a-6291456) (7+4*jO d.T) < 4*((sY.denominator (D.gj 2)).natDegree:ℤ)):
    rationalDerivative (d.R*d.T)=0:=by
 by_contra F
 have n:rationalDerivative (d.R*d.P)≠0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,A,zero_mul,zero_add]
  exact mul_ne_zero d.kn F
 let S:=support (ext (rationalDerivative (d.R*d.P))) ∪ (support (ext d.a) ∪ ((D.gj 2).map jK).roots.toFinset)
 have sd:=ujZ _ n S Finset.subset_union_left
 have sa:=ujZ _ d.an S (Finset.subset_union_left.trans Finset.subset_union_right)
 have f:((D.gj 2).map jK).roots.toFinset ⊆ S:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have m:(∑x∈S,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[N,unq jK (D.gj 2) D.GV S f,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[LD];simp only[Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have ol:=umP D S
 have s (x:L) (_:x∈S):
    ord x (ext d.a)%2≤ord x (ext (rationalDerivative (d.R*d.P))) +4*Fb D x + ord x (ext d.a):= by
  have J:=ugV x (abo (mul_ne_zero d.rn d.pn)) (by rw[uh8];exact abo n)
  rw[uh8,map_mul,sC x (abo d.rn) (abo d.pn)] at J
  have h:=(c x).fj
  have p:=(c x).ht
  have ha:=(c x).ha
  have u:=(c x).lo
  exact(izc _ _ _ _ ha u p h).trans (add_le_add_left (add_le_add_left J _) _)
 have C:=Finset.sum_le_sum s
 simp only[m,Finset.sum_add_distrib,←Finset.mul_sum,sd,sa] at C
 obtain⟨l,g,W,i,_,O⟩:=dgL
 have V:ji l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at W;omega)
 let Q:=ji g
 let b:=d.R+Q^2*d.T
 have o:rationalDerivative (b*d.P)=rationalDerivative (d.R*d.P):=by
  unfold b
  rw[add_mul,show Q^2*d.T*d.P=d.k*(Q*d.T)^2 by unfold Data.P;ring,ufR,TA d.k,A,uhJ]
  ring
 have t:b≠0:=by intro h;rw[h,zero_mul,umm] at o;exact n o.symm
 have v:=ujh (b*d.P) (by rw[o];exact n)
 rw[o,EU t d.pn] at v
 let M:=ji jF
 have U:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 have j:H/d.a=M^3*(d.R^4+M*d.T^4):=by rw[norm];unfold M;ring
 have wn:d.R^4+M*d.T^4≠0:=by intro e;exact div_ne_zero y d.an (by rw[j,e,mul_zero])
 have w:=congrArg jO j
 have B:M≠0:=Mn
 rw[ufz y d.an,EU (pow_ne_zero 3 B) wn,El B,U] at w
 have e:b^4=(d.R^4+M*d.T^4)+ji l*d.T^4:=by
  have q:M=ji l+Q^8:=by unfold M Q;rw[O,map_add,map_pow]
  unfold b
  rw[show 4=(2:ℕ)^2 by decide,add_pow_char_pow _ _ 2,mul_pow,←pow_mul,q]
  norm_num
  linear_combination -(ji l*d.T^4)*CharTwo.two_eq_zero (R:=E)
 have q:=ukm (show (d.R^4+M*d.T^4)+ji l*d.T^4≠0 by rw[←e];exact pow_ne_zero _ t)
 rw[←e,El t,EU V (pow_ne_zero _ d.tn),El d.tn,spatialDegree_algebraMap] at q
 clear*-w v C ol r q i
 omega


set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
open b9Q

def cPZ (t a k T l ε z:ℤ):=
 4*(k+T+4*l+a)+max (t+4*ε-a-2097156) (7+4*T)<4*z


namespace Data
variable (d:Data)
private lemma kkD {b D:E} (p:d.Q^2=d.lam*b+ji jF*d.o^2)
    (g:b≠0) (r:D^2=d.Q*d.o)
    (u:rationalDerivative D≠0):
    4*jO (rationalDerivative D)≤
    max (jO b+2*jO d.o) (7+4*jO d.o):=by
 obtain⟨c,a,s,t,_,q⟩:=dgL
 have ln:ji c≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at s;omega)
 let m:=ji a
 let h:=D+m^2*d.o
 have f:rationalDerivative h=rationalDerivative D:=by
  unfold h
  rw[ufR,TA,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have n:h≠0:=fun e=>u (by rw[←f,e,umm])
 have k:h^4=d.lam*b*d.o^2+ji c*d.o^4:=by
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,r,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,
    p,q,map_add,map_pow]
  unfold m
  linear_combination ((ji a)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have l:=ukm (k ▸ pow_ne_zero 4 n:d.lam*b*d.o^2+ji c*d.o^4≠0)
 rw[←k,El n,EU (mul_ne_zero d.ln g) (pow_ne_zero _ d.onz),
    EU d.ln g,El d.onz,EU ln (pow_ne_zero _ d.onz),
    El d.onz,d.ld,spatialDegree_algebraMap] at l
 have j:=ujh h (by rwa[f])
 rw[f] at j
 clear*-j l t
 omega

lemma erO {g D c:E} (m:g^2=d.lam)
    (p:rationalDerivative d.Q=0) (l:rationalDerivative g=0)
    (n:rationalDerivative d.k=0) (b:rationalDerivative (d.R*d.T)=0)
    (j:D^2=d.Q*d.o) (h:c^2=d.k):
    rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R) ∧
    rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P:=by
 have f:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply cKQ
  rw[h,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,m,j]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[f,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,TA D,TA d.Q,TA (g*d.R^2),TA g,uhJ,p,l,b]
  ring
 have e:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,n,b];ring
 rw[TA] at e
 rw[TA,TA d.a d.R]
 linear_combination d.a*e-(d.a*d.P*rationalDerivative d.R)*CharTwo.two_eq_zero (R:=E)

lemma iDH {b g:E} (H:d.Q^2=d.lam*b+ji jF*d.o^2)
    (J:b≠0) (s:g^2=d.lam)
    (C:rationalDerivative d.Q=0) (N:rationalDerivative g=0)
    (A:rationalDerivative d.k=0) (M:rationalDerivative (d.R*d.T)=0)
    (B:rationalDerivative (d.a*d.P)≠0):
    4*(jO (rationalDerivative (d.a*d.P))+jO d.R-jO d.P)≤
    max (max (jO b+2*jO d.o) (7+4*jO d.o))
        (2*jO d.k-4*jO d.R):=by
 obtain⟨D,x⟩:=(uh9 (d.Q*d.o)).mp (by rw[TA,C,d.od];ring)
 obtain⟨c,t⟩:=(uh9 d.k).mp A
 obtain⟨first,e⟩:=d.erO s C N A M x.symm t.symm
 have u:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero B d.rn;rw[e,z,zero_mul]
 have l:=congrArg jO e
 rw[EU B d.rn,EU u d.pn] at l
 have n:g≠0:=by intro z;apply d.ln;rw[←s,z,zero_pow (by decide)]
 have r:c≠0:=by intro z;apply d.kn;rw[t,z,zero_pow (by decide)]
 have q:=congrArg jO s
 rw[El n,d.ld] at q
 have p:=congrArg jO t
 rw[El r] at p
 have m:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[first,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:=mul_ne_zero (mul_ne_zero n (pow_ne_zero 2 d.rn)) u
 have f:=congrArg jO m
 rw[EU (mul_ne_zero n (pow_ne_zero _ d.rn)) u,EU n (pow_ne_zero _ d.rn),El d.rn] at f
 by_cases z:rationalDerivative D=0
 ·rw[z,zero_mul,add_zero] at f m
  have j:=ujh _ (show rationalDerivative (c*d.R)≠0 by rw[←m];exact v)
  rw[EU r d.rn] at j
  clear*-j l q p f
  omega
 have w:=d.kkD H J x.symm z
 by_cases y:rationalDerivative (c*d.R)=0
 ·rw[y,zero_add,EU z (pow_ne_zero _ d.rn),El d.rn] at f
  clear*-w l q p f
  omega
 have j:=ujh _ y
 rw[EU r d.rn] at j
 have h:=ukm (show rationalDerivative (c*d.R)+rationalDerivative D*d.R^2≠0 by rw[←m];exact v)
 rw[EU z (pow_ne_zero _ d.rn),El d.rn] at h
 clear*-w l q p f j h
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


set_option maxHeartbeats 3000000
namespace Data
lemma i9E {a k p v r i l j w g c:ℤ}
    (h:aZn a k p v r i l j) (f:2*c=k) (y:(c+r)%2=0)
    (n:2*w=r+k-p) (m:w-w%2≤g):
    0≤a-a%2-k+2*p+4*l-2*j+2*g:=by
 unfold aZn at h
 dsimp only at h
 obtain⟨e,T,Q,J,M,t,O,P,z,S,A,H,o,V,B,N,R,u,C⟩:=h
 have D:a-a%2+r+l≥0:=by clear*-e t o;omega
 have U:a-a%2+p+r+4*l-2*j≥0:=by omega
 have d:(a-a%2+p+r+4*l-2*j)%2=0:=by omega
 by_cases b:a-a%2+p+r+4*l-2*j≥2
 ·clear*-b f n m;omega
 have zero:a-a%2+p+r+4*l-2*j=0:=by omega
 have x:(l=0/\p=0/\r=0)\/(l=1/\p= -3/\r= -1):=by
  clear*-e t o A z zero u C D
  omega
 rcases x with ⟨h,q,s⟩|⟨h,q,s⟩ <;> clear*-q s n m f y zero <;> omega


end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

open b9Q
set_option maxHeartbeats 750000
set_option maxRecDepth 560
lemma fT6 {D:kA} (S:pX D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (W:q^2=(D.gj 2*D.gj 1).derivative) (F:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (x:L):
  let f:=max 0 (-ord x (ext (ukS S p q)))
  let k:=ord x (ext (PE p q r))
  let u:=ord x (ext (Uy S q r))
  (2*f≤k+4/\f≤1+ord x (ext (ji q)))/\(TN D x=1->k+u< -4→ -2≤k+u+f):=by
 dsimp only
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let k:=ext (PE p q r)
 let J:=ext (ukS S p q)
 let U:=ext (Uy S q r)
 have w:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have n:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 W F)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r W F)
 have g:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have wa:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have o:M^2*U=B+Q*v^2:=by
  have h:(ji jF)^2*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0≤ ord x P:=by dsimp only[P];rw[LD];positivity
 have y:0≤ ord x Q:=by dsimp only[Q];rw[LD];positivity
 have B0:0≤ ord x B:=by dsimp only[B];rw[LD];positivity
 have Pv:0≤ ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ ord x (Q^2*v):=umt S 2 1 q W x
 have Bv:0≤ ord x (B^2*v):=umt S 1 0 r F x
 have j:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=j.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have V:ord x (rationalDerivative M)=0:=by rw[j,uiZ]
 have N:ord x M≤1:=by have h:=ugV x n md;clear*-h V;omega
 let m:=max 0 (-ord x v)
 have a:m-2≤ord x k:=by
  have h:=cMP (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x w n kN wa P0 y B0 Pv Qv Bv
  unfold m
  clear*-h N
  omega
 have H:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   clear*-y
   omega
  rw[sC x (pow_ne_zero _ w) z,tI x w] at Qv
  clear*-y Qv
  unfold m
  omega
 constructor
 ·change 2*max 0 (-ord x J)≤ord x k+4/\max 0 (-ord x J)≤1+ord x Q
  by_cases jn:J=0
  ·rw[jn,uli];clear*-H a y;omega
  have A: -m≤2*ord x (M*J):=by
   have qv:Q*v=0∨-(m/2)≤ord x (Q*v):=by
    by_cases z:v=0
    ·left;rw[z,mul_zero]
    right
    rw[sC x w z]
    clear*-mq
    unfold m at *
    omega
   have ll:=uhn x (show Q*v+P≠0 by rw[←g];exact mul_ne_zero n jn) qv
     (.inr (show -(m/2)≤ord x P by clear*-P0 H;omega))
   rw[←g] at ll
   clear*-ll
   omega
  rw[sC x n jn] at A
  clear*-H mq a A N
  omega
 intro O c
 have e:Fb D x=1:=by
  have h:=(u0v D x).2
  have l:Fb D x=0\/Fb D x=1:=by unfold Fb;split<;>simp
  clear*-h l O
  omega
 have s:x∈uxJ D:=by
  by_contra h
  unfold Fb at e
  rw[if_neg h] at e
  omega
 obtain⟨i,_,wb⟩:=Finset.mem_map.mp s
 have me:ord x M=1:=ulo x ⟨i,wb.symm⟩
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)≤ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[g,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero w z
  have lj:M*J=0\/1+ord x J≤ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[sC x n b,me]
  have b:=uhn x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,sC x w z] at b
  right
  rw[sC x w (pow_ne_zero _ z),tI x z]
  clear*-b y
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[←o];exact mul_ne_zero (pow_ne_zero _ n) uN)
  (.inr B0) uq
 rw[←o,sC x (pow_ne_zero _ n) uN,tI x n,me] at u
 change ord x k+ord x U< -4 at c
 change -2≤ord x k+ord x U+max 0 (-ord x J)
 have mp:0<m:=by clear*-H a c u;omega
 have wc:0<m->ext (Ec S+ji (C 0))≠0 ∧
   ord x (ext (Ec S+ji (C 0)))=1-Fb D x-m:=by
  intro hm
  rw[map_zero,map_zero,add_zero,e]
  change v≠0/\ord x v=_
  unfold m at hm ⊢
  constructor
  ·intro z;rw[z,uli] at hm;omega
  omega
 have d:=eiS S p q r qn p2 W F R T norm x 0 1 m me H mq wc O (.inr mp)
 have vn:0≤PA D x:=by unfold PA;split<;>omega
 change m+1≤ord x k-4*PA D x+2*Fb D x at d
 clear*-d vn u e mp c
 omega

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
lemma fUC {H w:E} (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (m:H≠0) (x:w^2=d.R/d.T) (v:rationalDerivative w≠0):
    8*jO (rationalDerivative w) ≤
    max (jO H-jO d.a-6291456-4*jO d.T) 15:=by
 obtain⟨l,g,u,p,_,f⟩:=usP 4 (by decide)
 change l.natDegree<16 at p
 change jF=l+g^16 at f
 have y:ji l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at u;omega)
 let M:=ji jF
 have r:M≠0:=Mn
 have t:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 have b:H/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,x,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have s:w^8+M≠0:=by intro z;exact div_ne_zero m d.an (by rw[b,z,zero_mul,mul_zero])
 have j:=congrArg jO b
 rw[ufz m d.an,EU (pow_ne_zero _ r) (mul_ne_zero s (pow_ne_zero _ d.tn)),El r,t,
   EU s (pow_ne_zero _ d.tn),El d.tn] at j
 let h:=w+(ji g)^2
 have e:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have n:h≠0:=by intro z;exact v (by rw[←e,z,umm])
 have k:h^8=w^8+M+ji l:=by
  have c:M=ji l+(ji g)^16:=by unfold M;rw[f,map_add,map_pow]
  unfold h
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,←pow_mul,c]
  linear_combination -ji l*CharTwo.two_eq_zero (R:=E)
 have q:=ujh h (by rwa[e])
 have o:=ukm (show w^8+M+ji l≠0 by rw[←k];exact pow_ne_zero _ n)
 rw[←k,El n,spatialDegree_algebraMap] at o
 rw[e] at q
 clear*-j o q p
 omega

lemma iV0 {D c:E} (e:c^2=d.k)
   (a:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (f:rationalDerivative D≠0):
   2*jO (rationalDerivative D)≤jO d.k-2*jO d.R:=by
 have b:c≠0:=by intro z;apply d.kn;rw[←e,z,zero_pow (by decide)]
 have h:=ujh (c*d.R) (by rw[a];exact mul_ne_zero f (pow_ne_zero _ d.rn))
 rw[a,EU f (pow_ne_zero _ d.rn),El d.rn,EU b d.rn] at h
 have g:=congrArg jO e
 rw[El b] at g
 omega

lemma jma {D c:E} (n:c^2=d.k) (ds:D^2=d.Q*d.o)
   (a:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (f:rationalDerivative D≠0)
   {x:L} {i l:ℤ} (s:d.Site x i l):
   let e:=jT x (rationalDerivative D)
   let b:=jT x c+jT x d.R
   0≤e/\b-b%2≤2*jT x d.R+e ∧
    (jT x d.Q+jT x d.o)/2-(jT x d.Q+jT x d.o)/2%2≤e:=by
 have g:c≠0:=by intro z;apply d.kn;rw[←n,z,zero_pow (by decide)]
 have j:D≠0:=by intro z;apply f;rw[z,umm]
 have h:=congrArg (fun v=>ord x (ext v)) ds
 rw[map_pow,map_mul,tI x (abo j),sC x (abo d.qn) (abo d.onz)] at h
 have p:=ugV x (abo j) (by rw[uh8];exact abo f)
 rw[uh8] at p
 have q:=mul_ne_zero f (pow_ne_zero 2 d.rn)
 have m:=ugV x (abo (mul_ne_zero g d.rn)) (by rw[uh8,a];exact abo q)
 rw[uh8,a,map_mul (ext) c,map_mul (ext) (rationalDerivative D),map_pow,
   sC x (abo g) (abo d.rn),sC x (abo f) (pow_ne_zero _ (abo d.rn)),tI x (abo d.rn)] at m
 have hq:=s.hq
 have ho:=s.ho
 norm_num only[Nat.cast_ofNat] at m h
 dsimp only[jT] at hq ho ⊢
 exact⟨by omega,by omega,by omega⟩
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
namespace f0g
set_option maxHeartbeats 16000000
open tW
private def VS:Lean.RArray jE:= (sI 98 (sI 49 (sI 24 (sI 12 (sI 6 (sI 3 (sI 1 (UA Wq) (sI 2 (UA Wz) (UA (jB (mB 1) Wi)))) (sI 4 (UA Wx) (sI 5 (UA Wr) (UA (jB (mB 1) Wt))))) (sI 9 (sI 7 (UA (jB (jB (mB 1) Wi) Wt)) (sI 8 (UA (jB Wc (kG 3 1))) (UA (jB Wk (kG 2 1))))) (sI 10 (UA (jB (jB Wc (kG 3 1)) (kG (-4) 3))) (sI 11 (CA (Db (lN Wt) (lN (jB (jB (GZ (mB 4)) Wk) (kG 3 1))))) (UA (jB (jB (jB (jB Wq (kG 2 6)) Wp) (kG 8 1)) (kG (-8) 3))))))) (sI 18 (sI 15 (sI 13 (UA (jB (jB (jB Wq (kG 2 1)) WD) (kG (-2) 8))) (sI 14 (UA (jB (jB (jB Wf (kG 4 1)) (kG (-4) 3)) WK)) (UA (jB (jB (mB 4) Wk) (kG (-2) 8))))) (sI 16 (UA (jB (jB (mB 1) Wn) WM)) (sI 17 (UA WK) (UA (jB (jB Wq (kG 2 10)) WK))))) (sI 21 (sI 19 (CA (Db (lN WM) (lN (jB (jB Wy (kG (-2) 10)) WM)))) (sI 20 (CA (Db (lN Wi) (Db (lN WM) (lN (jB (jB (mB 3) Wf) WK))))) (UA Wn))) (sI 22 (UA We) (sI 23 (UA (jB (jB (mB 2) Wy) (kG 2 11))) (UA WB)))))) (sI 36 (sI 30 (sI 27 (sI 25 (UA (jB (mB 1) WD)) (sI 26 (UA (jB (jB Wq WD) (kG (-2) 12))) (UA (jB (jB Wy WB) (kG 2 12))))) (sI 28 (UA (jB Wk (kG (-2) 13))) (sI 29 (UA (jB Wu (kG 2 13))) (UA (jB Wn (kG (-2) 14)))))) (sI 33 (sI 31 (UA (jB Wg (kG 2 14))) (sI 32 (UA (jB We (kG (-2) 15))) (UA (jB Wd (kG 2 15))))) (sI 34 (UA (jB Wf (kG (-2) 16))) (sI 35 (UA (jB Wm (kG 2 16))) (UA (jB (jB Wc WD) (kG (-2) 17))))))) (sI 42 (sI 39 (sI 37 (UA (jB (jB Wh WB) (kG 2 17))) (sI 38 (UA (jB (jB Wa WD) (kG (-2) 18))) (UA (jB (jB Wb WB) (kG 2 18))))) (sI 40 (CA (Db (lN (jB (jB (jB Wd Wu) Wf) (kG (-2) 10))) (lN (jB (jB (jB Wg Wk) (kG (-2) 4)) Wf)))) (sI 41 (CA (Db (lN (jB (jB (jB We Wk) Wm) (kG 2 10))) (lN (jB (jB (jB (jB Wg We) (kG 2 5)) (kG (-2) 4)) (kG 2 10))))) (CA (Db (lN (jB (jB (jB Wn Wu) (kG 2 4)) Wm)) (lN (jB (jB (jB (jB Wn Wd) (kG (-2) 5)) (kG 2 4)) (kG (-2) 10)))))))) (sI 45 (sI 43 (CA (Db (lN (jB (jB Wn (kG (-2) 5)) Wf)) (lN (jB (jB (jB (jB (kG (-2) 0) Wn) Wu) Wf) (kG (-4) 10))))) (sI 44 (CA (Db (lN (jB (jB Wg (kG 2 5)) Wm)) (lN (jB (jB (kG (-2) 0) Wk) (kG (-4) 10))))) (CA (Db (lN (jB (jB (jB (jB (kG 2 0) Wg) Wk) Wm) (kG 4 10))) (lN (jB (jB (kG 2 0) Wu) (kG 4 10))))))) (sI 47 (sI 46 (UA WR) (UA (jB (jB Wa Wj) (kG (-2) 20)))) (sI 48 (UA (jB (jB (jB (mB 1) Wb) Wl) (kG 2 20))) (UA (jB (jB (kG 2 10) WR) (kG (-2) 20))))))))) (sI 73 (sI 61 (sI 55 (sI 52 (sI 50 (UA (jB (jB Wn We) (kG (-4) 21))) (sI 51 (UA (jB (jB (jB (mB 3) Wg) Wd) (kG 4 21))) (UA (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (GZ (mB 1)) (kG (-294) 0)) (kG (-2) 11)) (kG (-2) 5)) (kG (-2) 4)) (kG (-2360) 6)) (kG (-2) 10)) (kG (-10032) 1)) (kG 9014 3)) (kG (-718) 19)) (kG 851 7))))) (sI 53 (CA (Db (lN WD) (lN (jB (GZ (mB 1)) WB)))) (sI 54 (CA (Db (lN Wi) (lN (jB (GZ (mB 1)) Wz)))) (CA (Db (lN (jB (GZ (mB 1)) WH)) (lN WN)))))) (sI 58 (sI 56 (CA (Db (lN (jB (GZ (mB 1)) Wo)) (lN Ww))) (sI 57 (CA (Db (lN (jB (mB 2) Wy)) (lN (jB (GZ (mB 3)) Wq)))) (CA (Db (lN WF) (lN (jB (GZ (mB 1)) WE)))))) (sI 59 (CA (Db (lN (jB (GZ (mB 1)) Wb)) (lN Wa))) (sI 60 (CA (Db (lN (jB (GZ (mB 1)) WF)) (lN WE))) (CA (Db (lN (jB (GZ (mB 1)) WC)) (lN WQ))))))) (sI 67 (sI 64 (sI 62 (CA (Db (lN (jB (mB 1) WL)) (lN (jB (GZ (mB 2)) WR)))) (sI 63 (CA (Db (lN Ws) (lN (jB (GZ (mB 1)) Wv)))) (CA (Db (lN (jB (GZ (mB 1)) WG)) (lN WA))))) (sI 65 (CA (Db (lN (jB (GZ (mB 4)) Wb)) (lN (jB (mB 3) Wa)))) (sI 66 (CA (Db (lN (jB (GZ (mB 2)) WC)) (lN (jB (mB 1) WQ)))) (CA (Db (lN (jB (mB 1) Wl)) (lN (jB (GZ (mB 2)) Wj))))))) (sI 70 (sI 68 (CA (Db (lN (jB (GZ (mB 2)) Wo)) (lN (jB (mB 1) Ww)))) (sI 69 (CA (Db (lN (jB (mB 8) Wy)) (lN (jB (GZ (mB 9)) Wq)))) (CA (Db (lN (jB (mB 3) Wd)) (lN (jB (GZ (mB 4)) We)))))) (sI 71 (CA (Db (lN (jB (mB 4) WF)) (lN (jB (GZ (mB 5)) WE)))) (sI 72 (CA (Db (lN (jB (mB 7) Wu)) (lN (jB (GZ (mB 8)) Wk)))) (CA (Db (lN (jB (GZ (mB 4)) Wo)) (lN (jB (mB 3) Ww))))))))) (sI 85 (sI 79 (sI 76 (sI 74 (CA (Db (lN (jB (mB 4) Wd)) (lN (jB (GZ (mB 5)) We)))) (sI 75 (CA (Db (lN (jB (mB 2) Ws)) (lN (jB (GZ (mB 3)) Wv)))) (CA (Db (lN (jB (mB 5) WF)) (lN (jB (GZ (mB 6)) WE)))))) (sI 77 (CA (Db (lN (jB (mB 9) Wu)) (lN (jB (GZ (mB 10)) Wk)))) (sI 78 (CA (Db (lN (jB (GZ (mB 6)) Wm)) (lN (jB (mB 5) Wf)))) (CA (Db (lN (jB (mB 5) Wl)) (lN (jB (GZ (mB 6)) Wj))))))) (sI 82 (sI 80 (CA (Db (lN (jB (GZ (mB 5)) Wo)) (lN (jB (mB 4) Ww)))) (sI 81 (CA (Db (lN (jB (GZ (mB 3)) WC)) (lN (jB (mB 2) WQ)))) (CA (Db (lN (jB (mB 16) Wy)) (lN (jB (GZ (mB 17)) Wq)))))) (sI 83 (CA (Db (lN (jB (mB 7) Wd)) (lN (jB (GZ (mB 8)) We)))) (sI 84 (CA (Db (lN (jB (mB 8) WF)) (lN (jB (GZ (mB 9)) WE)))) (CA (Db (lN (jB (GZ (mB 7)) Wo)) (lN (jB (mB 6) Ww)))))))) (sI 91 (sI 88 (sI 86 (CA (Db (lN (jB (mB 8) Wd)) (lN (jB (GZ (mB 9)) We)))) (sI 87 (CA (Db (lN (jB (mB 4) Ws)) (lN (jB (GZ (mB 5)) Wv)))) (CA (Db (lN (jB (GZ (mB 5)) WG)) (lN (jB (mB 4) WA)))))) (sI 89 (CA (Db (lN (jB (mB 9) Wl)) (lN (jB (GZ (mB 10)) Wj)))) (sI 90 (CA (Db (lN (jB (GZ (mB 8)) Wo)) (lN (jB (mB 7) Ww)))) (CA (Db (lN (jB (GZ (mB 11)) Wm)) (lN (jB (mB 10) Wf))))))) (sI 94 (sI 92 (CA (Db (lN (jB (mB 10) Wl)) (lN (jB (GZ (mB 11)) Wj)))) (sI 93 (CA (Db (lN (jB (GZ (mB 17)) Wb)) (lN (jB (mB 16) Wa)))) (CA (Db (lN (jB (GZ (mB 9)) Wo)) (lN (jB (mB 8) Ww)))))) (sI 96 (sI 95 (CA (Db (lN (jB (mB 5) Ws)) (lN (jB (GZ (mB 6)) Wv)))) (CA (Db (lN (jB (mB 10) Wg)) (lN (jB (GZ (mB 11)) Wn))))) (sI 97 (CA (Db (lN (jB (mB 5) WO)) (lN (jB (GZ (mB 6)) WJ)))) (CA (Db (lN (jB (GZ (mB 4)) WC)) (lN (jB (mB 3) WQ))))))))))) (sI 147 (sI 122 (sI 110 (sI 104 (sI 101 (sI 99 (CA (Db (lN (jB (GZ (mB 20)) Wb)) (lN (jB (mB 19) Wa)))) (sI 100 (CA (Db (lN (jB (GZ (mB 7)) WG)) (lN (jB (mB 6) WA)))) (CA (Db (lN (jB (mB 13) Wl)) (lN (jB (GZ (mB 14)) Wj)))))) (sI 102 (CA (Db (lN (jB (mB 6) Ws)) (lN (jB (GZ (mB 7)) Wv)))) (sI 103 (CA (Db (lN (jB (GZ (mB 11)) Wo)) (lN (jB (mB 10) Ww)))) (CA (Db (lN (jB (mB 13) Wg)) (lN (jB (GZ (mB 14)) Wn))))))) (sI 107 (sI 105 (CA (Db (lN (jB (GZ (mB 5)) WC)) (lN (jB (mB 4) WQ)))) (sI 106 (CA (Db (lN (jB (GZ (mB 26)) Wb)) (lN (jB (mB 25) Wa)))) (CA (Db (lN (jB (mB 16) Wd)) (lN (jB (GZ (mB 17)) We)))))) (sI 108 (CA (Db (lN (jB (mB 8) Ws)) (lN (jB (GZ (mB 9)) Wv)))) (sI 109 (CA (Db (lN (jB (mB 17) WF)) (lN (jB (GZ (mB 18)) WE)))) (CA (Db (lN (jB (mB 16) Wg)) (lN (jB (GZ (mB 17)) Wn)))))))) (sI 116 (sI 113 (sI 111 (CA (Db (lN (jB (mB 8) WO)) (lN (jB (GZ (mB 9)) WJ)))) (sI 112 (CA (Db (lN (jB (GZ (mB 14)) Wo)) (lN (jB (mB 13) Ww)))) (CA (Db (lN (jB (mB 36) Wu)) (lN (jB (GZ (mB 37)) Wk)))))) (sI 114 (CA (Db (lN (jB (mB 18) Wl)) (lN (jB (GZ (mB 19)) Wj)))) (sI 115 (CA (Db (lN (jB (mB 8) WI)) (lN (jB (GZ (mB 9)) WS)))) (CA (Db (lN (jB (mB 37) Wy)) (lN (jB (GZ (mB 38)) Wq))))))) (sI 119 (sI 117 (CA (Db (lN (jB (GZ (mB 29)) Wb)) (lN (jB (mB 28) Wa)))) (sI 118 (CA (Db (lN (jB (GZ (mB 15)) Wo)) (lN (jB (mB 14) Ww)))) (CA (Db (lN (jB (mB 19) Wl)) (lN (jB (GZ (mB 20)) Wj)))))) (sI 120 (CA (Db (lN (jB (mB 19) Wg)) (lN (jB (GZ (mB 20)) Wn)))) (sI 121 (CA (Db (lN Wt) (lN (jB (GZ (mB 1)) Wr)))) (CA (Db (lN (jB (mB 9) Ws)) (lN (jB (GZ (mB 10)) Wv))))))))) (sI 134 (sI 128 (sI 125 (sI 123 (CA (Db (lN (jB (GZ (mB 6)) WC)) (lN (jB (mB 5) WQ)))) (sI 124 (CA (Db (lN (jB (GZ (mB 32)) Wb)) (lN (jB (mB 31) Wa)))) (CA (Db (lN (jB (GZ (mB 11)) WG)) (lN (jB (mB 10) WA)))))) (sI 126 (CA (Db (lN (jB (mB 21) Wl)) (lN (jB (GZ (mB 22)) Wj)))) (sI 127 (CA (Db (lN (jB (mB 10) Ws)) (lN (jB (GZ (mB 11)) Wv)))) (CA (Db (lN (jB (GZ (mB 17)) Wo)) (lN (jB (mB 16) Ww))))))) (sI 131 (sI 129 (CA (Db (lN (jB (mB 45) Wy)) (lN (jB (GZ (mB 46)) Wq)))) (sI 130 (CA (Db (lN (jB (GZ (mB 35)) Wb)) (lN (jB (mB 34) Wa)))) (CA (Db (lN (jB (GZ (mB 18)) Wo)) (lN (jB (mB 17) Ww)))))) (sI 132 (CA (Db (lN (jB (mB 23) Wl)) (lN (jB (GZ (mB 24)) Wj)))) (sI 133 (CA (Db (lN (jB (mB 23) Wg)) (lN (jB (GZ (mB 24)) Wn)))) (CA (Db (lN (jB (mB 11) Ws)) (lN (jB (GZ (mB 12)) Wv)))))))) (sI 140 (sI 137 (sI 135 (CA (Db (lN (jB (GZ (mB 7)) WC)) (lN (jB (mB 6) WQ)))) (sI 136 (CA (Db (lN (jB (GZ (mB 13)) WG)) (lN (jB (mB 12) WA)))) (CA (Db (lN (jB (mB 25) Wl)) (lN (jB (GZ (mB 26)) Wj)))))) (sI 138 (CA (Db (lN (jB (mB 25) Wg)) (lN (jB (GZ (mB 26)) Wn)))) (sI 139 (CA (Db (lN (jB (mB 12) Ws)) (lN (jB (GZ (mB 13)) Wv)))) (CA (Db (lN (jB (GZ (mB 20)) Wo)) (lN (jB (mB 19) Ww))))))) (sI 143 (sI 141 (CA (Db (lN (jB (mB 53) Wy)) (lN (jB (GZ (mB 54)) Wq)))) (sI 142 (CA (Db (lN (jB (GZ (mB 8)) WC)) (lN (jB (mB 7) WQ)))) (CA (Db (lN (jB (GZ (mB 22)) Wo)) (lN (jB (mB 21) Ww)))))) (sI 145 (sI 144 (CA (Db (lN (jB (mB 28) Wd)) (lN (jB (GZ (mB 29)) We)))) (CA (Db (lN (jB (mB 14) Ws)) (lN (jB (GZ (mB 15)) Wv))))) (sI 146 (CA (Db (lN (jB (GZ (mB 15)) WG)) (lN (jB (mB 14) WA)))) (CA (Db (lN (jB (mB 29) Wl)) (lN (jB (GZ (mB 30)) Wj)))))))))) (sI 172 (sI 159 (sI 153 (sI 150 (sI 148 (CA (Db (lN (jB (mB 29) Wg)) (lN (jB (GZ (mB 30)) Wn)))) (sI 149 (CA (Db (lN (jB (mB 74) WL)) (lN (jB (GZ (mB 75)) WR)))) (CA (Db (lN (jB (mB 60) Wu)) (lN (jB (GZ (mB 61)) Wk)))))) (sI 151 (CA (Db (lN (jB (mB 30) Wl)) (lN (jB (GZ (mB 31)) Wj)))) (sI 152 (CA (Db (lN (jB (mB 30) Wg)) (lN (jB (GZ (mB 31)) Wn)))) (CA (Db (lN (jB (mB 15) WO)) (lN (jB (GZ (mB 16)) WJ))))))) (sI 156 (sI 154 (CA (Db (lN (jB (GZ (mB 49)) Wb)) (lN (jB (mB 48) Wa)))) (sI 155 (CA (Db (lN (jB (GZ (mB 25)) Wo)) (lN (jB (mB 24) Ww)))) (CA (Db (lN (jB (GZ (mB 17)) WG)) (lN (jB (mB 16) WA)))))) (sI 157 (CA (Db (lN (jB (mB 33) Wl)) (lN (jB (GZ (mB 34)) Wj)))) (sI 158 (CA (Db (lN (jB (mB 33) Wg)) (lN (jB (GZ (mB 34)) Wn)))) (CA (Db (lN (jB (mB 33) Wd)) (lN (jB (GZ (mB 34)) We)))))))) (sI 165 (sI 162 (sI 160 (CA (Db (lN (jB (mB 68) Wu)) (lN (jB (GZ (mB 69)) Wk)))) (sI 161 (CA (Db (lN (jB (mB 34) Wl)) (lN (jB (GZ (mB 35)) Wj)))) (CA (Db (lN (jB (GZ (mB 27)) Wo)) (lN (jB (mB 26) Ww)))))) (sI 163 (CA (Db (lN (jB (mB 17) WO)) (lN (jB (GZ (mB 18)) WJ)))) (sI 164 (CA (Db (lN (jB (GZ (mB 28)) Wo)) (lN (jB (mB 27) Ww)))) (CA (Db (lN (jB (GZ (mB 19)) WG)) (lN (jB (mB 18) WA))))))) (sI 168 (sI 166 (CA (Db (lN (jB (mB 37) Wl)) (lN (jB (GZ (mB 38)) Wj)))) (sI 167 (CA (Db (lN (jB (mB 37) Wg)) (lN (jB (GZ (mB 38)) Wn)))) (CA (Db (lN (jB (mB 38) Wl)) (lN (jB (GZ (mB 39)) Wj)))))) (sI 170 (sI 169 (CA (Db (lN (jB (mB 38) Wg)) (lN (jB (GZ (mB 39)) Wn)))) (CA (Db (lN (jB (mB 19) WO)) (lN (jB (GZ (mB 20)) WJ))))) (sI 171 (CA (Db (lN (jB (mB 40) Wl)) (lN (jB (GZ (mB 41)) Wj)))) (CA (Db (lN (jB (mB 40) Wg)) (lN (jB (GZ (mB 41)) Wn))))))))) (sI 184 (sI 178 (sI 175 (sI 173 (CA (Db (lN (jB (mB 16) WF)) (lN (jB (GZ (mB 17)) WE)))) (sI 174 (CA (Db (lN (jB (GZ (mB 8)) WG)) (lN (jB (mB 7) WA)))) (CA (Db (lN (jB (mB 13) Wy)) (lN (jB (GZ (mB 14)) Wq)))))) (sI 176 (CA (Db (lN (jB (GZ (mB 4)) WG)) (lN (jB (mB 3) WA)))) (sI 177 (CA (Db (lN (jB (mB 6) WL)) (lN (jB (GZ (mB 7)) WR)))) (CA (Db (lN (jB (GZ (mB 3)) Wm)) (lN (jB (mB 2) Wf))))))) (sI 181 (sI 179 (CA (Db (lN (jB (GZ (mB 2)) WG)) (lN (jB (mB 1) WA)))) (sI 180 (CA (Db (lN (jB (GZ (mB 2)) Wb)) (lN (jB (mB 1) Wa)))) (CA (Db (lN WO) (lN (jB (GZ (mB 1)) WJ)))))) (sI 182 (CA (Db (lN (jB (mB 1) WF)) (lN (jB (GZ (mB 2)) WE)))) (sI 183 (CA (Db (lN (jB (GZ (mB 10)) WG)) (lN (jB (mB 9) WA)))) (CA (Db (lN (jB (mB 3) WO)) (lN (jB (GZ (mB 4)) WJ)))))))) (sI 190 (sI 187 (sI 185 (CA (Db (lN (jB (mB 6) Wd)) (lN (jB (GZ (mB 7)) We)))) (sI 186 (CA (Db (lN (jB (mB 7) WF)) (lN (jB (GZ (mB 8)) WE)))) (CA (Db (lN (jB (GZ (mB 2)) WH)) (lN (jB (mB 1) WN)))))) (sI 188 (CA (Db (lN Wg) (lN (jB (GZ (mB 1)) Wn)))) (sI 189 (CA (Db (lN (jB (GZ (mB 12)) Wo)) (lN (jB (mB 11) Ww)))) (CA (Db (lN (jB (GZ (mB 21)) Wo)) (lN (jB (mB 20) Ww))))))) (sI 193 (sI 191 (CA (Db (lN (jB (GZ (mB 6)) Wo)) (lN (jB (mB 5) Ww)))) (sI 192 (CA (Db (lN (jB (GZ (mB 3)) Wo)) (lN (jB (mB 2) Ww)))) (CA (Db (lN (jB (mB 2) WO)) (lN (jB (GZ (mB 3)) WJ)))))) (sI 195 (sI 194 (CA (Db (lN (jB (GZ (mB 10)) Wb)) (lN (jB (mB 9) Wa)))) (CA (Db (lN (jB (GZ (mB 6)) WG)) (lN (jB (mB 5) WA))))) (sI 196 (CA (Db (lN (jB (mB 1) Wg)) (lN (jB (GZ (mB 2)) Wn)))) (CA (Db (lN (jB (GZ (mB 1)) Wl)) (lN Wj)))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 ar7 c VS
  (pS 18 (pC 20838 11 0x134849670231d8e635ca5f3c16aa939fb8733ed913e3f6a27dae833a5ed217caf663b2123e8044b51230833b5740ca533e4d97e7e4e4f331a523b2542d449cf1ced5aaaa1080411920319fe4be473c4d49daced6aa123b006548a541881d4c69072ced6785676760000cd617b4763b01d48391261756c09a424b38118ec731ae52f9e0b5549cfdc399f6c89f1fb513ed7419d2f690be57b31d9091f424659c088419daba065299f274bf572727998d291d92a16a24e78e76ad5550840208c9018cff25f239e26a4ed676b55091d8032a452a0c40ea634839676b3c2b3b3b000066b0bda3b1d80ea41c8930bab65018a118a535c5aa848c6aa7a5f3c0ec109018d67859dab555d2103e8044b59a719413084ad9e163b2ba4247d09196834e045ae52f9e032820b439ff4cbf576715d4c6c7642459c08a6a3b04a276847192a9385fc1cffa82fc9e6ece93b56aaba4207d00896b34e328261095b3c2841290d719c9d8032aae97cf0424310c6ae820ee6785672ae9091d803452385e5d284ed5aaae9081f40225acd38ca0984256cf0b1d92a1f42465a0d3ced424328208115eea2fe2e7e4e8cf579b1d9090112d669d351d82513b4238c95c9c2fe0e7fd417e4f376749dab555d2103e8044b59a719413084ad9e14209486b8ce4ec0195574be7821218863574107733c2b39574848ec01a291c2f2e942a4ed5aa951090ca0ea634b5aa73b042408b039e165bad53e8a952a1679da840650412120318cf93a33d78996f1d8ec2a64a88486504131a48cb435ca5f3c008bd9f6527cf899db2de3b1d854c8486204131a5a091838633c2b393e80e06670b2dd9c9d854c8480d188e17970a1ba3b1d80ea41c8930bb35562939091f418820c2680c9dab554894820eb6784bc4e8) (pS 40 (pS 44 (pS 60 (pS 53 (pS 55 (pS 52 (pS 61 (pC 20833 1 0x9fb2dcfa2a6a60dbd2a0c40ea634ae0125d041dcd4c067b3c9) (pS 56 (pC 20833 1 0x4b73e8a981c2110ea61985) (pS 62 (pC 16737 1 0x7fd7007032d85) (pS 63 (pS 39 (pC 20855 3 0x107ef7cb3ea8064430816a81a91e54e024b2cc2bdf2cfa07953809520b574d81da0409038c6b3d717e078e9f39bd67a2cae6fd1a4152f40f1840b530d0122ac5a79b03b4207619fc8caf7488e5bcd8280) (pS 41 (pS 66 (pC 20849 1 0x20fdb08c88a702d481d29d03c61121b85) (pS 42 (pC 20849 1 0x26f60fdef9b0967cc88a6d2a8ed089c21c6240e14cdc5985) (pS 67 (pS 65 (pS 68 (pC 20849 1 W5) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0x20785a9038c4986953b4e3231da00ca95517cd82e2ba8017e3e16789) (pS 72 (pS 73 (pC 20849 1 0x2521724ed14980590442d4e1985) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20849 1 0x252192ced14980690442d4e1985) (pS 76 (pC 20849 1 0x20785a9038c4986953b4e3259da00ca95517cd83e52cfbe8017e6616789) (pS 77 (pS 78 (pC 16753 1 0x36734d5382d503ca781e04505585) (pS 79 (pS 80 (pS 81 (pC 20849 1 (kS W5 193 0x11 85 0x15)) (pS 82 (pC 16753 1 0xba414442d85) (pS 83 (pC 16753 1 0x65376814463585) (pS 84 (pS 85 (pC 20849 1 0x2551754ed14980590442d4e1985) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20849 1 0x215db60c88a702d481d29d03c04525585) (pS 89 (pS 90 (pS 91 (pC 16753 1 0x36db5a5382d503ca781e04505585) (pS 92 (pS 93 (pS 94 (pC 20849 1 0x2575f79680ed14980590442d501985) (pS 95 (pC 20849 1 0x2575b6ced149a8be6c1f7967d37d03ca6c044ca88a4204636016785) (pS 96 (pC 16753 1 0xec137c43d85) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20849 1 0x218db90c88a702d481d29d03c04525585) (pS 101 (pC 20849 1 0x2985f95b916814bc059044e5c2d521985) (pS 102 (pS 103 (pC 20849 1 W6) (pS 104 (pS 105 (pS 106 (pC 16753 1 0xbd55a40b41172e2d4c1985) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 16753 1 0xcd95a5da01a8222d4c1985) (pS 109 (pC 20849 1 WY) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20849 1 0x25bcbc1a70ed149a8be6c1faddb967d2742d481cc9c6240b2016785) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 0x25bced14981cd0442d4c1985) (pS 116 (pS 117 (pS 118 (pC 20849 1 0x37b20794e05a9039938c6cba9da293517cd80162cb382cfe785f1389) (pS 119 (pC 20855 2 WZ) (pS 121 (pC 20849 1 0x25d5fe5680ed14980590442d501985) (pS 122 (pS 123 (pC 20872 48 0x28f507c517a03cc420122964cc162c7340808c34812df7c5f7be267cf64de398da3d49fdafa717512945f85540840480e52704035f685f33058b2048e6830d624cfd52395791bc6ca0950271718970a7341018434017282509101ca4ed83a434cc1f0ab1f684ccfcfe5777b06726e731bf03b37867ab486843a8bcc4251c016204a660b1639a040461a4096fbe5784c267c0d2f87e3501e37809a983481252768e1c60018a2aa17ccc162cdd03f61c6789a434a2db10717512945f8539a080c21a00b509101ca4f48d9982c5957f15ecc4e933f448e55d5d2f8665691b28e40784d480e309306949da38a2f392ccc0058b1677009e04cf1328e84898846f0101406a43c81252768e1cd144d42f9983e4163e02c88cf0a107184983440600b5093a6123a52768e50be660b1639a3a9e17e67899f982795636534a9938b8c4b8594d426ce68a263108de020280d4878048a58d1ca17ccc162c40980cf0b2a11018434016a12392901ca4eda0a17ccc173cc899f1615cab098df21467bb24f09caca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e04d480e627184880c016a2aa17ccc162c734784cf0b54754a6a041ec2d49b4e9a84079cd020200c508d0be660b1628d98a885237870cf0b506d3a698a38135203989c612203005a8aa85f33058b1cd1c133c2d3a148da54d3203cc4451b0089c5585a64291b4a62228e04d480e927407804522ac2d2a9146950b680e68a26a17ccc1d4491e407804562c51c080901cc4e30d804cf0b44a13680b3e20e6168059f68e267426a4073138c2440600b51550be660b9e39a38267859f2e78406016085a034e68a12203949db3942f9983333ba4cfd123957574be19919e426db3899d4079888a3601138ab0b3a84db670c4451c09a901d24e80f008a455859c4da693274c265c41ec2cc1b2c9974079cd020200c508d0be660b1628d98a885237870cf0b2e6cb165441cc2cb2728f9058fa64ce6859509a901cc4e309101802d466d166165539451834bd32651c213841c612203005a049f20b1f39a39267cc2572ae272b86e36510916c9264d01e62228d8044e2ac2c9a122d92311147026a407493a03c02291561649227c82e3c420c2c8251cb8f39a289802c81109a9c19858f4723528b39a289811881109a9819858c45a10ed884c4a03cc4451b0089c5585893c210ed88311147026a407493a03c022915616210e864a09f0ab2039a289802c81109aa0198585261101e7341018434018d83509146e85f33058b1025a133f648e55c789e178d84360d01e51c09a901cc4e30d9411cd144d42f99800b162ce099fcf0be1389834120527f39a289810081109a981985803fa0f8d7d311147026a407493a03c022915615f4f8) (pC 20849 1 0x29e95ee6c1fe5abd67d3dced0a702d481cc9c6240b1c16785)) (pC 20849 1 W7))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 W0))))) (pC 20849 1 (kS WY 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20872 2 W8)) (pC 20872 3 W9))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 _h8)) (pC 20849 1 0x298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e16785)) (pC 20849 1 _h9))))) (pC 20849 1 0x2575570e5c64b85)) (pC 16753 1 0x2ae35a16a81d5382a822e5d011985))) (pC 20855 2 (sD WZ 43 4 0x3100001f5e45ef76d2491c6aca0110673f84ca9ad6a000000f31304be3c4f3989f))) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 _ha)))) (pC 20849 1 _hb))))) (pC 20872 4 (sD W9 71 2 0x100000018daf36c0713c84438cb39ed5ff15401206808a849421cd619991d46f89bd34aabb4aa18288f0c0852c491bcb667613c50d74e71881c545a5d311332f80ae40884d4c0cc2d7))) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 (sD WZ 12 4 0x40000010e89ac9103e45e423447266e6a42122d2a6978d19d44263885f))))))) (pC 20849 1 _hc)))))) (pC 20872 4 0x4078de026a60d204949da3871800628aa85f33058b3740fcf319e267610b279f2c7cc42378080a03521e734204949c018a3370b30af0a20c2c8c44135203949c612203005a8a9a5d33058b1cd1c133d23789b2510676103f51818886f0135204949c40600b58ab0b24339a2898202011a20ccc1e7cb1f4879ac4a584291bc38a67c789e1989785106760a3035884d480e5270152044e2ea086616c560)) (pC 20849 1 0x28f250db08e5d494a5f85)))) (pC 20855 3 _hd))) (pC 20833 1 0xa790fd57a0f342048b64f07fcb7cfa04119a425ded95e273f7e26773cd))))) (pS 41 (pS 57 (pC 20833 1 0x25bb393b0a980d2110ea71985) (pS 54 (pC 20833 1 0x11d8ec07520e44985) (pC 20872 35 0x30e556681039a0064a12c29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf1343c0809429a38a2f38c004666103f79f2c7cc4292c2148de1e533e484f0cc4bc1566718080804667b13681f9884a504231852c67e21f866242903f52018886081354069cd002480661501e37809a983481252768e1c60018a2aa17ccc162cdd03f3cc678989b1cd0846527015204420303fa20ccc162c378604cfc08ae45a6fd05f0cc8bc0e30135006284921e37830694b1a3942f9982c58812dd03f3cc67895201c60202011a20ccc226cf3e6972c7ca366272118de1c33f10fc3312f027493e26cc4639a2894032812487908c202309306949da3942f9983d2963f2099e16883136407840461a409293b47188ca2f391806a660b45743a5701dcd15cb3cd46203c6f01353069024a4ed1c38c003145542f9982c59ba07e838cf1313639a108ca4e02a40884058974509983d2963e378684cfbf93c674d99cbe19917851424b31364079cd08461011849834a4ed1c517ccc1eacb1f01640267ce82f92e2501e37809a983481252768e1c60018a2aa17ccc162cdd03f50c678992c9c6144c101008b56285f33082bbd5963e62128da4b0852378814cf9213c3312f082bb56101e62128e040461a40992c9c6144d42f9983d5963e02c804cfaf65f27c4ac28c313682b9cd0c4442309a8c2501a90f29380314553307af2c7e0133c2d1864cc734512ccc226cf6573034bd63e91d28e108cc4e10118480b22133c2a03c6f01353069024a4ed1c38c003145542f9982c59ba07ec38cf1326638c28982020116b250be6610637b2ac7cc4251b49610a46f10299f242786625e1266831b590e30a26407988402452ca17ccc1ecab1f0808c348130099fa74be39896451a226d06339a1888846135184a03521e52700628aa660b16784cf0b468407840461a409293b47145f136391ccc0058b166ce62fb4f248be04cf1b26f5349cd0625c2a03c6f01353069024a4ed1c38c003145542f9982c59ba07ec38cf1313639a108ca4e02a4088405a3942f9982c586f0c41b8e33eb84fa8d2b86645e113673735c58d891d39a14708466270808c2501a01950950be660f6b58fc8267857144d9cdc91e4079cd08461011849834a4ed1c636006542542f9983dad63f2099e15b926f6361c6144c01a40884d4e0cc2b61bcf6b5b50841856b2da94d20164089c5c26a606615a8d2683199946189b3d95cc0b20517a474e6851c211989c02cc166159546189b398123c80f39a108c202309306949da38a2f9983d7963e02c884cf0ac06144da0aef5e5901cd026a0164062844c44423293b055855e2b964f565aa88418556514226c80f39a108c202309306949da38b55517805a660e0ee68ae59e4aa94124f6259c6144c01a40884d4e0cc2a593cf4a5a48841854a311969273400c902d85a20c4d901e1011869024a4ed1c62328bce4601a9982d15d0e95c07734572cf3518925a2a03c6081353068048a58d1ca17ccc226c718211b4e6858cfa30ae4f8d275106490734512b4bd68a51c3140c1026a80d4878049a2cc2c92168a718513005902213538330a904540fda8462218204d501a90f28e004922cc2a1104803f2acc26a50831500b102430d99ec4d9650718211b067f644f924a8f3e61cac80e68019285b0a7c99eaace860d2f48a0c1026a60d28e004a26cb2838c108dcd4c0672cf24f566))) (pC 20872 12 0x30e556681039a0064a12c29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf1343c0809429a38a2f38c004666103f58b18852584291bc3a267c96570cc4bc1566718080804667b13681f9884a504231852c67e21f866242913681f9cd0c44423293a8a402d4416974cc101e101186b93aff4ce59f8e2b8df9b441407840461a409293b47145eb2901644d8e473306fd1f8133f484f16c6a0a07ea403110c1026a80d39a004900cc29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf12a4038c040402344199844d9e7cd2e58f946cc4e4231bc3867e21f86625e0805a2a03c6081353068048a58d1ca17ccc226c718211b4e6858cfa30ae4f8da20c920e68a25697ad14a3862818204d501a90f0093459859242d14e30a2600b204426a706615208a81fb508c4430409aa03521e51c00924598542209e7cc395901cd003250b614f84e3f4cf5567430697a45060813530694700251365941c60846e6a6033967927ab344d8e301352039049853648dd872718513006902213538330a72))) (pC 20833 1 0x29e4b73aea95b795c0ea71185)) (pS 19 (pC 4449 1 0xa616b85) (pS 19 (pC 20838 2 0x9db2dd6aa131881d4c6883016a48f294820ed0e7859db2dd6a9d854c84c6207531a52083811633c2ee) (pS 41 (pS 55 (pS 52 (pC 20872 20 0x32d548071700ca048a1cd1ca17ccc162c61309a8c18812e19e14c26135183080c016a12a20ccc1a5cb1639a146c812d8113d0319e268830af6a128bd01e62100894b2660b1639a10a426a306714cf8f93c73132488579c5d44a622409840802480661649061309a8c1840600b5091cd28a13306972c58a3640970cf8113c9b1290af5141a9ca2f407996802252c9982c58e6842909a8c19a533e3e4f1cc4d18597273409a8c18406019305a04d42533075baee123a52c204c026785a283add972a2f48e9cd0034812309947142cc2dca8a0eb75dc28bd23a016409184ca38916616e0eb748f1969026407e16dcb4a30c975ab0717512945f85a34356cc26135183080c016a129983d7963e73428d9025c577b15cbfc9a3442d8c42813287347145f33048780b162c73409a8c18812f099e168f50b6311204c26a306101802d42533058b1cd0a1c40970cf0aa74039a048a1cd1ca17ccc162c71830984d460c40968cf0b27553a1c5c625c2c9d4c26135183080c016a1239a1439a3942f9982c58812e299f5326c4ba9d147a517947101c90f30981ce660f6b58f9cd026a306204b9b9a4f2cf25cd47a7b5ac8145e51c407243cc260169981cd026a306204b9b9a4f2cf25acf4b63424baf5e5901c6144c016408840900cc2af24bad5b39a289a85f33028e203921e6130162c5826a306204bc267855b2ea8c2d58517ccc0a3880e487984c058b1639a04d460c409704cf0ab0615141a9ca2f998147101c90f30980b162c73409a8c18812e099e1538a06a1290285f33028e203921e6130162c58e681351831025c133c2a11048065a9cd007030d616d533d75a00e162c73409aa03142491d30994b080e203185b92678599ec8dce68a26a183ad1a5e91d01c2048c2651c60b30a7a91bbad0e68a2648f00e1022707e16d070) (pC 20872 32 0x2882c3939a04d403280c5094cc1e7cd2e58f984ca36306204bc26785a20bad1480d2f48e984c02452c9983cf963e71809a8c18812f19f4b8671cc4cafd48073418970b2bf38c289826a011a284cc215eb164879884a5842918338a67c7c9e1989a2842bcc4481339a04d4018a129982c58a1c306204b46785af5f900eb44dd883d85b4514257c734512b4bca9860e61657c71851304d40234619982c5921e65a29610a460cd299f1f27866264a873451299690261020091c198592a04d402470ca30ccc162c6132870c18812b299f8115c9ba80ae318d542d2f946192e9c6144b330697947101c90f30980b162c1351831025e133c2d1a1ab6a2f09a8048e193307af2c7cc2651b1831025b947e14cf134686b228bce30135008ccc216cb16310946d25842918338a67c949e1989a3d42d8c4481339a04d4018a129982c58a1c306204b46785b629d00e6812287347285f33058b1c60c261351831025a33c2a9d026a012386521a660b16309943860c4095e21f8533c4d21a504718512ccc1a5e51c407243cc2602c58b04d460c409784cf0b48d6bea8bc26a0123864cc1f0ab1f309946c60c4096e51f8533c4d236122a2f4c498850260122964cc162c71809a8c18812e19ffa15c731348d95ec244e68a25697988902651c483b0ad8828e2038e30135006284a85f33058b184c60c40968cf0b2bd6c41c6144d42f998147101c90f30980b162c1351831025e133c2c42f522a46a62501e50e68e28be6606130162c58e301351831025c133c2c4a352826be9c6144d42f9983e15640016408984ca3610c1831025e33c2c2a504d7d38c289a85f33028e2038022b1630984d460c409704cf0afa82431d147a73728bd23a61300914b24ea7259982c5826a306204ba5fcce0cfa5d338e6364ea71851301cd02290f30994b1a3942f9982c5885210c1833c67857551e9cdc91e4079439a38a2f998184c058b1638c04d460c409784cf0adc733d28d0d64517ccc237496739a14708466270162c5826a309704cf0a96729380b28f4d5b9982048e301352038c356176e2797fd923ce665f16f449d468517a59cc260122964af237472521204d6660b16184b8267d2e8de39d9c9e0f8da3d4af0e30a2699846e9ac851c407243cc2602c58b109026a309804cf0b78ba51a12ce80f287347145f33030980b162c71809a8c18812e099e159d47a6b228be66051c407243cc2602c58b1c6026a306204b8267857a321a0e606ada474c260122965186660f5e58f9c6026a306204b8ff317cbfd2e19c73cd5b39812be20f6158125d6ac1c6144d42f9983d7963e95f407946c02262a21484d460d019e157d25d7af2c80e30a2600b20442048066157925d6ac1c6144d42f998147101c90f30980b162c1351831025e133c2ac174c22a6347189680e38c006542542f9983d2963e61309a8c18812f19e1530f4a625ac80e68019285b0a94a28312d45e51c407243ce3061300d4cc162c1351831025cdcd27967929650209e7cc395901cd003250b614f89bb3098048a58c3938c4cf56501351831025633f132b95727278ce34a933d51834bd37661300914b187271958b04d460c4096cdd2f8133e4dcce398d3d4cb58729bb4079c60032a1230994a026a306204b06785bb4cb587271809a8069018a1230994a060c409584cf0a72)) (pC 20833 1 0x96e64c3a8c610602d491e59dab54a41096173fe52baf89)) (pC 20872 6 0xf3e4dda03cc261351831024a4ed1c58fa8a685f33038c0045e33c2bcf9872b2039a0064a16c29f265ac394dda03ce30019509184ca501351831025833c2dda65ac3938c04d403480c509184ca50306204ac2678539203cc261351831024a4ed1c58aa8a685f33039a0045adb332df24d0f3e4dda03ca1cd1c58f984d44f42f9981c6026a30620480b1e33c2bcf9872b2039a0064a16c29f265ac394dda03ce30019509184ca501351831025833c2dda65ac3938c04d403480c509184ca50306204ac26785392c54a3880e309a89e85f3304879cd026a30620480b1adb332df24d04e))))) (pC 20838 4 0x9a424b382aa793c041ad539898dbd8af6fc6833dca23a098a2cae3fb259c250c641a048e653c9e0425203cf9393d8965f3302bab91a793b55836e5aa840ad9a7194134091cc212d678529390816a09a4269e35b55c04a76ad5398b0e7e2e17e7fb247c9144b384a18c834091cca793c084a4079f2727b12cbe6605757234f276ab06dcb550815b34e32826812398425acf0a52754)) (pC 20838 8 0x4ed8ec840fa041018a492a16c24669d740c96873c2cb73e8a9508000292c2a543261d4631092ce04a5b9d89dab556dba15ec94579bcd9db2dd6a9d854c84c6207531a52083811633c2a60a616b854dba3b1d80ea41c8930bab62100245b0250c631ab9dae52f9e076084b0b9fea8beb6265b9f454a840001496140916c3b01d6769935d032884a539fbacbec9c2f998d9db2dd6a9d854c84c6207531a52083811633c2a60a616b854c1d4a435c6727600caaca5f3c23b212188635741237b3c2cb76727615301a4221d4e330bca3b1d80ea41c8930bb356e2938a70123261d4630839dab54fa1095276eb2fd9e4a17cbf3676ad54263103a98d10602d489f429041d8cf0a982985ae1530752900b1090c431a20e76ad53e841d61cf928ae5e27568)) (pS 42 (pC 20838 7 0x3a94835449e76b3b5aa7606481956684589b2471fc9676760000cd617b4764a85a8939e39dab55542100823240633fc97c8e7898ec7603a907224c2ecd45a893848192834fa0830193b5492e85873e137ba471fcdd0b54ec075018a44a41a74d53b4940c95a73eb44f5312ae9081f40ea048a330b3b63b2ba4a8840fa0122d848d741a7082325a1cf0b1d8ec07520e44985d8951080122d91d9739f424680aa3131d8ec07520e44985d963a6a2ce9a894048192834fa0830193b541cf8704dee91c7f4744e) (pS 60 (pS 39 (pC 20872 9 0x26a5080162044e3062749510a265a309504cfc9c579ba4707f36878a2f4080048a5933089b2450e68423594189c202309704cffd45f1cc4c4d8e30135203904985361aa878b155179470c4e02c49510a021132d39a0c258933e208e0f893450f265b23738ba895a5eb1548a1470c4e4280840c24058e499e16878a2f4079470c4e4281bc042402333038c2c67f488e2decf2bebc23ea313639a108ca506270152044202d1ca17ccc06f0c099f5b15ea385f4e615917844d8e68423294189c054811080b47285f33018530267e6729e2baa385f0cf4428f3e58fa03c26a407294189c022d1ca17ccc0e303096cceef099f5b95cab1af3e61cac80e68019285b0a7c4dda03c02252a59390a026ac3938cb47285f330184b4267e289e31f565707c6dd987271809a8069018a11293a4a885132d184ac267ee91c1f127289b1c6026a40720930a6a3648dce68a2600b204521e13520394a0c4ed1ca17ccc0612e0199f1ae672ac4d0f207ea2f4079884a38012998040461a4095941cd1bed95e275f899cb3cd75a2474a4e02c40910a020e30d68e50be660734604cfd1c2fea78af70d2b84fa303f75a247901e62200894a964e135203a85185b41fa46e73451300e102213530330a70351a0dc58) (pS 44 (pS 55 (pS 52 (pS 63 (pS 62 (pC 20872 3 0x48dde7cb2039a289802c811086101ca4f33d1018c2da933f448e55e43f1a1071834cf646e73451350c1d68d2f58aa474a3862701638267fcf2f84e2667b23739a289a860f3e75a34bd64091e407947002262a214041c6131099e16d07a) (pS 66 (pC 20855 5 0x52085a9038c488181c185953a953574d83df2cf9da382cf49bc4d20b61297cd83df2cf94e2072479da0089951138438c4bc2cf0b0416a40e54e070a5482276937af7cb3e206316c4b3f36791c66369066f64dced1498a6185a416c252f9b07be59f29c40e48f3b401132a2270871897859e1609e9c20fdb08c88a702d481d29d03c61121b856a) (pS 41 (pS 64 (pS 65 (pS 68 (pC 20872 3 WV) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0xb1da71919038ed00654468be6c171523cca889c21c625e16785) (pS 72 (pS 73 (pC 20872 4 0x4921692734513005902254c086101cc4ed1ca17ccc040630b7a4cfd52395625d80c4648e953084e107184880c016719a2828aa660b45753f2f8933c4d141d80b49517a474a38102203989c02ca1661540989243b01692734513247802c811403f0b80) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20872 3 0x924312ce68a2600d2044218407293bb028a13307a52c7c40630b824cfd12395791dc6d141d80c4b517a474e6851c081101cc4e01a58b30aa09243b018967345132478034811403f0b80) (pS 76 (pC 20849 1 0xb31a7192d038ed00654468be6c1f2967d23cca889c21c626016785) (pS 77 (pS 78 (pC 20872 3 (BH WV 92 2 0x321ee4221494c8e1cf2a6943434474c6d3)) (pS 79 (pS 175 (pS 80 (pS 82 (pC 20872 3 (BH WV 53 4 0x47140a677140c7dc38c2859f3ccc2e3737002ec77)) (pS 83 (pC 20872 3 (BH WV 40 0 0x8e281acce2821e985da6c413606956240af11593c49d3)) (pS 84 (pS 85 (pC 20855 2 0x12a8baa768a4c02c82211840e54f4c3360206316d4b3f448eabc8fc6d30aeaa9794e207008cd82479da1951138438c4b42cf9d05f2d89c2) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20872 3 (BH WV 79 2 0x1058aae71708d88f0414c00289a8f92a3f19f)) (pS 89 (pS 91 (pC 20872 4 0x101e3780869024a4ed1c101802d45542f39a4cc162cdd03f41c67fcc331b2596ac1cd144c80f32d0044a5942f9983d5963e4291bc0405e533e3c4f1cc4bc2374717211949c05481109ab47285f33058b0c199a04741c267e0c57a7317c33231ba39a040880e412616e8d5b32d147026a407493a03c022815614d4b4) (pS 93 (pS 94 (pC 20849 1 0x2575f79680e6149805904420901985) (pS 96 (pC 20849 1 0x2575b6ced149a8be6c1f79d8167d27903ca6c044ca88a4204636216785) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20872 3 (BH WV 79 2 0x1088ad671708d88f0414c00289a8f92a3f19f)) (pS 101 (pC 20849 1 0x2985f95b916814bc059044ed023081ca9e6c040c62dc967ea91d579378d) (pS 102 (pS 103 (pC 20849 1 W6) (pS 173 (pS 104 (pS 172 (pC 20872 3 (BH WV 40 0 0x14e289b32e2821e985da6c413606956240af11593c49d3)) (pS 105 (pS 106 (pC 20855 2 0x1db97a95a527421c62440c058c2ca9da728be6c0ed1c167c411d5625db97a95a5278059044c1f85dc) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 20855 2 0x1db99b15a5274ed021c62440c068c2ca9da728be6c1fad67e0167c411d5625db99b15a5278ed0069044e1f85dc) (pS 109 (pC 20849 1 WY) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20872 3 (sD WV 16 1 0x18b9afec29199a4be44561713b91056b7a2d5118ccd653fd85dd7cb528535)) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 (iY W0 61 0x12de768a4ca0e9205161405a80000000004fa31a56e00c3)) (pS 116 (pS 117 (pS 118 (pC 20854 2 W1) (pS 121 (pC 20849 1 (iY W0 61 0x12eaff2b40d80b4e422d6c1fe9ed111e8df73b4456e00c3)) (pS 119 (pC 20855 2 (iY WZ 200 0x2078f41a5605ff5aea1a4ce891261785018c73857f233de583f5f81)) (pS 122 (pS 123 (pS 124 (pS 125 (pC 20854 2 (BH W1 93 0 0x1d145e437c452564240a55af474a3678719)) (pS 127 (pS 128 (pC 20870 2 _hg) (pS 129 (pS 130 (pS 131 (pC 20870 2 (sD _hg 138 1 0x1ffc79dbce836ac16389142fd5933451350be66002c58b38267f3c2f84e275)) (pC 20872 42 0x7341018434017282509101ca4ed83a434cc1f0ab1f684ccfcfe5777b06726e731bf03b37867ab486843a8bcc4251c016204a660b1639a040461a4096fbe5784c267c0d2f87e3501e3780869024a4ed1c101802d45542f39a4cc162cdd03f41c67fcc331b486945b620e2ea2528bf0a7341018434016a12203949e91b33058b2afe2bd989d267e891cababa5f0cca84d480e527184880c016a2a408b47285f33058b1cd1b5371c267d70570fc6d23651c80f09a901c61260d293b47145e72599800b162cee013c099e24d528e84898846f0101406a43c81252768e1cd144d42f9983e4163e02c88cf0a107184983440600b5093a6123a52768e50be660b1639a3a9e17e67899f982795636534a9938b8c4b8594d426ce68a263108de020280d4878048a58d1ca17ccc162c40980cf0b2a11018434016a12392901ca4eda0a17ccc173cc899f1615cab098df21467bb24f09caca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e109c20e309101802d454811a17ccc162c7347c4cfe00ae1f89aa3aa535020f616a4da74d4203ce68101006284685f33058b146cc544291bc386785a8369d34c51c213841c612203005a8a902342f9982c58e68e899fc015c3f134e852369534c80f311146c02271561698135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b0a46d29888a38135203a49d01e01148ab0a6aa55228d2a16d01cd144d42f9983a8923c80f008ac58a38101203989c61b0099e1689426d0167c41cc2d0133a59f213841c612203005a8a9022d1ca17ccc173c734744cfe20ae1f899f2e78406016085a034e68a12203949db3942f9983333ba4cfd123957574be19919e426db3899d4079888a3601138ab0b3a09a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d84db670c4451c09a901d24e80f008a45585354e26d34993a6132e20f61660d964cba03ce68101006284685f33058b146cc544291bc386785973658b2a20e61658135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b3947c82c7d3267342ca84d480e627184880c016a3368b30a6a954e51460d2f4c9947084e107184880c0168127c82c7ce68e499f3095cab89cae1b8d944245b249934079888a3601138ab0b2609a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d848b648c4451c09a901d24e80f008a455853549244f905c7884185904a3971e734513005902290f0838c2440660b293b47285f330784cf8823956263d1c8d4a2ce68a260462044218407293b62285f3307c52c7c40630b7a4cfd52395791bc6c622d4867c53621640a2f00b2044e6810c203949e660203185b9267ea91cabc8de36290876c4262501e62228d8044e2ac2c49e0135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b0876c41888a38135203a49d01e01148ab0a6a8843a192827c2ac80e68a2600b2044218407293b60e85f3301018c2de933f548e55e46f1b0a4c2203ce682030868031b06a1228dd0be660b16204b4267ec91cab8f13c2f1b08)) (pC 20865 1 0x2504a8138b8c4b85)) (pC 20865 1 0xa81080901ca4e0806bed0be660b164091cd061ac499faa472af2378d))) (pC 20849 1 0x29ea5fdbf4e5d494a5f85))) (pC 20849 1 0x29ea1f14bd03cc84048ab26c1658ed0204634825bef8bfef8b3e7b26f398d)) (pC 20854 2 (BH W1 29 0 0x19182e9658e98950d70af5582250b2705152e34ab7400003b0b))) (pC 20849 1 W7))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 W0))))) (pC 20849 1 (kS WY 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20865 1 (_sR W8 241)))) (pC 20865 1 _hh)) (pC 20871 2 _hi))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 _h8)) (pC 20855 3 0x29a1b6c89c2d462440c02d4aa6c1f7967ced19177b0bebf84cdfa2cae1fd1a686db562197e174298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e167856a)) (pC 20849 1 _h9)))) (pC 20855 3 0x81e3f011a41254ed38206016a5545e769360b2cdd03f8399ff3198d9596d83b452640f35a0112aca2f9b07d659f2291f80817959f1e279cc4f84ae9da29291385a8c4881805b6dd17cd83eb2cfb62cfdd85f5584cdf4595c3e46574e5d494d682d481ca9c0a90452119856ab4))) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 _ha)))) (pC 20849 1 _hb)))) (pC 20865 1 (kS _hh 249 0x29001 92 0x1500e000002f))) (pC 20871 2 (sD _hi 32 4 0xa400442908aa57921c22829b20c2637916db2e0bd69886709680c1f9889e3989f))) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 0x2078fc046904953b4e081805a955179da4d82cb3740fe0e67fcc6634b31a7192cd347e0205034ed006544a8be6c1f2967c825e6785f0)))))) (pC 20849 1 _hc)))))) (pC 20872 5 0x510607e6221bc041901a90f204949c40600b5154cc162c734784cf0b43c2a3b47145e73408080466610b258b18852584291bc38a67c949e1989a20c2c8c44547213841c612203005a8a9a5f33058b1cd1c6333f744f1cc4d91e103f311151c6f0106204a49d01e806e15480734080804688333079f2c7d3866b129610a46f0d19f807e19897842c8d62210e16164622213841c612203005a8a9a854419983cf963e73476a85740cc667c4c6f1b64b123a882a40998350938680f28d8044c544295941cd020230d704cf0b86)) (pC 20855 2 0xa3c9436c2397525297e1650d500ed064d8586)) (pC 20855 2 (BH _hd 124 0 0x191c71420d521d9d98432dc4ce5022d8fb90de8bc832d4d2d7f))))) (pC 20833 1 0x14f25bc3f41e684208cd21259dae2af3e93c17402c7873e922bcd89)) (pS 53 (pC 20855 4 0x2078fc05a986904953b4e1cc006295517cd82cb3740fde667898b63b42232a702a41108169ca2f9b05a81f86059f5b15ea385f4e62b23e116c76844654e054822102d3945f360b50314c0b3f3394f15d51c2f8cf44522d8e602d481c849856c) (pS 57 (pC 20833 1 0x3393b01d40d20c5225a893ced5d032561cfdd238f89) (pS 62 (pC 16737 1 0x7fd9cdc0fa03252d85) (pS 196 (pC 20865 1 0x371187251c4071c60032a11a17ccc1e7cb1f48798a884e107184c026785) (pS 61 (pC 20865 1 0xdc4517ccc187273400c94a884e13579f2c7c612cfa41bcf7099e91bf648e0f91) (pS 65 (pS 180 (pC 20865 1 0x510667af3e75a371163ea2f48f203ce3051b00898a884e135184c126785) (pS 64 (pS 77 (pS 191 (pS 66 (pC 20865 1 0x257ed4238c289a85f33028e2038022b1648798a884e107184bc26785) (pC 20872 35 0x12486a11cd144a64d28d909d652016408a85983f134416a128bce30135008ccc215eb16310946d25842918338a67c949e198992442bce68a25311040880e5270152045410cc2d78a524f6231cd144a54700c98a884e13568e50be660b16184b8267ec91c1f12016408a43ca8e429313b47285f33038c04d4612c830ae9ba4cfed2395634cb41351831024a4e02a4089c31a9d42f9983d2963ed19e1b1c8e318d92a1cd144a65a081101ca4e02a408a4219855a495026a01138614a884f4619982d48612a899f7f0be4dd3a2f8c6130fe972b83e568c325d38c2896660f56697ac7ca3880e4878044c544270838c260133c2d1a1ab6a2f09a901ca4e02a4089c32660f5e58f8c25b9447226784c6f1b4686b228bce30135008ccc216cb16310946d25842918338a67c949e198985b188820440729380a902270ca3d4cc162c30965089e04cf487636d92756361cd144a019295109c26ae6eab9347285f3305988c25e133ece2b8efd595c1f1b27509a8044e1852a213d21a660b16184aa267e042f937500be3184c3fa5cae0f95a434a08e30a2599834bca3880e008ac5921e62a213841c612f099e1691ad7d51784d480e5270152044e1933058b0c259d30267a46f1a107183523657a734512ccc1f14d2f58fa624a3862701638267fcf2f84e2426a40729380a902270c68e50be660b16184aea71184cfc613c63ae0ae1f9195eb620e30a26a17ccc0a3880e008ac5921e62a213841c612f099e16217aa46be29640a2f4c49470204407313805942cc2c5291a9894079439a38a2f998004562c718315109c20e309704cf0b128d4a09afa71851350be66051c407004562c90f315109c20e309784cf0afa82431d4e6e48f203c02252a21384d58d8719ab9347285f3305988c25e133f1c4f18fab2b83e35b947a63628bca3880e38c0046ae5330487acc4c544270838c25e133e7617c6b12d8ab951e9ed6b1f499203ca1cd1c517ccc0e30011315109c20e309804cf0ae4a3d3dad640a2f28e20380233304879c60c544270838c25c133e7417c5b12d67a51a2578734512ccc1ecad2f58fa59ca38102203989c61202c784cf0b2bc6b21c6144d42f998147101c01158b243cc544270838c25e133c2de1914684b3a03ca1cd1c517ccc1ecab1f38c0044c544270838c25e133c2b3a8d0f656adac8145e016408947100ec2b29a125d7af2c80e30a2600b2044204806615781071835185ab6a2f9983d79cc0b1f48e9c60a3862701638267fcf2f84e264bae6038c289923c80f00894a884e13568e50be660f5e58f8c260133fab2b83e258125d7af2c80e30a2600b204420480661578b65d5185eacb20517947101c011998243ce3062a213841c612e099f3a0be2d895630a4a8b5238c289802c8110811c1985522a24901350089c30a54427a284cc168a309544cfbf85f26e9d17c630987f4b95c1f2ad4e057204521e51c315109c20f4619982c58e303096f862fa933c4d14257c734512b4bca9860e61657c71851302b902210230330b7cae5185a9ca2f998147101c01158b243ce3062a213841c612e099e1584a02a6347189680e38c006542342f9983d2963e90f315109c20e309804cf0a984e149e94c4b5901cd003250b6152924f6259c6144c01a4088408e0cc2a593c54768e311901c71800ca84685f33058b243cc544270838c25e133c2a3a4901350089c30a54427a284cc168a309544cfbf85f26e9d17c630987f4b95c1f2b45062328bca3880e38c0046660b4548798a884e107184b8267ce82f8d625408c9242d14e30a2600b20442047066151490)) (pC 20865 1 0x257ea4039a0c4b85)) (pC 20865 1 0x1d6891d32684d460c409293b47148142f9983cf963e7180163c6785)) (pC 20865 1 0x2882a409983cf9d68d2f58fa474e3051c081101cc4e3090163c26785))) (pC 20849 1 0x18e4ed02d4065031444aa889e905aba6c1ef967c625c167a4dfb2470f8d)))))))) (pC 20833 1 0x53c96e75d52b6f2b849c240c910602e76ad56c73f7617eae8b2b8f8d)) (pC 20838 4 0x53c55e8400916c9e11d92a1f4246ba0d3841192e0e7fea2fb9894a80b0d512708e844ec4ed5d03255b2467639fba8be66363b1d80ea41c8930bab653c55e950ae02c35449c238c91073b56a9f4690f3f7e17cbc4e8))) (pC 20838 2 0x9a424b382aa793c041ad539898dbd8af6fc6833dca23a098a2cae3fb34f276ab02ce4a024a0d054db8e62839fdd23ddd23bfa23815a1eace)))))
  h (by decide +kernel)
private lemma idD {a q o k p v r i l j e c:ℤ}
    (d:aZn a k p v r i l j) (b:ayg a k v r q i l)
    (hq:0≤q) (ho:0≤o) (xf:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (ee:0≤e) (de:c+r-(c+r)%2≤2*r+e)
    (xh:(q+o)/2-(q+o)/2%2≤e):
    0≤294*a-851*(a%2)+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j+718*e:=by
 unfold aZn at d
 unfold ayg at b
 dsimp only at d b
 obtain⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,yK,fr,kr,ap,rp⟩:=d
 obtain⟨⟨_,fq⟩,_,fl⟩:=b
 by_contra! xg
 have f0:0 ≤ a:= by clear*-a0;omega
 have f1:0 ≤ l:= by clear*-ll;omega
 have f2:0 ≤ (1)+(-l):= by clear*-ll;omega
 have f3:0 ≤ i:= by clear*-ii;omega
 have f4:0 ≤ j:= by clear*-jj;omega
 have f5:0 ≤ (1)+(-j):= by clear*-jj;omega
 have f6:0 ≤ (1)+(-l)+(-j):= by clear*-ll jj lj;omega
 have f7:0 ≤ p+(3)*l:= by clear*-pl;omega
 have f8:0 ≤ k+(2)*l:= by clear*-kl;omega
 have f9:0 ≤ p+(3)*l+-4*j:= by clear*-pj;omega
 have xi:(0 ≤ (-j)\/0 ≤ (-4)+k+(3)*l):= by clear*-OT;omega
 have xj:0 ≤ a+(2)*v+(-i)+(8)*l+-8*j:= by clear*-ch;omega
 have xk:0 ≤ a+(2)*l+(-(a%2))+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have xl:0 ≤ v+(4)*l+-4*j+(max 0 (-(a+2*r))):= by clear*-v0;omega
 have xm:0 ≤ (4)+k+-2*(max 0 (-(a+2*r))):= by clear*-kr;omega
 have xn:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-fq;omega
 have xo:0 ≤ (max 0 (-(a+2*r))):= by clear*-;omega
 have xp:0 ≤ a+(2)*r+(max 0 (-(a+2*r))):= by clear*-;omega
 have xq:(0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r))))):= by clear*-;omega
 have xr:(0 ≤ (-l)\/(0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (3)+v+(max 0 (-(a+2*r))))):= by clear*-fl ll;omega
 have xs:0 ≤ q:= by clear*-hq;omega
 have xt:0 ≤ o:= by clear*-ho;omega
 have xu:0 ≤ (2)+(-a)+(2)*o:= by clear*-xf;omega
 have xv:0 ≤ (a%2):= by clear*-;omega
 have xw:0 ≤ (1)+(-(a%2)):= by clear*-;omega
 have xx:0 ≤ a+(-(a%2))+-2*(a/2):= by clear*-;omega
 have xy:0 ≤ (-a)+(a%2)+(2)*(a/2):= by clear*-;omega
 have xz:0 ≤ k+-2*c:= by clear*-ck;omega
 have xA:0 ≤ (-k)+(2)*c:= by clear*-ck;omega
 have xB:0 ≤ q+-2*(q/2):= by clear*-qo;omega
 have xC:0 ≤ (-q)+(2)*(q/2):= by clear*-qo;omega
 have xD:0 ≤ o+-2*(o/2):= by clear*-oo;omega
 have xE:0 ≤ (-o)+(2)*(o/2):= by clear*-oo;omega
 have xF:0 ≤ v+-2*(v/2):= by clear*-ev;omega
 have xG:0 ≤ (-v)+(2)*(v/2):= by clear*-ev;omega
 have xH:0 ≤ p+(-(a%2))+-2*(p/2):= by clear*-ap;omega
 have xI:0 ≤ (-p)+(a%2)+(2)*(p/2):= by clear*-ap;omega
 have xJ:0 ≤ r+(-(a%2))+-2*(r/2):= by clear*-ap rp;omega
 have xK:0 ≤ (-r)+(a%2)+(2)*(r/2):= by clear*-ap rp;omega
 have xL:(0 ≤ (-o)+(-k)+v+-2*r\/0 ≤ (-q)+k+-2*p+v):= by clear*-u1;omega
 have xM:(0 ≤ o+k+(-v)+(2)*r\/0 ≤ (-q)+o+(2)*k+-2*p+(2)*r):= by clear*-u2;omega
 have xN:(0 ≤ q+(-k)+(2)*p+(-v)\/0 ≤ q+(-o)+-2*k+(2)*p+-2*r):= by clear*-u3;omega
 have xO:(0 ≤ q+-2*k+v\/0 ≤ (-2)*a+q+(-k)+v+-4*r):= by clear*-v1;omega
 have xP:(0 ≤ (-q)+(2)*k+(-v)\/0 ≤ (-2)*a+k+-4*r):= by clear*-v2;omega
 have xQ:(0 ≤ (2)*a+(-q)+k+(-v)+(4)*r\/0 ≤ (2)*a+(-k)+(4)*r):= by clear*-v3;omega
 have xR:0 ≤ e:= by clear*-ee;omega
 have xS:0 ≤ r+c+-2*((c+r)/2):= by clear*-;omega
 have xT:0 ≤ (1)+(-r)+(-c)+(2)*((c+r)/2):= by clear*-;omega
 have xU:0 ≤ (2)*r+e+-2*((c+r)/2):= by clear*-de;omega
 have xV:0 ≤ q+o+-4*((q+o)/4):= by clear*-;omega
 have xW:0 ≤ (3)+(-q)+(-o)+(4)*((q+o)/4):= by clear*-;omega
 have xX:0 ≤ (-1)+-294*a+-2*o+-2*k+-2*p+-2360*v+-2*r+-10032*l+(9014)*j+-718*e+(851)*(a%2):= by clear*-xg;omega
 have xY:(0 ≤ (-(a%2))\/0 ≤ (-1)+(a%2)):= by clear*-;omega
 have xZ:(0 ≤ (-l)\/0 ≤ (-1)+l):= by clear*-;omega
 have x0:(0 ≤ (-1)+(-(p/2))\/0 ≤ (p/2)):= by clear*-;omega
 have x1:(0 ≤ (-1)+(-(r/2))\/0 ≤ (r/2)):= by clear*-;omega
 have x2:(0 ≤ (2)+(-a)\/0 ≤ (-3)+a):= by clear*-;omega
 have x3:(0 ≤ (-(a/2))\/0 ≤ (-1)+(a/2)):= by clear*-;omega
 have x4:(0 ≤ (-1)+(-r)\/0 ≤ r):= by clear*-;omega
 have x5:(0 ≤ (-1)+(-(a/2))\/0 ≤ (a/2)):= by clear*-;omega
 have x6:(0 ≤ (-1)+(-((c+r)/2))\/0 ≤ ((c+r)/2)):= by clear*-;omega
 have x7:(0 ≤ (1)+(-e)\/0 ≤ (-2)+e):= by clear*-;omega
 have x8:(0 ≤ (-(o/2))\/0 ≤ (-1)+(o/2)):= by clear*-;omega
 have x9:(0 ≤ (-1)+(-(v/2))\/0 ≤ (v/2)):= by clear*-;omega
 have ya:(0 ≤ (-4)+(-r)\/0 ≤ (3)+r):= by clear*-;omega
 have yb:(0 ≤ (-2)+(-((c+r)/2))\/0 ≤ (1)+((c+r)/2)):= by clear*-;omega
 have yc:(0 ≤ (1)+(-c)\/0 ≤ (-2)+c):= by clear*-;omega
 have yd:(0 ≤ (-2)+(-(r/2))\/0 ≤ (1)+(r/2)):= by clear*-;omega
 have ye:(0 ≤ (8)+(-a)\/0 ≤ (-9)+a):= by clear*-;omega
 have yf:(0 ≤ (3)+(-o)\/0 ≤ (-4)+o):= by clear*-;omega
 have yg:(0 ≤ (4)+(-(a/2))\/0 ≤ (-5)+(a/2)):= by clear*-;omega
 have yh:(0 ≤ (7)+(-k)\/0 ≤ (-8)+k):= by clear*-;omega
 have yi:(0 ≤ (-4)+(-(r/2))\/0 ≤ (3)+(r/2)):= by clear*-;omega
 have yj:(0 ≤ (4)+(-o)\/0 ≤ (-5)+o):= by clear*-;omega
 have yk:(0 ≤ (2)+(-(o/2))\/0 ≤ (-3)+(o/2)):= by clear*-;omega
 have yl:(0 ≤ (5)+(-(a/2))\/0 ≤ (-6)+(a/2)):= by clear*-;omega
 have ym:(0 ≤ (9)+(-k)\/0 ≤ (-10)+k):= by clear*-;omega
 have yn:(0 ≤ (-6)+(-v)\/0 ≤ (5)+v):= by clear*-;omega
 have yo:(0 ≤ (5)+(-c)\/0 ≤ (-6)+c):= by clear*-;omega
 have yp:(0 ≤ (-5)+(-(r/2))\/0 ≤ (4)+(r/2)):= by clear*-;omega
 have yq:(0 ≤ (-3)+(-((c+r)/2))\/0 ≤ (2)+((c+r)/2)):= by clear*-;omega
 have yr:(0 ≤ (16)+(-a)\/0 ≤ (-17)+a):= by clear*-;omega
 have ys:(0 ≤ (7)+(-o)\/0 ≤ (-8)+o):= by clear*-;omega
 have yt:(0 ≤ (8)+(-(a/2))\/0 ≤ (-9)+(a/2)):= by clear*-;omega
 have yu:(0 ≤ (-7)+(-(r/2))\/0 ≤ (6)+(r/2)):= by clear*-;omega
 have yv:(0 ≤ (8)+(-o)\/0 ≤ (-9)+o):= by clear*-;omega
 have yw:(0 ≤ (4)+(-(o/2))\/0 ≤ (-5)+(o/2)):= by clear*-;omega
 have yx:(0 ≤ (-5)+(-(v/2))\/0 ≤ (4)+(v/2)):= by clear*-;omega
 have yy:(0 ≤ (9)+(-c)\/0 ≤ (-10)+c):= by clear*-;omega
 have yz:(0 ≤ (-8)+(-(r/2))\/0 ≤ (7)+(r/2)):= by clear*-;omega
 have yA:(0 ≤ (-11)+(-v)\/0 ≤ (10)+v):= by clear*-;omega
 have yB:(0 ≤ (10)+(-c)\/0 ≤ (-11)+c):= by clear*-;omega
 have yC:(0 ≤ (-17)+(-r)\/0 ≤ (16)+r):= by clear*-;omega
 have yD:(0 ≤ (-9)+(-(r/2))\/0 ≤ (8)+(r/2)):= by clear*-;omega
 have yE:(0 ≤ (5)+(-(o/2))\/0 ≤ (-6)+(o/2)):= by clear*-;omega
 have yF:(0 ≤ (10)+(-q)\/0 ≤ (-11)+q):= by clear*-;omega
 have yG:(0 ≤ (5)+(-(q/2))\/0 ≤ (-6)+(q/2)):= by clear*-;omega
 have yH:(0 ≤ (-4)+(-((c+r)/2))\/0 ≤ (3)+((c+r)/2)):= by clear*-;omega
 have yI:(0 ≤ (-20)+(-r)\/0 ≤ (19)+r):= by clear*-;omega
 have yJ:(0 ≤ (-7)+(-(v/2))\/0 ≤ (6)+(v/2)):= by clear*-;omega
 have f:(0 ≤ (13)+(-c)\/0 ≤ (-14)+c):= by clear*-;omega
 have g:(0 ≤ (6)+(-(o/2))\/0 ≤ (-7)+(o/2)):= by clear*-;omega
 have h:(0 ≤ (-11)+(-(r/2))\/0 ≤ (10)+(r/2)):= by clear*-;omega
 have m:(0 ≤ (13)+(-q)\/0 ≤ (-14)+q):= by clear*-;omega
 have n:(0 ≤ (-5)+(-((c+r)/2))\/0 ≤ (4)+((c+r)/2)):= by clear*-;omega
 have s:(0 ≤ (-26)+(-r)\/0 ≤ (25)+r):= by clear*-;omega
 have t:(0 ≤ (16)+(-o)\/0 ≤ (-17)+o):= by clear*-;omega
 have u:(0 ≤ (8)+(-(o/2))\/0 ≤ (-9)+(o/2)):= by clear*-;omega
 have w:(0 ≤ (17)+(-(a/2))\/0 ≤ (-18)+(a/2)):= by clear*-;omega
 have x:(0 ≤ (16)+(-q)\/0 ≤ (-17)+q):= by clear*-;omega
 have y:(0 ≤ (8)+(-(q/2))\/0 ≤ (-9)+(q/2)):= by clear*-;omega
 have z:(0 ≤ (-14)+(-(r/2))\/0 ≤ (13)+(r/2)):= by clear*-;omega
 have A:(0 ≤ (36)+(-k)\/0 ≤ (-37)+k):= by clear*-;omega
 have B:(0 ≤ (18)+(-c)\/0 ≤ (-19)+c):= by clear*-;omega
 have C:(0 ≤ (8)+(-((q+o)/4))\/0 ≤ (-9)+((q+o)/4)):= by clear*-;omega
 have D:(0 ≤ (37)+(-a)\/0 ≤ (-38)+a):= by clear*-;omega
 have H:(0 ≤ (-29)+(-r)\/0 ≤ (28)+r):= by clear*-;omega
 have J:(0 ≤ (-15)+(-(r/2))\/0 ≤ (14)+(r/2)):= by clear*-;omega
 have M:(0 ≤ (19)+(-c)\/0 ≤ (-20)+c):= by clear*-;omega
 have N:(0 ≤ (19)+(-q)\/0 ≤ (-20)+q):= by clear*-;omega
 have O:(0 ≤ (-j)\/0 ≤ (-1)+j):= by clear*-;omega
 have P:(0 ≤ (9)+(-(o/2))\/0 ≤ (-10)+(o/2)):= by clear*-;omega
 have Q:(0 ≤ (-6)+(-((c+r)/2))\/0 ≤ (5)+((c+r)/2)):= by clear*-;omega
 have R:(0 ≤ (-32)+(-r)\/0 ≤ (31)+r):= by clear*-;omega
 have S:(0 ≤ (-11)+(-(v/2))\/0 ≤ (10)+(v/2)):= by clear*-;omega
 have T:(0 ≤ (21)+(-c)\/0 ≤ (-22)+c):= by clear*-;omega
 have U:(0 ≤ (10)+(-(o/2))\/0 ≤ (-11)+(o/2)):= by clear*-;omega
 have V:(0 ≤ (-17)+(-(r/2))\/0 ≤ (16)+(r/2)):= by clear*-;omega
 have W:(0 ≤ (45)+(-a)\/0 ≤ (-46)+a):= by clear*-;omega
 have F:(0 ≤ (-35)+(-r)\/0 ≤ (34)+r):= by clear*-;omega
 have wa:(0 ≤ (-18)+(-(r/2))\/0 ≤ (17)+(r/2)):= by clear*-;omega
 have wb:(0 ≤ (23)+(-c)\/0 ≤ (-24)+c):= by clear*-;omega
 have wc:(0 ≤ (23)+(-q)\/0 ≤ (-24)+q):= by clear*-;omega
 have wd:(0 ≤ (11)+(-(o/2))\/0 ≤ (-12)+(o/2)):= by clear*-;omega
 have we:(0 ≤ (-7)+(-((c+r)/2))\/0 ≤ (6)+((c+r)/2)):= by clear*-;omega
 have wf:(0 ≤ (-13)+(-(v/2))\/0 ≤ (12)+(v/2)):= by clear*-;omega
 have wg:(0 ≤ (25)+(-c)\/0 ≤ (-26)+c):= by clear*-;omega
 have wh:(0 ≤ (25)+(-q)\/0 ≤ (-26)+q):= by clear*-;omega
 have wi:(0 ≤ (12)+(-(o/2))\/0 ≤ (-13)+(o/2)):= by clear*-;omega
 have wj:(0 ≤ (-20)+(-(r/2))\/0 ≤ (19)+(r/2)):= by clear*-;omega
 have wk:(0 ≤ (53)+(-a)\/0 ≤ (-54)+a):= by clear*-;omega
 have wl:(0 ≤ (-8)+(-((c+r)/2))\/0 ≤ (7)+((c+r)/2)):= by clear*-;omega
 have wm:(0 ≤ (-22)+(-(r/2))\/0 ≤ (21)+(r/2)):= by clear*-;omega
 have wn:(0 ≤ (28)+(-o)\/0 ≤ (-29)+o):= by clear*-;omega
 have wo:(0 ≤ (14)+(-(o/2))\/0 ≤ (-15)+(o/2)):= by clear*-;omega
 have wp:(0 ≤ (-15)+(-(v/2))\/0 ≤ (14)+(v/2)):= by clear*-;omega
 have wq:(0 ≤ (29)+(-c)\/0 ≤ (-30)+c):= by clear*-;omega
 have wr:(0 ≤ (29)+(-q)\/0 ≤ (-30)+q):= by clear*-;omega
 have ws:(0 ≤ (74)+(-e)\/0 ≤ (-75)+e):= by clear*-;omega
 have wt:(0 ≤ (60)+(-k)\/0 ≤ (-61)+k):= by clear*-;omega
 have wu:(0 ≤ (30)+(-c)\/0 ≤ (-31)+c):= by clear*-;omega
 have wv:(0 ≤ (30)+(-q)\/0 ≤ (-31)+q):= by clear*-;omega
 have ww:(0 ≤ (15)+(-(q/2))\/0 ≤ (-16)+(q/2)):= by clear*-;omega
 have wx:(0 ≤ (-49)+(-r)\/0 ≤ (48)+r):= by clear*-;omega
 have wy:(0 ≤ (-25)+(-(r/2))\/0 ≤ (24)+(r/2)):= by clear*-;omega
 have wz:(0 ≤ (-17)+(-(v/2))\/0 ≤ (16)+(v/2)):= by clear*-;omega
 have wA:(0 ≤ (33)+(-c)\/0 ≤ (-34)+c):= by clear*-;omega
 have wB:(0 ≤ (33)+(-q)\/0 ≤ (-34)+q):= by clear*-;omega
 have wC:(0 ≤ (33)+(-o)\/0 ≤ (-34)+o):= by clear*-;omega
 have wD:(0 ≤ (68)+(-k)\/0 ≤ (-69)+k):= by clear*-;omega
 have wE:(0 ≤ (34)+(-c)\/0 ≤ (-35)+c):= by clear*-;omega
 have wF:(0 ≤ (-27)+(-(r/2))\/0 ≤ (26)+(r/2)):= by clear*-;omega
 have wG:(0 ≤ (17)+(-(q/2))\/0 ≤ (-18)+(q/2)):= by clear*-;omega
 have wH:(0 ≤ (-28)+(-(r/2))\/0 ≤ (27)+(r/2)):= by clear*-;omega
 have wI:(0 ≤ (-19)+(-(v/2))\/0 ≤ (18)+(v/2)):= by clear*-;omega
 have wJ:(0 ≤ (37)+(-c)\/0 ≤ (-38)+c):= by clear*-;omega
 have wK:(0 ≤ (37)+(-q)\/0 ≤ (-38)+q):= by clear*-;omega
 have wL:(0 ≤ (38)+(-c)\/0 ≤ (-39)+c):= by clear*-;omega
 have wM:(0 ≤ (38)+(-q)\/0 ≤ (-39)+q):= by clear*-;omega
 have wN:(0 ≤ (19)+(-(q/2))\/0 ≤ (-20)+(q/2)):= by clear*-;omega
 have wO:(0 ≤ (40)+(-c)\/0 ≤ (-41)+c):= by clear*-;omega
 have wP:(0 ≤ (40)+(-q)\/0 ≤ (-41)+q):= by clear*-;omega
 have wQ:(0 ≤ (16)+(-(a/2))\/0 ≤ (-17)+(a/2)):= by clear*-;omega
 have wR:(0 ≤ (-8)+(-(v/2))\/0 ≤ (7)+(v/2)):= by clear*-;omega
 have wS:(0 ≤ (13)+(-a)\/0 ≤ (-14)+a):= by clear*-;omega
 have wT:(0 ≤ (-4)+(-(v/2))\/0 ≤ (3)+(v/2)):= by clear*-;omega
 have wU:(0 ≤ (6)+(-e)\/0 ≤ (-7)+e):= by clear*-;omega
 have wV:(0 ≤ (-3)+(-v)\/0 ≤ (2)+v):= by clear*-;omega
 have wW:(0 ≤ (-2)+(-(v/2))\/0 ≤ (1)+(v/2)):= by clear*-;omega
 have wX:(0 ≤ (-2)+(-r)\/0 ≤ (1)+r):= by clear*-;omega
 have wY:(0 ≤ (-(q/2))\/0 ≤ (-1)+(q/2)):= by clear*-;omega
 have wZ:(0 ≤ (1)+(-(a/2))\/0 ≤ (-2)+(a/2)):= by clear*-;omega
 have w0:(0 ≤ (-10)+(-(v/2))\/0 ≤ (9)+(v/2)):= by clear*-;omega
 have w1:(0 ≤ (3)+(-(q/2))\/0 ≤ (-4)+(q/2)):= by clear*-;omega
 have w2:(0 ≤ (6)+(-o)\/0 ≤ (-7)+o):= by clear*-;omega
 have w3:(0 ≤ (7)+(-(a/2))\/0 ≤ (-8)+(a/2)):= by clear*-;omega
 have w4:(0 ≤ (-2)+(-(p/2))\/0 ≤ (1)+(p/2)):= by clear*-;omega
 have w5:(0 ≤ (-q)\/0 ≤ (-1)+q):= by clear*-;omega
 have w6:(0 ≤ (-12)+(-(r/2))\/0 ≤ (11)+(r/2)):= by clear*-;omega
 have w7:(0 ≤ (-21)+(-(r/2))\/0 ≤ (20)+(r/2)):= by clear*-;omega
 have w8:(0 ≤ (-6)+(-(r/2))\/0 ≤ (5)+(r/2)):= by clear*-;omega
 have w9:(0 ≤ (-3)+(-(r/2))\/0 ≤ (2)+(r/2)):= by clear*-;omega
 have xa:(0 ≤ (2)+(-(q/2))\/0 ≤ (-3)+(q/2)):= by clear*-;omega
 have xb:(0 ≤ (-10)+(-r)\/0 ≤ (9)+r):= by clear*-;omega
 have xc:(0 ≤ (-6)+(-(v/2))\/0 ≤ (5)+(v/2)):= by clear*-;omega
 have xd:(0 ≤ (1)+(-q)\/0 ≤ (-2)+q):= by clear*-;omega
 have xe:(0 ≤ (-1)+(-c)\/0 ≤ c):= by clear*-;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 8 (.branch 6 (.leaf k) (.branch 7 (.leaf v) (.leaf (a%2)))) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.branch 10 (.leaf q) (.leaf r))))) (.branch 16 (.branch 13 (.branch 12 (.leaf o) (.leaf (a/2))) (.branch 14 (.leaf c) (.branch 15 (.leaf (q/2)) (.leaf (o/2))))) (.branch 19 (.branch 17 (.leaf (v/2)) (.branch 18 (.leaf (p/2)) (.leaf (r/2)))) (.branch 20 (.leaf e) (.branch 21 (.leaf ((c+r)/2)) (.leaf ((q+o)/4))))))) ⟨⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨xi,xj⟩⟩⟩⟩,⟨⟨⟨xk,⟨xl,xm⟩⟩,⟨xn,⟨xo,xp⟩⟩⟩,⟨⟨xq,⟨xr,xs⟩⟩,⟨xt,⟨xu,xv⟩⟩⟩⟩⟩,⟨⟨⟨⟨xw,⟨xx,xy⟩⟩,⟨xz,⟨xA,xB⟩⟩⟩,⟨⟨xC,⟨xD,xE⟩⟩,⟨xF,⟨xG,xH⟩⟩⟩⟩,⟨⟨⟨xI,⟨xJ,xK⟩⟩,⟨xL,⟨xM,xN⟩⟩⟩,⟨⟨xO,⟨xP,xQ⟩⟩,⟨⟨xR,xS⟩,⟨xT,xU⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨xV,⟨xW,xX⟩⟩,⟨xY,⟨xZ,x0⟩⟩⟩,⟨⟨x1,⟨x2,x3⟩⟩,⟨x4,⟨x5,x6⟩⟩⟩⟩,⟨⟨⟨x7,⟨x8,x9⟩⟩,⟨ya,⟨yb,yc⟩⟩⟩,⟨⟨yd,⟨ye,yf⟩⟩,⟨yg,⟨yh,yi⟩⟩⟩⟩⟩,⟨⟨⟨⟨yj,⟨yk,yl⟩⟩,⟨ym,⟨yn,yo⟩⟩⟩,⟨⟨yp,⟨yq,yr⟩⟩,⟨ys,⟨yt,yu⟩⟩⟩⟩,⟨⟨⟨yv,⟨yw,yx⟩⟩,⟨yy,⟨yz,yA⟩⟩⟩,⟨⟨yB,⟨yC,yD⟩⟩,⟨⟨yE,yF⟩,⟨yG,yH⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨yI,⟨yJ,f⟩⟩,⟨g,⟨h,m⟩⟩⟩,⟨⟨n,⟨s,t⟩⟩,⟨u,⟨w,x⟩⟩⟩⟩,⟨⟨⟨y,⟨z,A⟩⟩,⟨B,⟨C,D⟩⟩⟩,⟨⟨H,⟨J,M⟩⟩,⟨N,⟨O,P⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,⟨R,S⟩⟩,⟨T,⟨U,V⟩⟩⟩,⟨⟨W,⟨F,wa⟩⟩,⟨wb,⟨wc,wd⟩⟩⟩⟩,⟨⟨⟨we,⟨wf,wg⟩⟩,⟨wh,⟨wi,wj⟩⟩⟩,⟨⟨wk,⟨wl,wm⟩⟩,⟨⟨wn,wo⟩,⟨wp,wq⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨wr,⟨ws,wt⟩⟩,⟨wu,⟨wv,ww⟩⟩⟩,⟨⟨wx,⟨wy,wz⟩⟩,⟨wA,⟨wB,wC⟩⟩⟩⟩,⟨⟨⟨wD,⟨wE,wF⟩⟩,⟨wG,⟨wH,wI⟩⟩⟩,⟨⟨wJ,⟨wK,wL⟩⟩,⟨⟨wM,wN⟩,⟨wO,wP⟩⟩⟩⟩⟩,⟨⟨⟨⟨wQ,⟨wR,wS⟩⟩,⟨wT,⟨wU,wV⟩⟩⟩,⟨⟨wW,⟨wX,wY⟩⟩,⟨wZ,⟨w0,w1⟩⟩⟩⟩,⟨⟨⟨w2,⟨w3,w4⟩⟩,⟨w5,⟨w6,w7⟩⟩⟩,⟨⟨w8,⟨w9,xa⟩⟩,⟨⟨xb,xc⟩,⟨xd,xe⟩⟩⟩⟩⟩⟩⟩⟩
end f0g


namespace f0h
set_option maxHeartbeats 16000000
open tW
private def VS:Lean.RArray jE:= (sI 39 (sI 19 (sI 9 (sI 4 (sI 2 (sI 1 (UA Wq) (UA Wz)) (sI 3 (UA (jB (mB 1) Wi)) (UA Wx))) (sI 6 (sI 5 (UA (jB Wp Wz)) (UA Wr)) (sI 7 (UA (jB (jB (mB 1) Wi) Wt)) (sI 8 (UA (jB Wc (kG 3 1))) (UA (jB Wk (kG 2 1))))))) (sI 14 (sI 11 (sI 10 (UA (jB (jB Wc (kG 3 1)) (kG (-4) 3))) (CA (Db (lN Wt) (lN (jB (jB (GZ (mB 4)) Wk) (kG 3 1)))))) (sI 12 (UA (jB (jB (jB (jB Wq (kG 2 6)) Wp) (kG 8 1)) (kG (-8) 3))) (sI 13 (UA (jB (jB (jB Wq (kG 2 1)) WD) (kG (-2) 8))) (UA (jB (jB (jB Wf (kG 4 1)) (kG (-4) 3)) WK))))) (sI 16 (sI 15 (UA (jB (jB (mB 4) Wk) (kG (-2) 8))) (UA (jB (jB (mB 1) Wn) WM))) (sI 17 (UA WK) (sI 18 (UA (jB (jB Wq (kG 2 10)) WK)) (CA (Db (lN WM) (lN (jB (jB Wy (kG (-2) 10)) WM))))))))) (sI 29 (sI 24 (sI 21 (sI 20 (CA (Db (lN Wp) (Db (lN Wy) (Db (lN (jB (GZ (mB 2)) Wq)) (Db (lN (jB (GZ (mB 5)) Wm)) (Db (lN (jB (mB 3) Wf)) (lN Wa))))))) (CA (Db (lN Wp) (Db (lN (jB (mB 4) Wf)) (lN (jB (jB (mB 2) Wf) WK)))))) (sI 22 (CA (Db (lN Wi) (Db (lN WM) (lN (jB (jB (mB 3) Wf) WK))))) (sI 23 (UA Wn) (UA We)))) (sI 26 (sI 25 (UA (jB (jB (mB 2) Wy) (kG 2 11))) (UA WB)) (sI 27 (UA (jB (mB 1) WD)) (sI 28 (UA (jB (jB Wq WD) (kG (-2) 12))) (UA (jB (jB Wy WB) (kG 2 12))))))) (sI 34 (sI 31 (sI 30 (UA (jB Wk (kG (-2) 13))) (UA (jB Wu (kG 2 13)))) (sI 32 (UA (jB Wn (kG (-2) 14))) (sI 33 (UA (jB Wg (kG 2 14))) (UA (jB We (kG (-2) 15)))))) (sI 36 (sI 35 (UA (jB Wd (kG 2 15))) (UA (jB Wf (kG (-2) 16)))) (sI 37 (UA (jB Wm (kG 2 16))) (sI 38 (UA (jB (jB Wc WD) (kG (-2) 17))) (UA (jB (jB Wh WB) (kG 2 17))))))))) (sI 59 (sI 49 (sI 44 (sI 41 (sI 40 (UA (jB (jB Wa WD) (kG (-2) 18))) (UA (jB (jB Wb WB) (kG 2 18)))) (sI 42 (CA (Db (lN (jB (jB (jB Wd Wu) Wf) (kG (-2) 10))) (lN (jB (jB (jB Wg Wk) (kG (-2) 4)) Wf)))) (sI 43 (CA (Db (lN (jB (jB (jB We Wk) Wm) (kG 2 10))) (lN (jB (jB (jB (jB Wg We) (kG 2 5)) (kG (-2) 4)) (kG 2 10))))) (CA (Db (lN (jB (jB (jB Wn Wu) (kG 2 4)) Wm)) (lN (jB (jB (jB (jB Wn Wd) (kG (-2) 5)) (kG 2 4)) (kG (-2) 10)))))))) (sI 46 (sI 45 (CA (Db (lN (jB (jB Wn (kG (-2) 5)) Wf)) (lN (jB (jB (jB (jB (kG (-2) 0) Wn) Wu) Wf) (kG (-4) 10))))) (CA (Db (lN (jB (jB Wg (kG 2 5)) Wm)) (lN (jB (jB (kG (-2) 0) Wk) (kG (-4) 10)))))) (sI 47 (CA (Db (lN (jB (jB (jB (jB (kG 2 0) Wg) Wk) Wm) (kG 4 10))) (lN (jB (jB (kG 2 0) Wu) (kG 4 10))))) (sI 48 (UA (jB (jB (jB Wk Wh) Wa) (kG (-4) 19))) (UA (jB (jB (jB Wu Wc) Wb) (kG 4 19))))))) (sI 54 (sI 51 (sI 50 (UA (jB (jB (jB (jB (jB (jB (jB (jB (jB (GZ (mB 1)) (kG (-161795) 0)) (kG (-2) 11)) (kG (-13091) 4)) (kG (-202225) 6)) (kG (-80894) 10)) (kG 326704 2)) (kG (-1000032) 1)) (kG 362424 3)) (kG 229601 7))) (CA (Db (lN WD) (lN (jB (GZ (mB 1)) WB))))) (sI 52 (CA (Db (lN Wp) (lN (jB (GZ (mB 1)) Wx)))) (sI 53 (CA (Db (lN (jB (GZ (mB 2)) Wu)) (lN (jB (mB 1) Wk)))) (CA (Db (lN Wg) (lN (jB (GZ (mB 1)) Wn))))))) (sI 56 (sI 55 (CA (Db (lN (jB (mB 1) Wg)) (lN (jB (GZ (mB 2)) Wn)))) (CA (Db (lN (jB (GZ (mB 2)) WH)) (lN (jB (mB 1) WN))))) (sI 57 (CA (Db (lN (jB (GZ (mB 4)) Wm)) (lN (jB (mB 3) Wf)))) (sI 58 (CA (Db (lN WF) (lN (jB (GZ (mB 1)) WE)))) (CA (Db (lN (jB (GZ (mB 3)) Wh)) (lN (jB (mB 2) Wc))))))))) (sI 69 (sI 64 (sI 61 (sI 60 (CA (Db (lN (jB (GZ (mB 1)) Wb)) (lN Wa))) (CA (Db (lN (jB (GZ (mB 1)) Wu)) (lN Wk)))) (sI 62 (CA (Db (lN Wi) (lN (jB (GZ (mB 1)) Wz)))) (sI 63 (CA (Db (lN (jB (GZ (mB 1)) WH)) (lN WN))) (CA (Db (lN (jB (GZ (mB 1)) WL)) (lN WR)))))) (sI 66 (sI 65 (CA (Db (lN (jB (GZ (mB 2)) Wo)) (lN (jB (mB 1) Ww)))) (CA (Db (lN WO) (lN (jB (GZ (mB 1)) WJ))))) (sI 67 (CA (Db (lN (jB (GZ (mB 1)) Wo)) (lN Ww))) (sI 68 (CA (Db (lN (jB (GZ (mB 2)) Wb)) (lN (jB (mB 1) Wa)))) (CA (Db (lN (jB (GZ (mB 1)) Wl)) (lN Wj))))))) (sI 74 (sI 71 (sI 70 (CA (Db (lN (jB (mB 3) Wy)) (lN (jB (GZ (mB 4)) Wq)))) (CA (Db (lN (jB (GZ (mB 1)) WF)) (lN WE)))) (sI 72 (CA (Db (lN WL) (lN (jB (GZ (mB 1)) WR)))) (sI 73 (CA (Db (lN (jB (GZ (mB 3)) Wm)) (lN (jB (mB 2) Wf)))) (CA (Db (lN Ws) (lN (jB (GZ (mB 1)) Wv))))))) (sI 76 (sI 75 (CA (Db (lN (jB (mB 2) Wb)) (lN (jB (GZ (mB 3)) Wa)))) (CA (Db (lN Wl) (lN (jB (GZ (mB 1)) Wj))))) (sI 77 (CA (Db (lN Wd) (lN (jB (GZ (mB 1)) We)))) (sI 78 (CA (Db (lN (jB (mB 2) Wd)) (lN (jB (GZ (mB 3)) We)))) (CA (Db (lN (jB (GZ (mB 2)) WG)) (lN (jB (mB 1) WA)))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x141c18901c4a802d2c4208064c8e8026801b2028802b806e806d806c806b2850806a806980688067806680658064800d8063806280618060805f805e145480290058805d0c1a800f805c805b2886805a805980581c32805714562c988056805580548053805280513882801d24548050804f804e804d3c928012804c8006804b804a80493488804880472c5680218046245a2856185a80450410802380448043804280418040803f803e803d201c285e0402803c803b803a80398038005a800a8037488080360c0a803580341054105280330024308c80178032008a803180302020802f802e2c522852801828600866802c802a801a800904040018802880278025801010560036182a040e181a80242826042a1060802208268011802024588007801f1458801e201e14108004801c800c08281452047a8019801680151870800080148013800b8005285c041800384884145a800e0c0c0c128008800180021858246a282280032876246c2c3000001828145c447c2024104c202a307200261c64104a202218262c2e100e242c00224c7e446e005c080814682c5418521c34 0x585e103c6098809000000000c138c0b00000000020280390000122154139c3500000000020294110000131fc23d941100000403d430a42d00000c234e328027000000000a34985b0000111f4201802303832412ca29ac2f00000000060a880900000000263fa42d0181611ecc0d900f010ce102400ca823000000001617a827000000000a2a9853050ee009d011945d0386a609c8269457000012214e1aa8510000091b4a29805d000000000a2f98530000000008308809030a6304c40480230000080842018019020ae219c2048c0d00000a1dc208900f0000000010119c35000006164829840f000000000a349859000000000011945b0000111f5617a87700000103c6098867000000002442c46f00000000001ba85d000000002237a46d0404a70d401ba8230000011ec609880900000302c202981b000000002237a42d00000c1cd235a01f000008084e3280370000111bce32847b00032a08c825945300000b15500f9c35000000001c41a46d0000000010129c350000060a48269457000000000826a4570000090b4c139469000000000c29805d000000001c41a46b0000000008258c0d0000000010128c0b000000001846ac2f0386a11ec00ca823088fa70d423d900f00000219c2049411010ce10246069013000000000609882700000c234e1a8001000000001839ac2f000000002442ac2f00000b1546098809000000000012945d000000000c2c90530000000022379c35000000000a29805d060e670d401bac31000000000e1a9827038caa13d010803700000000223e9c350000000006058405028d21014807a85f000000002237ac2f00000000023d9411000000001839a87700000219c2048c0d000005164829840f000012204e1aa851000000002440b0730000000022379c65000000000e1a8039000007195427a02100000412ca29ac2f00000000100ca823000000000208900f0000070d401ba82300000000263fb07300000000060d880900000c1cce1a802700000000162a9c3500000c1cce1a803700000103c6098809000000001617a87700000000082694570000011ec6068809000000000e1a8037000000000e3280370000000006098867000000000e1a847b000000000a2c90530000000006069013000000000e32a84f0000000008259453000000000202900f000000000e1aa85100000000060688090000000018399c3500000000043384090000000006098809
  (pS 50 (pC 12646 11 0x655791856a250cc57c52f673989b29b68936177637e36c4924266385b60db16fd0624682e3cf0069733129b1d9ff62dc3c699d8fda0647b1891d093c2a8990b3c2a84cc0125f22c68ea468638560092f9163475234071c2a8990b3c2a84dc3e45018da91246863854d9a167854d29b689361775276eab0ad14863544f198af893f679329b68936177637e36c4924266385b60db16fd0624682e3cf0069733129b1d9ff62dc3c699d8fda0647b1891d093c2a8990b3c2a84cc0125f22c68ea468638560092f9163475234071c2a8990b3c2a84dc3e45018da91246863854d9a167854d29b6893617752b16f2290c69c78bf44071c2e6) (pS 42 (pS 43 (pS 46 (pS 61 (pC 16743 10 0x20fbbcad009958e1574b403518584d4f4b851c04921c066d00d1f6799a1e8dab6c4a863de86399d38f8af993f4f3bf6874b1ab161b803e276230a72bb3e925effa0fda7d8f686e8f2b22e299152ba5fdabe31831f4e67855a71f3440a7dac4b638541674953b8de5779da938e14514ac40b112c2e675baa998064e9854471fdbe88f97b3fd12e8e365b97f9c723ca358c6e0566a0e3f01d29763cbbcee7e352b0a0c2c11e62b4a735b02578f88531c2b529403f1d614d857c0cc44d72b4158e14934687522419857276) (pS 41 (pS 45 (pC 16743 9 _hj) (pC 16743 9 (iY (sD _hj 185 1413 0x2309) 3 0x37a94ab75e80ce4d2f3325b48a023e6652adb18d4315ca131ef5c87e85cd0f567c92377d8fd4ea40cfc5fdac0a523cac6360ca6bfa85eea34a04d7bab2c3c6d70d2d61336bb7c9ec50d119b5951655065dc6a6ced0e85574dff2aa06f90457eadaccb9d3ac7df6d4a4e6998e13a71212680d6e14ab642f70a544cd))) (pS 70 (pC 4433 1 0x9b0b985) (pS 19 (pC 4453 3 _hk) (pS 19 (pC 4433 1 0x3630b785) (pC 4455 14 0x2e9577be38b67d3eaf421fdc38e2714ab018f8f97650d01c79df54397c40e51f0d58f2d7513bd9327aa231f1531c2c7716151858462d8344cc48198af8a5ece736fcd2acb67716cfa6d5e843fb871c4b3e6db7cd450e385766e94e0b2ae1322a9a33b3f227ecfd9f613eb79a5596ceaccd767d3eaf421fdc38e259f36dbe6a2871c2bb372c2ea277b89149478a18e158b60c833120662be2976b3a3cd80c105907c1aaa8e19d9fc25ecf2561778697171be6a3871c2b7316c19066240cc57c52ed67479b01db625b856e5cc27f0a958506160ad33998c9eaaaa3871c2b52a615b8568586c845a2662d83253120662c1697b3d4d3f371bde0d08a70ab01dac6598d761447022985246e1d093c29460250304c94d526650c70a50138f0c6370a55b217b852a260ce46360467d4c4e1c70b62058896158b60c94c4953c198b05a5ecf343b58cb31aec2b7316c1929892a7833160b4bd9e69e6ca558d44af99d8e15b8a2642cf0a5100e16adb12a18f7a18e674e3e2be64fd3cefda1d2c6ac6e7b5897b4d440ec70afcf21398572b206031bda92219d8e15982404d714940fa7d5e843fb871c4d881622585c54db92296881c38f9dec439cbf87fd3601e42730ae4b055b217b852a057ef1495f4babd087f70e389c511517066a1a0ec79df5439beb8ba1e1b12fdbc7524accc1c70afcb0f213985722426)))))) (pS 41 (pC 16743 11 _hl) (pS 62 (pS 44 (pC 16743 14 0x76fc1590b4aa9a32c6f1a7ecf25855eeceacfc7d19e38fabd0879b124d84e61630ab2d9d599aecfa7d5e843fb871c4b1059384f040d7d4071c2e894d08cb688862863855cc27f0ac96e60f6da17a30ec2c136393b136139858c26c6f7834229c2931e6c05bdf159f8c972531c7d5e843cd89c5b952e039942f2fe6fb7eaee3f91e6c03c84e615c89b6309bc2936139858c263ed64f6962ecc1c7c57c52f4e730693373b7e0ac85a554d196378d3f679269ae1b691ccbabb887f70e3898ad13054fe0435f3f1431c2936139858c29816d9522cc2b8406098c348af0ad8ba5a01a8c2c26880cc245d8576726e2af75a3192c2aa615b8526960c0dd0aa70a4d13fad18c9615e42730ae44db184de149ba5451301a1390b3529c7d684a3c9c4936e7b5897b4d440ec70afd8a5580c7c7cbb28680e3cefaa1cbe20728f86b833fd46f95066385897ede3a9256660e3857ef2c144684d65adeaa14e15ca38909b09cc2c6342d1d614d857a) (pC 16743 13 0x82684e6b41134fabb887438e26c6f4de245b85b980ccd6399438fa46092f75771fc8f3601a054165a18cfc648cd11c7d99912f362599955e4615a8943315f14bd9ce626b0b47bf4177db2d9c521c7e83f1f12ccc2acb67423e8cd1c7d5e843cd8926c2730b18ddba17785655791856a250cc57c52f673989ba2534232da21ccec70ab984fe1592dcc1edb42f461d85826c6e9ed3375712066187c97b3cda8de9f9acc4d86d95bef455d8ec4933c84e6149af308ec2934f699ce642eca198af9a5ecf36a0fe679a4cece482684e6b41134fabb887438e26c6f75bf122cc2dcc0666b1cca1c7d230497babb8fe479b00d10d8c8a62152389e32507654f766644bcde6b332abc8c2b5128662be297b39cc4d291ec0a65a0b85c53196378d3fa00d427e5f359a2bbd2108fa32c71f57a10f362574b403518584d129a1196adb4ca70aecdc5a52436b6050670bd24509fb7c92d291ee16b6f186cae2a0bf39312f6f92cdba17785d19606c23255b8526c36cadf7a2aec762499e42730a4d798476149a7b4ce73217650cc57cd2f679b507f33cd26766c725a)) (pC 4454 3 W2)))) (pS 46 (pS 45 (pS 41 (pS 66 (pS 57 (pC 12647 9 0xe2c2a30ae8ac8ba561d72bb6531531c2b975eb22e958755de2d56531631c2bd72c57b916e1621f899079bf4f9320bc2933c84e6149ad301d03641985268ac8ba561d32d48923cd531c29371615185e1c0d6435b3056139aaf2499079bf4f9320bc2933c84e6149ad301d0364198526611600de9618da91176a2e385266e) (pC 16743 11 0x161b803e276230a72bb3e925effa0fda7d8f686e8f2b22e15059dd716feca527a39ac478fc2f725cac4b64ae0a904444aea22bc429b8f052aa5ee6f929f63fe2d439b915870a82ce92a771bcaef3b5271c28a5881622585291d1ac6370355cb4071f80e94bb1e5de773f1b72523bd5bb55cb3971e11c14bb18928990b3c294149c68bca358c6e06aa438fc074a5d8f2ef3b9f8d665cc27f0a9585061609b0f315a539ad812bc7c4298e15aa01f8e4746b18d07d554e1c741dd9f925d8c6d881622585b9391deafd554d1c7913909f6313005019ebfb148dd6ce4ca58f97d443e925075853615e983b859673770069d5e16c40b112c29e6ca51dc2d5b564a0b8e56313005073da358c682c0de94d99531c37767e51ec634a02566031a0b03725119283a657d9fb4968f5283b2a763d12a0ef66834d852a6e638651cc64e2a9d8e1627f5a3192c2b85503a90d12ce54b81e90c581c70afcd075853615ea24e6b674d6d4897f42bc2b83b0de9a912ce54b81e921591c70afcdcd50d888e8c90d3316767e497b3f67d8975bcdb5523626f0576f92821a538fd36d89fb62c147a9fb3ec27c8f459bb6d4b30576fb92fe8a44d536ecfc49fbb91cb69f6bbef0a3c7c8b80336c344b1d260a8a941c70afd6aa46c4de0aedf250434a71fa6db13f2c5828f57f67d84f91e8b3066126a611a660e38589fd68c64b0ad0e00cdb0d12c74982a2a5071c2bf0a82849461a71f4f2da90435a0dd89662a00f66834d852a2841b584d1b1379293284e3ec5828fb289593e479a50b0f819889a984699838e16267497f44dd995e1625fb78ea49599838e15f9a033113538d17968763856624)) (pC 12641 1 0x107dd90b2d4890cbf09e94e385)) (pC 16743 11 0xd4f4b851c04921c066d00d1f6799a1e880611895d46cd9a14811e3d577c29e5e58fa14e4e356057c9d8266a15e7670cc57c52f6799a1e68afa0ba2da499d9e33b3f227ecfd9f613eb79ab0291d82e36ac81a72d89391d1acc374d0554e1c741dd9f925d8c6d881622585b9391d30dd352a9e38f227213ec62600a0e64694da66829b3280e3a0eecfc92ec634a0eb0a6c2bd38651cc64a0ca1c70b6205889616e4ca5c9fe07a430f2531c70b00d02ae19476a1a48cce1c7c57c52f4e2599aac40b112c2e2a6dc914b440e1c7cef621ce5fc3fe9b00b0c05f9950eb94d8994c561c70bba17785e1c0d6435b3056139aaf2499079bf4f9320bc2933c84e61498b4075e06ca330a4dc32ad006f48266b4d88bb5c71c29337393a9345a2dfe6be25ad360a2b9e1743dbe4c4bf6f1d492b33071c2bf02d273a3318598d111a1191c2b97cad671a2f2d20763856624767c)) (pS 59 (pC 16743 13 0x668b1a730233eaa284e38594e060b6ceb60e59c34effa1eefb40c4bb18d74a703c5bf8c60c7d49fdcb52ed0292f7626c40b112c2dcd68ef56ed572cedc7d27b44fda3cae9f4bcdb9391deaddaae59cb8f08e0a5d8c4944c859e14a201f949c183b859673770069d5e16c40b112c29e6ca51dc2d5b564a0b8e5631300513216785286e70ca398c9419438e1414e4131c26434ce1c70ab0d55a3a642c8bb0a49ea4fe3a67566d25098d3bfa47dd89b102c44b0b7249e8c41d85808a28990b3c29434067231bdbfdcddfd544434a71c2866126b95886563852ad90bdc2956a7a5c28e02490e03368068fb3ccd0f471546254374f4341d38fa548fec7a0bd47938d58b0dc01f13b1185395d9f492f7fd07ed3ec7b437479591714a5fdd3063e84aee6710c575ad38fcd1029f6bef6921e4d6c70a82ce92a771bcaef3b5271c28a295881622585cceb7553300c9d30a88e3fb7d11f2f67fa25d1c6cb72ff38d17946b18dc0d55071f80e94bb1e5de773f1aa49585061608f315a539ad812bc7c4298e15aa01f8eb0a6c2be3d336e85de15845f91586365ca6c4a2b4e38563d645811586355de248d4c70aa4f5cb0af742cabb0b11c36da814819561731adc0bf343ac32a488680e385662641e6fd3e4c82f0a4cf213985262d01d781b28cc29302fcd0ebb595273501c70ba21342323852ad1a1d6c906614a899cac220c7355934e6be01258e16c220c73502c88d3431c2a97cad671a2f2d20763856624) (pC 16742 3 0x3e4106552bfa88c5143a7f35a7eef53910af2f1bf23dc87ea2f195d95090d9919deec494f9041954ae2319bbfaa6878fa9c88579789f91ee4314ddfdea6576542838e14a52))) (pS 41 (pC 16743 11 _hl) (pS 62 (pS 44 (pC 16743 14 0x11d8f6090d5b132bea18e163b05c6d59034e5b12b4edd5615a290c6a89e3315f127ecf243b37c60b099324f1c7d5dc43cd89d1019848bb0ae4dcc2d978dc1119b3152c38e17742ef0a5a52606e82753152438e157309fc2b25b983e078586a17a406bc762609b09a58303742a9c2931e77a60122dc2e2dca9701cca1797f37dbf5771fc8f36009af308ec29366859e1499b9a1dbaac2b45218d513c662be24fd9e494ac986d9aba5004d4d04a897638f63848a7631b01cc7557006955e15b1bb742ef0aa9856e149a58303742a9c2935881622585c5b922969a881c38f9dec43dcbf87f53601e42730ae44d798476149b342cf0a4cd0b56a2996aa732389c38f8af9a5e9e6d41fccc6b362a8c4a86e9e8683a71f4a91fd8f417a8f271b12fdbc7524accc1c70afda2234232385722476) (pC 16743 11 0x23b1ec121ab62657d431c2c760b8dab235c34e256b742ef0b2d82cbff03f11921879298cfa5b92f67932de8cbfe8465b444314b1c2b925614185822639c36f564598526298134e5405a5d4e1c70a5302dbd5916615c17309fc2a5614185826c26bcc23b0a4d9a1678526f93957c608ccc1b3681debf2599da3b39010ac86995e17742ef0acaaf230ad44a198af8a5ece7313587381e161a85e8e1af1d896e9ed3375712066187c97b3cda8de9f9acc4c738fee04598526300b49c9ebad0670e3853cef4c0245b85b980ccd6399438fa46092f75771fc8f3601a004645310064713c64a0eca9eeccc8979bcd6626bcc23b0a4d3da673990bb28662be697b3cda83f99e6933b4760b8dab2069cb627742ef0a5a72651ebad0670e38554c2b70ad13da66eae240cc30f92f679b51bd3f359898e71fdc08b30a4c60169393d75a0ce1c70b637badf8916616e6033358e650e3e91824bdd5dc7f23cd807909cc2b934008c8a6200c8e278c941d953dd99912f379acc4d798476149a7b4ce73217650cc57cd2f679b507f33cd26765a6a)) (pC 4449 1 0xada5458cf050a8b3b3a3c36d940e97afcd))))) (pS 45 (pS 43 (pS 46 (pS 61 (pC 16743 6 (sD W2 217 1 0x9d404573eebe23e36ad1ccd09185c0da310dd520b9589df44af5752a8c4f47ba6b4e7aeab58ac84b4dabc0c7cfd4938aadd478ad00781a0ac70a4841f7795a0132b1c2ae96806a30b09a343a9120cc2bb39)) (pS 70 (pC 4433 1 0x9b0b985) (pS 19 (pC 4453 3 _hk) (pS 19 (pC 4433 1 0x3630b785) (pS 19 (pC 12647 15 0x67231b0233ea6270e385b102c44b0ac5b064a624a9e0cc582d2f679a1dac6598d7615b98b60c94c4953c198b05a5ecf34f3652ac6a257ccec70adc513216785288070b0ccbe9417d2eaf421fdc38e83bb3f24bb1915273017d23e31a53cb7f21e98b538e16c40b112c2876b196635d8571e6ca5291d0db7f42bc2944c859e14a201b9b3b6d4b305edf74bfc88e696dd9f613f772396d3ed77df5478f9158dcf6b5eea3231c2ee7b5af751918e1549f9e42730ae4024a81c6f6a48867638566090135c5b01f4fabd087f70e389095980c681a4a0e198af893f67c57cd2f278650e9fa2a40b65b4632585decf6965902410b04871f68028fa7130c0b65b4632585b2f7ba4967a1208582438fb40147d38986527909cc2b92c156c85ee14a815fbc5257d2eaf421fdc38e2415fb95c132f24dabd087f70e3858c6a95ab688a6b83350d0863ceff91f4f3bea87371ae6daef061b7d3075c29497abe9527763cd52897ede3a9c1d522101c70afcb0f2139857224) (pC 4455 10 0x174abbdf1c5b3e9f57a10fee1c7138dcab760f555213871f2f82a7d6c4a95ab695607df1f2eca1a438f3bfe25e9e77d50e5e371b956ec1eaaa4270e3e5f054fad895258f2d7513bd9327aa231f1531c2e372add83d55484e1c7cbe0a9f5b12a51dc5854616117513bdc48a4a3c50c70ac5b064198903315f14bb59d1e6d86c32feb552871f7cd1fdecf612e54d7c8a94574a538b5e1155494e385585de1a5c5c6f9a8e1c70adcc5b064198903315f14bb59d1e6b16099af3133130662b8297b3d4c4cd6f454a03b6c4b70adcb984fe152b0a0c2c15a67331fa9155470e3856a54c2b70ad0b0d9084cc5b064a6240cc582d2f67a9a7e6e3b3fef04b32aec2ac4a7895e4975b07cd01a77fd0f77da0625d8c6a9076b196635d856e1d093c29460250304c94d526650c70a50138f0c6370a55b217b852a11c78631b852426)))))) (pS 62 (pS 54 (pC 16759 12 0xedf8846782b2aa232c6f1a7d67930180c1acafa8c59856e76fc1590b4aa9a32c6f1a7d67930182630d215e15b960abdd68c6258554c25b8526960c0dd0a53852689fd68c625857908e615c89b6308de149ba5451301a1390b352963eb4251e27124db9ed6bdd46431c2bf22752b83c3478b0bf44058e17cba95cc0dd0a5f857067fa8df2a0c6385908b2661dd6e12dd510518f8df3789c4bf7960a23426b2d6f5505385728e942426c239858c68c6e55bb07aaa909c2c7cbe0a9f2d89e192c8b665fd6aaa44ca149722c71301db622dc2b71363c381bc6b18e54395614471e18c370a484ce2945fd95f092cc15cdf22aaacbaa8f1379b034faec682d26fdf6c8a4a0e6385247527234aedbb09026a20b2d9e1743abf24ab6427b852adcf6b5eea3218e15f816939d18c61661e4239857226d8c2378526c239858c26b1f72a6265d9ab62b82975d8926523ac24d857a) (pC 16743 9 0x1955e4615a8943315f14bd9ce626948f60532d05c2e298cb1bc69fd006a13f2f9acc0a53a18cb688733c658ded4fd9e4b0ab2d9d08fa33471f57a10f36249b09cc2c66894d08cb56da6538576726e80fc1590b4b9668cb1bc69fb3c980c011d87be904da5c531c7803509f9712cc538aa30db491078e3ebc2e97271315a260a9fc086e4f8a0b8e1574b40351858426c2730b185302db2a4598570d129a1196adb4ca70aece4dcb052b22da8065e49e38f133a0a7282544baf8d52)) (pC 4454 3 (BH W2 175 0 0x13ebc1787e6a51e5ccf5d811331fb9ee3134648d2f2391e9ef8227329539e4d323)))) (pS 46 (pC 16743 13 0x1077bea21ec4de804d017e72625edfe65ba5d6f8c70fe4fa241f7642cb5224197d09e94e38552d4f4b851c04921c066d00d1f6799a1e88acadf7a4edccfc854404921c076d00d1f574e99a1eaa91c8e8d661ba682aa70e3a0eecfc92ec636c40b112c2dc9c8e986e9a954f1c7913909f6313005073234a6d33414d994071d07767e497631a5075853615ea5b97ff5665f4a0be9f57a10fee1c741dd9f925d8c8a5614185823ac29b0af4a4e1946634c87a6638589fd68c64b0b99d6ea8a0eb927d5e843d1a45394bdd8d7e681570ca3b50d246670e3e2bda97a712cce1946634c87a6638589fd68c64b0ae30a625c97ba8ce1c70afcd02ae19461b859ec6670e3e2bda97a712cca4d4f98aa312a1ba7a1a0e9c7d2a47f63d05ea3c9c6b82312eb60eacdbea034242d1f7777b0875b1afc6160997d2886d351abb887434efea1eec6c4feb463258576ac962ad8019b7d4868485a3d948692f6777b0875b22fcd06dd24b3d86d34c153bfa8798af7a5e9f359949638b0a8c2c5645d2c9875ca6c4ca62b0e385611781ac86b66c270dd96c4b745645d2c9875cc4d94c541c70ac22f03590d6cd84e1bb2d896e522605c04f2641985267909cc2935a603a06c8330a4cba45d2b0ebb595273521c70a4cba83c184b0948e14a975078361d6c986614a9cad311862a6d9070e3eaf421cdc4e2a8c4a86e9e8683a71f4a91fd8f417a8f271ae08c4bad83ab36fa80d090b47ddddec21d6c6bf2ea0f0622c252385725875268b4aedbb5ad36092d9e1743d7e4e666dea904b5dd70405e37cdf6f92fc0b49ce8cc616617507831161291c2b91074a8da2f2d207638566522484) (pS 62 (pS 18 (pC 16743 7 0x4760b8dab2069cb627e655bb00c34aaf2d895275268b45bfcd7c4b5a6c14573c2e87b7c99089b661dd6e12dd60963e37cde4e25f816939d198c2cc6888d08c8e15c9d49a2d2bb6ed6b4d824b6785d0f5f93999b7aa412d775c10178df37dbe4bf02d273a3318598d111a1191c2b9297cad671a2f2d20763856676) (pS 59 (pS 21 (pC 4449 1 0xf66834d85) (pS 21 (pC 4455 5 0x54b4241008c99288c13bbd5dc43cd8d152d099586080cbc94c609ddeaee21e6c6a902d96d18c96177b3da596409042c121c7da00a3e9c4c36884d08c8e15c816cb68c64b0b65ef7492cf42410b04871f68028fa7130da2134232385725258) (pC 4455 11 0xdd0bbc2b2abc8c2b5128662be297b39cc4d660cdd8035b3564a638f63848a76312dca9856e15a0b547a29bab89838f861d25e9e6d46f4f1accedfa0b2d2396a3c6767ce97b3c9660cdd8035b3564a638f63848a76312dca9856e15a2d4532d757151838f861d25e9e6d46f4f1accb04d8091ac63b0a4c52b261b66ae9401353412a25d8e3d8e1229d8c6809299a4a407b41a138e15b1dfad580916615c29896ad49d44fa90e3dbbe21cec4bf34008c9e8a60191c4f1c7941cd53db33225e6c6b314ac986d9aba5004d4d04a897638f63848a7631a024a6692901ed0684e3856c77ec9ab0901312c2b85312d5a93a89f521c7b77c439d897e68b514c0301692389e38f2839aa7b66644bcd8d665826bcc23b0a4c5aa3d14e73217670e3e2bde97a79b507f331b6a2996aa73217670e3e2bde97a79b507f331ab04dba17785616cbdcc2d3372d119d9f3a5ecf2598337600d6cd59298e3d8e1229d8c4b72a615b85689ee4b51e81c4c1c7c30e92f4f36a37a78d6626c048d631d8526295916d4032f24f1c7899d0539412a25d7c6809299a4a407b41a138e15b1dfad580916615c614c4b92f7519c38e15f9a004645392cf403713c71e507354f6ccc8979b1acc4d798476149a7b92d47b3997660e3e2bde97a79b507f331a4c52b22da8065e49e38f133a0a7282544baf8d5cc27f0a9585061609b3e4e4131d06a3071c2b56e85de15530adc2936024c31d852677ec9ab0901312c2935e611d8526cd0b3c29338c2989725eea33871c2bf344f7259eaa73713071f15ef4bd3cda83f998d665852))) (pC 4454 2 0x23b05c6d59034e5b13f32add8061a55796c4d2))) (pC 4454 2 0x15b4a8b19e0a15167674786db281d2f5f9a2b2a2c6784142a2cece8f1b8f6508a5d7c6d2)))) (pS 46 (pS 43 (pS 51 (pC 12647 8 0x6a7a5c28e02490e03368068fb3ccd0f4585a3dfa0bbed96ce290e3f41f8f8962d8305255110cc198af8a5ece836fcd3ac29b0af4cd10416c36d32b8a43315f14bd9e4b93b020cb495e1713c64a0e9a9eeccd0979bfcc516e7cf91ee43160f8cb65714871c28acadf7a4ef99f90a880924380eda01a3eae9d3343d539eae46882e260ec57c52f5741aecfc92ec7a275853615e855c328c370b3d8cce1c7c57b52f4e25a9f34412ac383a65a38a43b15f14bd5d2bf9ae4eca42be82e8b691ccd19d9f913f67ecfb09f5bcd15f7313a2df4d1bb3ee8f7b3f227ecfb3ec27d6c8a9406008ec3df4826d2e298e3c01a84fcb8980c011d885a6333c71f66684bcd896e15b148037138cd488cecf612f6792a5f2523dfa43f8d95c501c70b6a2996aa732389c38f8af7a5e9e6d41fccc6bb2e613f854ac2830b051d9c8254350bd32b8a5601bf4bd7e4cf7259eaa73713071f15ef4bd3cda83f998d766a526c7c58) (pS 69 (pC 16743 13 0x94f230ad448198af8a5ece7313653c8f989a8943315c14bd9ea6266b7a2a515de90847d19638fabd0879b12bbc37a612b6859d76154b8b0a8c2aef0d2e2e3c951e38e149b1d9f81b24ca330a3a1278528990b3c294135881622585b924f40d90661601e42730ae5c222026a0ed0dc94171c292135a603a06c8330a4d9a1678526846e76c23faec42d2e59f0c8927c8e389e195a8b665fd6e5a91328525c8e389528aef48567e3e8cd1c7d5e843cd895de1bd3095b42cebb0aa5c5854615778697171e4a8f1c70a4d83608496655d8511c08ae14909ac40b112c2dc927a06c8330b00f21398572e111013507686e4a0b8e14909ad398c046bb0a4d9a1678526846e58050928f1504a9a7d5e843a1c712c09213508febb39680e3ef9a3fb5898aef48423e8cb1c7d5e843cd895d41e0c2584a470b08dce56090639aac8b04065a2a6ac38e1548d35a21b692269f57710e871c4bb611fd76216972cf864493e471c4c577a42b3f1f4668e3eaf421e6c4aea0f0612c252385846e72b04831cd564582032d153561c70aa4b05421ec8922956e98846b70aa9a1625d852677ef3621817cab70a4cefd011adc2931806adfaf0366198526cd0b3c293667aa224c8a10b7cdccc931918f54ac41abcd527e68) (pC 12662 8 0x2534560c9544a838bc3315f14bacf36c30ef88a9a541c5e1d8af8a5d57ecfc92e63d1a449888e8c877c222dd69ecfb12f0b3b3f24bacf36c076b196632ec2ee24c94a6b4d403a3341a42c70bb09325113500ea2dd704f498e152309325022c68ea4680b1c2b0932502c6d39278b1c2ee5132133c2a8))) (pC 16743 12 0x6a7a5c28e02490e03368068fb3ccd0f440308c4aea366cd0a408f1eabbe14f2f2c7d0a7271ab02be4ec13350af3b38662be297b3ccd0f3457d05d16d24cecf19d9f913f67ecfb09f5bcd58141595bef49db99f90a880924380eda01a3eae9d3343d515f7313a2df4d1bb3ee8f7b3f227ecfb3ec27d6c8ac291c8e8d661ba682aa70e3a0eecfc92ec636c40b112c2dc9c8e986e9a954f1c7913909f6313005073234a6d33414d994071d07767e497631a5075853615e9c328cc6990f4cc70b13fb3a35b85cceb7545075c93eaf421e8d229ca5eec6bf340ab8651da8692333871f15ed4bd389666ac5518950dd3d0d074e3e9523fb1e82f51e4e35c118975b07566df501a12168fbbbbd843ad8d7e588ec042b2ad88cbb0ac05f9950eb94d8994c561c70bba17785611781b08c8698aa6bcb63499079bf4f9320bc2933c84e61498b4075e06ca330a4dc32ad006f48266b4d88bb5c71c293373b39584643f510115350192ecb47d9f4886f63cd15b2d721ab628cce193bed47d9e4b3584643f510115350192ecb47d9f4886f63cd15b2d721ab628cce193bed47d9e4b32c124b72ffeaccbe9417d3eaf421fdc38e83bb3f24bb1914ac2830b0475853615e9c328cc6990f4cc70b13fb3a35b857185312e4bdd4670e3857e681570ca30dc2cf6333871f15ed4bd389666a30b04cbe944369a8d5dc43a1a77f50f763627f6746b70aed592c55b00336fa90d090b47b290d25eceef610eb645f9a0dba4967b0da6982a77f50f315ef4bd3e6b32c47642b229bb8034eaf0ac05f9950eb989b298a838e17742ef0ac22f0361190d3154d796c69320f37e9f2641785267909cc2937cca54048bb0a4dc32ad006f48266b89976a8e385266e7672527c)) (pS 61 (pC 4455 4 0x20fbbcad009958e1574b4035185842d64d48df2e0d1d50963852d46e4796a558347542838e1491d883eef2b4026563855d2d00d461610b5935237cb834754258e14b51b91e5a9c1a3aa14a0e385247658) (pS 41 (pC 20855 11 0x163eff35949419ac7c58252ea7138dfe642b2429c2c277fcc4478584ee649c427859c26c78681bc6b18e54395614471e18c370a484cc980b4c925d605080b1c2ba04246b6d05f1c2bf1bc4ee7b5af75190c70afcf211cc2b908c088570a481303218c6091a42a0c7ed0323cc624ab6427b852a7026b781b018dfcd64e1538526b1f72a6265d9ab62b82975d892690) (pS 43 (pC 16743 14 0xcdd2108febb2a9c38fbe68fed625855eece847d19a38fabd0879b124d84e61631b9dbf108cf0565544658de34fd9e49565b3b8b67d36af421fdc38e25882c9c27856c733871c2e894d08cb6904fa863855cc27f0ac96e60f6da17a30ec2c136393b136139858c6e26c36cadf7a2aec76249993016981499afbaa101c70b02db2b7dc4f8c9137616f1bb9ed6bdd46463857e7909cc2b938136c61378526c2730b184c7dd256c5d943315f14bd9ce626933b7e0ac85a554d196378d3f67925596ceaccd767d3eaf421fdc38e27742ef0ac4164e13c2b6399c38e1744a68465b48231431c2ae613f8564b7307b6d0bd18761609b1c89b1bde0d08a70a4cc980b4c925d605080e38581b56d8950e74c6da7c9dcf6b5eea3231c2bf3c84e615c9c09b6309bc29366859e1499d89b09cc2c6371f6b27b4b389838f8af8a5e9ce60d6658) (pC 20855 13 0x2c6f51766a9151021463cefb51e4bcc8cee271b61190fd4522a20424c79df6a3ca79919dc4e3490fb349249f9a0e178b07a5d6f9309dff3111e1613b9927eccc40ec2ce483463642b32292957c02424c70a82684e522924c2121638522c06616991494abe2428c70ae47d9a4924fcd070bc583d2eb7c984eff9888f0b09dcc93884f0b3920d04c3a113c29332602d324975814202c70b21d91499524da5d5090b1c2ba04246b6d05f1c2bf1bc488c088570a4812499ac0ac986e99c630a55b213dc295667026189649e8c5b947625fa29e423985727026d8c2378526c239858c26b1f72a53622ecf5b15c14baec4931458fb9529b126cca2b62b82975d8928))))))))
  h (by decide +kernel)
private lemma idE {a q o k p v r i l j w c:ℤ}
    (d:aZn a k p v r i l j) (b:ayg a k v r q i l)
    (hq:0≤q) (ho:0≤o) (e:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0):
    0≤161795*a-229601*(a%2)+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j:=by
 unfold aZn at d
 unfold ayg at b
 dsimp only at d b
 obtain⟨a0,pl,kl,ek,ev,g,ii,il,jj,lj,pj,ch,fj,v0,wR,fr,kr,f,rp⟩:=d
 obtain⟨⟨_,fq⟩,_,fl⟩:=b
 by_contra! h
 have f0:0 ≤ a:= by clear*-a0;omega
 have f1:0 ≤ l:= by clear*-g;omega
 have f2:0 ≤ (1)+(-l):= by clear*-g;omega
 have f3:0 ≤ i:= by clear*-ii;omega
 have f4:0 ≤ (-i)+l:= by clear*-il;omega
 have f5:0 ≤ j:= by clear*-jj;omega
 have f6:0 ≤ (1)+(-l)+(-j):= by clear*-g jj lj;omega
 have f7:0 ≤ p+(3)*l:= by clear*-pl;omega
 have f8:0 ≤ k+(2)*l:= by clear*-kl;omega
 have f9:0 ≤ p+(3)*l+-4*j:= by clear*-pj;omega
 have m:(0 ≤ (-j)\/0 ≤ (-4)+k+(3)*l):= by clear*-OT;omega
 have n:0 ≤ a+(2)*v+(-i)+(8)*l+-8*j:= by clear*-ch;omega
 have s:0 ≤ a+(2)*l+(-(a%2))+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have t:0 ≤ v+(4)*l+-4*j+(max 0 (-(a+2*r))):= by clear*-v0;omega
 have u:0 ≤ (4)+k+-2*(max 0 (-(a+2*r))):= by clear*-kr;omega
 have x:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-fq;omega
 have y:0 ≤ (max 0 (-(a+2*r))):= by clear*-;omega
 have z:0 ≤ a+(2)*r+(max 0 (-(a+2*r))):= by clear*-;omega
 have A:(0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r))))):= by clear*-;omega
 have B:(0 ≤ (-i)\/(0 ≤ (-a)\/(0 ≤ (-2)+a\/(0 ≤ (-5)+(-v)\/(0 ≤ (3)+v\/0 ≤ r))))):= by clear*-wR ii;omega
 have C:(0 ≤ (-i)\/(0 ≤ (4)+v\/0 ≤ (2)+v+(max 0 (-(a+2*r))))):= by clear*-fr ii;omega
 have D:(0 ≤ (-l)\/(0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (3)+v+(max 0 (-(a+2*r))))):= by clear*-fl g;omega
 have H:0 ≤ q:= by clear*-hq;omega
 have J:0 ≤ o:= by clear*-ho;omega
 have M:0 ≤ (2)+(-a)+(2)*o:= by clear*-e;omega
 have N:0 ≤ (a%2):= by clear*-;omega
 have O:0 ≤ (1)+(-(a%2)):= by clear*-;omega
 have P:0 ≤ a+(-(a%2))+-2*(a/2):= by clear*-;omega
 have Q:0 ≤ (-a)+(a%2)+(2)*(a/2):= by clear*-;omega
 have R:0 ≤ k+-2*c:= by clear*-ck;omega
 have S:0 ≤ (-k)+(2)*c:= by clear*-ck;omega
 have T:0 ≤ q+-2*(q/2):= by clear*-qo;omega
 have U:0 ≤ (-q)+(2)*(q/2):= by clear*-qo;omega
 have V:0 ≤ o+-2*(o/2):= by clear*-oo;omega
 have W:0 ≤ (-o)+(2)*(o/2):= by clear*-oo;omega
 have F:0 ≤ v+-2*(v/2):= by clear*-ev;omega
 have wa:0 ≤ (-v)+(2)*(v/2):= by clear*-ev;omega
 have wb:0 ≤ p+(-(a%2))+-2*(p/2):= by clear*-f;omega
 have wc:0 ≤ (-p)+(a%2)+(2)*(p/2):= by clear*-f;omega
 have wd:0 ≤ r+(-(a%2))+-2*(r/2):= by clear*-f rp;omega
 have we:0 ≤ (-r)+(a%2)+(2)*(r/2):= by clear*-f rp;omega
 have wf:(0 ≤ (-o)+(-k)+v+-2*r\/0 ≤ (-q)+k+-2*p+v):= by clear*-u1;omega
 have wg:(0 ≤ o+k+(-v)+(2)*r\/0 ≤ (-q)+o+(2)*k+-2*p+(2)*r):= by clear*-u2;omega
 have wh:(0 ≤ q+(-k)+(2)*p+(-v)\/0 ≤ q+(-o)+-2*k+(2)*p+-2*r):= by clear*-u3;omega
 have wi:(0 ≤ q+-2*k+v\/0 ≤ (-2)*a+q+(-k)+v+-4*r):= by clear*-v1;omega
 have wj:(0 ≤ (-q)+(2)*k+(-v)\/0 ≤ (-2)*a+k+-4*r):= by clear*-v2;omega
 have wk:(0 ≤ (2)*a+(-q)+k+(-v)+(4)*r\/0 ≤ (2)*a+(-k)+(4)*r):= by clear*-v3;omega
 have wl:0 ≤ k+(-p)+r+-4*((r+k-p)/4):= by clear*-eq de;omega
 have wm:0 ≤ (-k)+p+(-r)+(4)*((r+k-p)/4):= by clear*-eq de;omega
 have wn:0 ≤ (-1)+-161795*a+-2*o+-13091*p+-202225*v+-80894*r+(326704)*i+-1000032*l+(362424)*j+(229601)*(a%2):= by clear*-h;omega
 have wo:(0 ≤ (-(a%2))\/0 ≤ (-1)+(a%2)):= by clear*-;omega
 have wp:(0 ≤ (-i)\/0 ≤ (-1)+i):= by clear*-;omega
 have wq:(0 ≤ (-2)+(-k)\/0 ≤ (1)+k):= by clear*-;omega
 have wr:(0 ≤ (-q)\/0 ≤ (-1)+q):= by clear*-;omega
 have ws:(0 ≤ (1)+(-q)\/0 ≤ (-2)+q):= by clear*-;omega
 have wt:(0 ≤ (-2)+(-(p/2))\/0 ≤ (1)+(p/2)):= by clear*-;omega
 have wu:(0 ≤ (-4)+(-v)\/0 ≤ (3)+v):= by clear*-;omega
 have wv:(0 ≤ (-(a/2))\/0 ≤ (-1)+(a/2)):= by clear*-;omega
 have ww:(0 ≤ (-3)+(-p)\/0 ≤ (2)+p):= by clear*-;omega
 have wx:(0 ≤ (-1)+(-r)\/0 ≤ r):= by clear*-;omega
 have wy:(0 ≤ (-1)+(-k)\/0 ≤ k):= by clear*-;omega
 have wz:(0 ≤ (-l)\/0 ≤ (-1)+l):= by clear*-;omega
 have wA:(0 ≤ (-1)+(-(p/2))\/0 ≤ (p/2)):= by clear*-;omega
 have wB:(0 ≤ (-1)+(-((r+k-p)/4))\/0 ≤ ((r+k-p)/4)):= by clear*-;omega
 have wC:(0 ≤ (-2)+(-(r/2))\/0 ≤ (1)+(r/2)):= by clear*-;omega
 have wD:(0 ≤ (-(q/2))\/0 ≤ (-1)+(q/2)):= by clear*-;omega
 have wE:(0 ≤ (-1)+(-(r/2))\/0 ≤ (r/2)):= by clear*-;omega
 have wF:(0 ≤ (-2)+(-r)\/0 ≤ (1)+r):= by clear*-;omega
 have wG:(0 ≤ (-1)+(-c)\/0 ≤ c):= by clear*-;omega
 have wH:(0 ≤ (3)+(-a)\/0 ≤ (-4)+a):= by clear*-;omega
 have wI:(0 ≤ (-1)+(-(a/2))\/0 ≤ (a/2)):= by clear*-;omega
 have wJ:(0 ≤ (-((r+k-p)/4))\/0 ≤ (-1)+((r+k-p)/4)):= by clear*-;omega
 have wK:(0 ≤ (-3)+(-v)\/0 ≤ (2)+v):= by clear*-;omega
 have wL:(0 ≤ (-(o/2))\/0 ≤ (-1)+(o/2)):= by clear*-;omega
 have wM:(0 ≤ (2)+(-r)\/0 ≤ (-3)+r):= by clear*-;omega
 have wN:(0 ≤ (-c)\/0 ≤ (-1)+c):= by clear*-;omega
 have wO:(0 ≤ (-o)\/0 ≤ (-1)+o):= by clear*-;omega
 have wP:(0 ≤ (2)+(-o)\/0 ≤ (-3)+o):= by clear*-;omega
 have wQ:(0 ≤ (-2)+(-(v/2))\/0 ≤ (1)+(v/2)):= by clear*-;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 7 (.branch 6 (.leaf k) (.leaf v)) (.branch 8 (.leaf (a%2)) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.leaf q))))) (.branch 15 (.branch 12 (.branch 11 (.leaf r) (.leaf o)) (.branch 13 (.leaf (a/2)) (.branch 14 (.leaf c) (.leaf (q/2))))) (.branch 17 (.branch 16 (.leaf (o/2)) (.leaf (v/2))) (.branch 18 (.leaf (p/2)) (.branch 19 (.leaf (r/2)) (.leaf ((r+k-p)/4))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,m⟩,⟨n,⟨s,t⟩⟩⟩,⟨⟨u,x⟩,⟨y,⟨z,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,C⟩,⟨D,⟨H,J⟩⟩⟩,⟨⟨M,N⟩,⟨O,⟨P,Q⟩⟩⟩⟩,⟨⟨⟨R,S⟩,⟨T,⟨U,V⟩⟩⟩,⟨⟨W,F⟩,⟨wa,⟨wb,wc⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨wd,we⟩,⟨wf,⟨wg,wh⟩⟩⟩,⟨⟨wi,wj⟩,⟨wk,⟨wl,wm⟩⟩⟩⟩,⟨⟨⟨wn,wo⟩,⟨wp,⟨wq,wr⟩⟩⟩,⟨⟨ws,wt⟩,⟨wu,⟨wv,ww⟩⟩⟩⟩⟩,⟨⟨⟨⟨wx,wy⟩,⟨wz,⟨wA,wB⟩⟩⟩,⟨⟨wC,wD⟩,⟨wE,⟨wF,wG⟩⟩⟩⟩,⟨⟨⟨wH,wI⟩,⟨wJ,⟨wK,wL⟩⟩⟩,⟨⟨wM,wN⟩,⟨wO,⟨wP,wQ⟩⟩⟩⟩⟩⟩⟩
end f0h


lemma iDG {g D c:E} (N:c^2=d.k) (ds:D^2=d.Q*d.o)
    (qd:rationalDerivative d.Q=0) (S:g^2=d.lam)
    (v:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R))
    (e:rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P)
    (B:rationalDerivative (d.a*d.P)≠0)
    {x:L} {i l j:ℤ} (s:d.Site x i l)
    (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
    (U:l=0\/j=0)
    (hi:ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) i l):
    -5*jT x d.V-28*l+4*i+20*j≤2*jT x (rationalDerivative (d.a*d.P)):=by
 have lo:=s.lo;have C:=s.sub;have one:=s.one;have p:=s.ht;have ha:=s.ha
 have hv:=s.hv;have vv:=s.ev;have v0:=s.v0;have fj:=s.fj
 have q:=ugV x (abo (mul_ne_zero d.an d.pn)) (by rw[uh8];exact abo B)
 rw[uh8,map_mul,sC x (abo d.an) (abo d.pn)] at q
 let m:=4*j-4*l-jT x d.V
 by_cases mp:0<m
 swap
 ·unfold m at mp
  clear*-mp U lo C one p ha hv vv q OT
  unfold jT at *
  rcases OT with z|⟨z,_,pt,_⟩ <;> omega
 let r:=jT x d.R
 let f:=max 0 (-(jT x d.a+2*r))
 obtain⟨⟨hk,hq⟩,ii,li⟩:=hi
 have b:m+l+i≤f:=by
  unfold m at *
  unfold f r
  clear*-mp OT U lo C v0 one ii li
  rcases OT with z|⟨z,_,_,hh⟩ <;> omega
 have n:m%2=0:=by unfold m;omega
 have M:2*m+2*i≤jT x d.a:=by unfold f at b;unfold r at b;clear*-fj b;omega
 have rr:2*r≤ -3*m-3*i-l:=by
  unfold f at b
  clear*-M lo one b mp
  omega
 have A:c≠0:=by intro z;apply d.kn;rw[←N,z,zero_pow (by decide)]
 have O:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←ds,z,zero_pow (by decide)]
 have w:g≠0:=by intro z;apply d.ln;rw[←S,z,zero_pow (by decide)]
 have F:=adL x d.qn qd
 have W:=adL x d.onz d.od
 have qo:m≤jT x d.Q/\m≤jT x d.o:=by
  have u:=s.keep71
  unfold f r at b
  change jT x d.Q%2=0 at F
  change jT x d.o%2=0 at W
  clear*-M u hq b F W lo one n
  omega
 have dh:m≤ord x (ext D):=by
  have h:=congrArg (fun y=>ord x (ext y)) ds
  rw[map_pow,map_mul,tI x (abo O),sC x (abo d.qn) (abo d.onz)] at h
  norm_num only[Nat.cast_ofNat] at h
  unfold jT at qo
  omega
 have ch: -1≤ord x (ext c):=by
  have h:=congrArg (fun y=>ord x (ext y)) N
  rw[map_pow,tI x (abo A)] at h
  norm_num only[Nat.cast_ofNat] at h
  have lb:=s.hk
  unfold jT at lb
  omega
 have gn:ord x (ext g)=0:=by
  have h:=congrArg (fun y=>ord x (ext y)) S
  rw[map_pow,tI x (abo w),d.lo] at h
  omega
 have J:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero B d.rn;rw[e,z,zero_mul]
 have T:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[v,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have H:=abo (mul_ne_zero (mul_ne_zero w (pow_ne_zero 2 d.rn)) J)
 have t:m+2*r≤ord x (ext (g*d.R^2*rationalDerivative (d.a*d.R))):=by
  rw[T,map_add]
  rw[←min_self (m+2*r)]
  apply uhn x (by rw[←map_add,←T];exact H)
  ·by_cases z:rationalDerivative (c*d.R)=0
   ·left;rw[z,map_zero]
   right
   have h:=ugV x (abo (mul_ne_zero A d.rn)) (by rw[uh8];exact abo z)
   rw[uh8,map_mul,sC x (abo A) (abo d.rn)] at h
   clear*-ch h rr mp n one lo
   unfold r at *
   unfold jT at *
   omega
  ·by_cases z:rationalDerivative D=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=ugV x (abo O) (by rw[uh8];exact abo z)
   rw[uh8] at h
   rw[map_mul,map_pow,sC x (abo z) (pow_ne_zero _ (abo d.rn)),tI x (abo d.rn)]
   norm_num only[Nat.cast_ofNat]
   unfold r at *
   unfold jT at *
   clear*-h dh n
   omega
 rw[map_mul,map_mul,map_pow,sC x (mul_ne_zero (abo w) (pow_ne_zero _ (abo d.rn))) (abo J),
   sC x (abo w) (pow_ne_zero _ (abo d.rn)),tI x (abo d.rn),gn] at t
 norm_num only[Nat.cast_ofNat] at t
 have h:=congrArg (fun y=>ord x (ext y)) e
 rw[map_mul,map_mul,sC x (abo B) (abo d.rn),sC x (abo J) (abo d.pn)] at h
 clear*-h t rr p C lo one
 unfold m r at *
 unfold jT at *
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data

set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace fR3
open tW
private def VS:Lean.RArray jE:= (sI 38 (sI 19 (sI 9 (sI 4 (sI 2 (sI 1 (CA (Db (lN (jB (jB (jB (jB (jB Wq Wi) Wx) Wr) Wh) Wk)) (lN (jB (jB (jB (jB (jB (jB Wy Wz) Wp) Wt) Wc) Wu) (mB (-1)))))) (CA (Db (lN (jB Wf WD)) (lN (jB (jB Wm WB) (mB (-1))))))) (sI 3 (CA (Db (lN (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (mB (-1)) WM) Wg) Wa) We) Wr) Wh) WE) Wl) WJ) Ws) (kG 5 6)) (kG (-5) 7)) (kG (-2) 1)) (kG 2 2)) (kG 2 5)) (kG (-4) 16)) (kG 4 17))) (lN (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB (jB WK Wn) Wb) Wd) Wt) Wc) WF) Wj) WO) Wv) (kG (-5) 6)) (kG 5 7)) (kG 2 1)) (kG (-2) 2)) (kG (-2) 5)) (kG 4 16)) (kG (-4) 17))))) (CA (Db (lN (jB (jB (jB (jB Wr Wh) Wk) (kG (-2) 1)) (kG 2 2))) (lN (jB (jB (jB (jB (jB Wt Wc) Wu) (kG 2 1)) (kG (-2) 2)) (mB (-1)))))))) (sI 6 (sI 5 (UA Wa) (UA Ww)) (sI 7 (UA (jB (jB (mB 1) WL) Wo)) (sI 8 (UA (jB Wj (kG 3 19))) (CA (_qp (lN (jB (kG 2 3) Wh)) (lN (jB (kG (-2) 3) Wc)))))))) (sI 14 (sI 11 (sI 10 (CA (_qp (lN (jB (jB WQ (kG 2 12)) Wl)) (lN (jB (jB WC (kG (-2) 12)) Wj)))) (CA (_qp (lN (jB (kG 2 14) Ws)) (lN (jB (kG (-2) 14) Wv))))) (sI 12 (CA (_qp (lN (jB (jB (jB (kG 4 8) Wh) Wd) Wj)) (lN (jB (jB (jB (kG (-4) 8) Wc) We) Wl)))) (sI 13 (CA (_qp (lN (jB (jB WQ (kG 2 9)) Wb)) (lN (jB (jB WC (kG (-2) 9)) Wa)))) (CA (_qp (lN (jB (jB (kG 2 5) Wt) Wd)) (lN (jB (jB (kG (-2) 5) Wr) We))))))) (sI 16 (sI 15 (CA (_qp (lN (jB (jB (jB Wa We) WI) (kG (-2) 7))) (lN (jB (jB (jB Wb Wd) WS) (kG 2 7))))) (CA (_qp (lN (jB (jB (jB Wc (kG (-2) 11)) (kG (-2) 21)) (kG (-4) 2))) (lN (jB (jB (jB Wh (kG 2 11)) (kG 2 21)) (kG 4 2)))))) (sI 17 (CA (_qp (lN (jB (jB Wv WI) (kG (-4) 17))) (lN (jB (jB Ws WS) (kG 4 17))))) (sI 18 (UA (jB WB (kG (-2) 6))) (CA (_qp (lN (jB (kG 2 1) Wp)) (lN (jB (kG (-2) 1) Wx))))))))) (sI 28 (sI 23 (sI 21 (sI 20 (CA (_qp (lN (jB (kG 2 16) WH)) (lN (jB (kG (-2) 16) WN)))) (UA Waa)) (sI 22 (UA (jB (jB (jB (jB (kG 2 23) (kG 8 19)) Wa) WW) (kG (-8) 18))) (UA (jB Wx (kG (-2) 1))))) (sI 25 (sI 24 (UA (jB (jB (jB (jB (kG 8 0) (mB 4)) Wh) Wd) Wj)) (UA (jB (jB (jB (jB (jB (jB (jB (mB (-1)) (kG (-3) 10)) (kG 4 4)) (kG (-8) 13)) WP) (kG (-17) 19)) (kG (-4) 21)) (kG (-32) 0)))) (sI 26 (UA WS) (sI 27 (UA (jB WN (kG (-2) 16))) (CA (_qp (lN (jB (kG 2 6) WD)) (lN (jB (kG (-2) 6) WB)))))))) (sI 33 (sI 30 (sI 29 (CA (Db (lN WT) (lN (jB (jB Wb (kG (-2) 11)) WT)))) (CA (Db (lN (jB (jB (jB (jB (jB (jB (mB (-1)) Wq) Wi) Wx) Wr) Wh) Wk)) (lN (jB (jB (jB (jB (jB Wy Wz) Wp) Wt) Wc) Wu))))) (sI 31 (UA (jB (jB (jB WU WX) (kG (-4) 18)) (kG 4 19))) (sI 32 (UA WR) (UA (jB (jB (kG 2 21) (mB 2)) Wb))))) (sI 35 (sI 34 (UA WX) (CA (Db (lN (jB (jB (jB WU Wh) WI) (kG (-2) 11))) (lN (jB (jB (jB WU Wc) Ws) (kG (-2) 13)))))) (sI 36 (CA (Db (lN Wb) (lN (jB Wa (mB (-1)))))) (sI 37 (CA (Db (lN WI) (lN (jB WS (mB (-1)))))) (UA (jB Wc (kG 2 19))))))))) (sI 57 (sI 47 (sI 42 (sI 40 (sI 39 (UA (jB (jB WX Wa) (kG 2 11))) (CA (Db (lN (jB (jB (jB (jB (kG 2 10) (kG 4 11)) Ws) WP) Wc)) (lN (jB (jB (kG 2 10) (kG 4 11)) Wh))))) (sI 41 (UA Wv) (CA (Db (lN (jB (mB (-1)) Wy)) (lN Wq))))) (sI 44 (sI 43 (CA (Db (lN (jB (jB (jB Wv (kG 2 13)) Wh) WP)) (lN (jB (jB (jB (jB Wv (kG 2 13)) (kG (-2) 4)) WI) (kG (-2) 11))))) (CA (Db (lN (jB (jB Wv WU) (kG (-2) 4))) (lN (jB (jB (jB (jB Wv WU) Wh) (kG (-2) 10)) (kG (-4) 11)))))) (sI 45 (CA (Db (lN (jB (jB (jB WS (kG 2 11)) WP) Wc)) (lN (jB (jB (jB (jB WS (kG 2 11)) Ws) (kG (-2) 13)) (kG 2 4))))) (sI 46 (CA (Db (lN (jB (mB 1) Wb)) (lN (jB Wa (mB (-2)))))) (CA (Db (lN (jB (mB 1) WI)) (lN (jB WS (mB (-2)))))))))) (sI 52 (sI 49 (sI 48 (CA (Db (lN (jB (jB (kG 2 4) Ws) WP)) (lN (jB (jB Wc (kG (-2) 10)) (kG (-4) 11))))) (CA (Db (lN (jB (mB 2) Wb)) (lN (jB Wa (mB (-3))))))) (sI 50 (UA (jB (jB (kG 2 15) Wb) WQ)) (sI 51 (UA (jB (mB 1) WC)) (CA (Db (lN WL) (lN (jB WR (mB (-1))))))))) (sI 54 (sI 53 (CA (Db (lN (jB (mB 1) Ws)) (lN (jB Wv (mB (-2)))))) (CA (Db (lN (jB (mB 4) Wb)) (lN (jB Wa (mB (-5))))))) (sI 55 (CA (Db (lN (jB (mB 3) Wb)) (lN (jB Wa (mB (-4)))))) (sI 56 (CA (Db (lN (jB (jB (jB (mB (-1)) Wy) WG) WN)) (lN (jB (jB Wq WA) WH)))) (CA (Db (lN (jB (jB (mB (-1)) Wf) WD)) (lN (jB Wm WB))))))))) (sI 67 (sI 62 (sI 59 (sI 58 (CA (Db (lN (jB (jB (mB (-1)) W4) WU)) (lN (jB W3 WP)))) (UA (jB (jB Wj (kG (-4) 18)) (kG 3 19)))) (sI 60 (CA (_qp (lN (jB (kG 2 25) WP)) (lN (jB (kG (-2) 25) WU)))) (sI 61 (CA (Db (lN (jB (jB (mB 1) W4) WU)) (lN (jB (jB W3 WP) (mB (-2)))))) (CA (Db (lN Ws) (lN (jB Wv (mB (-1))))))))) (sI 64 (sI 63 (CA (Db (lN (jB (mB 2) WI)) (lN (jB WS (mB (-3)))))) (CA (Db (lN (jB (mB 6) Ws)) (lN (jB Wv (mB (-7))))))) (sI 65 (CA (Db (lN (jB (mB 3) WI)) (lN (jB WS (mB (-4)))))) (sI 66 (CA (Db (lN (jB (mB 2) Ws)) (lN (jB Wv (mB (-3)))))) (CA (Db (lN (jB (mB 4) Ws)) (lN (jB Wv (mB (-5)))))))))) (sI 72 (sI 69 (sI 68 (CA (Db (lN WT) (lN (jB WX (mB (-1)))))) (CA (Db (lN WL) (Db (lN WT) (lN (jB (jB WU WX) (mB 3))))))) (sI 70 (UA (jB (jB (jB Wa WC) (kG 2 19)) (kG (-2) 24))) (sI 71 (UA WQ) (UA (jB (jB (jB Wc We) Wl) (kG (-8) 0)))))) (sI 74 (sI 73 (UA (jB (jB Wc (mB 4)) (kG (-2) 24))) (CA (Db (lN (jB (jB (mB (-2)) Wf) WD)) (lN (jB (jB Wm WB) (mB 1)))))) (sI 75 (CA (Db (lN (jB (mB 1) WT)) (lN (jB WX (mB (-2)))))) (sI 76 (CA (Db (lN (jB (jB (mB 2) W4) WU)) (lN (jB (jB W3 WP) (mB (-3)))))) (CA (Db (lN (jB (mB 4) WI)) (lN (jB WS (mB (-5)))))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x801944204026102e54985c961892608a54803c845c723474801080010052342e003a00000c111406283860945c88800d2860281d5c4e3c4e0c10141a3c21281c4c0e2c2e0424604c4c8a60884c885c788006286a104a5444800c5432403480248008802328622c382c4c80223c44582880212c1d8020801f3c56801e284c1054801d5448801c801b801a282a3454801880172c4e3c508016604280158014800580132808286c3c5480128002508c60864c66801128462840800f5064006e800e104e800b800a1044800980042c1c1802480a8007284e5c306038002e18704c3e54405458541f545c8003340e80005c44 0x1810c608842d000000002845bc630589a412c029b42f00001319da07a86d00000000301ca809000000001626d41e00000d0be607a84f0c073202e606dc3d00000000261fa847000000002013bc21000a6500560da839000000002633b40f00000000301ccc3f020b2014da17a8470104010b4000b42f00000000261fa84100000000060d9011000000002e18d82902096014d617a84d000000001e28b40f0000010b4000b42f00001202e606b40f00000000261fb40f000004164029b42f000000001626904b000000002405dc3d000000002e18bc45000000000029902f00001202e606dc3d000000002c14c80b000000000029ac2f000000001a17cc0f000000000029b42f00000014ca00ac1b000000002405cc0d000000000a00ac1b000000000608842d
  (pS 0 (pC 22101 4 0x16d3105204ef1202d20aca1b397661d8653307f5b878bfc4677a60361b7c88f0acbb6119e910d443a5c39ef3fae007a7944b729d89710d2cf22fcab0aca270efc59aec1c7b6ab496f19972d114659866a595d416af2d62cab0aca35b7eaf7499172bc8c4faca58e7779a2e813bc2b61c6102) (pS 28 (pS 34 (pC 22374 8 0x11940a9294d29becc6c31f02721ac052991e163134846502a4a534a6fb31b0c7cebe88c6169582111944c46be1ce71384e82d57019ff4e04e43580a5323c2c62675f44630b629590421a0a5335c2c6260465044d298c2d247c890616e5846a5700854505b9d80d86133f8f8175f9edbd7c258731859d7d118c2d8a5aac821a15c5f4659c343070b1e6c08ca089a53185a42378b48c64318d4dd4c86c3419fc9a1d4346b30b4ae08de2d23190c635375321b0d067f273afa23185a562b549c236985403263697d85863e6657d5e401260b185a4ea6a3be3016c5371418c8cc31f3ad332bda016c537141861e446) (pC 22375 10 0x2a8e84877e7288101638749b5743270538a7638552440f3208aeafaa21306163130232aae3cc99b4265a4c61607223fba7182c6154a1005a41594dbb0c9e60feb58789fe231de980d90ab7254cd28b1604b89c2354a944064ecd2fb0b0c7daba193829c53b1c2a95846555428208498b2c8e61e9c0e447f74e3058c2a94c88d0a03181e280e7661b4fe4e07223fba7182c615492139b0b7e435c2a56b09cfe488da6150a9b2f39bb6b79ed57a1ae1523584e7f259846a950a973b36d6f2fb1ed96ae864e0a714ec70aa45bf21aec569ab1b179223698558ad3e5e7376c4f3daaf435d8ad2d6362f259846a9562b4d9d9db72fbcf6cb5743270538a76385525600ec5b4a2250f7d5b1601a49c62252aa68f7d8b0d6c7ab0068bda179a18bde63120201a0f4c41595c50edd674c3cf01b2156e4a99a5162c097304f7dca25c4d092a1b30b0c5aaba444494330eced9fa7058f35b999e248bd05a0a995e736f1323ad17a0a2260f7d5bcb6c7b34a747bb91d85a1cc3ca2c5b81d68878e31ee85e6892f798c4b9490423d82d054eaf39b78995ad890d054cad8cd162dc18102330d6e8c589c58793f8f81c88fee9c60b18552560169056536ec327983fad61e27f88c77a76e51129a6b261a8d50ff4de7596e7199a58653f93019111250cc7332769458b6e025c6c4e54)) (pS 34 (pC 22391 9 0xe18ddd510b19da36618f29957b1feaf212cc7122b854122cd74475934bc2501318541dd7d18c61619614b863775442c6768d9863c1380c94baeae4b10318504f75f463185585288e18ddd510b19da36618f02c6489bb2c30c617040bf10712523c26312b0a510236985403263697d85863e6657d5e40126098c2a94ccafabc805b14dc501618748462111944c46be1ce71384e82d57019ff4dd7541b26686f98ba94a5e12bc3a6917d253aba23a7a1280a2e131d26826143c2c4016133c2c4609ef88389284c7492cc83c89ed60499921263cd86585211bc5a46385e1c27416ab80cff498ef4dd7541b26686f98ba94a5e12bc3a6917d253aba23a7a1280a2e131d26826143c2c4016133c2c4609ef88389284c7492cc83c89ed60499921263cd865852544e) (pC 22647 9 0x3863524e40a3553b18608c79088ca26235f0e7344e13a0b2ae031ff4d3889bb206152cba744c79a44dd9030a909d131e6ac294b9444a69887c995712e154956f540ef3a930e11fe90ef6db4b49b1d7ace99a564a823c25f12db2263a24a9180e4f854e6d26c7585b8a99a564a923c25f12db2263a24a9180e4f854e586e9236398468a5b45d4162b157922c7c91346c7308d15270508ac2ef8abc9164e609326c9238c9f0b244c93453d5457b91d85a29aed8c3c9163d3a5a4499ad8a774c7102ac66458b949229e9aa07624a638a1563322c5b338490506a0a509378942cfb350508d141b2531c5e68af9285a2a4aca07624a2ea4558cc8b172523ed66e42345493a2bc9162e01c10508a6a0de6b2b88aa4ad875c9209ae6d473c195c455256ce66d8b920acd890d054e56c66458b708646e18d4939028d54ec618231eda456e28d51698169d9130986108c9a71137640c2a5974e898f3489bb20615213a263cd58525654))))
  h (by decide +kernel)
lemma row {a q o k p v r i l j w c d e yy:ℤ}
    (h:aZn a k p v r i l j) (f:ayg a k v r q i l)
    (hq:0≤q) (ho:0≤o) (m:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1->a+2*r< -1->a+2*r-2≤v)
    (n:2*d=a+r-o) (s:4*e=k-2*r-2*o) (wT:4*yy=q-o)
    (pa:d%2=0) (pb:e%2=0) (py:yy%2=0):
    0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8):=by
 unfold aZn at h
 unfold ayg at f
 dsimp only at h f
 obtain⟨g,pl,kl,ek,ev,ll,b,il,jj,lj,pj,ch,fj,v0,wU,fr,kr,ap,rp⟩:=h
 obtain⟨⟨_,fq⟩,_,fl⟩:=f
 by_contra! t
 have f0:0 ≤ ((k+r-p)/8)+(-(e/2))+e+c+(-k)+((c+r)/2)\/0 ≤ (-((k+r-p)/8))+(e/2)+(-e)+(-c)+k+(-((c+r)/2))+(-1):= by clear*-b;omega
 have f1:0 ≤ (d/2)+(-d)\/0 ≤ (-(d/2))+d+(-1):= by clear*-b;omega
 have f2:0 ≤ (-1)+(-((k+r-p)/4))+(-(a/2))+a+r+c+(-k)+(p/2)+(-p)+(q/2)+(-q)+(5)*(d/2)+-5*d+-2*(e/2)+(2)*e+(2)*((c+r)/2)+-4*(yy/2)+(4)*yy\/0 ≤ ((k+r-p)/4)+(a/2)+(-a)+(-r)+(-c)+k+(-(p/2))+p+(-(q/2))+q+-5*(d/2)+(5)*d+(2)*(e/2)+-2*e+-2*((c+r)/2)+(4)*(yy/2)+-4*yy:= by clear*-b;omega
 have f3:0 ≤ c+(-k)+((c+r)/2)+-2*(e/2)+(2)*e\/0 ≤ (-c)+k+(-((c+r)/2))+(2)*(e/2)+-2*e+(-1):= by clear*-b;omega
 have f4:0 ≤ a:= by clear*-g;omega
 have f5:0 ≤ j:= by clear*-jj;omega
 have f6:0 ≤ (1)+(-l)+(-j):= by clear*-ll jj lj;omega
 have f7:0 ≤ p+(3)*l:= by clear*-pl;omega
 have f8:(0 ≤ (2)*c+(-k)/\0 ≤ (-2)*c+k):= by clear*-ck;omega
 have f9:(0 ≤ (a%2)+(2)*(p/2)+(-p)/\0 ≤ (-(a%2))+-2*(p/2)+p):= by clear*-ap;omega
 have u:(0 ≤ (2)*(q/2)+(-q)/\0 ≤ (-2)*(q/2)+q):= by clear*-qo;omega
 have x:(0 ≤ (4)*((k+r-p)/4)+(-k)+(-r)+p/\0 ≤ (-4)*((k+r-p)/4)+k+r+(-p)):= by clear*-eq de;omega
 have y:(0 ≤ (a%2)+(2)*(a/2)+(-a)/\0 ≤ (-(a%2))+-2*(a/2)+a):= by clear*-g;omega
 have z:(0 ≤ (2)*((c+r)/2)+(-c)+(-r)/\0 ≤ (-2)*((c+r)/2)+c+r):= by clear*-cs;omega
 have A:(0 ≤ a+r+(-o)+-2*d/\0 ≤ (-a)+(-r)+o+(2)*d):= by clear*-n;omega
 have B:(0 ≤ k+-2*r+-2*o+-4*e/\0 ≤ (-k)+(2)*r+(2)*o+(4)*e):= by clear*-s;omega
 have C:(0 ≤ q+(-o)+-4*yy/\0 ≤ (-q)+o+(4)*yy):= by clear*-wT;omega
 have D:0 ≤ d+-2*(d/2):= by clear*-g;omega
 have H:(0 ≤ (2)*(e/2)+(-e)/\0 ≤ (-2)*(e/2)+e):= by clear*-pb;omega
 have J:(0 ≤ (2)*(yy/2)+(-yy)/\0 ≤ (-2)*(yy/2)+yy):= by clear*-py;omega
 have M:0 ≤ i:= by clear*-b;omega
 have N:0 ≤ (2)*v+(8)*l+a+(-i)+-8*j:= by clear*-ch;omega
 have O:0 ≤ e+-2*(e/2):= by clear*-g;omega
 have P:0 ≤ (8)*((k+r-p)/8)+(4)+(-k)+(-r)+p:= by clear*-eq de;omega
 have Q:0 ≤ (-1)+-3*a+(4)*k+-8*p+(-v)+-17*l+-4*o+-32*((k+r-p)/8):= by clear*-t;omega
 have R:0 ≤ o:= by clear*-ho;omega
 have S:0 ≤ yy+-2*(yy/2):= by clear*-g;omega
 have T:(0 ≤ (2)*(d/2)+(-d)/\0 ≤ (-2)*(d/2)+d):= by clear*-pa;omega
 have U:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-g;omega
 have V:0 ≤ (-1)+((k+r-p)/8)+(-(e/2))+e+c+(-k)+((c+r)/2)\/0 ≤ (-((k+r-p)/8))+(e/2)+(-e)+(-c)+k+(-((c+r)/2)):= by clear*-b;omega
 have W:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-v0;omega
 have F:0 ≤ l:= by clear*-ll;omega
 have wa:0 ≤ (2)*o+(2)+(-a):= by clear*-m;omega
 have wb:0 ≤ (max 0 (-(a+2*r))):= by clear*-g;omega
 have wc:0 ≤ v+(-k)+(-o)+-2*r\/0 ≤ v+k+(-q)+-2*p:= by clear*-u1;omega
 have wd:0 ≤ (-a)\/0 ≤ a+(-1):= by clear*-b;omega
 have we:0 ≤ (-o)\/0 ≤ o+(-1):= by clear*-b;omega
 have wf:0 ≤ k+(2)*l:= by clear*-kl;omega
 have wg:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-g;omega
 have wh:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-v3;omega
 have wi:0 ≤ q:= by clear*-hq;omega
 have wj:0 ≤ (-1)+(-((k+r-p)/8))\/0 ≤ ((k+r-p)/8):= by clear*-b;omega
 have wk:0 ≤ q+(2)*p+(-k)+(-v)\/0 ≤ q+(2)*p+-2*k+(-o)+-2*r:= by clear*-u3;omega
 have wl:0 ≤ q+v+-2*k\/0 ≤ q+v+(-k)+-2*a+-4*r:= by clear*-v1;omega
 have wm:0 ≤ o+(2)*r+(-v)+k\/0 ≤ o+(2)*r+(-q)+-2*p+(2)*k:= by clear*-u2;omega
 have wn:0 ≤ (1)+(-a)\/0 ≤ a+(-2):= by clear*-b;omega
 have wo:0 ≤ (1)+(-o)\/0 ≤ o+(-2):= by clear*-b;omega
 have wp:0 ≤ (2)*k+(-q)+(-v)\/0 ≤ k+-2*a+-4*r:= by clear*-v2;omega
 have wq:0 ≤ (2)+(-a)\/0 ≤ a+(-3):= by clear*-b;omega
 have wr:0 ≤ (2)*q+(-a)+(a%2):= by clear*-qq;omega
 have ws:0 ≤ (1)+(-(a%2)):= by clear*-g;omega
 have wt:0 ≤ (-l)\/0 ≤ l+(-1):= by clear*-b;omega
 have wu:0 ≤ (1)+(-q)\/0 ≤ q+(-2):= by clear*-b;omega
 have wv:0 ≤ (4)+(-a)\/0 ≤ a+(-5):= by clear*-b;omega
 have ww:0 ≤ (3)+(-a)\/0 ≤ a+(-4):= by clear*-b;omega
 have wx:0 ≤ (-1)+(-((k+r-p)/8))+(-(yy/2))+yy\/0 ≤ ((k+r-p)/8)+(yy/2)+(-yy):= by clear*-b;omega
 have wy:0 ≤ (-1)+(d/2)+(-d)\/0 ≤ (-(d/2))+d:= by clear*-b;omega
 have wz:0 ≤ (-1)+(-(v/2))+v\/0 ≤ (v/2)+(-v):= by clear*-b;omega
 have wA:0 ≤ p+-4*j+(3)*l:= by clear*-pj;omega
 have wB:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-ev;omega
 have wC:0 ≤ (1)+(-(v/2))+v\/0 ≤ (v/2)+(-v)+(-2):= by clear*-b;omega
 have wD:0 ≤ (-q)\/0 ≤ q+(-1):= by clear*-b;omega
 have wE:0 ≤ (2)+(-o)\/0 ≤ o+(-3):= by clear*-b;omega
 have wF:0 ≤ (6)+(-q)\/0 ≤ q+(-7):= by clear*-b;omega
 have wG:0 ≤ (3)+(-o)\/0 ≤ o+(-4):= by clear*-b;omega
 have wH:0 ≤ (2)+(-q)\/0 ≤ q+(-3):= by clear*-b;omega
 have wI:0 ≤ (4)+(-q)\/0 ≤ q+(-5):= by clear*-b;omega
 have wJ:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (max 0 (-(a+2*r)))+(-1):= by clear*-b;omega
 have wK:0 ≤ (-l)\/0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ v+(max 0 (-(a+2*r)))+(3):= by clear*-fl ll;omega
 have wL:0 ≤ a+(-(a%2))+(2)*l+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have wM:0 ≤ (a%2):= by clear*-g;omega
 have wN:0 ≤ k+r+(-p)+-8*((k+r-p)/8):= by clear*-g;omega
 have wO:0 ≤ k+(4)+-2*(max 0 (-(a+2*r))):= by clear*-kr;omega
 have wP:0 ≤ (-2)+(d/2)+(-d)\/0 ≤ (-(d/2))+d+(1):= by clear*-b;omega
 have wQ:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/0 ≤ (max 0 (-(a+2*r)))+(-2):= by clear*-b;omega
 have wR:0 ≤ (2)+(-(v/2))+v\/0 ≤ (v/2)+(-v)+(-3):= by clear*-b;omega
 have wS:0 ≤ (4)+(-o)\/0 ≤ o+(-5):= by clear*-b;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf ((k+r-p)/8)) (.branch 2 (.leaf (e/2)) (.leaf e))) (.branch 4 (.leaf c) (.branch 5 (.leaf k) (.leaf ((c+r)/2))))) (.branch 9 (.branch 7 (.leaf (d/2)) (.branch 8 (.leaf d) (.leaf ((k+r-p)/4)))) (.branch 11 (.branch 10 (.leaf (a/2)) (.leaf a)) (.branch 12 (.leaf r) (.leaf (p/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf p) (.branch 15 (.leaf (q/2)) (.leaf q))) (.branch 17 (.leaf (yy/2)) (.branch 18 (.leaf yy) (.leaf j)))) (.branch 22 (.branch 20 (.leaf l) (.branch 21 (.leaf (a%2)) (.leaf o))) (.branch 24 (.branch 23 (.leaf i) (.leaf v)) (.branch 25 (.leaf (max 0 (-(a+2*r)))) (.leaf (v/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,u⟩,⟨x,⟨y,z⟩⟩⟩,⟨⟨A,B⟩,⟨C,⟨D,H⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,M⟩,⟨N,O⟩⟩,⟨⟨P,Q⟩,⟨R,⟨S,T⟩⟩⟩⟩,⟨⟨⟨U,V⟩,⟨W,⟨F,wa⟩⟩⟩,⟨⟨wb,wc⟩,⟨wd,⟨we,wf⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨wg,wh⟩,⟨wi,wj⟩⟩,⟨⟨wk,wl⟩,⟨wm,⟨wn,wo⟩⟩⟩⟩,⟨⟨⟨wp,wq⟩,⟨wr,⟨ws,wt⟩⟩⟩,⟨⟨wu,wv⟩,⟨ww,⟨wx,wy⟩⟩⟩⟩⟩,⟨⟨⟨⟨wz,wA⟩,⟨wB,⟨wC,wD⟩⟩⟩,⟨⟨wE,wF⟩,⟨wG,⟨wH,wI⟩⟩⟩⟩,⟨⟨⟨wJ,wK⟩,⟨wL,⟨wM,wN⟩⟩⟩,⟨⟨wO,wP⟩,⟨wQ,⟨wR,wS⟩⟩⟩⟩⟩⟩⟩
end fR3


set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace fR2
open tW
private def VS:Lean.RArray jE:= (sI 40 (sI 20 (sI 10 (sI 5 (sI 2 (sI 1 (CA (Db (lN (jB (jB (jB Wq (kG 2 1)) Wp) Wr)) (lN (jB (jB (jB (jB Wq (kG 2 1)) Wh) (kG (-2) 5)) (kG 2 3))))) (CA (Db (lN Wm) (lN (jB Wf (mB (-1))))))) (sI 3 (CA (Db (lN (jB (jB (jB Wx Wt) Wy) (kG (-2) 1))) (lN (jB (jB (jB Wx Wr) Wh) (kG (-2) 5))))) (sI 4 (CA (Db (lN WD) (lN (jB WB (mB (-1)))))) (UA WK)))) (sI 7 (sI 6 (UA (jB WB Wg)) (UA (jB (jB (jB (jB (kG 2 2) (kG 8 7)) Wa) Wg) (kG (-8) 8)))) (sI 8 (UA (jB (jB (jB Wa Wm) (kG 2 7)) (kG (-2) 11))) (sI 9 (UA (jB (jB We Wa) (kG 2 1))) (UA (jB (jB (jB (jB (jB (jB (mB (-1)) (kG (-11) 10)) (kG (-16) 2)) (kG (-4) 1)) (kG 32 9)) (kG (-82) 7)) (kG 25 6))))))) (sI 15 (sI 12 (sI 11 (CA (Db (lN Wg) (Db (lN Wb) (Db (lN (jB Wa (mB (-2)))) (Db (lN (jB (mB (-5)) Wp)) (Db (lN (jB Wx (mB 3))) (lN Wz))))))) (UA (jB Wr (kG 2 7)))) (sI 13 (UA Wq) (sI 14 (UA (jB (jB (kG 2 0) (mB 2)) Wb)) (UA (jB (jB Wr (mB 4)) (kG (-2) 11)))))) (sI 17 (sI 16 (CA (Db (lN Wg) (Db (lN (jB Wx (mB 4))) (lN (jB (jB Wx We) (mB 2)))))) (UA Wa)) (sI 18 (CA (Db (lN (jB (jB (jB (jB (kG 2 10) (kG 4 1)) Wh) Wp) Wr)) (lN (jB (jB (kG 2 10) (kG 4 1)) Wt)))) (sI 19 (CA (Db (lN Wd) (lN (jB (jB Wb (kG (-2) 1)) Wd)))) (CA (Db (lN (jB (jB (jB (kG (-2) 12) Wd) (kG (-4) 7)) (kG 4 8))) (lN (jB (jB (jB (jB (kG 2 12) We) (kG 4 7)) (kG (-4) 8)) (mB (-1))))))))))) (sI 30 (sI 25 (sI 22 (sI 21 (CA (Db (lN (jB (jB Wc Wx) (kG (-2) 3))) (lN (jB (jB (jB (jB Wc Wx) Wt) (kG (-2) 10)) (kG (-4) 1))))) (UA (jB (jB (mB 1) WD) WM))) (sI 23 (UA (jB Wk (kG 3 7))) (sI 24 (UA (jB (jB (kG 2 4) Wb) Wf)) (UA We)))) (sI 27 (sI 26 (CA (_qp (lN (jB (kG 2 12) Wp)) (lN (jB (kG (-2) 12) Wx)))) (CA (Db (lN (jB (jB (jB (jB (mB 1) (kG (-3) 12)) Wz) (kG 6 8)) (kG (-6) 7))) (lN (jB (jB (jB (jB (kG 3 12) Wi) (kG (-6) 8)) (kG 6 7)) (mB (-2))))))) (sI 28 (CA (Db (lN (jB (jB (jB (jB (mB 1) Wb) (kG (-4) 12)) (kG 8 8)) (kG (-8) 7))) (lN (jB (jB (jB (jB Wa (kG 4 12)) (kG (-8) 8)) (kG 8 7)) (mB (-2)))))) (sI 29 (CA (Db (lN (jB (jB (jB (kG (-3) 12) Wz) (kG 6 8)) (kG (-6) 7))) (lN (jB (jB (jB (jB (kG 3 12) Wi) (kG (-6) 8)) (kG 6 7)) (mB (-1)))))) (CA (Db (lN Wg) (lN (jB Wn (mB (-1)))))))))) (sI 35 (sI 32 (sI 31 (UA Wc) (CA (Db (lN (jB (jB (jB (jB (jB (mB (-1)) Wp) (kG (-4) 7)) Wb) Wn) (kG 4 8))) (lN (jB (jB (jB (jB Wx (kG 4 7)) Wa) Wg) (kG (-4) 8)))))) (sI 33 (UA (jB (jB (jB Wx We) (kG (-4) 8)) (kG 4 7))) (sI 34 (CA (Db (lN (jB (jB (kG 2 3) Wh) Wp)) (lN (jB (jB Wr (kG (-2) 10)) (kG (-4) 1))))) (CA (Db (lN (jB (jB (jB Wc (kG 2 5)) Wt) Wp)) (lN (jB (jB (jB (jB Wc (kG 2 5)) (kG (-2) 3)) Wy) (kG (-2) 1)))))))) (sI 37 (sI 36 (CA (Db (lN (jB (jB (jB (jB (mB 3) (kG (-3) 12)) Wz) (kG 6 8)) (kG (-6) 7))) (lN (jB (jB (jB (jB (kG 3 12) Wi) (kG (-6) 8)) (kG 6 7)) (mB (-4)))))) (CA (Db (lN (jB (mB (-1)) Wl)) (lN Wj)))) (sI 38 (UA (jB (mB 1) Wm)) (sI 39 (CA (_qp (lN (jB (jB Wf (kG 2 13)) Wb)) (lN (jB (jB Wm (kG (-2) 13)) Wa)))) (CA (Db (lN (jB (jB (jB (jB (mB 2) (kG (-3) 12)) Wz) (kG 6 8)) (kG (-6) 7))) (lN (jB (jB (jB (jB (kG 3 12) Wi) (kG (-6) 8)) (kG 6 7)) (mB (-3)))))))))))) (sI 60 (sI 50 (sI 45 (sI 42 (sI 41 (CA (Db (lN (jB (jB (jB (jB (mB 3) Wb) (kG (-4) 12)) (kG 8 8)) (kG (-8) 7))) (lN (jB (jB (jB (jB Wa (kG 4 12)) (kG (-8) 8)) (kG 8 7)) (mB (-4)))))) (CA (Db (lN (jB (jB WF (kG (-2) 7)) (kG 2 8))) (lN (jB (jB (jB WE (kG 2 7)) (kG (-2) 8)) (mB (-1))))))) (sI 43 (CA (Db (lN WD) (Db (lN Wd) (lN (jB (jB Wx We) (mB 3)))))) (sI 44 (CA (Db (lN WM) (lN (jB (jB Wr (mB (-4))) (kG 3 7))))) (CA (Db (lN (jB (jB (mB (-1)) WO) (kG (-2) 7))) (lN (jB WJ (kG 2 7)))))))) (sI 47 (sI 46 (UA WB) (UA (jB (jB Wk (kG (-4) 8)) (kG 3 7)))) (sI 48 (CA (_qp (lN (jB (jB Wf (kG 2 14)) Wu)) (lN (jB (jB Wm (kG (-2) 14)) Wk)))) (sI 49 (CA (Db (lN (jB (jB (jB (jB (mB (-1)) (kG 2 12)) (kG (-4) 8)) (kG 4 7)) Ws)) (lN (jB (jB (jB (kG (-2) 12) (kG 4 8)) (kG (-4) 7)) Wv)))) (CA (_qp (lN (jB (jB Wf (kG 2 15)) Wi)) (lN (jB (jB Wm (kG (-2) 15)) Wz)))))))) (sI 55 (sI 52 (sI 51 (UA Wn) (CA (Db (lN (jB (jB (jB (jB (mB 2) Wb) (kG (-4) 12)) (kG 8 8)) (kG (-8) 7))) (lN (jB (jB (jB (jB Wa (kG 4 12)) (kG (-8) 8)) (kG 8 7)) (mB (-3))))))) (sI 53 (CA (Db (lN (jB (jB (jB (jB (jB (jB (mB (-1)) Wl) (kG (-2) 11)) Wi) Wp) (kG 4 8)) (kG (-4) 7))) (lN (jB (jB (jB (jB (jB Wj (kG 2 11)) Wz) Wx) (kG (-4) 8)) (kG 4 7))))) (sI 54 (CA (Db (lN (jB (jB (jB (jB (jB (jB (mB (-1)) WF) Wd) Wi) Wh) (kG 2 8)) (kG (-2) 7))) (lN (jB (jB (jB (jB (jB WE We) Wz) Wc) (kG (-2) 8)) (kG 2 7))))) (CA (Db (lN (jB (jB (jB (mB (-2)) Wl) Wa) Wy)) (lN (jB (jB (jB Wj Wb) Wq) (mB 1)))))))) (sI 57 (sI 56 (CA (Db (lN WM) (lN (jB WK (mB (-1)))))) (CA (Db (lN (jB (jB (jB (jB (jB (jB (mB (-1)) (kG (-2) 11)) Wi) Wh) Wp) (kG 4 8)) (kG (-4) 7))) (lN (jB (jB (jB (jB (jB (kG 2 11) Wz) Wc) Wx) (kG (-4) 8)) (kG 4 7)))))) (sI 58 (CA (Db (lN (jB (mB (-1)) Ws)) (lN Wv))) (sI 59 (CA (Db (lN WG) (lN (jB WA (mB (-1)))))) (CA (_qp (lN (jB (jB (jB (kG 8 16) Wt) Wi) Wk)) (lN (jB (jB (jB (kG (-8) 16) Wr) Wz) Wu))))))))) (sI 70 (sI 65 (sI 62 (sI 61 (CA (Db (lN (jB (jB (jB (mB (-1)) Wl) Wd) Wi)) (lN (jB (jB Wj We) Wz)))) (CA (Db (lN Wg) (Db (lN (jB (jB Wa (kG 2 1)) (mB 1))) (lN (jB (jB (jB Wx Wb) (kG (-2) 1)) (mB 2))))))) (sI 63 (CA (Db (lN (jB (mB (-2)) Ws)) (lN (jB Wv (mB 1))))) (sI 64 (CA (Db (lN (jB (jB (jB (jB (mB 1) (kG (-2) 12)) (kG 4 8)) (kG (-4) 7)) Wl)) (lN (jB (jB (jB (jB (kG 2 12) (kG (-4) 8)) (kG 4 7)) Wj) (mB (-2)))))) (CA (Db (lN (jB (jB (jB (jB (mB 4) Wb) (kG (-4) 12)) (kG 8 8)) (kG (-8) 7))) (lN (jB (jB (jB (jB Wa (kG 4 12)) (kG (-8) 8)) (kG 8 7)) (mB (-5))))))))) (sI 67 (sI 66 (CA (Db (lN (jB (jB (jB (jB (jB (jB (mB (-3)) (kG 2 12)) (kG (-4) 8)) (kG 4 7)) Wd) (kG (-2) 1)) Wl)) (lN (jB (jB (jB (jB (jB (jB (kG (-2) 12) (kG 4 8)) (kG (-4) 7)) We) (kG 2 1)) Wj) (mB 2))))) (CA (Db (lN (jB (mB (-1)) WH)) (lN WN)))) (sI 68 (CA (_qp (lN (jB (kG 2 17) Wt)) (lN (jB (kG (-2) 17) Wr)))) (sI 69 (CA (Db (lN (jB (jB (jB (jB (jB (jB (jB (mB 1) Wb) (kG (-2) 12)) (kG 4 8)) (kG (-4) 7)) Wd) (kG (-2) 1)) Wl)) (lN (jB (jB (jB (jB (jB (jB (jB Wa (kG 2 12)) (kG (-4) 8)) (kG 4 7)) We) (kG 2 1)) Wj) (mB (-2)))))) (CA (Db (lN (jB (jB (mB 1) Wb) Wf)) (lN (jB (jB Wa Wm) (mB (-2)))))))))) (sI 75 (sI 72 (sI 71 (CA (Db (lN Wh) (lN (jB Wc (mB (-1)))))) (UA (jB (jB (mB 1) Wc) Wd))) (sI 73 (CA (Db (lN (jB (jB (jB Wb Wd) (kG (-2) 1)) Wl)) (lN (jB (jB (jB (jB Wa We) (kG 2 1)) Wj) (mB (-1)))))) (sI 74 (CA (Db (lN Wo) (lN (jB Ww (mB (-1)))))) (CA (_qp (lN (jB (kG 2 18) Wh)) (lN (jB (kG (-2) 18) Wc))))))) (sI 77 (sI 76 (CA (Db (lN (jB (mB (-2)) WL)) (lN (jB WR (mB 1))))) (CA (_qp (lN (jB (jB (kG 2 19) WH) Wi)) (lN (jB (jB (kG (-2) 19) WN) Wz))))) (sI 78 (CA (Db (lN (jB (jB (jB (jB (mB 1) (kG (-2) 12)) Wd) (kG (-4) 7)) (kG 4 8))) (lN (jB (jB (jB (jB (kG 2 12) We) (kG 4 7)) (kG (-4) 8)) (mB (-2)))))) (sI 79 (CA (Db (lN (jB (jB (jB (jB (jB (jB (jB (mB (-1)) Wm) Ws) Wh) Wp) (kG (-4) 7)) Wn) (kG 4 8))) (lN (jB (jB (jB (jB (jB (jB Wf Wv) Wc) Wx) (kG 4 7)) Wg) (kG (-4) 8))))) (UA Wf))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x802380331c66309a4c9630881c88285028420c874484346c180e1c801c82307e1c7e347840743c72084230323858205c1028246480211c56801a801428361c38202a2c26240c801d2c1c288a006c3046288004461c341c0a145f280e184d04682c4030528015282830663c7c102e04631c26042220361c521c3e083e8047804628662822282480458044106a8011185f284d804380428041800c8040803f3026803e2810803d8002803c803b0854803a8039803880372056803680358034800b803280318030802f802e802d1404802c802b802a8029282e8028802780261c3680258024145c800a8022802020080018801f801e801c0478103c801b0c4208280c040424801980188009800580170c5680161c54243a8003346810428013801280100004800f800e800d142c04140c1c0c161c5880081c5a80078006081e241e3448080480042c302c540438800008332820241408141c06240a044e04340832180228142c2404108001184a 0x701d205984b00000b20d4129803000000001608984b0000001b46029023038b62105819bc6103006305c2320019038a6f184c258463000008024e15942d00000000060b88290000050b44198c05000008024406841100000000182988330000000002128c2300000000102b9c0700000701c419a04100000000000ca81b00000000000c8c0500000612c00d840502046b044e2ba40b00000000062b84230000000000368c050000010e56089803000008024e2da8670482a612c41a04350000000010049c55000000001829a86700000000021c8c2300000b03d20a8411000000001412a43b00000000040fb033000000001819ac3100000000000c840500000701cc01a80f000008024208b03500000612d426806d000000000420846900000000041a04350000010e5412980300000716c420b033000000001410984b000000001205980300000000000c8805000000000406841100000701cc25a80f000000000e03b859000000000419a0410000000002088c4300000c0cce03a02b000000000c25a84e00000000000d88050000000010049c5b000000000208b035000000001612a057000000000419ac1f0000000004198c050000000004199c41000000000c01a84e00000b0c4c25a84d00000701d0158435000000000c01a80f00000000120a984b0000000016089803000000001205984b0301e5180402841100000000120588340000000010049c07000000000c25a80f038b6e164c25942d0000000014129803000000000c25a84d0000000010049c2b000000000e03a02b
  (pS 1 (pC 17749 14 0x8cb90c9485961c24f7d58a5943ac2dbb748a44b0aa2ca2fa8da28e84ac2bc321770af28b28bea368be28f20cab8ca615e190bb8579409436b14b7192c2a980bb8553429286468bf70b69363270bd68232e432521658709f476e2ad4641732c6e8f633197785b76e91489615430ed2ba515069895288223da88adca420a196354429cfe57aa190e4e154e1c1363270aa685250c8d17ea20977db231cf0da906d595378db4a0c22cf56bc21d2c3fa232ac84530a13e2ccab574c364448e99389a26938644d8c9c28d43582cf4a3b5b1385385d1cd89734b53b054950e47794a3a5a989c28e84ac2bc32427309dca8cc1525e50e47794a3a5a989c2a0e4749734b53b0549786484e613b951982a4bca50d60b45a92c4e4e154e1c1363270aa70c89b19385184) (pS 33 (pS 35 (pS 36 (pC 4449 1 0x2b8224d85) (pS 39 (pS 40 (pS 26 (pS 41 (pS 10 (pS 42 (pC 5990 12 0x625b81e546258b0d0afc2d8290ed13c3a9487c4896218b2be43e3510466f35e66707e4cd9524a43b44f0ea521f1332b1a8ca61996b6f2cb13e8a208a02306c4258704c0b0007c6131761cc4b703ca8c4b161a15f85b1b2e331954859c3ab2cdc5b8ab6158c3e15b04d508dc2ec2466040c8cf2f89d4654d802ca9a666c3a449d1108c2e845982306c4258704c0b0007c6131761f30460d884b0e09817c00c0550a8f2f32250539a7d80b2792608f8515312eff4f33afe4e258750e325e28c3e1574e336c691d20434c2730b80342bf0b61c56) (pS 42 (pC 5734 7 0x312dc0f3464b161a15f85b02a625dfe9e675fc9c961c342bf0b614028c782903c90450270b7ab5c0e384312c382b3659b00595f70825870514e5b0008b6c3d283785709927444230ba0176404643091890514ce336c891cd309cc2e070dab04) (pC 14182 13 0x312dc0f2a312c586857e16c1487689e1d4a43e244b10c595f21f1a8823379af33383f266ca92521da27875290f899958d46530ccb5b796589f4510450625b81e546258b391ef94a3c5007138508c1b10961c840b0007c6131761f30d78a20f855d5532c045b61314c2a47018e47be528f1401c4e16f56b81c708612c3ad6c6cda50b2875659b8b5d292cd8e654d9d5148546358b48aa07207d253785d493a221185d1aa11b85d89a8ad85630f851af1441f0abaaa65808b6c26298548e1b06441085a3350148c33e1c24b0e11836212c390816000f8c262ec3e60c2a625dfe9e675fc9c4b0e29fc1d8d5a97346ce6e52545f23ba64f5d38cdb1a47486984e6170047011836212c390b466bc9ac05230cd0125872102f80180aa151e58615312eff4f33afe4e25876028e6028dcc6668a35e2883e1432e9c66d8d239a613985c090238cc89406857e16c56))) (pS 10 (pC 5905 1 0x1542869b87) (pS 10 (pC 10086 11 0xb28ad230f85a12d90f2a312c58632155da8ffb3d9e72488ee7d958963d278a3c832ae314c2d096c879518962c31e312d191e546258b3c8339b467da006415312a102850edd4a270a258862caf90f8d4428edc6632b77a2ec292eeb0bd97198caa42ce1d5966e2d540e40fa4a6f0ba911af553600b2bee46c32555769258b48aa028d8cde15765b400045b61397c2a47093a221185d1aa11b85d829ec856c20fc23e2453d90ad840c248fe69ebdd90144c67863e8ef2cf3014730146e6333450542a80909616a3884e2d41af1441f0a18c85519bc2a470dab040d0afc2d8) (pS 10 (pC 18022 10 0x2ca2b48c3e1684b643cd192c5987695c1220a989501a15f85b01ad67f20c63b0b60502f641a8986e151043584ab0a907422b0a78c4b46479a3258b0d0afc2d830ed2b824415312a2c0a72b1a8debc1e150436127c9b02817b20d44c370a6b095615222087814561a0c2d404ecd5c0c8e563389c2b8cf65b22668c962cc3b4ae091054c4a80d0afc2d804ecd5817b20d44e370a10c09d86830a91154) (pC 18278 15 0x2a5282227ac9b7724096185986234d8abec87bf3e5e6535194963e9ba53d3edc4455f5b5d348ce16258be8aa599fdebfcc454eb6d3d500d665258b741a15f85b0a293552ae7621252e1c9233858962e9301e8d8e17904f11621585a12d90f2a312c5860d0afc2d80913cc8908e144b10c595f21f1a8820b35e667b74e3852cb090913cc8908e144b10c595f21f1a8822814cc54e59f6e64ec87154866f4dc8ef3c7322c42b0a124241d16a2878c3e2765c6632a90b3875659b8b44aa07207d253785d493a221185d1456c2b187c2b6d508dc2ec0c107322c42b0a124241d16a2878c3e242644917c67c84a1e1cac2e3b547a6883280d0afc2d80902f65071e394461780e6458856146bc5107c286715bc4588561684b643ca8c4b1618342bf0b60da29857923a9c4e1420b35e66456837d939225c17259b4530af2475389c284503991621585214ae172b20961cca9b0059534ccd8749d1108c2e8cdc325e6ca8094a616854e5d28884b87222466a3292c5a85d38cdb1a47086984e617006857e16c380d59214))))) (pC 4449 1 0xd2a625185)) (pC 18278 10 0x1a3d3546a2a6e1ea5a6d1240859b8763eb774946525870c5167d069207c2d6ee928ca4b0e187422b0a78a607746785292c39e29e642bdf9250f8560d0a5cddb296861c7deedb0602071cb4627e7aaddd9f5f84292c3faaddd25194961c3141542869b87285303bb8e14a4b0e50c9b52ed90b430c8c5a449a9108c2f8)) (pC 5478 2 0x1566fa4b02a58724eab128c2fe)) (pC 6263 4 0x4f5c2f1e3284b0f04cc454de12aea108f4c54c9b61c0a82c3921264aec681858280))) (pC 5393 1 0x14091f325296587)) (pS 2 (pS 35 (pS 3 (pC 18262 10 0x15bba4a3292c3e850a1dba949c2896218b37c8f8d444311c092b8a2587a426ec6cda4d4c19b9162d6b6366d285943ab2cdc5a25d292cd8e654d9d5148d61d22a81c81f495bc2ea49d111185d1aa1370bb13515b0ac63e146bc510f855d5532c0676e4c82a470dab34) (pC 22647 16 0x4f5c2f1e3284b0f04cc454de12aea108f4d67d069203e153b47b3b63419bcd82ea49370f04cc454de12aea108f4ed13016eebc93043e153850742158514c2cd15da9be92b8c333dfb114848b2896187e174358c37f18ac331d33405371162e5a09988a9bc255d4211e98203f31709d628da6926e1d3a2b5421b856c4098b35714470acde28459db92a0a6828874ecb8db1284e145286a3bca918666089c28a0f568c8f64204e14146319a00d4822809c2aa3884e2aa0f18634ee3444a13852424c95d8d030b0500fa291c0c94a946c258b24c97d8ca30b10618d3b8d11284e1490579c32480f8559f41a480f8530c69dc68894270a494a7b6291a76559a1c2271368980b775d298470a283a10ac28a5b63b1371c145435ce66c3db6a80c70f8f722423e250518be2610153635fb118931430ea8e2138aa8080fcc5c2758a369a49b878a1256ec9203e17c41508a412c29a02a6c6bf6231263361d51c42715519b5421b856c3213b8d75284e1490510e9d971b62509c28a5294d47795230cce11385141ead191ec8409c2828c633401a904501385547109c5541e4e5022)) (pC 5393 1 0x14091f325296587)) (pC 18551 17 0xa048f99294a25877d148e064a54a3612c589eb85e3c650961c54c9b61c0a88c3c00ab37d25814258724eab114615f938909325f6328c2c40ae0889b0a902bce192407c2acfa08d90cf0a1322e9f8cacf08ac4da2616f1da4a66c9b8b49a9104615e05074215851460d1ec50ea2ad7338a30ec18ec48058f2853e15f050271b80c24b0ac48a6023b8514214adb41c81825873a1e214ac641c81825871ebdc6e06a8dbbcd3ed0a128f553d26a44118578281256ec9203e1424f7d58a59426b0b6edd22904b0a28b28bea368a3a10ac28f0c84770a3c28b28bea368be28f20cab8c2985420ce6c59f6032094c4940f0c84770a3c281286d6296e30961453011dc28a56b68f64204e141754411123681192984e241754418d996d021b2a4942a3884e2aa1d685250c8d14f8d198da79bc6518537b134d2aea4c28c39bd89a6a0d4ceb26b4a472849a9104615e26891394284b643c94612c5d0a9cba5110970e4448cca328962ca03425f85580646))))
  h (by decide +kernel)
lemma row {a q o k p v r i l j w c aa bb yy:ℤ}
    (e:aZn a k p v r i l j) (d:ayg a k v r q i l)
    (hq:0≤q) (ho:0≤o) (g:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1->a+2*r< -1->a+2*r-2≤v)
    (wT:2*aa=a+r-o) (wU:4*bb=k-2*r-2*o) (wV:4*yy=q-o)
    (pa:aa%2=0) (pb:bb%2=0) (py:yy%2=0) (pw:(k+r-p)%8=0):
    0≤11*a+16*v+4*r-32*i+82*l-25*(a%2):=by
 unfold aZn at e
 unfold ayg at d
 dsimp only at e d
 obtain⟨f,pl,kl,ek,ev,ll,b,il,jj,lj,pj,ch,fj,v0,wS,fr,kr,ap,rp⟩:=e
 obtain⟨⟨_,fq⟩,_,fl⟩:=d
 by_contra! h
 have f0:0 ≤ o+(2)*r+(-v)+k\/0 ≤ o+(2)*r+(-q)+-2*p+(2)*k:= by clear*-u2;omega
 have f1:0 ≤ (-(a%2))\/0 ≤ (a%2)+(-1):= by clear*-b;omega
 have f2:0 ≤ v+(-k)+(-o)+-2*r\/0 ≤ v+k+(-q)+-2*p:= by clear*-u1;omega
 have f3:0 ≤ (-l)\/0 ≤ l+(-1):= by clear*-b;omega
 have f4:0 ≤ j:= by clear*-jj;omega
 have f5:0 ≤ l+(-i):= by clear*-il;omega
 have f6:0 ≤ (2)*v+(8)*l+a+(-i)+-8*j:= by clear*-ch;omega
 have f7:0 ≤ a+(-(a%2))+(2)*l+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have f8:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-f;omega
 have f9:0 ≤ (-1)+-11*a+-16*v+-4*r+(32)*i+-82*l+(25)*(a%2):= by clear*-h;omega
 have m:0 ≤ (-i)\/0 ≤ (-a)\/0 ≤ a+(-2)\/0 ≤ (-5)+(-v)\/0 ≤ v+(3)\/0 ≤ r:= by clear*-wS b;omega
 have n:0 ≤ k+(2)*l:= by clear*-kl;omega
 have s:0 ≤ o:= by clear*-ho;omega
 have t:0 ≤ (2)*o+(2)+(-a):= by clear*-g;omega
 have u:0 ≤ k+(4)+-2*(max 0 (-(a+2*r))):= by clear*-kr;omega
 have x:0 ≤ (-i)\/0 ≤ v+(4)\/0 ≤ v+(max 0 (-(a+2*r)))+(2):= by clear*-fr b;omega
 have y:0 ≤ a:= by clear*-f;omega
 have z:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-v3;omega
 have A:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-f;omega
 have B:0 ≤ (-2)*(v/2)+(-(max 0 (-(a+2*r))))+-4*l+(4)*j\/0 ≤ (2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+-4*j+(-1):= by clear*-b;omega
 have C:0 ≤ q+v+-2*k\/0 ≤ q+v+(-k)+-2*a+-4*r:= by clear*-v1;omega
 have D:0 ≤ (1)+(-l)+(-j):= by clear*-ll jj lj;omega
 have H:0 ≤ p+(3)*l:= by clear*-pl;omega
 have J:0 ≤ (2)*q+(-a)+(a%2):= by clear*-qq;omega
 have M:0 ≤ (max 0 (-(a+2*r))):= by clear*-f;omega
 have N:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-ev;omega
 have O:0 ≤ (1)+-3*(v/2)+r+(6)*j+-6*l\/0 ≤ (3)*(v/2)+(-r)+-6*j+(6)*l+(-2):= by clear*-b;omega
 have P:0 ≤ (1)+(-a)+-4*(v/2)+(8)*j+-8*l\/0 ≤ a+(4)*(v/2)+-8*j+(8)*l+(-2):= by clear*-b;omega
 have Q:0 ≤ (-3)*(v/2)+r+(6)*j+-6*l\/0 ≤ (3)*(v/2)+(-r)+-6*j+(6)*l+(-1):= by clear*-b;omega
 have R:0 ≤ (-i)\/0 ≤ i+(-1):= by clear*-b;omega
 have S:0 ≤ q:= by clear*-hq;omega
 have T:0 ≤ (-1)+(-v)+-4*l+(-a)+i+(4)*j\/0 ≤ v+(4)*l+a+(-i)+-4*j:= by clear*-b;omega
 have U:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-v0;omega
 have V:0 ≤ (2)*k+(-q)+(-v)\/0 ≤ k+-2*a+-4*r:= by clear*-v2;omega
 have W:0 ≤ q+(2)*p+(-k)+(-v)\/0 ≤ q+(2)*p+-2*k+(-o)+-2*r:= by clear*-u3;omega
 have F:0 ≤ (3)+-3*(v/2)+r+(6)*j+-6*l\/0 ≤ (3)*(v/2)+(-r)+-6*j+(6)*l+(-4):= by clear*-b;omega
 have wa:0 ≤ (-1)+(-(a/2))\/0 ≤ (a/2):= by clear*-b;omega
 have wb:0 ≤ (1)+(-(a%2)):= by clear*-f;omega
 have wc:(0 ≤ (a%2)+(2)*(a/2)+(-a)/\0 ≤ (-(a%2))+-2*(a/2)+a):= by clear*-f;omega
 have wd:0 ≤ (2)+-3*(v/2)+r+(6)*j+-6*l\/0 ≤ (3)*(v/2)+(-r)+-6*j+(6)*l+(-3):= by clear*-b;omega
 have we:0 ≤ (3)+(-a)+-4*(v/2)+(8)*j+-8*l\/0 ≤ a+(4)*(v/2)+-8*j+(8)*l+(-4):= by clear*-b;omega
 have wf:0 ≤ (-(v/2))+-2*l+(2)*j\/0 ≤ (v/2)+(2)*l+-2*j+(-1):= by clear*-b;omega
 have wg:0 ≤ (-l)\/0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ v+(max 0 (-(a+2*r)))+(3):= by clear*-fl ll;omega
 have wh:0 ≤ (-j)\/0 ≤ k+(-4)+(3)*l:= by clear*-OT;omega
 have wi:0 ≤ (-1)+(-(p/2))+-2*l\/0 ≤ (p/2)+(2)*l:= by clear*-b;omega
 have wj:0 ≤ l:= by clear*-ll;omega
 have wk:0 ≤ p+-4*j+(3)*l:= by clear*-pj;omega
 have wl:(0 ≤ (a%2)+(2)*(p/2)+(-p)/\0 ≤ (-(a%2))+-2*(p/2)+p):= by clear*-ap;omega
 have wm:0 ≤ (-1)+(2)*(v/2)+-4*j+(4)*l+(-(r/2))\/0 ≤ (-2)*(v/2)+(4)*j+-4*l+(r/2):= by clear*-b;omega
 have wn:(0 ≤ (a%2)+(2)*(r/2)+(-r)/\0 ≤ (-(a%2))+-2*(r/2)+r):= by clear*-ap rp;omega
 have wo:0 ≤ i:= by clear*-b;omega
 have wp:0 ≤ (2)+(-a)+-4*(v/2)+(8)*j+-8*l\/0 ≤ a+(4)*(v/2)+-8*j+(8)*l+(-3):= by clear*-b;omega
 have wq:0 ≤ (-1)+(-(a/2))+-2*(max 0 (-(a+2*r)))+(-r)+(-v)+(4)*j+-4*l\/0 ≤ (a/2)+(2)*(max 0 (-(a+2*r)))+r+v+-4*j+(4)*l:= by clear*-b;omega
 have wr:0 ≤ (-1)+(-(v/2))+(-(max 0 (-(a+2*r))))+(-r)+(-q)+(2)*j+-2*l\/0 ≤ (v/2)+(max 0 (-(a+2*r)))+r+q+-2*j+(2)*l:= by clear*-b;omega
 have ws:0 ≤ (-2)+(-(a/2))+a+(-o)\/0 ≤ (a/2)+(-a)+o+(1):= by clear*-b;omega
 have wt:0 ≤ (-j)\/0 ≤ j+(-1):= by clear*-b;omega
 have wu:0 ≤ (-1)+-2*(max 0 (-(a+2*r)))+(-r)+(-q)+(-v)+(4)*j+-4*l\/0 ≤ (2)*(max 0 (-(a+2*r)))+r+q+v+-4*j+(4)*l:= by clear*-b;omega
 have wv:0 ≤ (-1)+(-(r/2))\/0 ≤ (r/2):= by clear*-b;omega
 have ww:0 ≤ (-((k+r-p)/8))\/0 ≤ ((k+r-p)/8)+(-1):= by clear*-b;omega
 have wx:(0 ≤ (8)*((k+r-p)/8)+(-k)+(-r)+p/\0 ≤ (-8)*((k+r-p)/8)+k+r+(-p)):= by clear*-pw;omega
 have wy:0 ≤ (-1)+(-(a/2))+(-(max 0 (-(a+2*r))))+(-r)\/0 ≤ (a/2)+(max 0 (-(a+2*r)))+r:= by clear*-b;omega
 have wz:0 ≤ (-i)\/0 ≤ a+(2)*r+(1)\/0 ≤ v+(-a)+-2*r+(2):= by clear*-ng b;omega
 have wA:0 ≤ (-2)+(-(r/2))\/0 ≤ (r/2)+(1):= by clear*-b;omega
 have wB:0 ≤ (1)+-2*(v/2)+(4)*j+-4*l+(-(a/2))\/0 ≤ (2)*(v/2)+-4*j+(4)*l+(a/2)+(-2):= by clear*-b;omega
 have wC:0 ≤ (4)+(-a)+-4*(v/2)+(8)*j+-8*l\/0 ≤ a+(4)*(v/2)+-8*j+(8)*l+(-5):= by clear*-b;omega
 have wD:0 ≤ (-3)+(2)*(v/2)+-4*j+(4)*l+(-(max 0 (-(a+2*r))))+-2*r+(-(a/2))\/0 ≤ (-2)*(v/2)+(4)*j+-4*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(2):= by clear*-b;omega
 have wE:0 ≤ (-1)+(-c)\/0 ≤ c:= by clear*-b;omega
 have wF:(0 ≤ (2)*c+(-k)/\0 ≤ (-2)*c+k):= by clear*-ck;omega
 have wG:0 ≤ (1)+(-a)+-2*(v/2)+(4)*j+-4*l+(-(max 0 (-(a+2*r))))+-2*r+(-(a/2))\/0 ≤ a+(2)*(v/2)+-4*j+(4)*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-2):= by clear*-b;omega
 have wH:0 ≤ (1)+(-a)+(a%2)\/0 ≤ a+(-(a%2))+(-2):= by clear*-b;omega
 have wI:0 ≤ (-q)\/0 ≤ q+(-1):= by clear*-b;omega
 have wJ:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-fq;omega
 have wK:0 ≤ (-a)+(-(max 0 (-(a+2*r))))+-2*r+(-(a/2))\/0 ≤ a+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-1):= by clear*-b;omega
 have wL:0 ≤ (-(q/2))\/0 ≤ (q/2)+(-1):= by clear*-b;omega
 have wM:(0 ≤ (2)*(q/2)+(-q)/\0 ≤ (-2)*(q/2)+q):= by clear*-qo;omega
 have wN:0 ≤ (-2)+(-((c+r)/2))\/0 ≤ ((c+r)/2)+(1):= by clear*-b;omega
 have wO:(0 ≤ (2)*((c+r)/2)+(-c)+(-r)/\0 ≤ (-2)*((c+r)/2)+c+r):= by clear*-cs;omega
 have wP:0 ≤ (1)+-2*(v/2)+(-(max 0 (-(a+2*r))))+-4*l+(4)*j\/0 ≤ (2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+-4*j+(-2):= by clear*-b;omega
 have wQ:0 ≤ (-1)+(-(a%2))+(-(r/2))+(-q)+(-v)+-4*l+i+(4)*j\/0 ≤ (a%2)+(r/2)+q+v+(4)*l+(-i)+-4*j:= by clear*-b;omega
 have wR:0 ≤ (a%2):= by clear*-f;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf o) (.leaf r)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf q)))) (.branch 7 (.branch 6 (.leaf p) (.leaf (a%2))) (.branch 8 (.leaf l) (.branch 9 (.leaf j) (.leaf i))))) (.branch 15 (.branch 12 (.branch 11 (.leaf a) (.leaf (max 0 (-(a+2*r))))) (.branch 13 (.leaf (v/2)) (.branch 14 (.leaf (a/2)) (.leaf (p/2))))) (.branch 17 (.branch 16 (.leaf (r/2)) (.leaf ((k+r-p)/8))) (.branch 18 (.leaf c) (.branch 19 (.leaf (q/2)) (.leaf ((c+r)/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨m,n⟩,⟨s,⟨t,u⟩⟩⟩,⟨⟨x,y⟩,⟨z,⟨A,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨C,D⟩,⟨H,⟨J,M⟩⟩⟩,⟨⟨N,O⟩,⟨P,⟨Q,R⟩⟩⟩⟩,⟨⟨⟨S,T⟩,⟨U,⟨V,W⟩⟩⟩,⟨⟨F,wa⟩,⟨wb,⟨wc,wd⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨we,wf⟩,⟨wg,⟨wh,wi⟩⟩⟩,⟨⟨wj,wk⟩,⟨wl,⟨wm,wn⟩⟩⟩⟩,⟨⟨⟨wo,wp⟩,⟨wq,⟨wr,ws⟩⟩⟩,⟨⟨wt,wu⟩,⟨wv,⟨ww,wx⟩⟩⟩⟩⟩,⟨⟨⟨⟨wy,wz⟩,⟨wA,⟨wB,wC⟩⟩⟩,⟨⟨wD,wE⟩,⟨wF,⟨wG,wH⟩⟩⟩⟩,⟨⟨⟨wI,wJ⟩,⟨wK,⟨wL,wM⟩⟩⟩,⟨⟨wN,wO⟩,⟨wP,⟨wQ,wR⟩⟩⟩⟩⟩⟩⟩
end fR2

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
private lemma iKz (d:Data) {g D c w:E}
    (n:g^2=d.lam) (H:rationalDerivative g=0)
    (l:D^2=d.Q*d.o) (m:c^2=d.k) (q:w^2=d.R/d.T)
    (r:rationalDerivative (d.a*d.R)=0)
    (v:rationalDerivative (c*d.R)=0) (x:rationalDerivative D=0)
    (C:rationalDerivative w=0):
    ∃ A B b:E,A≠0/\B≠0/\b≠0 ∧
      A^2=(g*(d.a*d.R))/d.o/\B^2=(c*d.R)/(d.R^2*d.o)/\b^2=D/d.o ∧
      rationalDerivative B=rationalDerivative b+rationalDerivative A:=by
 have J:g≠0:=by intro z;apply d.ln;rw[←n,z,zero_pow (by decide)]
 have u:c≠0:=by intro z;apply d.kn;rw[←m,z,zero_pow (by decide)]
 have y:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←l,z,zero_pow (by decide)]
 have M:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[←q,z,zero_pow (by decide)]
 have p:=mul_ne_zero (pow_ne_zero 2 d.rn) d.onz
 obtain⟨A,f⟩:=(uh9 (g*(d.a*d.R)/d.o)).mp (by
  rw[uv7 _ _ d.onz,TA,H,r,d.od];ring)
 obtain⟨B,h⟩:=(uh9 (c*d.R/(d.R^2*d.o))).mp (by
  rw[uv7 _ _ p,TA (d.R^2),v,uhJ,d.od];ring)
 obtain⟨b,e⟩:=(uh9 (D/d.o)).mp (by rw[uv7 _ _ d.onz,x,d.od];ring)
 have an:A≠0:=by intro z;apply div_ne_zero (mul_ne_zero J (mul_ne_zero d.an d.rn)) d.onz;rw[f,z,zero_pow (by decide)]
 have s:B≠0:=by intro z;apply div_ne_zero (mul_ne_zero u d.rn) p;rw[h,z,zero_pow (by decide)]
 have N:b≠0:=by intro z;apply div_ne_zero y d.onz;rw[e,z,zero_pow (by decide)]
 refine⟨A,B,b,an,s,N,f.symm,h.symm,e.symm,?_⟩
 have t:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply cKQ
  rw[m,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,n,l]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have O:b^4=d.Q/d.o:=by
  rw[show 4=2*2 by rfl,pow_mul,←e,div_pow,l]
  field_simp [d.onz]
 have j:B=b+b^2/w+A:=by
  apply cKQ
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,←pow_mul,show 2*2=4 by rfl,O,←e,←f,←h,t,q]
  field_simp [d.onz,d.tn,d.rn]
  ring_nf
  simp only[CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero]
 rw[j,ufR,ufR,uv7 _ _ M,uhJ,C]
 ring

private lemma iuV (d:Data) {g D c A B b:E}
    (s:g^2=d.lam) (r:D^2=d.Q*d.o) (n:c^2=d.k)
    (an:A≠0) (w:B≠0) (yn:b≠0)
    (u:A^2=(g*(d.a*d.R))/d.o) (v:B^2=(c*d.R)/(d.R^2*d.o)) (yy:b^2=D/d.o) (x:L):
    2*jT x A=jT x d.a+jT x d.R-jT x d.o ∧
    4*jT x B=jT x d.k-2*jT x d.R-2*jT x d.o ∧
    4*jT x b=jT x d.Q-jT x d.o:=by
 have f:g≠0:=by intro z;apply d.ln;rw[←s,z,zero_pow (by decide)]
 have e:c≠0:=by intro z;apply d.kn;rw[←n,z,zero_pow (by decide)]
 have q:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←r,z,zero_pow (by decide)]
 have l:=congrArg (jT x) s
 have m:=congrArg (jT x) n
 have p:=congrArg (jT x) r
 have h:=congrArg (jT x) u
 have j:=congrArg (jT x) v
 have t:=congrArg (jT x) yy
 rw[Mv x f,show jT x d.lam=0 from d.lo x] at l
 rw[Mv x e] at m
 rw[Mv x q,Gf x d.qn d.onz] at p
 rw[Mv x an,zlq x (mul_ne_zero f (mul_ne_zero d.an d.rn)) d.onz,
    Gf x f (mul_ne_zero d.an d.rn),Gf x d.an d.rn] at h
 rw[Mv x w,zlq x (mul_ne_zero e d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    Gf x e d.rn,Gf x (pow_ne_zero 2 d.rn) d.onz,Mv x d.rn] at j
 rw[Mv x yn,zlq x q d.onz] at t
 norm_num only[Nat.cast_ofNat] at l m p h j t
 exact⟨by omega,by omega,by omega⟩

private lemma iUN {A B a:E} (f:B≠0) (yn:a≠0)
    (c:rationalDerivative B=rationalDerivative a+rationalDerivative A)
    (e:rationalDerivative A≠0) (x:L):
    min (jT x B-jT x B%2) (jT x a-jT x a%2)≤jT x (rationalDerivative A):=by
 have b:rationalDerivative A=rationalDerivative B+rationalDerivative a:=by
  rw[c,add_comm (rationalDerivative a),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases d:rationalDerivative B=0
 ·rw[d,zero_add] at b
  rw[b]
  exact(min_le_right _ _).trans (zls x yn (b ▸ e))
 by_cases g:rationalDerivative a=0
 ·rw[g,add_zero] at b
  rw[b]
  exact(min_le_left _ _).trans (zls x f d)
 exact(min_le_min (zls x f d) (zls x yn g)).trans (zlK x e b)

lemma iP3 (d:Data) {H w:E} (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (m:H≠0) (x:w^4=d.R/d.T) (v:rationalDerivative w≠0):
    16*jO (rationalDerivative w) ≤
    max (jO H-jO d.a-6291456-4*jO d.T) 31:=by
 obtain⟨l,g,u,p,_,f⟩:=usP 5 (by decide)
 change l.natDegree<32 at p
 change jF=l+g^32 at f
 have y:ji l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at u;omega)
 let M:=ji jF
 have r:M≠0:=Mn
 have t:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 have b:H/d.a=M^3*((w^16+M)*d.T^4):=by
  rw[norm,show 16=4*4 by rfl,pow_mul,x,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have s:w^16+M≠0:=by intro z;exact div_ne_zero m d.an (by rw[b,z,zero_mul,mul_zero])
 have j:=congrArg jO b
 rw[ufz m d.an,EU (pow_ne_zero _ r) (mul_ne_zero s (pow_ne_zero _ d.tn)),El r,t,
   EU s (pow_ne_zero _ d.tn),El d.tn] at j
 let h:=w+(ji g)^2
 have e:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have n:h≠0:=by intro z;exact v (by rw[←e,z,umm])
 have k:h^16=w^16+M+ji l:=by
  have c:M=ji l+(ji g)^32:=by unfold M;rw[f,map_add,map_pow]
  unfold h
  rw[show 16=(2:ℕ)^4 by decide,add_pow_char_pow _ _ 2,←pow_mul,c]
  linear_combination -ji l*CharTwo.two_eq_zero (R:=E)
 have q:=ujh h (by rwa[e])
 have o:=ukm (show w^16+M+ji l≠0 by rw[←k];exact pow_ne_zero _ n)
 rw[←k,El n,spatialDegree_algebraMap] at o
 rw[e] at q
 clear*-j o q p
 omega


private lemma aHj (d:Data) (D:kA) (z:d.a=ji (D.gj 2))
    (cap:∀i,D.k i≤3) (b:E) (yn:b≠0) (l t r u w v e p q y m:ℤ)
    (j:∀x:L,0≤l*jT x d.a+t*jT x d.o+r*jT x d.k+u*jT x d.P+w*jT x d.V+
      v*jT x d.R+e*Fb D x+p*TN D x+q*uk3 D x+y*(jT x d.a%2)+m*jT x b) (f:0≤e):
    0≤l*jO d.a+t*jO d.o+r*jO d.k+u*jO d.P+w*jO d.V+
      v*jO d.R+e*((D.n0+D.n1:ℕ):ℤ)+p*D.n1+q*D.n3+y*(sY.denominator (D.gj 2)).natDegree+m*jO b:=by
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext b)∪
      (support (ext d.a)∪support (ext d.o))))))))))
 have B:=urE D s Finset.subset_union_left
 have C:=umP D s
 have Q:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have c:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h))
 have g:(∑ x∈s,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[z,unq jK (D.gj 2) D.GV s c,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[LD];simp only[Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have N:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have T:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have S:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have H:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have M:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have J:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have O:=ujZ _ yn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
 have n:=Finset.sum_le_sum (s:=s) (fun x _=>j x)
 simp only[jT,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,g,N,S,H,M,J,B,Q,O,T] at n
 have A:=mul_le_mul_of_nonneg_left C f
 linarith only[n,A]
def dy4 (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤7*a+2*p+13*v+3*r-12*i+66*l-60*j-12*z ∨
 0≤-14*a+16*k+49*v-30*r-8*i+227*l-150*j-15*z ∨
 0≤3*a-4*k+8*p+v+17*l+4*o-5*j+max (t+4*ε-a-2097156-4*T) 31 ∨
 0≤11*a+16*v+4*r-32*i+82*l-25*z
private lemma jWh (a o k p v r l i j e:ℤ) (h:0≤2*p+13*v-4*r-12*i+66*l-60*j-12*(a%2)+7*o+14*e):
 0≤0*a+7*o+0*k+2*p+13*v+-4*r+66*l+-12*i+-60*j+-12*(a%2)+14*e:=by omega
private lemma jWi (a o k p v r l i j e:ℤ) (h:0≤-14*a+49*v+2*r-8*i+227*l-150*j-15*(a%2)+32*o+64*e):
 0≤(-14)*a+32*o+0*k+0*p+49*v+2*r+227*l+-8*i+-150*j+-15*(a%2)+64*e:=by omega
private lemma jWm {a o k p v r l i j e w q A yy:ℤ}
 (B:w-w%2≤e) (C:4*w=k+r-p) (h:0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8))
 (b:aZn a k p v r i l j) (O:0≤o) (n:a≤2*o+2)
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (H:4*A=k-2*r-2*o) (F:4*yy=q-o) (T:A%2=0) (U:yy%2=0)
 (V:min k (2*a+4*r)≤q+(v-k)) (W:min (q+(v-k)) k≤2*a+4*r):
 0≤3*a+4*o+-4*k+8*p+1*v+0*r+17*l+0*i+-5*j+0*(a%2)+16*e:=by
 rcases OT with R|⟨t,N,P,_⟩
 ·clear*-B C h R
  omega
 unfold aZn at b
 dsimp only at b
 obtain⟨D,_,_,_,_,_,Q,_,_,S,_,J,M,_⟩:=b
 have m:l=0:=by clear*-t S;omega
 have f:4≤p:=by clear*-P m;omega
 have u:4*r-4*p+4*k-16≤16*e:=by clear*-B C;omega
 by_contra! x
 have c:3*a+4*p+v+4*o+4*r-16<5:=by clear*-u m t x;omega
 have y:0≤3*a+4*r:=by clear*-M m;omega
 have z:8≤2*v+a:=by clear*-Q J m t;omega
 have g:a≤2:=by clear*-n f c y z;omega
 have zero:a=0/\o=0/\r=0/\v=4:=by
  clear*-D O f c z g y
  have d:a=0\/a=1\/a=2:=by omega
  rcases d with rfl|rfl|rfl <;> omega
 have s:q+4=k:=by clear*-N m zero V W;omega
 clear*-s H F T U zero
 omega
private lemma jWj (a o k p v r l i j e:ℤ) (h:0≤11*a+16*v+4*r-32*i+82*l-25*(a%2)):
 0≤11*a+0*o+0*k+0*p+16*v+4*r+82*l+-32*i+0*j+-25*(a%2)+0*e:=by omega
private lemma i92 (d:Data) (D:kA)
 (m:∀x:L,Site d x (TN D x) (Fb D x))
 (cap:∀i,D.k i≤3)
 (b:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
 (qd:rationalDerivative d.Q=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
 {H:E} (hn:H≠0) (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (t ε:ℤ) (hd:jO H≤t+4194300+4*ε)
    (ad:d.a=ji (D.gj 2))
 {c e w:E} (hc:d.k=c^2) (he:d.Q*d.o=e^2) (hw:d.R/d.T=w^2)
 (wn:w≠0) (wf:rationalDerivative (d.a*d.R)=0) (wc:rationalDerivative (c*d.R)=0)
 (wg:rationalDerivative e=0) (wd:rationalDerivative w=0)
 (p:∀x:L,aZn (jT x d.a) (jT x d.k) (jT x d.P) (jT x d.V)
    (jT x d.R) (TN D x) (Fb D x) (uk3 D x))
 (ck:∀x:L,2*jT x c=jT x d.k)
 (cs:∀x:L,(jT x c+jT x d.R)%2=0)
 (we:∀x:L,2*jT x w=jT x d.R+jT x d.k-jT x d.P):
    dy4 (jO d.a) (jO d.o) (jO d.k) (jO d.P) (jO d.V)
       (jO d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree
       (jO d.T) t ε:=by
 obtain⟨A,B,l,an,U,yn,aa,bb,yy,db⟩:=d.iKz gl gd he.symm hc.symm hw.symm wf wc wg wd
 have j:=d.iuV gl he.symm hc.symm an U yn aa bb yy
 have dw (x:L):jT x w%2=0:=adL x wn wd
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 unfold dy4
 by_cases F:rationalDerivative A≠0
 ·left
  have dl:=ujh A F
  have C:=congrArg jO aa
  have J:=congrArg jO gl
  rw[El gn,d.ld] at J
  rw[El an,ufz (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz,EU gn (mul_ne_zero d.an d.rn),EU d.an d.rn] at C
  have y:=d.aHj D ad cap (rationalDerivative A) F 0 7 0 2 13 (-4) 66 (-12) (-60) (-12) 14 (fun x=>by
   have f:=m x
   have⟨⟨M,N,O⟩,⟨u,S,v⟩⟩:=d.aG9 x
   obtain⟨r,n,q⟩:=j x
   have h:=@iJQ.row (jT x d.a) (jT x d.Q) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x w) (jT x c) (jT x A) (jT x B) (jT x l) (jT x (rationalDerivative A)) (p x) (extra x) f.hq f.ho f.keep71 (adL x d.qn qd)
      (adL x d.onz d.od) M N O u S v (b x)
      (ck x) (cs x) (we x) (dw x) f.qord f.neg r n q (zls x an F) (iUN U yn db F x)
   exact jWh (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (Fb D x) (TN D x) (uk3 D x) (jT x (rationalDerivative A)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at C J
  clear*-C J dl y
  omega
 right
 have wa:=not_ne_iff.mp F
 have pa (x:L):jT x A%2=0:=adL x an wa
 rw[wa,add_zero] at db
 by_cases dn:rationalDerivative B≠0
 ·left
  have dl:=ujh B dn
  have C:=congrArg jO bb
  have J:=congrArg jO hc
  rw[El cn] at J
  rw[El U,ufz (mul_ne_zero cn d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    EU cn d.rn,EU (pow_ne_zero 2 d.rn) d.onz,El d.rn] at C
  have dy:rationalDerivative l≠0:=by rw[←db];exact dn
  have y:=d.aHj D ad cap (rationalDerivative B) dn (-14) 32 0 0 49 2 227 (-8) (-150) (-15) 64 (fun x=>by
   have f:=m x
   have⟨⟨M,N,O⟩,⟨u,S,v⟩⟩:=d.aG9 x
   obtain⟨r,n,q⟩:=j x
   have h:=@iJR.row (jT x d.a) (jT x d.Q) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x w) (jT x c) (jT x A) (jT x B) (jT x l) (jT x (rationalDerivative B)) (p x) (extra x) f.hq f.ho f.keep71 (adL x d.qn qd)
      (adL x d.onz d.od) M N O u S v (b x)
      (ck x) (cs x) (we x) (dw x) f.qord f.neg r n q (pa x) (zls x U dn) (by rw[db];exact zls x yn dy)
   exact jWi (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (Fb D x) (TN D x) (uk3 D x) (jT x (rationalDerivative B)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at C J
  clear*-C J dl y
  omega
 right
 have wb:=not_ne_iff.mp dn
 have pb (x:L):jT x B%2=0:=adL x U wb
 have py (x:L):jT x l%2=0:=adL x yn (db.symm.trans wb)
 obtain⟨W,ws⟩:=(uh9 w).mp wd
 have s:W≠0:=by intro z;apply wn;rw[ws,z,zero_pow (by decide)]
 have wo (x:L):4*jT x W=jT x d.k+jT x d.R-jT x d.P:=by
  have w1:=congrArg (jT x) ws
  rw[Mv x s] at w1
  norm_num only[Nat.cast_ofNat] at w1
  have w2:=we x
  clear*-w1 w2
  omega
 by_cases df:rationalDerivative W≠0
 ·left
  have w4:W^4=d.R/d.T:=by rw[hw,ws];exact pow_mul W 2 2
  have hi:=d.iP3 norm hn w4 df
  have y:=d.aHj D ad cap (rationalDerivative W) df 3 4 (-4) 8 1 0 17 0 (-5) 0 16 (fun x=>by
   have f:=m x
   have⟨⟨M,N,O⟩,⟨u,S,v⟩⟩:=d.aG9 x
   obtain⟨r,n,q⟩:=j x
   have h:=@fR3.row (jT x d.a) (jT x d.Q) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x w) (jT x c) (jT x A) (jT x B) (jT x l) (p x) (extra x) f.hq f.ho f.keep71 (adL x d.qn qd)
      (adL x d.onz d.od) M N O u S v (b x)
      (ck x) (cs x) (we x) (dw x) f.qord f.neg r n q (pa x) (pb x) (py x)
   exact jWm (zls x s df) (wo x) h (p x) f.ho f.keep71 (b x) n q (pb x) (py x) u v) (by decide)
  clear*-hd hi y
  omega
 right
 have wh:=not_ne_iff.mp df
 have pw (x:L):(jT x d.k+jT x d.R-jT x d.P)%8=0:=by
  rw[←wo]
  have ww:jT x W%2=0:=adL x s wh
  clear*-ww
  omega
 have y:=d.aHj D ad cap W s 11 0 0 0 16 4 82 (-32) 0 (-25) 0 (fun x=>by
  have f:=m x
  have⟨⟨M,N,O⟩,⟨u,S,v⟩⟩:=d.aG9 x
  obtain⟨r,n,q⟩:=j x
  have h:=@fR2.row (jT x d.a) (jT x d.Q) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x w) (jT x c) (jT x A) (jT x B) (jT x l) (p x) (extra x) f.hq f.ho f.keep71 (adL x d.qn qd)
     (adL x d.onz d.od) M N O u S v (b x)
     (ck x) (cs x) (we x) (dw x) f.qord f.neg r n q (pa x) (pb x) (py x) (pw x)
  exact jWj (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) (Fb D x) (TN D x) (uk3 D x) (jT x W) h) (by decide)
 clear*-y
 omega

private lemma iOT {a o k p v r i l j q:ℤ} (s:aZn a k p v r i l j)
  (W:0≤o) (F:0≤q)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k)
  (v1:min k (2*a+4*r)≤q+(v-k)):
  0≤2*a-5*(a%2)+v+r+8*l-2*i:=by
 obtain⟨g,ht,V,T,u,Q,C,P,jj,_,_,hv,w,e,R,B,_,S,rp⟩:=s
 have t:0≤j:=by clear*-jj;omega
 have f:(a+r)%2=0:=by clear*-S rp;omega
 have U:0≤2*a+v+r+8*l-2*i:=by clear*-g hv w e Q P t;omega
 by_cases A:a%2=0
 ·clear*-U A;omega
 ·have b:a%2=1:=by clear*-g A;omega
  by_contra c
  rcases lt_or_ge (a+2*r) 0 with z|x
  ·have H:max 0 (-(a+2*r))=-(a+2*r):=max_eq_right (by omega)
   rw[H] at w e B
   rcases Q with rfl|rfl
   ·have D:i=0:=by clear*-P C;omega
    subst i;clear*-c g b z f w e t u;omega
   ·rcases C with rfl|rfl
    ·clear*-c g b z f w e t u;omega
    ·by_cases m:v< -4
     ·have J:=B rfl m;clear*-c g b z f w e t u J;omega
     ·have n:v= -4:=by clear*-c g b z f w e t u m;omega
      have h:a=1:=by clear*-c g b z f w e t u n;omega
      have hr:=R rfl h n
      clear*-z h hr;omega
  ·have H:max 0 (-(a+2*r))=0:=max_eq_left (by omega)
   rw[H] at e
   rcases Q with rfl|rfl
   ·have D:i=0:=by clear*-P C;omega
    subst i
    have y:v=0:=by clear*-c g b x f e t u;omega
    have d:a=1:=by clear*-c g b x f e y;omega
    have O:r=1:=by clear*-c d x f e y;omega
    have M:1≤p:=by clear*-ht S d;omega
    clear*-W F V T u1 v1 y d O M;omega
   ·rcases C with rfl|rfl
    ·clear*-c g b x f e t u;omega
    ·have m:v= -4:=by clear*-c g b x f e t u;omega
     have d:a=1:=by clear*-c g b x f m;omega
     have N:r=0:=by clear*-c d x m;omega
     clear*-d N f;omega

end Data
def dy6 (a o k p v r l i j z T t ε:ℤ):Prop:=
 (0≤2*(294*a-851*z+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j)+718*(k-2*r) ∧
  0≤2*a-5*z+v+r+8*l-2*i) ∨
 0≤4*(a-z-k+2*p+4*l-2*j)+max (t+4*ε-a-2097156-4*T) 15 ∨
 (0≤161795*a-229601*z+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j/\Data.dy4 a o k p v r l i j z T t ε)

lemma a5j (D:kA) (x:L):Fb D x=0\/uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain⟨i,d,a⟩:=Finset.mem_map.mp l
  obtain⟨j,e,b⟩:=Finset.mem_map.mp z
  have c:=BinaryIRSProfile.domain.injective ((jK).injective (a.trans b.symm))
  have f:D.k i<2:=(Finset.mem_filter.mp d).2
  have g:D.k j=3:=(Finset.mem_filter.mp e).2
  rw[c] at f
  omega
 exact .inl (if_neg l)
namespace Data
variable (d:Data) (D:kA)
 (GA:∀x:L,Site d x (TN D x) (Fb D x))
 (cap:∀i,D.k i≤3)
 (bdx:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include GA cap bdx extra kd qd fl gl gd
set_option maxHeartbeats 2700000
lemma iUP (m:rationalDerivative (d.a*d.P)≠0):
 -5*jO d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)≤2*jO (rationalDerivative (d.a*d.P)):=by
 obtain⟨e,l⟩:=(uh9 (d.Q*d.o)).mp (by rw[TA,qd,d.od];ring)
 obtain⟨c,j⟩:=(uh9 d.k).mp kd
 obtain⟨f,b⟩:=d.erO gl qd gd kd fl l.symm j.symm
 let s:=ui8 D∪(uqV D∪(support (ext d.V)∪support (ext (rationalDerivative (d.a*d.P)))))
 have n:=urE D s Finset.subset_union_left
 have p:=umP D s
 have q:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have t:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have r:=ujZ _ m s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr h)))
 have g:=Finset.sum_le_sum (s:=s) (fun x _=>d.iDG j.symm l.symm qd gl f b m
      (GA x) (bdx x) (a5j D x) (extra x))
 simp only[jT,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,r,t,n,q] at g
 linarith only[g,p]

set_option maxHeartbeats 9000000 in
lemma eLo {H:E} (hn:H≠0) (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (t ε:ℤ) (hd:jO H≤t+4194300+4*ε)
    (ad:d.a=ji (D.gj 2))
    (np:rationalDerivative (d.a*d.P)=0):
    dy6 (jO d.a) (jO d.o) (jO d.k) (jO d.P) (jO d.V)
       (jO d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree
       (jO d.T) t ε:=by
 obtain⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[TA,qd,d.od];ring)
 obtain⟨c,p⟩:=(uh9 d.k).mp kd
 have cn:c≠0:=by intro z;apply d.kn;rw[p,z,zero_pow (by decide)]
 obtain⟨b,g⟩:=d.erO gl qd gd kd fl he.symm p.symm
 rw[np,zero_mul] at g
 have q:rationalDerivative (d.a*d.R)=0:=(mul_eq_zero.mp g.symm).resolve_right d.pn
 rw[q,mul_zero,add_zero] at b
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←TA,fl,zero_div]
 obtain⟨w,M⟩:=(uh9 _).mp wr
 have F:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[M,z,zero_pow (by decide)]
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext (rationalDerivative e))∪
      (support (ext (rationalDerivative w))∪support (ext d.o))))))))))
 have O:=urE D s Finset.subset_union_left
 have S:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have n:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h))
 have m:(∑ x∈s,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.GV s n,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[LD];simp only[Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have i:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have W:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have U:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have C (x:L):2*jT x c=jT x d.k:=by
  unfold jT;rw[p,map_pow,tI x (abo cn)];norm_num
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,kd,fl];ring
 have f (x:L):aZn (jT x d.a) (jT x d.k) (jT x d.P) (jT x d.V)
    (jT x d.R) (TN D x) (Fb D x) (uk3 D x):=by
  have u:=GA x
  have p1:=adL x (mul_ne_zero d.an d.pn) np
  have p2:=adL x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,sC x (abo d.an) (abo d.pn)] at p1
  rw[map_mul,sC x (abo d.rn) (abo d.pn),add_comm] at p2
  obtain⟨⟨kr,_⟩,uu,_⟩:=extra x
  have N:=bdx x
  have lj:=a5j D x
  refine⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p1,p2⟩
  ·exact N.imp_right And.left
  ·have ht:=u.ht;clear*-ht N;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear*-hv fj ll il N lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear*-v0 ll N;omega
 unfold dy6
 by_cases J:rationalDerivative e≠0
 ·left
  refine⟨?_,?_⟩
  ·have se:=ujZ _ J s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
   have j:=Finset.sum_le_sum (s:=s) (fun x _=>by
    have l:=GA x
    have⟨⟨v,u2,u3⟩,⟨A,v2,v3⟩⟩:=d.aG9 x
    have⟨e0,e1,e2⟩:=d.jma p.symm he.symm b J l
    exact f0g.idD (f x) (extra x) l.hq l.ho l.keep71 (adL x d.qn qd)
     (adL x d.onz d.od) v u2 u3 A v2 v3 (bdx x) (C x) e0 e1 e2)
   simp only[jT,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,m,i,sk,sP,W,U,O,sj,se,so] at j
   linarith only[j,S,d.iV0 p.symm b J]
  ·have j:=Finset.sum_le_sum (s:=s) (fun x _=>by
    have l:=GA x
    have⟨⟨v,_,_⟩,⟨A,_,_⟩⟩:=d.aG9 x
    exact iOT (f x) l.ho l.hq v A)
   simp only[jT,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,m,i,W,U,O] at j
   linarith only[j,S]
 right
 have r:=not_ne_iff.mp J
 rw[r,zero_mul] at b
 have cs (x:L):(jT x c+jT x d.R)%2=0:=by
  have hh:=adL x (mul_ne_zero cn d.rn) b
  rw[map_mul,sC x (abo cn) (abo d.rn)] at hh
  exact hh
 have we (x:L):2*jT x w=jT x d.R+jT x d.k-jT x d.P:=by
  have h:=congrArg (fun y=>ord x (ext y)) M
  rw[map_div₀,map_pow,tI x (abo F),Xq x (abo d.rn) (abo d.tn)] at h
  unfold jT
  rw[Data.P,map_mul,sC x (abo d.kn) (abo d.tn)]
  norm_num only[Nat.cast_ofNat] at h
  clear*-h
  omega
 by_cases B:rationalDerivative w≠0
 ·left
  have sw:=ujZ _ B s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have j:=Finset.sum_le_sum (s:=s) (fun x _=>i9E (f x) (C x) (cs x) (we x)
      (show jT x w-jT x w%2≤jT x (rationalDerivative w) from by
       unfold jT
       rw[←uh8]
       apply ugV x (abo F)
       rw[uh8]
       exact abo B))
  simp only[jT,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,m,i,sk,sP,W,U,O,sj,sw] at j
  have wg:=d.fUC norm hn M.symm B
  clear*-j S wg hd
  omega
 right
 refine⟨?_,d.i92 D GA cap bdx extra qd gl gd hn norm t ε hd ad p he M F q b r (not_ne_iff.mp B) f C cs we⟩
 have j:=Finset.sum_le_sum (s:=s) (fun x _=>by
  have l:=GA x
  have⟨⟨v,u2,u3⟩,⟨A,v2,v3⟩⟩:=d.aG9 x
  exact f0h.idE (f x) (extra x) l.hq l.ho l.keep71 (adL x d.qn qd)
   (adL x d.onz d.od) v u2 u3 A v2 v3 (bdx x)
   (C x) (cs x) (we x) (adL x F (not_ne_iff.mp B)))
 simp only[jT,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,m,i,sk,sP,W,U,O,sj,so] at j
 linarith only[j,S]
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

namespace Data
private lemma ayk (d:Data) (x:L) {W:E} (f:W≠0)
    (c:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    min (jT x d.k+jT x d.o+jT x d.V) (2*jT x d.a+2*jT x d.R+2*jT x d.P)+3*(jT x d.R-jT x d.P)≤2*jT x W ∧
    min (2*jT x W-3*(jT x d.R-jT x d.P)) (2*jT x d.a+2*jT x d.R+2*jT x d.P)≤jT x d.k+jT x d.o+jT x d.V ∧
    min (2*jT x W-3*(jT x d.R-jT x d.P)) (jT x d.k+jT x d.o+jT x d.V)≤2*jT x d.a+2*jT x d.R+2*jT x d.P:=by
 have e:d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2≠0:=fun h=>pow_ne_zero 2 f (by rw[c,h,mul_zero])
 have b:=zlw x e (mul_ne_zero (mul_ne_zero d.kn d.onz) d.vn)
   (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.rn)) (pow_ne_zero 2 d.pn)) rfl
 rw[Gf x (mul_ne_zero d.kn d.onz) d.vn,Gf x d.kn d.onz,Gf x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) (pow_ne_zero _ d.pn),Mv x d.pn,Gf x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),
    Gf x d.ln (pow_ne_zero _ d.an),Mv x d.an,Mv x d.rn,show jT x d.lam=0 from d.lo x] at b
 have h:=congrArg (jT x) c
 rw[Mv x f,Gf x (pow_ne_zero 3 (div_ne_zero d.rn d.pn)) e,Mv x (div_ne_zero d.rn d.pn),zlq x d.rn d.pn] at h
 norm_num only[Nat.cast_ofNat,zero_add] at b h
 clear*-b h
 omega

set_option maxHeartbeats 5000000 in
lemma dxq (d:Data) {C O H W:E}
    (c:C^2=d.V*d.aux) (g:O^2=d.o) (e:H*d.P=C*O)
    (f:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    W^2*d.o*d.V*d.P=d.R^3*(H*(d.R/d.P)+d.o*d.V^2/d.P^2)^2:=by
 have pn:=d.pn
 have h:=congrArg (·^2) e
 rw[mul_pow,mul_pow,c,g] at h
 have b:=d.pivot
 unfold den at b
 have q:(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)*d.o*d.V*d.P^2=
     H^2*d.P^2*d.R^2+d.o^2*d.V^4:=by
  rw[h]
  unfold aux den
  linear_combination -(d.o^2*d.V^2)*b - (d.k*d.R^2*d.o^3*d.V^3)*CharTwo.two_eq_zero (R:=E)
 rw[f,add_pow_char _ _ 2]
 field_simp
 linear_combination d.R^3*q

set_option maxHeartbeats 5000000 in
private lemma fRE (d:Data) {C O H W:E}
    (g:C^2=d.V*d.aux) (p:O^2=d.o) (j:H*d.P=C*O)
    (m:rationalDerivative H=0) (c:W≠0)
    (l:rationalDerivative (d.R*d.P)=0)
    (n:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (x:L):
    (2*jT x W+jT x d.o+jT x d.V+jT x d.P-3*jT x d.R)%4=0:=by
 let b:=H*(d.R/d.P)+d.o*d.V^2/d.P^2
 have pn:=d.pn
 have q:rationalDerivative b=0:=by
  have h:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ pn,←TA,l,zero_div]
  unfold b
  rw[ufR,TA,m,h,uv7 _ _ (pow_ne_zero 2 pn),TA,d.od,uhJ,uhJ]
  ring
 have e:W^2*d.o*d.V*d.P=d.R^3*b^2:=d.dxq g p j n
 have f:b≠0:=by
  intro z
  rw[z,zero_pow (by decide:2≠0),mul_zero] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 c) d.onz) d.vn) pn e
 have o:=congrArg (jT x) e
 rw[Gf x (mul_ne_zero (mul_ne_zero (pow_ne_zero _ c) d.onz) d.vn) pn,
    Gf x (mul_ne_zero (pow_ne_zero _ c) d.onz) d.vn,Gf x (pow_ne_zero _ c) d.onz,
    Gf x (pow_ne_zero _ d.rn) (pow_ne_zero _ f),Mv x c,Mv x d.rn,Mv x f] at o
 norm_num only[Nat.cast_ofNat] at o
 have r:jT x b%2=0:=adL x f q
 clear*-r o
 omega

private lemma fRD (d:Data) {C O H W:E}
    (c:C^2=d.V*d.aux) (j:O^2=d.o) (e:H*d.P=C*O)
    (g:rationalDerivative H=0) (b:W≠0) (m:rationalDerivative W=0)
    (f:rationalDerivative (d.R*d.P)=0)
    (h:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (x:L):
    (jT x d.o+jT x d.V+jT x d.P-3*jT x d.R)%4=0:=by
 have l:jT x W%2=0:=adL x b m
 have n:=fRE d c j e g b f h x
 clear*-l n
 omega

set_option maxHeartbeats 1500000 in
private lemma iP9 {a k p v r l i j q o w:ℤ}
    (D:0≤a) (m:-3*l≤p) (R:-2*l≤k) (n:v%2=0)
    (J:l=0\/l=1) (ii:i=0\/i=1) (il:i≤l) (jj:0≤j)
    (ch:i+8*j≤2*v+8*l+a)
    (e:2*max 0 (-(a+2*r))≤a-a%2+2*l)
    (B:i=1->a=1->v= -4->0≤r)
    (d:i=1->v< -4 → -2≤v+max 0 (-(a+2*r)))
    (H:0≤o) (od:o%2=0) (M:a-a%2≤2*q)
    (s:min (o+2*r) (q+2*(p-k))≤v-k) (U:min (v-k) (o+2*r)≤q+2*(p-k))
    (u:min k (2*a+4*r)≤q+(v-k)) (N:min (q+(v-k)) (2*a+4*r)≤k)
    (V:min (q+(v-k)) k≤2*a+4*r)
    (ek:k%2=0) (T:(r+p)%2=0) (hq:0≤q) (z:a≤2*o+2)
    (kr:2*max 0 (-(a+2*r))≤k+4) (g:l=1->0<max 0 (-(a+2*r)) → -3≤v+max 0 (-(a+2*r)))
    (S:l=0\/j=0) (C:4*j-4*l≤v+max 0 (-(a+2*r)))
    (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (O:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w)
    (F:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
    (wd:w%2=0) (A:(o+v+p-3*r)%4=0)
    (b:a=1->p= -3->v= -4->r=1->o<4->False):
    0≤7*(a-a%2)+6*p+8*v+4*r+54*l-16*i-16*j:=by
 rw[←le_sub_iff_add_le] at O
 simp only[min_le_iff] at s u2 U u N V O F
 rcases ii with rfl|rfl
 ·clear*-D m n J jj e C g S
  by_cases f:a+2*r<0
  ·rw[max_eq_right (show 0≤-(a+2*r) by omega)] at e C g
   rcases J with rfl|rfl
   ·have vv:a%2≤v+(-(a+2*r))-4*j:=by clear*-C n;omega
    clear*-m jj e vv;omega
   have j0:j=0:=by clear*-S;omega
   specialize g rfl (by omega)
   clear*-e g m j0;omega
  rw[max_eq_left (show -(a+2*r)≤0 by omega)] at C
  have t:a%2≤a+2*r:=by clear*-f;omega
  clear*-D t jj J m C;omega
 have l1:l=1:=by clear*-il J;omega
 subst l
 have j0:j=0:=by clear*-S;omega
 subst j
 by_cases W:v< -4
 ·specialize d rfl W
  have Q:2≤-(a+2*r):=by clear*-n d W;omega
  rw[max_eq_right (show 0≤-(a+2*r) by clear*-Q;omega)] at d e kr
  have eq:q+(v-k)=2*a+4*r:=by clear*-kr Q u V;omega
  have gt:v-k<o+2*r:=by clear*-eq Q z M;omega
  have pr:v=p+(a+2*r):=by clear*-gt s U eq;omega
  clear*-pr n e d
  have ap:a%2≤p+2:=by clear*-pr n d;omega
  omega
 by_contra c
 have vv:v= -4:=by clear*-n D m e c W;omega
 subst v
 have aa:a=1\/a=2\/a=3:=by clear*-D ch m e c;omega
 have y:(a=2/\p= -3/\r= -1) ∨
   (a=1/\p= -2/\r=0) ∨
   (a=1/\p= -3/\r=1) ∨
   (a=3/\p= -3/\r= -1):=by
  clear*-aa m e B T c
  rcases aa with h|h|h
  ·have P:=B rfl h rfl
   rcases(show p= -2\/p= -3 by clear*-P h m c;omega) with x|x
   ·exact .inr (.inl ⟨h,x,by clear*-T P h x c;omega⟩)
   ·exact .inr (.inr (.inl ⟨h,x,by clear*-T P h x c;omega⟩))
  ·exact .inl ⟨h,by omega,by omega⟩
  ·exact .inr (.inr (.inr ⟨h,by omega,by omega⟩))
 clear*-y R s u2 U u N V M hq H od b wd O F A ek
 rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 ·clear*-H s u N M;omega
 ·clear*-R H s u;omega
 ·have lo:4≤o:=le_of_not_gt (b rfl rfl rfl rfl)
  clear*-lo R O F wd A
  omega
 ·clear*-H s u N M;omega


private lemma iI8 (d:Data) (x:L)
    (w:0≤jT x d.o) (Q:-2≤jT x d.k) (B:d.den≠0) (r:d.aux≠0) {C O H W:E} (s:C≠0) (on:O≠0) (v:H≠0) (y:W≠0)
    (A:C^2=d.V*d.aux) (S:O^2=d.o) (D:H*d.P=C*O)
    (J:rationalDerivative H=0) (T:rationalDerivative W=0)
    (N:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    jT x d.a=1->jT x d.P= -3->jT x d.V= -4->jT x d.R=1->jT x d.o<4->False:=by
 intro q f b n M
 have u:jT x d.k= -2:=by
  obtain⟨⟨j,_⟩,⟨g,_⟩⟩:=aG9 d x
  rw[q,b,n] at g
  rw[f,b,n] at j
  clear*-j g w Q
  omega
 have h:=congrArg (jT x) D
 have c:=congrArg (jT x) A
 have o:=congrArg (jT x) S
 rw[Gf x v d.pn,Gf x s on] at h
 rw[Mv x s,Gf x d.vn r] at c
 rw[Mv x on] at o
 have t:jT x H%2=0:=adL x v J
 have z:jT x W%2=0:=adL x y T
 have m:=ayk d x y N
 obtain⟨l,p⟩:=zlD d x B r
 norm_num only[Nat.cast_ofNat] at c o
 rw[f] at h
 rw[b] at c
 rw[f,n,b] at l
 rw[q,f,b,u] at p
 rw[q,f,b,u,n] at m
 have e:jT x d.o=0\/jT x d.o=2:=by clear*-M w o;omega
 clear*-h c o t z m l p e
 rcases e with e|e <;> rw[e] at m l p o
 ·clear*-m z;omega
 clear*-h c o t l p;omega

private lemma fRC (d:Data) {C O H U W:E}
    (g:C^2=d.V*d.aux) (p:O^2=d.o) (h:H*d.P=C*O)
    (j:H/d.o=U^2)
    (l:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    d.o*(W+d.R/d.P*U)^4=d.Q+d.V^3/d.P^4:=by
 have b:=d.pivot
 have pn:=d.pn
 have on:=d.onz
 have c:d.o*d.P^2*U^4=d.V*d.aux:=by
  rw[show U^4=(U^2)^2 by ring,←j]
  have f:=congrArg (·^2) h
  simp only[mul_pow,p,g] at f
  field_simp
  linear_combination f
 have e:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
  rw[l]
  unfold den at b
  field_simp
  linear_combination -(d.R)*b + (d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)
 have n:d.aux*d.R^4=d.k*d.P^4+d.V^2*d.den:=by
  unfold aux
  rw[show (d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den)*d.R^4=
   d.k*d.o^2*d.V^2*d.R^4+(d.lam*d.a^2*d.R^4*d.P^2)*d.den by ring]
  have q:d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den+d.V^2:=by
   rw[←b,add_comm (d.V^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[q,add_mul,show d.k*d.den*d.den=d.k*d.den^2 by ring,den,add_pow_char _ _ 2]
  linear_combination (d.k*d.o^2*d.V^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have v:d.k^2*d.o*d.R^2+d.k*d.V=d.Q*d.P^2:=by
  unfold V P
  rw[d.rel]
  linear_combination (d.k^2*d.o*d.R^2)*CharTwo.two_eq_zero (R:=E)
 rw[show (W+d.R/d.P*U)^4=((W+d.R/d.P*U)^2)^2 by ring,add_pow_char _ _ 2,e,
    add_pow_char _ _ 2,add_pow_char _ _ 2]
 field_simp
 have m:d.V^2*d.den=d.V^2*d.P^2+d.o*d.R^2*d.V^3:=by unfold den;ring
 linear_combination d.P^4*v + d.R^4*c + d.V*n + d.V*m +
    (d.o*d.R^2*d.V^4)*CharTwo.two_eq_zero (R:=E)

private lemma iQb (d:Data) {b B:E} (m:d.Q^2=d.lam*b+ji jF*d.o^2)
    (n:b≠0) (l:d.o*B^4=d.Q+d.V^3/d.P^4) (bd:rationalDerivative B≠0):
    8*jO (rationalDerivative B)≤jO b-2*jO d.o ∨
    8*jO (rationalDerivative B)≤6*jO d.V-8*jO d.P-2*jO d.o ∨
    8*jO (rationalDerivative B)≤16:=by
 obtain⟨c,a,p,r,_,k⟩:=usP 4 (by decide)
 change c.natDegree<16 at r
 change jF=c+a^16 at k
 let f:=B+(ji a)^2
 have g:rationalDerivative f=rationalDerivative B:=by unfold f;rw[ufR,uhJ,add_zero]
 have j:f≠0:=fun e=>bd (by rw[←g,e,umm])
 have e:d.o^2*f^8=d.lam*b+(d.V^3/d.P^4)^2+ji c*d.o^2:=by
  have w:(B+(ji a)^2)^(2^3)=B^(2^3)+((ji a)^2)^(2^3):=add_pow_char_pow _ _ 2 3
  rw[←pow_mul] at w
  change f^8=B^8+(ji a)^16 at w
  have q:=congrArg (·^2) l
  rw[mul_pow,←pow_mul,add_pow_char _ _ 2,m,k,map_add,map_pow] at q
  rw[w,mul_add]
  change d.o^2*B^8=_ at q
  rw[q]
  linear_combination ((ji a)^16*d.o^2)*CharTwo.two_eq_zero (R:=E)
 have on:=pow_ne_zero 2 d.onz
 have s:=mul_ne_zero on (pow_ne_zero 8 j)
 have h:=zlL (show d.lam*b+(d.V^3/d.P^4)^2+ji c*d.o^2≠0 by rw[←e];exact s)
   (jO b) (6*jO d.V-8*jO d.P) (16+2*jO d.o)
   (by intros;rw[EU d.ln n,d.ld];omega)
   (by
     intros
     rw[El (div_ne_zero (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn)),
       ufz (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn),El d.vn,El d.pn]
     omega)
   (by
     intros
     have ln:ji c≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at p;omega)
     rw[EU ln on,El d.onz,spatialDegree_algebraMap];omega)
 rw[←e,EU on (pow_ne_zero 8 j),El d.onz,El j] at h
 have u:=ujh f (by rwa[g])
 rw[g] at u
 clear*-u h
 omega


private lemma jez (d:Data) {b C O H W:E}
    (v:d.Q^2=d.lam*b+ji jF*d.o^2) (w:b≠0)
    (y:C≠0) (on:O≠0) (j:H≠0)
    (x:C^2=d.V*d.aux) (r:O^2=d.o) (p:H*d.P=C*O)
    (A:rationalDerivative H=0)
    (M:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
    (J:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (N:rationalDerivative W≠0):
    2*jO (rationalDerivative W)≤jO d.a+jO d.R-jO d.o ∨
    8*jO (rationalDerivative W)≤jO b-2*jO d.o ∨
    8*jO (rationalDerivative W)≤6*jO d.V-8*jO d.P-2*jO d.o ∨
    8*jO (rationalDerivative W)≤16:=by
 obtain⟨U,l⟩:=(uh9 (H/d.o)).mp (by rw[uv7 _ _ d.onz,A,d.od];ring)
 have s:U≠0:=fun h=>div_ne_zero j d.onz (by rw[l,h];ring)
 let c:=d.R/d.P*U
 let B:=W+c
 have z:d.o*B^4=d.Q+d.V^3/d.P^4:=fRC d x r p l J
 have t:2*jO c≤jO d.a+jO d.R-jO d.o:=by
  have q:=congrArg jO l
  have h:=congrArg jO p
  have o:=congrArg jO r
  rw[ufz j d.onz,El s] at q
  rw[EU j d.pn,EU y on] at h
  rw[El on] at o
  unfold c
  rw[EU (div_ne_zero d.rn d.pn) s,ufz d.rn d.pn]
  clear*-q h o M
  omega
 have e:rationalDerivative W=rationalDerivative B+rationalDerivative c:=by
  unfold B;rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases n:2*jO (rationalDerivative W)≤jO d.a+jO d.R-jO d.o
 ·exact .inl n
 have g:rationalDerivative B≠0:=by
  intro u
  rw[u,zero_add] at e
  have h:=ujh c (by rwa[←e])
  rw[←e] at h
  clear*-h t n
  omega
 have m:jO (rationalDerivative W)≤jO (rationalDerivative B):=by
  by_cases f:rationalDerivative c=0
  ·rw[e,f,add_zero]
  have h:=ujh c f
  have a:=ukm (show rationalDerivative B+rationalDerivative c≠0 by rwa[←e])
  rw[←e] at a
  clear*-h t n a
  omega
 have D:=iQb d v w z g
 clear*-D m
 omega

private lemma f4p (d:Data) (c:rationalDerivative d.k=0) (n:rationalDerivative d.Q=0)
    (j:rationalDerivative (d.R*d.P)=0) {g:E} (l:g^2=d.lam):
    ∃ W:E,W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2) ∧
      W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
 have p:rationalDerivative d.V=0:=by
  rw[V,d.rel,TA,c,ufR,TA,TA d.Q,d.od,n,uhJ,uhJ]
  ring
 have f:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ d.pn,←TA,j,zero_div]
 have m:rationalDerivative d.lam=0:=by rw[←l,uhJ]
 have h:rationalDerivative ((d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))=0:=by
  rw[show (d.R/d.P)^3=(d.R/d.P)^2*(d.R/d.P) by ring,TA,TA,uhJ,f,ufR,
    TA (d.k*d.o),TA d.k,c,d.od,p,TA _ (d.P^2),TA _ (d.R^2),TA d.lam,m,uhJ,uhJ,uhJ]
  ring
 obtain⟨W,b⟩:=(uh9 _).mp h
 refine⟨W,b.symm,?_⟩
 rw[←b]
 have e:=d.pivot
 have pn:=d.pn
 unfold den at e
 field_simp
 linear_combination -(d.R)*e + (d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)

set_option maxHeartbeats 28000000 in
private lemma jey {a k o p v r l j q w e:ℤ}
    (H:l=0\/l=1) (x:0≤a) (A:0≤o) (C:0≤q) (b:a≤2*o+2)
    (z:-2*l≤k) (t:k%2=0) (u:v%2=0)
    (B:4*j-3*l≤p) (D:8*j≤2*v+8*l+a) (y:0≤j)
    (s:4*j-4*l≤v+max 0 (-(a+2*r))) (c:2*max 0 (-(a+2*r))≤k+4)
    (d:min (v-k) (q+2*(p-k))≤o+2*r) (f:min (v-k) (o+2*r)≤q+2*(p-k))
    (g:min (q+(v-k)) k≤2*a+4*r)
    (m:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w)
    (n:w-w%2≤e):
    0≤a+8*p-4*r+20*l-16*j-a%2+4*e:=by
 rw[←le_sub_iff_add_le,min_le_iff] at m
 rcases m with m|m
 ·clear f g
  rw[min_le_iff] at d
  grind
 clear d s
 have h:2*(-(a+2*r))≤k+4:=le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by decide)) c
 clear c
 rw[min_le_iff] at f g
 grind


set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

private lemma iI1 {a o k p v r l j q g w u:ℤ}
 (ha:0≤a) (M:-2*l≤k) (ev:v%2=0) (fk:2*max 0 (-(a+2*r))≤k+4) (b:l=0\/l=1) (ek:k%2=0) (s:o%2=0) (hp:4*j-3*l≤p) (hv:8*j≤2*v+8*l+a) (U:0≤j)
 (z:0≤o) (A:0≤q) (y:q%2=0) (x:(r+p)%2=0)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (d:a≤2*o+2) (C:a-a%2≤2*q)
 (W:min (o+2*r) (q+2*(p-k))≤v-k/\min (v-k) (q+2*(p-k))≤o+2*r/\min (v-k) (o+2*r)≤q+2*(p-k))
 (i:min k (2*a+4*r)≤q+(v-k)/\min (q+(v-k)) (2*a+4*r)≤k/\min (q+(v-k)) k≤2*a+4*r)
 (T:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w/\min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v/\min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (du:w-1≤u) (H:u%2=0) (t:g%2=0) (dg:q+o-2≤2*g)
 (B:(2*w+o+v+p-3*r)%4=0)
 :
 0≤o+p+r+4*l+2*u+g-2*w:=by
 have F:=le_sub_iff_add_le.mpr T.1
 have te:=T.2
 clear T
 simp only[min_le_iff] at W i F te
 by_contra! f
 have hl:0≤l:=by clear*-b;omega
 have m:o+p+r+4*l+g≤0:=by clear*-du f s t x;omega
 have h: -(2*(a+2*r))≤a-a%2+2*l:=by clear*-fj;omega
 have e: -3*l≤p:=by clear*-hp U;omega
 have cases:a=0\/a=1\/a=2\/a=6:=by
  clear*-m ha z A hl s y x t dg d C h e
  omega
 have n:0≤2*v+8*l+a:=by clear*-hv U;omega
 have R: -2*(a+2*r)≤k+4:=by clear*-fk;omega
 obtain⟨J,s1,N⟩:=W
 obtain⟨Q,P,S⟩:=i
 have D:=F
 obtain⟨V,O⟩:=te
 rcases cases with rfl|rfl|rfl|rfl
 ·rcases b with rfl|rfl
  ·have c:(o= 0/\p= 0/\r= 0/\q= 0/\g= 0)\/(o= 0/\p= 0/\r= 0/\q= 2/\g= 0):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-O D M n B du f H;omega
   ·clear*-J O D M B du f H;omega
  ·clear*-m z A s y x t dg d C h e;omega
 ·rcases b with rfl|rfl
  ·have c:(o= 0/\p= 0/\r= 0/\q= 0/\g= 0)\/(o= 0/\p= 0/\r= 0/\q= 2/\g= 0):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-N P V D n du f H;omega
   ·clear*-N J P Q;omega
  ·have c:(o= 0/\p= -3/\r= -1/\q= 0/\g= 0)\/(o= 0/\p= -3/\r= -1/\q= 2/\g= 0):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-O D M n B du f H;omega
   ·clear*-J O D M B du f H;omega
 ·rcases b with rfl|rfl
  ·have c:(o= 0/\p= 0/\r= 0/\q= 2/\g= 0)\/(o= 0/\p= 1/\r= -1/\q= 2/\g= 0):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-N J P Q;omega
   ·clear*-N s1 Q V D ek n du f H;omega
  ·have c:(o= 0/\p= -3/\r= -1/\q= 2/\g= 0)\/(o= 0/\p= -2/\r= -2/\q= 2/\g= 0):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-N J P Q;omega
   ·clear*-J S O D M du f H;omega
 ·rcases b with rfl|rfl
  ·have c:(o= 2/\p= 0/\r= -4/\q= 4/\g= 2):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-J S O D M du f H;omega
  ·have c:(o= 2/\p= -3/\r= -5/\q= 4/\g= 2):=by
    clear*-m z A s y x t dg d C h e
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear*-N S ev n R;omega

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
private lemma enX (d:Data) {W:E}
    (g:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3) (j:W≠0)
    (h:2*jO d.V≠jO d.k+2*jO d.P):
    jO d.k+jO d.R-jO d.P≤2*jO W:=by
 have a:=mul_ne_zero d.kn d.rn
 have b:=mul_ne_zero d.rn (pow_ne_zero 2 d.vn)
 have c:=pow_ne_zero 3 d.pn
 have e:=ukm (show W^2+d.R*d.V^2/d.P^3≠0 by
   rw[g,add_assoc,CharTwo.add_self_eq_zero,add_zero];exact div_ne_zero a d.pn)
 have f:=ukm (show W^2+d.k*d.R/d.P≠0 by
   rw[g,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero];exact div_ne_zero b c)
 rw[g,add_assoc,CharTwo.add_self_eq_zero,add_zero,←g] at e
 rw[g,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm (d.R*d.V^2/d.P^3),←g] at f
 rw[El j,ufz a d.pn,EU d.kn d.rn,ufz b c,EU d.rn (pow_ne_zero 2 d.vn),El d.vn,El d.pn] at e f
 clear*-e f h;omega

private lemma iI7 (d:Data) {B a:E} (yy:a^2=d.o*d.V) (yd:rationalDerivative a≠0)
 (h:d.o*B^4=d.Q+d.V^3/d.P^4):
 ∃ J:E,J≠0/\J^2=d.Q*d.o/\rationalDerivative J≠0 ∧
   rationalDerivative J=rationalDerivative a*d.V/d.P^2 ∧
   2*jO (rationalDerivative J)≤jO d.o+3*jO d.V-4*jO d.P:=by
 let J:=d.o*B^2+a*d.V/d.P^2
 have g:J^2=d.Q*d.o:=by
  have z:(a*d.V/d.P^2)^2=d.o*(d.V^3/d.P^4):=by
   rw[div_pow,mul_pow,yy];ring
  unfold J
  rw[add_pow_char _ _ 2,z,show (d.o*B^2)^2=d.o*(d.o*B^4) by ring,h,
     mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
 have k:J≠0:=fun e=>mul_ne_zero d.qn d.onz (by rw[←g,e,zero_pow (by decide)])
 have l:rationalDerivative d.V=0:=by
  have t:=congrArg rationalDerivative yy
  rw[uhJ,TA,d.od,zero_mul,zero_add] at t
  exact(mul_eq_zero.mp t.symm).resolve_left d.onz
 have c:rationalDerivative J=rationalDerivative a*d.V/d.P^2:=by
  unfold J
  rw[ufR,TA,d.od,uhJ,uv7 _ _ (pow_ne_zero 2 d.pn),TA,l,uhJ]
  field_simp [d.pn]
  <;>ring
 have j:rationalDerivative J≠0:=by
  rw[c]
  exact div_ne_zero (mul_ne_zero yd d.vn) (pow_ne_zero 2 d.pn)
 refine⟨J,k,g,j,c,?_⟩
 have m:a≠0:=fun z=>mul_ne_zero d.onz d.vn (by rw[←yy,z,zero_pow (by decide)])
 have f:=ujh a yd
 have b:=congrArg jO yy
 rw[El m,EU d.onz d.vn] at b
 rw[c,ufz (mul_ne_zero yd d.vn) (pow_ne_zero _ d.pn),EU yd d.vn,El d.pn]
 norm_num only[Nat.cast_ofNat] at b ⊢
 clear*-b f;omega


def cRd (a o k p v r l j t:ℤ):Prop:=
 0≤2*a+2*r+8*l+o+3*v-2*k
private lemma iQc (d:Data) (D:kA) (ad:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
 (m:∀x:L,Site d x (TN D x) (Fb D x))
 (c:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
 (po:∀x:L,jT x d.a+2*jT x d.R< -1 →
     jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
 (qd:rationalDerivative d.Q=0) (S:rationalDerivative (d.R*d.P)=0)
 {b:E} (bg:d.Q^2=d.lam*b+ji jF*d.o^2) (bn:b≠0)
 {t:ℤ} (bt:jO b≤2*t)
 {C O H W:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0) (g:W≠0)
 (M:C^2=d.V*d.aux) (oo:O^2=d.o) (N:H*d.P=C*O)
 (r:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
 (T:rationalDerivative H=0) (f:rationalDerivative W≠0)
 (nc:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
 (v:2*jO (rationalDerivative W)≤jO d.a+jO d.R-jO d.o)
 (j:∃e:E,e^2=d.o*d.V/\rationalDerivative e≠0 ∧
      ∀x:L,jT x d.a+jT x d.P+jT x d.o+jT x d.V-1≤jT x H+jT x (rationalDerivative e))
 (u:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
 (ne:2*jO d.V≠jO d.k+2*jO d.P):
 cRd (jO d.a) (jO d.o) (jO d.k) (jO d.P)
   (jO d.V) (jO d.R) ((D.n0+D.n1:ℕ):ℤ) D.n3 t:=by
 unfold cRd
 obtain⟨U,F⟩:=(uh9 (H/d.o)).mp (by rw[uv7 _ _ d.onz,T,d.od];ring)
 have un:U≠0:=fun h=>div_ne_zero hn d.onz (by rw[F,h];ring)
 let n:=d.R/d.P*U
 let B:=W+n
 have hb:d.o*B^4=d.Q+d.V^3/d.P^4:=fRC d M oo N F r
 obtain⟨e,yy,yd,ay⟩:=j
 obtain⟨J,jn,jq,l,je,p⟩:=iI7 d yy yd hb
 have wc:=d.enX u g ne
 have y:=div_ne_zero (mul_ne_zero (pow_ne_zero 2 f) l) (pow_ne_zero 2 g)
 have A:=d.aHj D ad cap _ y 0 1 0 1 0 1 4 0 0 0 1 (fun x=>by
  rw[zlq x (mul_ne_zero (pow_ne_zero 2 f) l) (pow_ne_zero 2 g),
    Gf x (pow_ne_zero 2 f) l,Mv x f,Mv x g]
  norm_num only[Nat.cast_ofNat]
  have s:=m x
  have hj:0≤uk3 D x:=by have:=c x;clear*-this;omega
  have hp:4*uk3 D x-3*Fb D x≤jT x d.P:=by have ht:=s.ht;have:=c x;clear*-ht this;omega
  have hv:8*uk3 D x≤2*jT x d.V+8*Fb D x+jT x d.a:=by
   have hv:=s.hv;have fj:=s.fj;have ll:=s.lo;have one:=s.one
   have jj:=c x;have lj:=a5j D x
   clear*-hv fj ll one jj lj;omega
  have rp:(jT x d.R+jT x d.P)%2=0:=by
   rw[←Gf x d.rn d.pn]
   exact adL x (mul_ne_zero d.rn d.pn) S
  have du:jT x W-1≤jT x (rationalDerivative W):=by
   have w:=zls x g f;clear*-w;omega
  have dg:jT x d.Q+jT x d.o-2≤2*jT x (rationalDerivative J):=by
   have w:=zls x jn l
   have z:=congrArg (jT x) jq
   rw[Mv x jn,Gf x d.qn d.onz] at z
   norm_num only[Nat.cast_ofNat] at z
   clear*-w z;omega
  obtain⟨ta,tb⟩:=d.aG9 x
  have q:=iI1 s.ha s.hk s.ev (extra x).1.1 s.lo s.ek (adL x d.onz d.od) hp hv hj
   s.ho s.hq (adL x d.qn qd) rp s.fj s.keep71 s.qord ta tb (ayk d x g r) du
   (adL x f (uhJ (Hj W))) (adL x l (uhJ (Hj J))) dg
   (fRE d M oo N T g S r x)
  change 0≤jT x d.o+jT x d.P+jT x d.R+4*Fb D x+2*jT x (rationalDerivative W)+jT x (rationalDerivative J)-2*jT x W at q
  linarith only[q]) (by decide)
 rw[ufz (mul_ne_zero (pow_ne_zero 2 f) l) (pow_ne_zero 2 g),
   EU (pow_ne_zero 2 f) l,El f,El g] at A
 norm_num only[Nat.cast_ofNat] at A
 linarith only[A,p,v,wc]

private lemma iC0 {a o k p v r q g:ℤ}
  (f:0≤a) (m:0≤k) (w:v%2=0) (z:k%2=0) (x:0≤p) (y:0≤q) (s:(r+p)%2=0)
  (A:a-a%2≤2*q) (u:0≤v) (h:0≤a+2*r)
  (B:min (o+2*r) (q+2*(p-k))≤v-k) (C:min (v-k) (q+2*(p-k))≤o+2*r) (D:min (v-k) (o+2*r)≤q+2*(p-k))
  (n:(o+v+p-3*r)%4=0) (t:g%2=0) (c:k+r-p-2≤2*g):0≤(a-a%2)+2*p+3*v+4*g:=by
 by_contra! b
 have d:k=0:=by clear*-b f m z w u c h;omega
 have l:v=0:=by clear*-b f m w u c h d;omega
 have e:2*g=r-p-2:=by clear*-b f m u c h d l t s;omega
 subst k;subst v
 rcases(show o+2*r=0\/q+2*p=0 by clear*-B C D y x;omega) with j|j
 ·clear*-j n e t s;omega
 ·clear*-j b f h y x A e t s;omega

private lemma iC2 {a o k p v r q g:ℤ}
  (d:0≤a) (n:-2≤k) (t:v%2=0) (x:k%2=0) (z:-3≤p) (y:0≤o) (A:0≤q) (w:(r+p)%2=0)
  (u:a-a%2≤2*q) (s:-4≤v) (h:0≤a+2*r)
  (B:min (o+2*r) (q+2*(p-k))≤v-k) (C:min (v-k) (q+2*(p-k))≤o+2*r) (D:min (v-k) (o+2*r)≤q+2*(p-k))
  (J:min k (2*a+4*r)≤q+(v-k)) (M:min (q+(v-k)) (2*a+4*r)≤k) (N:min (q+(v-k)) k≤2*a+4*r)
  (H:g%2=0) (c:k+r-p-2≤2*g):0≤(a-a%2)+2*p+3*v+18+4*g:=by
 by_contra! b
 have e:k=-2:=by clear*-b d n x t s c h;omega
 have m:v=-4:=by clear*-b d n t s c h e;omega
 have l:2*g=r-p-4:=by clear*-b d n s c h e m H w;omega
 subst k;subst v
 have f:q=0:=by clear*-A h J M N;omega
 have j:p=-3:=by clear*-f d h y u z B C D;omega
 clear*-b d h f u j w l;omega

private lemma iC4 {a o k p v r q g:ℤ}
  (f:0≤a) (m:4≤k) (y:4≤p) (w:v%2=0) (z:k%2=0) (x:0≤q) (s:(r+p)%2=0)
  (A:a-a%2≤2*q) (u:4≤v) (h:0≤a+2*r)
  (B:min (o+2*r) (q+2*(p-k))≤v-k) (C:min (v-k) (q+2*(p-k))≤o+2*r) (D:min (v-k) (o+2*r)≤q+2*(p-k))
  (n:(o+v+p-3*r)%4=0) (t:g%2=0) (c:k+r-p-2≤2*g):0≤(a-a%2)+2*p+3*v-20+4*g:=by
 by_contra! b
 have d:k=4:=by clear*-b f m z w u c h;omega
 have l:v=4:=by clear*-b f m w u c h d;omega
 have e:2*g=r-p+2:=by clear*-b f m u c h d l t s;omega
 subst k;subst v
 rcases(show o+2*r=0\/q+2*(p-4)=0 by clear*-B C D x y;omega) with j|j
 ·clear*-j n e t s;omega
 ·clear*-j b f h x y A e t s;omega

private lemma iCZ {a o k p v r q w P:ℤ}
  (y:0≤a) (B:0≤k) (H:v%2=0) (U:2*(-(a+2*r))≤k+4) (D:k%2=0) (u:o%2=0) (M:0≤p) (N:0≤2*v+a)
  (z:0≤o) (A:0≤q) (x:q%2=0) (O:(r+p)%2=0) (J:2*(-(a+2*r))≤a-a%2) (b:a≤2*o+2) (C:a-a%2≤2*q)
  (R:0≤v+(-(a+2*r))) (h:a+2*r<0)
  (F:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (V:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (W:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (i:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (S:w%2=0) (n:(o+v+p-3*r)%4=0) (Q:P%2=0)
  (s:k+r-p-2≤2*P) (t:r+2*v-3*p-2≤2*P):0≤(a-a%2)+2*p+3*v+4*P:=by
 by_contra! m
 have f:q+(v-k)=2*a+4*r:=by clear*-B h v1 v2 v3;omega
 have T:v-k≤o+2*r:=by clear*-f b C y z A h u x;omega
 rcases(show (v-k=q+2*(p-k)/\v-k≤o+2*r)\/(v-k=o+2*r/\o+2*r≤q+2*(p-k)) by clear*-T F u2 u3;omega) with ⟨e,l⟩|⟨e,l⟩
 ·have d:v=a+2*r+p:=by clear*-f e;omega
  have c:q=k+a+2*r-p:=by clear*-f e;omega
  rcases(show (2*w-3*(r-p)=2*a+2*r+2*p/\2*a+2*r+2*p≤k+o+v)\/(k+o+v=2*a+2*r+2*p/\2*a+2*r+2*p≤2*w-3*(r-p))\/(2*w-3*(r-p)=k+o+v/\k+o+v≤2*a+2*r+2*p) by clear*-V W i;omega) with ⟨j,g⟩|⟨j,g⟩|⟨j,g⟩
  ·clear*-m y B H U D u M N z A x O J b C R h d c l j g S n Q s t;lia
  ·clear*-m y B H U D u M N z A x O J b C R h d c l j g S n Q s t;omega
  ·clear*-m y B H U D u M N z A x O J b C R h d c l j g S n Q s t;omega
 ·clear*-m f e l b C y z A h u x R M B N J H O D Q s t V W i S n;omega

private lemma iC1 {a o k p v r q w U:ℤ}
  (x:0≤a) (Q:-2≤k) (N:v%2=0) (R:2*(-(a+2*r))≤k+4) (M:k%2=0) (z:o%2=0) (W:-3≤p) (P:0≤2*v+8+a)
  (B:0≤o) (C:0≤q) (A:q%2=0) (H:(r+p)%2=0) (y:2*(-(a+2*r))≤a-a%2+2) (c:a≤2*o+2) (D:a-a%2≤2*q)
  (p1:-3≤v+(-(a+2*r))) (h:a+2*r<0)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (i:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (F:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (S:w%2=0) (m:(o+v+p-3*r)%4=0) (J:U%2=0)
  (V:k+r-p-2≤2*U) (n:r+2*v-3*p-2≤2*U):0≤(a-a%2)+2*p+3*v+18+4*U:=by
 by_contra! f
 have g:v-(a+2*r)=-3:=by clear*-f x Q N R M y p1 V h;omega
 have l:2*U=k+r-p-2:=by clear*-f x Q N R M y p1 V h g J H;omega
 have b:a%2=1:=by clear*-g N;omega
 rcases(show 2*a+4*r<k\/(k=-2/\a+2*r=-1) by clear*-Q R h M;omega) with wb|⟨wc,s⟩
 ·have e:q+(v-k)=2*a+4*r:=by clear*-wb v1 v2 v3;omega
  have wa:v-k≤o+2*r:=by clear*-e c D x B C h b z A;omega
  rcases(show (v-k=q+2*(p-k)/\v-k≤o+2*r)\/(v-k=o+2*r/\o+2*r≤q+2*(p-k)) by clear*-wa u1 u2 u3;omega) with ⟨d,u⟩|⟨d,u⟩
  ·have O:p=-3:=by clear*-e d g;omega
   rcases(show (2*w-3*(r-p)=2*a+2*r+2*p/\2*a+2*r+2*p≤k+o+v)\/(k+o+v=2*a+2*r+2*p/\2*a+2*r+2*p≤2*w-3*(r-p))\/(2*w-3*(r-p)=k+o+v/\k+o+v≤2*a+2*r+2*p) by clear*-i F wu;omega) with ⟨t,j⟩|⟨t,j⟩|⟨t,j⟩
   ·clear*-f x Q N R M z O P B C A H y c D h g l b e d u t j S m J n;omega
   ·clear*-f x Q N R M z O P B C A H y c D h g l b e d u t j S m J n;omega
   ·clear*-f x Q N R M z O P B C A H y c D h g l b e d u t j S m J n;omega
  ·clear*-f x Q N R M z W P B C A H y c D h g l b e d u i F wu S m J n;omega
 ·subst k
  have we:v=-4:=by clear*-g s;omega
  subst v
  rcases(show o+2*r=-2\/q+2*p+4=-2\/(o+2*r=q+2*p+4/\q+2*p+4≤-2) by clear*-u1 u2 u3;omega) with T|T|⟨T,j⟩
  ·clear*-f x W P B C z A H y c D s b l n T m J;omega
  ·clear*-f x W P B C z A H y c D s b l n T i F wu S m J;omega
  ·clear*-f x W P B C z A H y c D s b l n T j i F wu S m J;omega

private lemma iC3 {a o k p v r q w P:ℤ}
  (y:0≤a) (B:4≤k) (N:4≤p) (H:v%2=0) (U:2*(-(a+2*r))≤k+4) (D:k%2=0) (u:o%2=0) (M:8≤2*v+a)
  (z:0≤o) (A:0≤q) (x:q%2=0) (O:(r+p)%2=0) (J:2*(-(a+2*r))≤a-a%2) (b:a≤2*o+2) (C:a-a%2≤2*q)
  (R:4≤v+(-(a+2*r))) (h:a+2*r<0)
  (F:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (V:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (W:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (i:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (S:w%2=0) (n:(o+v+p-3*r)%4=0) (Q:P%2=0)
  (s:k+r-p-2≤2*P) (t:r+2*v-3*p-2≤2*P):0≤(a-a%2)+2*p+3*v-20+4*P:=by
 by_contra! m
 have f:q+(v-k)=2*a+4*r:=by clear*-B h v1 v2 v3;omega
 have T:v-k≤o+2*r:=by clear*-f b C y z A h u x;omega
 rcases(show (v-k=q+2*(p-k)/\v-k≤o+2*r)\/(v-k=o+2*r/\o+2*r≤q+2*(p-k)) by clear*-T F u2 u3;omega) with ⟨e,l⟩|⟨e,l⟩
 ·have d:v=a+2*r+p:=by clear*-f e;omega
  have c:q=k+a+2*r-p:=by clear*-f e;omega
  rcases(show (2*w-3*(r-p)=2*a+2*r+2*p/\2*a+2*r+2*p≤k+o+v)\/(k+o+v=2*a+2*r+2*p/\2*a+2*r+2*p≤2*w-3*(r-p))\/(2*w-3*(r-p)=k+o+v/\k+o+v≤2*a+2*r+2*p) by clear*-V W i;omega) with ⟨j,g⟩|⟨j,g⟩|⟨j,g⟩
  ·clear*-m y B N H U D u M z A x O J b C R h d c l j g S n Q s t;lia
  ·clear*-m y B N H U D u M z A x O J b C R h d c l j g S n Q s t;omega
  ·clear*-m y B N H U D u M z A x O J b C R h d c l j g S n Q s t;omega
 ·clear*-m f e l b C y z A h u x R N B M J H O D Q s t V W i S n;omega

private lemma iQa {a o k p v r l j q w J:ℤ}
  (s:0≤a) (kl:-2*l≤k) (m:v%2=0) (u:2*max 0 (-(a+2*r))≤k+4) (lo:l=0\/l=1) (g:k%2=0) (P:o%2=0)
  (hp:4*j-3*l≤p) (hv:8*j≤2*v+8*l+a) (jj:j=0\/j=1) (F:l=0\/j=0) (H:0≤o) (t:0≤q) (Q:q%2=0) (y:(r+p)%2=0)
  (n:2*max 0 (-(a+2*r))≤a-a%2+2*l) (c:a≤2*o+2) (x:a-a%2≤2*q)
  (e:4*j-4*l≤v+max 0 (-(a+2*r))) (D:l=1->0<max 0 (-(a+2*r))→-3≤v+max 0 (-(a+2*r)))
  (i:j=1->4≤k/\4≤p)
  (z:min (o+2*r) (q+2*(p-k))≤v-k) (A:min (v-k) (q+2*(p-k))≤o+2*r) (B:min (v-k) (o+2*r)≤q+2*(p-k))
  (M:min k (2*a+4*r)≤q+(v-k)) (N:min (q+(v-k)) (2*a+4*r)≤k) (O:min (q+(v-k)) k≤2*a+4*r)
  (S:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (T:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (U:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (R:w%2=0) (d:(o+v+p-3*r)%4=0) (C:J%2=0)
  (b:k+r-p-2≤2*J) (f:r+2*v-3*p-2≤2*J):0≤(a-a%2)+2*p+3*v+18*l-20*j+4*J:=by
 rcases jj with rfl|rfl
 ·rcases lo with rfl|rfl
  ·by_cases h:a+2*r<0
   ·rw[max_eq_right (by omega)] at u n e
    simpa using iCZ s (by omega) m u g P (by omega) (by omega) H t Q y (by simpa using n) c x (by simpa using e) h z A B M N O S T U R d C b f
   ·rw[max_eq_left (by omega)] at e
    simpa using iC0 s (by omega) m g (by omega) t y x (by omega) (by omega) z A B d C b
  ·by_cases h:a+2*r<0
   ·rw[max_eq_right (by omega)] at u n e D
    simpa using iC1 s (by omega) m u g P (by omega) (by omega) H t Q y (by simpa using n) c x (D rfl (by omega)) h z A B M N O S T U R d C b f
   ·rw[max_eq_left (by omega)] at e
    simpa using iC2 s (by omega) m g (by omega) H t y x (by omega) (by omega) z A B M N O C b
 ·have l0:l=0:=by clear*-F;omega
  subst l
  obtain⟨V,W⟩:=i rfl
  by_cases h:a+2*r<0
  ·rw[max_eq_right (by omega)] at u n e
   simpa using iC3 s V W m u g P (by omega) H t Q y (by simpa using n) c x (by simpa using e) h z A B M N O S T U R d C b f
  ·rw[max_eq_left (by omega)] at e
   simpa using iC4 s V W m g t y x (by omega) (by omega) z A B d C b

set_option maxHeartbeats 1900000 in
private lemma zeu81 {a k p v r i l j q o u:ℤ}
    (lo:l=0∨l=1) (ii:i=0∨i=1) (jj:j=0∨j=1) (ij:i≤l) (dis:l=0∨j=0)
    (zero:0≤a) (hk:-2*l≤k) (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a)
    (ev:v%2=0) (ek:k%2=0) (rp:(r+p)%2=0) (ho:0≤o) (ao:a≤2*o+2)
    (qord:a-a%2≤2*q) (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
    (vl:4*j-4*l≤v+max 0 (-(a+2*r)))
    (reg:i=1 → a=1 → v= -4 → 0≤r) (neg:i=1 → a+2*r< -1 → a+2*r-2≤v)
    (z:min (o+2*r) (q+2*(p-k))≤v-k) (A:min (v-k) (q+2*(p-k))≤o+2*r)
    (B:min (v-k) (o+2*r)≤q+2*(p-k))
    (M:min k (2*a+4*r)≤q+(v-k)) (N:min (q+(v-k)) (2*a+4*r)≤k) (O:min (q+(v-k)) k≤2*a+4*r)
    (ue:u%2=0) (wz:k+r-p-2≤2*u) (wA:r+2*v-3*p-2≤2*u)
    (s:0≤a-a%2+2*p+3*v+18*l-20*j+4*u)
    (ban:a=1 → k= -2 → p= -3 → v= -4 → r=1 → False):
    0≤2*(a-a%2)+4*p+5*v-8*i+32*l-24*j+4*u:=by
 by_contra! g
 have m:i=1:=by clear*-g s ii hp hv lo jj;omega
 have l1:l=1:=by clear*-m lo ij;omega
 have j0:j=0:=by clear*-dis l1;omega
 subst i l j
 have pc:p= -3∨p= -2∨p= -1∨p=0:=by clear*-hp g s hv;omega
 have zc:o+2*r≤v-k∨q+2*p≤v+k:=by clear*-z;omega
 have mc:2*k≤q+v∨2*a+4*r≤q+v-k:=by clear*-M;omega
 have qc:2*v+a≥ -7:=by clear*-hv;omega
 have vv:2*v+a≤ -1:=by clear*-g s hp;omega
 have cKO:a=1→v= -4→0≤r:=reg rfl
 have neg1:a+2*r< -1→a+2*r-2≤v:=neg rfl
 have vv4:-4≤v:=by
  by_contra! vl4
  let f:= -(a+2*r)
  have h0:2≤f:=by unfold f;clear*-ev vl vl4;omega
  have h1:-2≤v+f:=by unfold f at *;clear*-neg1 h0;omega
  have h2:2*f≤a-a%2+2:=by unfold f;clear*-fj;omega
  have h3:2*f-4≤k:=by unfold f at *;clear*-O qc qord h0 hk;omega
  have h4:v-k<o+2*r:=by unfold f at *;clear*-O qc h0 h1 qord ao h3;omega
  have h5:q+2*p=v+k:=by clear*-zc B h4;omega
  have h6:-2≤p:=by unfold f at *;clear*-O h0 h1 h3 h5;omega
  have h7:-6≤a-a%2+2*v:=by clear*-h1 h2;omega
  have h8:a-a%2+2*v= -6 ∨ a-a%2+2*v= -4:=by clear*-g s h7 h6;omega
  have h9:v+f=p:=by unfold f at *;clear*-O h0 h3 h5 mc;omega
  have rR:-6-2*v≤k:=by clear*-ek h5 h6 h7 qord;omega
  unfold f at *
  clear*-rR h6 h8 h9 h2 wz g ev ue;rcases h8 with hh|hh <;>omega
 have v4:v= -4:=by clear*-zero ev vv4 g s hp fj wz hk ue;omega
 subst v
 have ac:a≤7:=by clear*-vv;omega
 have rc:-6≤r∧r≤4:=by clear*-zero ac fj g wz hp hk ue;omega
 have k0:-2≤k:=by clear*-hk;omega
 have fs:0≤r ∨ r= -1 ∨ r= -2 ∨ r≤ -3:=by omega
 clear*-zero hk pc qc vv ek rp ho ao qord fj vl cKO neg1 zc A B mc N O s g wz wA ue ban ac rc fs
 rcases pc with hp|hp|hp|hp <;> subst p
 ·by_cases w:a=1
  ·have m:=ban w
   have y:=cKO w rfl
   have kr:k= -2∧r=1:=by clear*-hk rp w y s g wz ue;omega
   exact m kr.1 rfl rfl kr.2
  rcases fs with hf|hf|hf|hf <;>omega
 all_goals omega
private lemma bust81 {aux c v O o h p r:ℤ}
 (m:aux= -10) (A:2*c=v+aux) (B:2*O=o) (E0:h+p=c+O) (D0:h%2=0)
 (par:(o+v+p-3*r)%4=0) (p0:p= -3) (v0:v= -4) (r0:r=1):False:=by omega

def cQ0 (a o k p v r l i j z t:ℤ):Prop:=
 let x:=a-z+8*p-4*r+20*l-16*j
 2*v=k+2*p ∨
 (0≤7*(a-z)+6*p+8*v+4*r+54*l-16*i-16*j/\0≤2*(a-z)-2*p+9*v+2*r+32*l-8*i-24*j) ∨
 (0≤x+2*(a+r-o)/\cRd a o k p v r l j t)\/0≤x+t-o\/0≤x+3*v-4*p-o\/0≤x+8

set_option maxHeartbeats 4000000 in
private lemma i1E (d:Data) (D:kA) (ad:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
    (r:∀x:L,Site d x (TN D x) (Fb D x))
    (m:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
    (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {b:E} (bg:d.Q^2=d.lam*b+ji jF*d.o^2) (bn:b≠0)
    {t:ℤ} (bt:jO b≤2*t)
    (po:∀x:L,jT x d.a+2*jT x d.R< -1 →
     jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0)
    (nc:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
    (A:(∃l:E,l^2=d.o*d.V/\rationalDerivative l≠0 ∧
      ∀x:L,jT x d.a+jT x d.P+jT x d.o+jT x d.V-1≤jT x H+jT x (rationalDerivative l))):
    cQ0 (jO d.a) (jO d.o) (jO d.k)
      (jO d.P) (jO d.V) (jO d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree t:=by
 unfold cQ0
 dsimp only
 have S:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,kd,fl]
  ring
 obtain⟨W,M,N⟩:=f4p d kd qd S gl
 by_cases y:W=0
 ·left
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=by
   rw[y,zero_pow (by decide:2≠0)] at N
   exact add_right_cancel (N.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have j:=congrArg jO h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,EU d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     EU d.rn (pow_ne_zero 2 d.vn),El d.vn,El d.pn] at j
  clear*-j;omega
 by_cases ne:2*jO d.V=jO d.k+2*jO d.P
 ·exact .inl ne
 right
 by_cases J:rationalDerivative W=0
 ·left
  refine⟨?_,?_⟩
  ·have sl:=d.aHj D ad cap d.a d.an 7 0 0 6 8 4 54 (-16) (-16) (-7) 0 (fun x=>by
    have c:=r x
    have v:=m x
    have lj:=a5j D x
    have j0:0≤uk3 D x:=by clear*-v;omega
    have hv:TN D x+8*uk3 D x≤2*jT x d.V+8*Fb D x+jT x d.a:=by
     have hv:=c.hv;have fj:=c.fj;have w:=c.lo;have il:=c.sub;clear*-hv fj w il v lj;omega
    have kl:-2≤jT x d.k:=by
     have w:=c.lo;have u:=c.hk;clear*-w u;omega
    have rp:(jT x d.R+jT x d.P)%2=0:=by
     rw[←Gf x d.rn d.pn];exact adL x (mul_ne_zero d.rn d.pn) S
    have vl:4*uk3 D x-4*Fb D x≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
     have v0:=c.v0;have w:=c.lo;clear*-v0 w v;omega
    obtain⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.aG9 x
    obtain⟨wl,_,wu⟩:=ayk d x y M
    have s:=iP9 c.ha c.ht c.hk c.ev c.lo c.one c.sub j0 hv c.fj c.reg
     (extra x).2.1 c.ho (adL x d.onz d.od) c.qord u1 u3 v1 v2 v3
     c.ek rp c.hq c.keep71 (extra x).1.1 (extra x).2.2 lj vl u2 wl wu
     (adL x y J) (fRD d cc oo eq hd y J S M x)
     (iI8 d x c.ho kl dn an cn on hn y cc oo eq hd J M)
    clear*-s;omega) (by decide)
   linarith only[sl]
  ·obtain⟨f,wb⟩:=(uh9 (d.R*d.P)).mp S
   have wi:f≠0:=fun z=>mul_ne_zero d.rn d.pn (by rw[wb,z,zero_pow (by decide)])
   let e:=f*d.V/d.P^2
   have wc:e≠0:=div_ne_zero (mul_ne_zero wi d.vn) (pow_ne_zero 2 d.pn)
   have wa:e^2=d.R*d.V^2/d.P^3:=by
    unfold e;rw[div_pow,mul_pow,←wb];field_simp [d.pn]
   let q:=W+e
   have wh:q^2=d.k*d.R/d.P:=by
    unfold q;rw[add_pow_char _ _ 2,N,wa,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   have wk:q≠0:=fun z=>div_ne_zero (mul_ne_zero d.kn d.rn) d.pn (by rw[←wh,z,zero_pow (by decide)])
   have vd:rationalDerivative d.V=0:=by
    rw[V,d.rel,TA,kd,ufR,TA,TA d.Q,d.od,qd,uhJ,uhJ];ring
   have wf:rationalDerivative q=rationalDerivative e:=by
    unfold q;rw[ufR,J,zero_add]
   have dl:rationalDerivative e≠0:=by
    intro wo
    have hL:rationalDerivative e=rationalDerivative f*(d.V/d.P^2):=by
     unfold e;rw[show f*d.V/d.P^2=f*(d.V/d.P^2) by ring,TA,uv7 _ _ (pow_ne_zero 2 d.pn),vd,uhJ];ring
    rw[wo] at hL
    have wq:rationalDerivative f=0:=(mul_eq_zero.mp hL.symm).resolve_right (div_ne_zero d.vn (pow_ne_zero 2 d.pn))
    obtain⟨l,yy,yd,_⟩:=A
    have wB:=d.dxq cc oo eq M
    let n:=H*(d.R/d.P)+d.o*d.V^2/d.P^2
    have wj:(W*l*f)^2=(d.R^2*n)^2:=by
     rw[mul_pow,mul_pow,yy,←wb,mul_pow]
     change W^2*(d.o*d.V)*(d.R*d.P)=(d.R^2)^2*n^2
     have F:=congrArg (·*d.R) wB
     change (W^2*d.o*d.V*d.P)*d.R=(d.R^3*n^2)*d.R at F
     linear_combination F
    have B:W*l*f=d.R^2*n:=by
     have h0:(W*l*f+d.R^2*n)^2=0:=by rw[add_pow_char _ _ 2,wj,CharTwo.add_self_eq_zero]
     have h1:W*l*f+d.R^2*n=0:=by by_contra wv;exact pow_ne_zero 2 wv h0
     exact add_right_cancel (h1.trans (CharTwo.add_self_eq_zero _).symm)
    have ws:rationalDerivative n=0:=by
     unfold n;have hq:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ d.pn,←TA,S,zero_div]
     rw[ufR,TA,hd,hq,uv7 _ _ (pow_ne_zero 2 d.pn),TA,d.od,uhJ,uhJ];ring
    have wg:rationalDerivative (W*l*f)=0:=by rw[B,TA,uhJ,ws];ring
    have wp:rationalDerivative (W*l*f)=W*f*rationalDerivative l:=by rw[TA,TA W,J,wq];ring
    rw[wp] at wg
    exact yd ((mul_eq_zero.mp wg).resolve_left (mul_ne_zero y wi))
   have wr:rationalDerivative q≠0:=by rw[wf];exact dl
   have wy:=d.aHj D ad cap _ dl 2 0 0 4 5 0 32 (-8) (-24) (-2) 4 (fun x=>by
    have c:=r x
    have v:=m x
    have lj:=a5j D x
    have hp:4*uk3 D x-3*Fb D x≤jT x d.P:=by have ht:=c.ht;clear*-ht v;omega
    have hv:8*uk3 D x≤2*jT x d.V+8*Fb D x+jT x d.a:=by
     have hv:=c.hv;have fj:=c.fj;have w:=c.lo;have one:=c.one;clear*-hv fj w one v lj;omega
    have wx:uk3 D x=0\/uk3 D x=1:=v.imp_right And.left
    have kj:uk3 D x=1->4≤jT x d.k/\4≤jT x d.P:=by
     intro hj;rcases v with h0|⟨_,wt,ww,_⟩
     ·omega
     ·have l0:Fb D x=0:=by clear*-lj hj;omega
      rw[l0] at wt ww;exact⟨by omega,by omega⟩
    have rp:(jT x d.R+jT x d.P)%2=0:=by rw[←Gf x d.rn d.pn];exact adL x (mul_ne_zero d.rn d.pn) S
    have vl:4*uk3 D x-4*Fb D x≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
     have v0:=c.v0;have w:=c.lo;clear*-v0 w v;omega
    obtain⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.aG9 x
    obtain⟨wl,wm,wu⟩:=ayk d x y M
    have ue:jT x (rationalDerivative e)%2=0:=adL x dl (uhJ (Hj e))
    have wz:jT x d.k+jT x d.R-jT x d.P-2≤2*jT x (rationalDerivative e):=by
     have h1:=zls x wk wr;rw[wf] at h1
     have h2:=congrArg (jT x) wh
     rw[Mv x wk,zlq x (mul_ne_zero d.kn d.rn) d.pn,Gf x d.kn d.rn] at h2
     norm_num only[Nat.cast_ofNat] at h2;omega
    have wA:jT x d.R+2*jT x d.V-3*jT x d.P-2≤2*jT x (rationalDerivative e):=by
     have h1:=zls x wc dl
     have h2:=congrArg (jT x) wa
     rw[Mv x wc,zlq x (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
        Gf x d.rn (pow_ne_zero 2 d.vn),Mv x d.vn,Mv x d.pn] at h2
     norm_num only[Nat.cast_ofNat] at h2;omega
    have s:=iQa c.ha c.hk c.ev (extra x).1.1 c.lo c.ek (adL x d.onz d.od)
     hp hv wx lj c.ho c.hq (adL x d.qn qd) rp c.fj c.keep71 c.qord vl (extra x).2.2 kj
     u1 u2 u3 v1 v2 v3 wl wm wu (adL x y J) (fRD d cc oo eq hd y J S M x) ue wz wA
    have h81:TN D x+8*uk3 D x≤2*jT x d.V+8*Fb D x+jT x d.a:=by
     have t:=c.hv;have f:=c.fj;have w:=c.lo;have il:=c.sub
     clear*-t f w il v lj;omega
    have t:=zeu81 c.lo c.one wx c.sub lj c.ha c.hk hp h81 c.ev c.ek rp c.ho c.keep71 c.qord c.fj vl
     c.reg c.neg u1 u2 u3 v1 v2 v3 ue wz wA s
    have g:0≤2*(jT x d.a-jT x d.a%2)+4*jT x d.P+5*jT x d.V-8*TN D x+32*Fb D x-24*uk3 D x+4*jT x (rationalDerivative e):=by
     apply t
     intro a0 k0 p0 v0 r0
     have o0:=c.ho
     have par:=fRD d cc oo eq hd y J S M x
     have o2:2≤jT x d.o:=by clear*-o0 par v0 p0 r0;omega
     obtain⟨⟨d1,d2,_⟩,⟨b1,_,b3⟩⟩:=zlD d x dn an
     have m1:jT x d.den= -6:=by clear*-d1 d2 o2 p0 r0 v0;omega
     have m2:jT x d.aux= -10:=by clear*-b1 b3 m1 k0 a0 o2 p0 v0;omega
     have A:=congrArg (jT x) cc
     have B:=congrArg (jT x) oo
     have heq81:=congrArg (jT x) eq
     rw[Mv x cn,Gf x d.vn an] at A
     rw[Mv x on] at B
     rw[Gf x hn d.pn,Gf x cn on] at heq81
     norm_num only[Nat.cast_ofNat] at A B
     have D0:jT x H%2=0:=adL x hn hd
     exact bust81 m2 A B heq81 D0 par p0 v0 r0
    linarith only[g]) (by decide)
   have we:2*jO (rationalDerivative e)≤jO d.R+2*jO d.V-3*jO d.P:=by
    have u:=ujh e dl
    have U:=congrArg jO wa
    rw[El wc,ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
       EU d.rn (pow_ne_zero 2 d.vn),El d.vn,El d.pn] at U
    norm_num only[Nat.cast_ofNat] at U;omega
   linarith only[wy,we]
 right
 have sl:=d.aHj D ad cap _ J 1 0 0 8 0 (-4) 20 0 (-16) (-1) 4 (fun x=>by
  have c:=r x
  have v:=m x
  have lj:=a5j D x
  have hp:4*uk3 D x-3*Fb D x≤jT x d.P:=by
   have ht:=c.ht;clear*-ht v;omega
  have hv:8*uk3 D x≤2*jT x d.V+8*Fb D x+jT x d.a:=by
   have hv:=c.hv;have fj:=c.fj;have w:=c.lo;have one:=c.one
   clear*-hv fj w one v lj;omega
  have vl:4*uk3 D x-4*Fb D x≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
   have v0:=c.v0;have w:=c.lo;clear*-v0 w v;omega
  obtain⟨⟨_,u2,u3⟩,⟨_,_,v3⟩⟩:=d.aG9 x
  have s:=jey c.lo c.ha c.ho c.hq c.keep71 c.hk c.ek c.ev hp hv
    (by clear*-v;omega) vl (extra x).1.1 u2 u3 v3 (ayk d x y M).1 (zls x y J)
  clear*-s;linarith only[s]) (by decide)
 have p:=jez d bg bn cn on hn cc oo eq hd nc M J
 rcases p with p|p|p|p
 ·left
  exact⟨by linarith only[p,sl],iQc d D ad cap r m extra po qd S bg bn bt dn an cn on hn y cc oo eq M hd J nc p A N ne⟩
 ·right;left;linarith only[p,sl,bt]
 ·right;right;left;linarith only[p,sl]
 ·right;right;right;linarith only[p,sl]

lemma ikD (d:Data) {C O H W:E}
    (j:C^2=d.V*d.aux) (s:O^2=d.o) (l:H*d.P=C*O)
    (q:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (w:W≠0) (v:rationalDerivative W=0)
    (m:rationalDerivative (d.R*d.P)=0) (x:rationalDerivative d.V=0)
    (n:rationalDerivative H≠0):
    ∃ B:E,B≠0/\rationalDerivative B≠0 ∧
      B^2=d.o*d.V*d.P^3/d.R^5/\rationalDerivative H=W*rationalDerivative B:=by
 have p:=d.pn
 have r:=d.rn
 let t:=d.o*d.V^2/(d.R*d.P)
 let B:=(H+t)/W
 have h:=d.dxq j s l q
 have c:H*(d.R/d.P)+d.o*d.V^2/d.P^2=(H+t)*(d.R/d.P):=by
  unfold t
  field_simp
  <;>ring
 rw[c,mul_pow,div_pow] at h
 have f:B^2=d.o*d.V*d.P^3/d.R^5:=by
  unfold B
  rw[div_pow]
  field_simp at h ⊢
  <;>linear_combination -h
 have g:B≠0:=fun e=>div_ne_zero (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 p))
    (pow_ne_zero 5 r) (by rw[←f,e,zero_pow (by decide)])
 have u:rationalDerivative t=0:=by
  unfold t
  rw[uv7 _ _ (mul_ne_zero r p),TA,d.od,uhJ,m]
  ring
 have e:W*B=H+t:=by rw[mul_comm];exact div_mul_cancel₀ _ w
 have b:=congrArg rationalDerivative e
 rw[TA,v,zero_mul,zero_add,ufR,u,add_zero] at b
 exact⟨B,g,fun h=>n (by rw[←b,h,mul_zero]),f,b.symm⟩

set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

namespace fPC
open tW
private lemma ajO (a:ℤ):0≤a\/0≤ -a-1:=by omega
private def VS:Lean.RArray jE:= (sI 28 (sI 14 (sI 7 (sI 3 (sI 1 (CA (Db (lN Wy) (lN (jB Wq (mB (-1)))))) (sI 2 (CA (Db (lN Wi) (lN (SE (GZ Wi) (mB 1))))) (CA (Db (lN (jB (mB (-1)) Wp)) (lN (SE (GZ (jB (mB (-1)) Wp)) (mB 1))))))) (sI 5 (sI 4 (CA (Db (lN (jB (jB (jB Wr Wh) Wu) (kG (-2) 6))) (lN (jB (jB (jB Wr Wc) WD) (kG (-2) 8))))) (UA Wn)) (sI 6 (UA Wa) (UA (jB (jB WK (kG (-4) 10)) (kG 3 0)))))) (sI 10 (sI 8 (UA (jB Wc (kG 2 0))) (sI 9 (UA Wk) (CA (_qp (lN (jB (jB (jB (kG 2 11) Wk) (kG (-2) 8)) (kG (-2) 12))) (lN (jB (jB (jB (kG (-2) 11) Wu) (kG 2 8)) (kG 2 12))))))) (sI 12 (sI 11 (UA (jB (jB (jB We Wg) (kG 8 0)) (kG (-8) 10))) (UA (jB (jB Wj WF) (mB 1)))) (sI 13 (UA (jB (jB (jB (jB (jB (mB (-1)) WK) Wt) (kG (-2) 6)) (kG (-7) 0)) WO)) (CA (_qp (lN (jB (jB (jB (jB Wk Wr) (kG 3 8)) (kG (-5) 6)) (kG (-2) 15))) (lN (jB (jB (jB (jB Wu Wt) (kG (-3) 8)) (kG 5 6)) (kG 2 15))))))))) (sI 21 (sI 17 (sI 15 (UA (jB (jB (kG 2 2) (mB 1)) Ws)) (sI 16 (CA (_qp (lN (jB (kG 2 1) WG)) (lN (jB (kG (-2) 1) WA)))) (CA (_qp (lN (jB (jB WJ WA) Wl)) (lN (jB (jB WO WG) Wj)))))) (sI 19 (sI 18 (CA (Db (lN WH) (lN (jB (jB Wo (kG (-2) 6)) WH)))) (CA (Db (lN (jB (jB (jB (kG 2 11) Wh) (kG (-2) 5)) (kG (-3) 3))) (Db (lN (jB (jB (jB (kG 2 11) (kG (-2) 18)) (kG (-4) 8)) Wt)) (lN (jB (jB (jB (jB (jB (kG 2 11) (kG (-2) 18)) (kG (-2) 8)) Wu) (kG (-2) 6)) (kG (-2) 3))))))) (sI 20 (UA WB) (UA (jB (jB (jB Wr WN) (kG (-4) 10)) (kG 4 0)))))) (sI 24 (sI 22 (UA (jB (jB (jB (jB (kG 2 3) (kG 8 0)) Ww) Wg) (kG (-8) 10))) (sI 23 (UA WN) (CA (Db (lN (jB (jB Wr (kG (-4) 10)) (kG 4 0))) (lN (jB WN (mB (-2)))))))) (sI 26 (sI 25 (UA Wq) (UA (jB (jB WJ Ws) (mB 1)))) (sI 27 (UA (jB WJ (kG (-2) 2))) (CA (Db (lN (jB (mB 1) WH)) (lN (jB (jB (jB (jB (kG 4 5) (kG 4 6)) (mB 7)) WD) WH))))))))) (sI 42 (sI 35 (sI 31 (sI 29 (CA (Db (lN (jB (jB (jB (jB (kG 2 18) (kG 4 6)) WD) Wt) Wc)) (lN (jB (jB (kG 2 18) (kG 4 6)) Wh)))) (sI 30 (CA (Db (lN (jB (mB 1) WL)) (lN (SE (GZ (jB (mB 1) WL)) (mB 1))))) (CA (_qp (lN (jB (kG 2 19) Wh)) (lN (jB (kG (-2) 19) Wc)))))) (sI 33 (sI 32 (UA (jB (jB (mB 1) WB) WH)) (CA (Db (lN (jB (jB WB Wr) (kG (-2) 4))) (lN (jB (jB (jB (jB WB Wr) Wh) (kG (-2) 18)) (kG (-4) 6)))))) (sI 34 (CA (Db (lN (jB (mB 1) WC)) (lN (SE (GZ (jB (mB 1) WC)) (mB 1))))) (CA (_qp (lN (jB (kG 2 20) Wu)) (lN (jB (kG (-2) 20) Wk))))))) (sI 38 (sI 36 (UA (jB (jB Ww (kG 2 0)) (kG (-2) 17))) (sI 37 (CA (Db (lN (jB (mB 2) WH)) (lN (SE (GZ (jB (mB 2) WH)) (mB 1))))) (CA (Db (lN (jB (mB (-2)) WI)) (lN (SE (GZ (jB (mB (-2)) WI)) (mB 1))))))) (sI 40 (sI 39 (CA (Db (lN (jB (mB 3) WL)) (lN (SE (GZ (jB (mB 3) WL)) (mB 1))))) (CA (_qp (lN (jB (kG 2 21) Wt)) (lN (jB (kG (-2) 21) Wr))))) (sI 41 (CA (Db (lN (jB (jB (jB (jB (jB Wc Wk) Wr) (kG (-2) 16)) (kG 3 6)) (kG (-3) 8))) (lN (jB (jB (jB (jB (jB Wc Wk) Wr) (kG (-2) 18)) (kG (-2) 6)) (kG (-2) 8))))) (UA Ww))))) (sI 49 (sI 45 (sI 43 (CA (Db (lN (jB (mB (-3)) Wp)) (lN (SE (GZ (jB (mB (-3)) Wp)) (mB 1))))) (sI 44 (UA (jB (mB 1) Wy)) (UA (jB (jB Wc (mB 4)) (kG (-2) 17))))) (sI 47 (sI 46 (CA (Db (lN (jB (mB (-2)) WW)) (lN (SE (GZ (jB (mB (-2)) WW)) (mB 1))))) (CA (_qp (lN (jB (jB (kG 2 22) Wm) WM)) (lN (jB (jB (kG (-2) 22) Wf) WK))))) (sI 48 (CA (Db (lN (jB (mB (-5)) Wp)) (lN (SE (GZ (jB (mB (-5)) Wp)) (mB 1))))) (CA (Db (lN (jB (mB 1) Wi)) (lN (SE (GZ (jB (mB 1) Wi)) (mB 1)))))))) (sI 52 (sI 50 (CA (Db (lN (jB (mB (-1)) Wm)) (lN (SE (GZ (jB (mB (-1)) Wm)) (mB 1))))) (sI 51 (UA (jB (jB (kG 2 5) (mB 2)) Wo)) (UA (jB (jB WN Ww) (kG 2 6))))) (sI 54 (sI 53 (CA (Db (lN (jB (mB (-3)) WI)) (lN (SE (GZ (jB (mB (-3)) WI)) (mB 1))))) (CA (Db (lN (jB (mB 4) Wo)) (lN (SE (GZ (jB (mB 4) Wo)) (mB 1)))))) (sI 55 (CA (Db (lN (jB (mB (-4)) Wm)) (lN (SE (GZ (jB (mB (-4)) Wm)) (mB 1))))) (CA (Db (lN (jB (mB (-4)) WI)) (lN (SE (GZ (jB (mB (-4)) WI)) (mB 1)))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x8007546e18405468486a186c0c061862442c3c1c0c18185d185c000c401f002a4822144418360028201320064466800014503c320402442e800608043818085e00560460100e4c4c4428444814454846103c443600300c2e1c268004585a800f800e0c4f0c4e1c3e800d800c0c28800b800a2408544a5042103d1c4080090c1b80088002482a2c141006141b4422181880050c404852200c18228003280a8001000014103832 0x6064a08885500000000042abc1d06842c05d405a40900000000061498190000000008078c07000000000201c01f00000000261dc42f00000a02c02ba00d00000000002ba00d000000000c0c9411000000000402bc1d000000001a10b017000000001c0cbc33000000001405a40900000a02c000a00d0000000014058001
  (pS 0 (pC 18262 13 0x275848123985211d02185c8b671756d5b04df96fa0b9af2e62864574a36c390bea1048f27ac694b985992875d4063571c92541561378b903a2246d43b1704664a5b04df97084416f405cc50c8ae946d87802283d63490c4ee615d38650af856d80af85440430aeccca98d309bc331eba1430837803d6071318b34a00b6a54f5a1ca73887aea7021430837803d6871318b0d0a1841bc01eb03898c5a05aa5aaa1d13a86378b0c692a92fad534b4290b29bf14121ebaba05aa5aaa1d13a86378b0d028049d612048e61484740861722d9c5d5b56c137e5be82e6bcb98a1915d28db0e42fa84123c9eb1a52e61664a1d75018d5c7249505584de2e40e8891b50ec5c1199296c137e5c21105bd017314322ba51b61e008a0f58d24313b98574e1942be15b602be151010c2bb332a634c26f0cc7ae29a083492273e01c282c2a3949f9f829a1c93c2b9350151261378bc14d0e49e15c9a80a829349bc5a4c14d10b22218a24f6b84fe96fc83d895e9c129e5a4454308b4a6455497c9c9bca4f1618202) (pC 22374 10 0xfd02291350634c26f0cc7817f2645e00762ad24fb36c58160a831202ee00762ad2cfb36c5eefd0541890177af10830bf3eb631244785d9ab43298d9bf8a842a9cf58185a69378f6d0376f8a8462c0c26f16920a09f697270d31561f1542101916661d27609bf2d44861d2c45deb283c4a061cd032026942d3a4dfae9ea29213b22810d154347a96a528c6b9a759dd270f2944a05c0da6f16132802da8d3d68729ce21eba984ca0ab6a9593f0b1bcaaeccb29bf921c37ab84ca0aab49ed531bcb0aa0b29be434121c97aba43989f38a4ff0928715854c600cffa90e23d4d228c2c0f75995aee9244e7c2a56e4dfd278bc142f6015a629a534c26f0cc7a8e124276446271bc3d4b48a04e80c6a4b1ca1b9e9cadb49bc582b5753486984de198f5c921222d015314c62ea3284be1415aba9a434c26f0cc7a48488b4054c5318ba8b9b06))
  h (by decide +kernel)
lemma row {a k p v r i l j o q c h z y b n:ℤ}
 (d:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (wx:q%2=0) (ww:o%2=0) (e:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (f:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (wy:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (wz:z%2=0)
 (bs:2*b=o+v+3*p-5*r) (db:b-b%2≤n) (bd:y=n+z):
 0≤ -p+v+2*r+7*l+n:=by
 by_contra! g
 have f0:0 ≤ (-l)\/0 ≤ l+(-1):= by clear*-hi il;omega
 have f1:= ajO ((-(z/2)))
 have f2:= ajO ((-1)+(-(b/2)))
 have f3:0 ≤ v+(-k)+(-o)+-2*r\/0 ≤ v+k+(-q)+-2*p:= by clear*-tv;omega
 have f4:0 ≤ i:= by clear*-hi;omega
 have f5:0 ≤ j:= by clear*-hj;omega
 have f6:0 ≤ p+-4*j+(3)*l:= by clear*-hp;omega
 have f7:0 ≤ k+(2)*l:= by clear*-hk;omega
 have f8:0 ≤ o:= by clear*-ho;omega
 have f9:(0 ≤ (2)*c+o+-2*p+-2*h/\0 ≤ (-2)*c+(-o)+(2)*p+(2)*h):= by clear*-hh;omega
 have m:0 ≤ c+(-i)+(8)*l+-8*j:= by clear*-co;omega
 have s:0 ≤ y+(-h)+(1):= by clear*-dy;omega
 have t:0 ≤ (-1)+p+(-v)+-2*r+-7*l+(-n):= by clear*-g;omega
 have u:(0 ≤ o+v+(3)*p+-5*r+-2*b/\0 ≤ (-o)+(-v)+-3*p+(5)*r+(2)*b):= by clear*-bs;omega
 have w:0 ≤ (2)*(b/2)+(1)+(-b):= by clear*-d;omega
 have x:(0 ≤ (2)*(z/2)+(-z)/\0 ≤ (-2)*(z/2)+z):= by clear*-wz;omega
 have A:(0 ≤ n+z+(-y)/\0 ≤ (-n)+(-z)+y):= by clear*-bd;omega
 have B:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-d;omega
 have C:0 ≤ (2)*c+(-k)+-2*o+-3*v\/0 ≤ (2)*c+-2*a+-4*p+(-v)\/0 ≤ (2)*c+-2*a+-2*p+(-o)+-2*r+-2*v:= by clear*-cc;omega
 have D:0 ≤ q:= by clear*-hq wx;omega
 have H:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-fv;omega
 have J:0 ≤ (2)*v+(8)*l+a+(-i)+-8*j:= by clear*-hv;omega
 have M:0 ≤ (max 0 (-(a+2*r))):= by clear*-d;omega
 have N:0 ≤ v+-4*j+(4)*l\/0 ≤ (max 0 (-(a+2*r)))+(-2):= by clear*-fv ev;omega
 have O:0 ≤ l:= by clear*-hi il;omega
 have P:0 ≤ n+(-b)+(1):= by clear*-db;omega
 have Q:0 ≤ n+-2*(b/2):= by clear*-db;omega
 have R:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))):= by clear*-po;omega
 have S:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-t3;omega
 have T:= ajO ((1)+(-(k/2)))
 have U:(0 ≤ (2)*(k/2)+(-k)/\0 ≤ (-2)*(k/2)+k):= by clear*-ek;omega
 have V:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-hq;omega
 have W:0 ≤ q+v+-2*k\/0 ≤ q+v+(-k)+-2*a+-4*r:= by clear*-tk;omega
 have F:= ajO ((1)+(-(o/2)))
 have wa:(0 ≤ (2)*(o/2)+(-o)/\0 ≤ (-2)*(o/2)+o):= by clear*-ww;omega
 have wb:0 ≤ a+(2)*l+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have wc:= ajO ((2)+(-(max 0 (-(a+2*r)))))
 have wd:= ajO ((-2)+(-(v/2)))
 have we:= ajO ((3)+(-(k/2)))
 have wf:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-ev;omega
 have wg:0 ≤ k+o+v+-2*z+(3)*r+-3*p\/0 ≤ k+o+v+-2*a+-2*r+-2*p:= by clear*-zu;omega
 have wh:0 ≤ a:= by clear*-d;omega
 have wi:= ajO ((-3)+(-(b/2)))
 have wj:0 ≤ (1)+(-l):= by clear*-hl;omega
 have wk:0 ≤ k+(4)+-2*(max 0 (-(a+2*r))):= by clear*-e;omega
 have wl:= ajO ((-2)+(-((r+p)/2)))
 have wm:(0 ≤ (2)*((r+p)/2)+(-r)+(-p)/\0 ≤ (-2)*((r+p)/2)+r+p):= by clear*-rp;omega
 have wn:= ajO ((-5)+(-(b/2)))
 have wo:= ajO ((1)+(-(z/2)))
 have wp:= ajO ((-1)+(-r))
 have wq:0 ≤ (2)*o+(2)+(-a):= by clear*-f;omega
 have wr:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-d;omega
 have ws:= ajO ((-3)+(-(v/2)))
 have wt:= ajO ((4)+(-a))
 have wu:= ajO ((-4)+(-r))
 have wv:= ajO ((-4)+(-(v/2)))
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf l) (.leaf (z/2))) (.branch 3 (.leaf (b/2)) (.branch 4 (.leaf v) (.leaf k)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf r) (.leaf q))) (.branch 9 (.leaf p) (.branch 10 (.leaf i) (.leaf j))))) (.branch 17 (.branch 14 (.branch 12 (.leaf c) (.branch 13 (.leaf h) (.leaf y))) (.branch 15 (.leaf n) (.branch 16 (.leaf b) (.leaf z)))) (.branch 20 (.branch 18 (.leaf (max 0 (-(a+2*r)))) (.branch 19 (.leaf a) (.leaf (k/2)))) (.branch 21 (.leaf (o/2)) (.branch 22 (.leaf (v/2)) (.leaf ((r+p)/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨m,s⟩,⟨t,u⟩⟩⟩⟩,⟨⟨⟨w,⟨x,A⟩⟩,⟨⟨B,C⟩,⟨D,H⟩⟩⟩,⟨⟨J,⟨M,N⟩⟩,⟨⟨O,P⟩,⟨Q,R⟩⟩⟩⟩⟩,⟨⟨⟨⟨S,⟨T,U⟩⟩,⟨⟨V,W⟩,⟨F,wa⟩⟩⟩,⟨⟨wb,⟨wc,wd⟩⟩,⟨⟨we,wf⟩,⟨wg,wh⟩⟩⟩⟩,⟨⟨⟨wi,⟨wj,wk⟩⟩,⟨⟨wl,wm⟩,⟨wn,wo⟩⟩⟩,⟨⟨wp,⟨wq,wr⟩⟩,⟨⟨ws,wt⟩,⟨wu,wv⟩⟩⟩⟩⟩⟩
end fPC

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

namespace fPD
open tW
private lemma ajO (a:ℤ):0≤a\/0≤ -a-1:=by omega
private def VS:Lean.RArray jE:= (sI 45 (sI 22 (sI 11 (sI 5 (sI 2 (sI 1 (CA (Db (lN Wy) (lN (jB Wq (mB (-1)))))) (CA (Db (lN (jB (mB 1) Wi)) (_qp (lN (jB Wz (mB (-2)))) (lN (jB (jB Wp (kG (-2) 3)) Wi)))))) (sI 3 (CA (Db (lN (jB (jB Wc (kG (-4) 5)) (kG 4 0))) (lN (jB Wz (mB (-2)))))) (sI 4 (CA (Db (lN Wm) (lN (jB Wf (mB (-1)))))) (CA (Db (lN (jB (mB (-1)) WD)) (lN (SE (GZ (jB (mB (-1)) WD)) (mB 1)))))))) (sI 8 (sI 6 (CA (Db (lN (jB (mB (-1)) WM)) (lN (SE (GZ (jB (mB (-1)) WM)) (mB 1))))) (sI 7 (CA (Db (lN (jB (jB (jB (jB (jB (kG 2 9) Wb) Wd) Wh) (kG (-3) 3)) (kG 3 6))) (lN (jB (jB (jB (kG 2 9) (kG (-2) 2)) (kG (-5) 3)) Wf)))) (CA (Db (lN Wi) (lN (jB (jB Wp (kG (-2) 3)) Wi)))))) (sI 9 (CA (Db (lN (jB (jB (jB We (kG 2 3)) Wh) Wa)) (lN (jB (jB (jB (jB We (kG 2 3)) WF) (kG (-2) 6)) (kG 2 10))))) (sI 10 (UA (jB Wq Wl)) (UA Wk))))) (sI 16 (sI 13 (sI 12 (UA (jB (jB Wz Wx) (kG 2 3))) (UA (jB (jB (jB Wc Wz) (kG (-4) 5)) (kG 4 0)))) (sI 14 (UA (jB (jB (kG 2 11) (mB 2)) Wp)) (sI 15 (CA (_qp (lN (jB (jB (jB (kG 2 14) We) (kG (-2) 6)) (kG (-2) 15))) (lN (jB (jB (jB (kG (-2) 14) Wd) (kG 2 6)) (kG 2 15))))) (UA (jB (jB (jB WJ Wl) (kG 8 0)) (kG (-8) 5)))))) (sI 19 (sI 17 (UA (jB (jB WA Ws) (mB 1))) (sI 18 (UA (jB (jB (jB (jB (jB (jB (jB (jB (mB (-1)) (kG (-6) 6)) Wh) (kG 3 3)) (kG 2 13)) (kG (-25) 0)) (kG 17 5)) WG) (kG (-3) 7))) (UA (jB (jB WB Wg) (mB 1))))) (sI 20 (UA (jB (jB (kG 2 8) (mB 1)) Wg)) (sI 21 (CA (Db (lN (jB (jB (jB (kG 2 14) Wb) (kG (-2) 11)) (kG (-3) 4))) (Db (lN (jB (jB (jB (kG 2 14) (kG (-2) 2)) (kG (-4) 6)) Wh)) (lN (jB (jB (jB (jB (jB (kG 2 14) (kG (-2) 2)) (kG (-2) 6)) Wd) (kG (-2) 3)) (kG (-2) 4)))))) (CA (Db (lN (jB (jB WE Wc) (kG (-2) 10))) (lN (jB (jB (jB (jB WE Wc) Wb) (kG (-2) 2)) (kG (-4) 3)))))))))) (sI 33 (sI 27 (sI 24 (sI 23 (UA (jB (jB Wf (kG (-4) 5)) (kG 3 0))) (UA WE)) (sI 25 (UA Wx) (sI 26 (UA Wq) (UA We)))) (sI 30 (sI 28 (CA (Db (lN (jB (jB (jB WE (kG 2 6)) Wb) Wh)) (lN (jB (jB (jB (jB WE (kG 2 6)) (kG (-2) 10)) Wd) (kG (-2) 3))))) (sI 29 (CA (Db (lN (jB (jB (jB (jB (kG 2 2) (kG 4 3)) WF) Wh) Wa)) (lN (jB (jB (kG 2 2) (kG 4 3)) Wb)))) (CA (Db (lN (jB Wx (kG 2 3))) (lN (jB (jB (mB (-1)) Wp) (kG (-2) 3))))))) (sI 31 (UA Wz) (sI 32 (UA (jB Wa (kG 2 0))) (UA (jB WB (kG (-2) 8))))))) (sI 39 (sI 36 (sI 34 (CA (Db (lN (jB (mB (-1)) WH)) (lN (SE (GZ (jB (mB (-1)) WH)) (mB 1))))) (sI 35 (UA Wj) (UA (jB (jB (kG 2 17) (mB 1)) Ws)))) (sI 37 (CA (Db (lN Wt) (lN (SE (GZ Wt) (mB 1))))) (sI 38 (UA (jB WA (kG (-2) 17))) (CA (Db (lN Wo) (lN (SE (GZ Wo) (mB 1)))))))) (sI 42 (sI 40 (CA (_qp (lN (jB (jB (kG 2 18) Wt) Wm)) (lN (jB (jB (kG (-2) 18) Wr) Wf)))) (sI 41 (UA (jB (jB (jB (jB (kG 2 4) (kG 8 0)) Wx) Wl) (kG (-8) 5))) (CA (Db (lN (jB (jB (jB (jB (jB Wa We) Wc) (kG (-2) 9)) (kG 3 3)) (kG (-3) 6))) (lN (jB (jB (jB (jB (jB Wa We) Wc) (kG (-2) 2)) (kG (-2) 3)) (kG (-2) 6))))))) (sI 43 (CA (Db (lN (jB (jB (jB Wc Wb) Wd) (kG (-2) 3))) (lN (jB (jB (jB Wc Wa) WF) (kG (-2) 6))))) (sI 44 (CA (Db (lN Wu) (lN (SE (GZ Wu) (mB 1))))) (CA (Db (lN (jB (jB (jB (jB WA Wr) Wf) WL) (mB 1))) (lN (jB (jB (jB (jB WA Wr) (kG (-2) 6)) Wp) (mB 1))))))))))) (sI 68 (sI 56 (sI 50 (sI 47 (sI 46 (CA (_qp (lN (jB (jB (jB (kG 2 14) (kG 2 6)) Wh) (kG (-2) 19))) (lN (jB (jB (jB (kG (-2) 14) (kG (-2) 6)) Wc) (kG 2 19))))) (UA (jB (jB Wx (kG 2 0)) (kG (-2) 1)))) (sI 48 (CA (Db (lN WC) (lN (SE (GZ WC) (mB 1))))) (sI 49 (UA (jB (jB (kG 2 20) (mB 1)) WL)) (CA (Db (lN (jB (jB (jB WA Wr) Wf) (kG (-2) 20))) (lN (jB (jB (jB WA Wr) Wm) (kG (-2) 21)))))))) (sI 53 (sI 51 (UA (jB (jB (jB (kG 2 21) (mB 1)) Wp) Wm)) (sI 52 (CA (Db (lN (jB (mB 1) Wi)) (lN (jB (jB (jB (jB (kG 4 11) (kG 4 3)) (mB 7)) WF) Wi)))) (UA (jB (jB (mB 1) WE) Wi)))) (sI 54 (CA (Db (lN (jB (jB (jB (jB (jB (kG 2 2) (kG 2 3)) (kG 2 6)) Wb) Wd) Wh)) (_qp (lN (jB (jB (jB (kG 2 2) (kG 5 3)) Wm) (kG (-2) 9))) (lN (jB (jB (jB (kG (-2) 2) (kG (-5) 3)) Wf) (kG 2 9)))))) (sI 55 (CA (Db (lN (jB (mB 5) Wp)) (lN (SE (GZ (jB (mB 5) Wp)) (mB 1))))) (CA (Db (lN (jB (mB (-4)) Wt)) (lN (SE (GZ (jB (mB (-4)) Wt)) (mB 1))))))))) (sI 62 (sI 59 (sI 57 (CA (Db (lN (jB (mB 1) WW)) (lN (SE (GZ (jB (mB 1) WW)) (mB 1))))) (sI 58 (CA (_qp (lN (jB (kG 2 22) Wb)) (lN (jB (kG (-2) 22) Wa)))) (CA (Db (lN (jB (mB 2) Wd)) (lN (SE (GZ (jB (mB 2) Wd)) (mB 1))))))) (sI 60 (CA (Db (lN (jB (mB 1) WP)) (lN (SE (GZ (jB (mB 1) WP)) (mB 1))))) (sI 61 (CA (_qp (lN (jB (kG 2 23) Wd)) (lN (jB (kG (-2) 23) We)))) (CA (Db (lN (jB (mB (-2)) WT)) (lN (SE (GZ (jB (mB (-2)) WT)) (mB 1)))))))) (sI 65 (sI 63 (CA (_qp (lN (jB (kG 2 24) Wh)) (lN (jB (kG (-2) 24) Wc)))) (sI 64 (CA (Db (lN (jB (mB 2) Wi)) (lN (SE (GZ (jB (mB 2) Wi)) (mB 1))))) (CA (Db (lN (jB (mB (-2)) Wo)) (lN (SE (GZ (jB (mB (-2)) Wo)) (mB 1))))))) (sI 66 (CA (Db (lN (jB (mB 3) WW)) (lN (SE (GZ (jB (mB 3) WW)) (mB 1))))) (sI 67 (CA (Db (lN (jB (mB 4) Wi)) (lN (SE (GZ (jB (mB 4) Wi)) (mB 1))))) (CA (Db (lN (jB (mB 6) Wd)) (lN (SE (GZ (jB (mB 6) Wd)) (mB 1)))))))))) (sI 79 (sI 73 (sI 70 (sI 69 (CA (Db (lN (jB (mB 3) WP)) (lN (SE (GZ (jB (mB 3) WP)) (mB 1))))) (CA (Db (lN (jB (mB 1) WC)) (lN (SE (GZ (jB (mB 1) WC)) (mB 1)))))) (sI 71 (CA (Db (lN (jB (mB (-3)) WT)) (lN (SE (GZ (jB (mB (-3)) WT)) (mB 1))))) (sI 72 (CA (Db (_qp (lN (jB (jB (kG 2 10) WF) Wh)) (lN (jB (jB (kG (-2) 10) WE) Wc))) (Db (_qp (lN (jB (jB (kG 2 2) (kG 4 3)) Wb)) (lN (jB (jB (kG (-2) 2) (kG (-4) 3)) Wa))) (_qp (lN (jB (jB (jB (jB (kG 2 2) (kG 4 3)) WF) Wh) Wa)) (lN (jB (jB (jB (jB (kG (-2) 2) (kG (-4) 3)) WE) Wc) Wb)))))) (CA (Db (lN (jB (jB (jB Wf (kG 3 0)) (kG (-4) 5)) (mB (-1)))) (_qp (lN (jB (jB (kG 4 5) Wm) (kG (-3) 0))) (lN (jB (jB (kG (-4) 5) Wf) (kG 3 0))))))))) (sI 76 (sI 74 (UA (jB (mB 1) Wy)) (sI 75 (CA (Db (lN (jB (mB (-4)) WC)) (lN (SE (GZ (jB (mB (-4)) WC)) (mB 1))))) (CA (Db (lN (jB (mB (-5)) WC)) (lN (SE (GZ (jB (mB (-5)) WC)) (mB 1))))))) (sI 77 (CA (Db (lN (jB (mB (-3)) WH)) (lN (SE (GZ (jB (mB (-3)) WH)) (mB 1))))) (sI 78 (UA (jB WR (kG (-2) 20))) (CA (Db (lN (jB (mB (-1)) Wt)) (lN (SE (GZ (jB (mB (-1)) Wt)) (mB 1))))))))) (sI 85 (sI 82 (sI 80 (CA (Db (lN Wg) (lN (SE (GZ Wg) (mB 1))))) (sI 81 (CA (Db (lN Wl) (lN (jB Wj (mB (-1)))))) (CA (Db (lN Wp) (lN (SE (GZ Wp) (mB 1))))))) (sI 83 (UA (jB (jB Wa (mB 4)) (kG (-2) 1))) (sI 84 (CA (Db (lN (jB (mB 3) Wd)) (lN (SE (GZ (jB (mB 3) Wd)) (mB 1))))) (CA (Db (lN (jB (mB 3) Wi)) (lN (SE (GZ (jB (mB 3) Wi)) (mB 1)))))))) (sI 88 (sI 86 (CA (Db (lN (jB (mB (-4)) WT)) (lN (SE (GZ (jB (mB (-4)) WT)) (mB 1))))) (sI 87 (CA (Db (lN (jB (mB (-7)) Wt)) (lN (SE (GZ (jB (mB (-7)) Wt)) (mB 1))))) (CA (Db (lN (jB (mB 5) Wi)) (lN (SE (GZ (jB (mB 5) Wi)) (mB 1))))))) (sI 89 (CA (Db (lN (jB (mB (-4)) Wo)) (lN (SE (GZ (jB (mB (-4)) Wo)) (mB 1))))) (sI 90 (CA (Db (lN (jB (mB 7) Wd)) (lN (SE (GZ (jB (mB 7) Wd)) (mB 1))))) (CA (Db (lN (jB (mB (-3)) WC)) (lN (SE (GZ (jB (mB (-3)) WC)) (mB 1))))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 aBI c VS 0x2c0c08580828404a0c482c1a0c382ca60c22449800921854108f140454640418086c444260aa2c3614181450105b8011509404842c664022802a8024184e1c08080e04a80c0e249e4c9a8060805f805e805d805c0c03805b0c66805a80598058003280578056484c2c10283880558054805328a434a0805280518050804f804e804d804c4058804b804a80498048184f086480470838804680458005804430368043040e8042288f8025804124243c203828085c001280200c108040803f40620c6e803e8021803d803c803b8018803a803980383068081680198037800a8036302e8035803480098014803328548032105080318030802f0c3a802e081a800f802d802c802b0c0c4c600c4e283e043c802980288027385b381d141480265096181d80132c28800c0c160c540416381e180c102a0c9c3450802380220c4f2c1d800e801f1018801e107c801d28363412801c0404801b344480040402607a8012142c1022800b800108030466182c801a145680030000801780108016608c0830801510041c241054107d800680024880800d085018062c3480078008083a8000 0x282a024cc16b81e00000d07d0059c41010770165a099c2500000b0d4049a83f000000000a0a989100000217460bc0590282ae07c201b069000004014402283900000318d2069c250507e601c627883900000601ca0a90050605e5054000900500000000141c980700000201141c983700001008de10ac35000005054c168831000009034e12942d000000005a09ac35000005054802b82900000802d21380910200a3045a099c25000000000202a8a5000000000402405900001008e831cc61058d6d04d2069c250481a7094a2b9005000000001a0994570189ea0452069c25000000000a1690050000000002078817000001015834a8a500000d04d0059c4100002d04d61aa83f0282a4014608980d0507260dd2069c250703e9034e12902300000802d2139c2500000802d21388390300e505400090050006650b5a099c250000250b5a099c2500000c0bd61a9807000000000c06942d0586ed04d2069c25000000015a099c250282a0004c1684050000030452069c2500000b0d4000a83f00066117460bc0590200b008de10b81f0000000008069415000000001834a83900000201141c98070000000002018c17000000000627a81108932f11e010ac35000005054000901900000000042e8c040282a024cc16907d000000000049a83f000009034e129023000000000049b41300000708d212ac0d000000000201b069000000000a2b900500001008de10b81e040167104a0a982d0000000012361c250000181ec000b41300001008e62cb81f000012134019b413000000001817ac35000000000000a83f000000000201881700000802d2138c1108933012c000b41300000000224cbc47000005054000982d000000000202b06900000000224cc04b00000000161aa83f000005054049982d00000d04d2069c2500001008de10b829000000000a0a9005000000000019b4130000000010059c41000000000a0a809300001008e62cb85c00001008de10b81f000000000a0a982d000000000a0a8001000000001a099c25000000001005a427000000000000b413000000002011bc210000000012069c25
  (pS 0 (pS 1 (pS 2 (pS 3 (pC 18278 12 0x1b9fc66b4f6c07133a8c2cc7b9fc66a1aa62e14094a2c3cc7ede16c990b61660cdcfe335c0e9cf6ce470b2373f8dd4593a1428e3b8784458522996211cc2c96290c737928547d358b703229d2ec238132a4a796e8cb34e75358b3160e5bcd485476e9661b29a69a63e9e69c2a3298cc5b86c659a73a9ac598cb79a80a8edd2cc346d8334d35e4c15184d653198f70659a73a9ac598cb79a80a8edd2cc36534d34c7d3cd3854653198b70d88196211cc2c96290c73714374d62dc0c8a74bb08e04ca929e5ba9729b603e5907c730702ac90c3986ca69a6b9061dc063316e1b4b94db01f2c83e3a0539218730d1b60cd34d719304d713198f30d94d34d720c3b80c662db3820a0cb108e6164b148639b8a1ba6b1661b2886730ad9c0c8a74bb08e04ca929e5ba503df0df7298cb10f922bc4d32d2b31df2331f258160dc86faf26cb6c2a316122992ecc50a5494e2319d32b8482635988952b5563b9354ea4b148639b8a1ba6b16122992ecc50a5494e2319d32b8482635988952b5563b9354e944960583721beb8d16d84ee2c245325db8a969c2778ce8e6570904c6b3112a56aac7726a9d287061b284a6980b493870b7118cf3db0c9868db0e8c05a4a0385b88c679e40257b992ede4b9661d2a38ccc7518cf5c24131acc44a95aab1dc9aa095ee64bb7152cac3a604cc7618cf5c24131acc44a95aab1dc9aa5012bdcc976e2e59874c1998ea319eb8482635988952b5563b9354a065592b98abaa36c3a3016b0e16e2319e7901c30508) (pC 22374 11 0x28042b7d3d393268c28ea564a9299d680234242770ea0ada338c89b78686618fad60d49b1d25e09605fa80ca09dc39a92691886f3f5d29d3734d4c59a9269189621bcfd74a84dcc3903524c7525d44bd78989469dad4309dc5a8429267b4ceb5443ccbe8eb969a984ee2d5812af4b3dcb6fa3ae4b6e696984efd89901ed58354017ea01d72b2ab89dc5aa515860ea564a9299d680234242770e4d8ea564bc10cc709dc38c1d4ac952533ad00468484ee1d095f28e92f0433202770e30828042b7d3d393268c29a86e9491f8e47f9d2a55b479231415b46719136f0d0cc31e421a3a92eb52e1808c51461c610aa1405b3218a30e421b0b800e90450518718a1415b46719136f0d0cc31e6a1aa1d6ec3ba0e63427f0a2e93e97b9a86a4741cc664fc28b178a97bf6cc619c2e34725252518c62ef0c504339b66aa45bc3908f6ae9e1bee5396f001d330770e3086736cd548b787219ad9b5522de1c610219cdb35522de1c931d5ce7b7546df5e5ab4c6a61518b184339b66aa45bc3cc63dab1b6acd7001d22baa3119ac58c504339b66aa45bc3909278da460218a30e31410ce6d9aa916f0e4335b36aa45bc38c2039415b46719136f0d0cc31e4249e3691808d59ca30e4335b36aa45bc39018a0ada338c89b78686618f2124f1b48c04fae9509b98718a0ada338c89b78686618f219ad9b5522de1c61050a0ada338c89b78686618f2124f1b48c0431461c866b66d548b78720314389962b54)) (pC 4369 1 0x2c8485)) (pS 2 (pC 18198 7 0x196925a338c3c8ebb1a6cb65366de467d1941b9e4ee2d438da4e8b258930736b984ee3c64ac52754f331813966c2a31ea1ca93a2f4c8bff670e6d7336c2772632475d8ea9e6e813b361d43952745e9917fece1cdae66d84ee4c62891d763aa7998da9cb9b49dc5c8ebd5caec653d4eb926d84ee2c6286c521217338) (pS 3 (pC 22647 17 0xf19688718714ea37d3920546150767e473217acda4a316b029bb6eb23fb12628d6112c5a0ecfc8e642f59b49462d60310767e473717acda4771683b3f239b8bd66d23b8b0c2814ea37d3920546145376dd647f624c51ac2258b0c41d9f91cc85eb36928c5a0ecfc8e642f59b49462c3160a0e0a4282b33c65a21c61c53a8df4e481518514ddb7591fd893146b08962c311556650bf72d30e30f7399a67c5d6a06c2d27290a861c14d6999a675ad3674f44abb5619b0e0b2a36b02b9eb5a5d3d12aed5866c3c63122dcb7799d6a06db22d29186922c5a2d22be4cf64ada362f9994722d2b4916512c5b122de23d22bf6dcb6e8a8ade7b333ad60a30f15789d70f88f30b108b682ea2a73ea6d60d70dd93670755b0cd87868445b417c96d15e0cab53972d48e30f04f452141598d69bd85fbd6b4ba916e9d2128c3c150ab22a9998e3c0fbc2d9320b61600fbdec2ff8c2f0adcd9670ea2b74eb22baac66ea73eac921b759430e52141599d1face1d054e5f64b4a38c3b80a751b0b49ce8982a184a316508a6b4b6f7c1d6b493f6d5666c3aed1b59c1d6b493f6d5466c3bd4150ab22a9998e3c0fbc2d9320b61600fbdee945485d856e6c290a0acc5083b3f2e590bd66d2518b41d9f972c85eb36928c58620ecfcb9642f59b49462d0767e5cb217acda4a316185083b3f2e590bd66d2518b41d9f972c85eb36928c58614148505666a583836) (pC 22374 5 0x1e32d11c61d4b33dd46fa7a7270d18514ddb7591fd89314d61258b18a0ad84f4e3286df50e93cd726854b2eb3b7d955bd7fb12c2e6c3948505cc32c38)))) (pS 1 (pS 2 (pS 3 (pS 8 (pS 6 (pS 29 (pC 22647 12 0xb9c098500793d63f89f6128c359344dc6a5e4451461c331942ec32148e15fb7cd5465bc229e4331e898160de39334870110128c3c82c052a1974c09850072231f8c308ee3d74375646e74f4c589da875a477168b1a1ae2db526224ed21dc38663285d864291c2a266da164114a5187580a7a542832c5cdf467a87d72028b5229e7f835c6a54b2b48f693baadc06a9ded49824587980cc650bb0c8523857edf355196f08a790cc7a877ab1a4615095f2d66dd877419d247a954d84b940b06dc3c0075d3a15a6530ade2d8b3bed85770b8d1c94948a30c62e515a11a8acf8cd90e28c3c0482c052a14416258e9c03c9c25186b17058963a700e38c308ee2ca20b02c1b58e9c039011dc3944743c4db170a722ea5a833a02ba4d71d8cd03162da8a2f46367a9c518786eda602428f23cb0a04848b0e502dd7701b23ff4650ee1f755b80d53bda93048b0ea851310d0e35c79d2611c2c376d3b2f9d261161e6200331942ec32148e15fb7cd5465bc229e4331e89eab3e789047286128c5c82c0663285d864291c2a266da164114a5187582819e6d1b9d01f7e4d34c8aaa61dc2298f0cc650bb0c8523850cc650b171681a69ca470afdbe6aa32de114f2198fcee44d9643f06c5ce45d4b50679ac7a159ee3b2ade0310c7e77db0aee171a39292914618c5ca4235159f19b21c51878090625854280a8e) (pC 22391 9 0x46480ff25125afe686c381a824796844daec46d5ec45bcd69ef041f034862614594663e608b0a45191136be598470265494f2c2823ce3dd8834a96bb5462706db91167ac06cc5d6ba3b3e5606f56438d9ecee3e61fb7cf23fcd24ad51cb1c74a28a12be5d567cf1c8ff349515461781b20fdbe6aa35bc253c8cc7a12be5acdbb0ee833a48f52a9b20fdbe6aa35bc253c8cc7e77a46e7442ba9e4709d8f42b01e5bf99fca4bf657842bd619e8833f26d45e8459dac32b6fd687292f4e53060319a47e940d878a11c0a091c2c048312c0560f6a88c7421a4ba58b5749461f07b54463a10d25d2c490eaca3165183da01f34434c518728966a)) (pC 14183 6 0x17180621875cc627d71ea9dd8834e9d76d1896af5c6e203e27266d185f1b622419c9547184854f22fa82058c561a5162fd416268a50fd968c4bd1d0b6a28bd18d9ea728c3c252ae180c261db90909dc3c2570b18c85b0b002da2d35195118a39d430f3851baadc06c37a220396869458b2898)) (pS 42 (pC 5991 7 0x783703a54a960276a3da4916148be36c4483392a8e3090a0816d4517a31b3d4e518798f06e074a952c04ed47b4922c2917c6d8890672551c61214102dd770dfae13b30ee1e60a3b344dc6a5c54cac7717baadc06a9ded49828b0f3032233a598470265494f2c28a3c1ae352a595a8f6922da8a2f46367a9ca30f301223325998a14a929c4633a6570904c6b3112a56aac77265415e0d71a952cad47b4916ebb86fd709d98770f301223325998a14a929c4633a6570904c6b3112a56aac7726541451e0d71a952cad47b49dd56e0354ef6a4c14587980911992ccc50a5494e2319d32b8482635988952b5563b932a0a280c) (pS 7 (pC 14455 7 0x1718062185ae3189f5c7aa77620d3a5aed51896af5c6e203e27266a8c2f8db1120ce4a51c612153c8bea0816314c349162fd416268a50becaa312f4742da8a2f46367a9c518784a55c30184c3b721211dc3c2570b18c82d858016d169a8ca88c28e72861e70a3755b80d86f444072a86922c5944c5caf7cda1f4c6aaa713ed23bc4432705af6b1d1d40f2709461ac5c16bdac7475038e30c23b8b2882c0b5ceb563a3a81c908ee1ca23a1e26f10b09ae6747e922c318f828619f37d1c282917a1ecd735c51bd646844bd3988007d2bdf1681aa6ea811c2b76b9d6a072f4f94db81beb63daeb1fc9ac26471a1583000fa50354f8711c2e0f6c003e940ecbd2d022c3cb0f61209ae6063a6ba74284c7e5bd2598f0a62808e0c) (pC 22631 10 0x2ed254041688f35028c3aef2d255ab05a23cd48a30f38bba01f520ed11e68f729a86da4a31670bbaa5807c4c65360e5bcd58d389462d77403ea41da23cd6548e349462ce0d9749bb0867a630477b4b0c950111dc2aeb8da54c4453b4203b8719119d2cc238132a453cb0a9c5d86c1b058c8384770e74ba4dd8433d31823bda586142ee807d483b4479a3da8a3a923db44316ba4dd8433d31823bda5861422c150a0206d15d4cc8591348ee2e1226f10b099b86fb485438477b4f0c86871ae3ce9311c2c376d3b2f9d261161e60644674b308e04ca914f2c64448a5cb3314295229c4619d32b8605403d4a8088ee17ce32a7222a8c2eeda765ca9c88c150c3cc4e2ec360db4d8c8384770e8b8a258888fc3bd2ec360db4d8c8384770e8b8a25888570af4bb0d836d36320e11dc3a289636d615700cc54c3bd15472ec360db4d8c8384770e8b056db591fc0786eb70d254c3a2b6ac601c187a44d2681592962e01ea38ebce3dd8834a9d76d189f5058986943af5a31275836dee9177a2a51ee45aece1bad6130e922e93e6033a604d5f4354f84ed8fd245843b1f836dee9177a2a51ee45aece1bad6130e922e93e61173c147fd0d53315ab09162d031f051fccd5fb37a378107cdb2d412cc2458b988e8ac9bc995e1bec543b547725019891dc3f9c654e786fb328c2e0db7ba45de8a947b916bb386eb584c3a48ba4f989c1eee71836dc56458a8bf0dd662e5ae86a3f0ee2c7bb9c60db715a0545c6d5c062e5aec0c7e11dc5d150470660f6c14593a122c0786eb70f4b88da1dc3e0f6c003e68d97d311a43b8780966a19119d2cc238132a453cb0911992ccc50a548a7118674cae12098d662254ad2ac3b932a0c0a52)))) (pC 22294 5 0x24a3da143cef820e2389a434330c5c893b110cc509dc3c1735886f2c29f61518b2089e94c5f89888a76850c27716a2449d88866284ee1d135087c9e4602a1d0a336389dc5a27a5317e2430546218bb04140c)) (pC 4369 1 0x2c8485)) (pS 2 (pC 5910 7 0x2b6925a338c3c69d7ab95d89e6f27ca8c3c6d8a4ea9e6630272cd85463db2871b49d164b1260e6d7309dc78c8d3af572bb13cdc7c9dc3c69d763aa79ba04ecd876ca1c6d274592c49839b5cc2771e314469d7ab95d89e6e3e4ee1e34ebb1d53ccc6d4e5cda4ee2db2871b49d164b1260e6d7309dc78c50e0a4242e6) (pS 3 (pS 28 (pS 20 (pC 14439 8 0x5ae9bc6df051ca13722a71a47716b5d3786ae5ad9281c94e48b796a85214159816cb31df1681b27220491349162c1715bb91a0d94c1b573e51f36301506d1d8a9ec881d3d1b55859b08962c17ab4da36b3c5d3d1a58ced5836e69b2b362c1758acf174f4694ab12ed569a6dacd844b1f4cb5d3786ae5ad9281c94e48b796a9185214159988d85376d84ab8cc3b893959b09862e4b5d30caaf2b0112928c3c96ba6f1ad9692808901a87928c5aa2c148505660c) (pC 22647 19 0x5aca321c7e8f639426f28eb36928c5ad65190e3ad53cb441bca3acd8db49463d5016cb31dbd6015d4d05cc89e48b1e0b8ac1ace065306d4e7c91f36301506d1d8a9ec88096aa3361c1547144b3ed8615c2a877ab18b6176b1d153487b32de65a81c61f6bc56ee46836530687539e48e36969f572362e20ce1db2d2f6e8daac99b499c6b322c86259762a5a7ed8ad765c03d2d958328e91c61ed36b8af144b60cafa55d9e806789b2aabccab2d21c731b7c9048791012d5666c3c802cac39f6e1b68977994681561e561c03c74de651be93c349509462ec2a15b6bb5e71d8a9ec8809e1a8341a4a317b5a8e28963add8615c2dc90dbb561aef22025aa0349c2cde2e7dc8eb386bb94733158096a90d26166c16a98faeacaab9c1f77994715809e1a4a84a3175140dc0aa38a259f6c30ae1415b4fb0d2e51b0aff0c034059e55896ea605ead368dacf1252c66b54ec66ec05a2328c5aa462c1b1485056678e64b4638c3950a6edb0957198771272b36130c5a0dc96a5abe3fb4d223acdc549463d06e705ae590dd66e2a4a31ed4f1cc968c71872a92d74de35b2501189c947116c5aa2c148505660c0592cea9963c276fdd8d3d66d66458b05b2cc76f58057534173227922c79b02e2b06b38297f7634364577d991f3417158359c0ca60da9cf923e69b461485056614ddb612ae330ee24e566c2618b290a0acc180b2d2cea99af9ed89fbb1afacd8cca3160b6598eda45753220b991349463cd81758ac1b5f252feec696b3715cd66518f05c5656796d24a54057349462cda30a4282b34a8b25a00ec855c66b6aeaab37928c59485056695189dcd6facd56f595719c4ad2eacde5948505660c6a5828)) (pC 5649 1 0x3c65a27187)) (pC 22374 5 0x78cb44718752ccf751be9e9c9c34615415b09e9c650dbea1d27d83541e551eb2ab7ae2525cda5c62cd726854b2eb3b7d955bd7fb12c2e6c3d8290a0b98638)))))
  h (by decide +kernel)
lemma row {a k p v r i l j o q c h w y z u:ℤ}
 (b:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (f:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (w7:q%2=0) (w6:o%2=0) (d:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (e:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (w8:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (jw:2*w=2*c+2*p-v)
 (cv:w-w%2≤y+r+p\/2*p+(a+p-(a+p)%2)≤y+r+p)
 (dd:z-z%2≤u):
 0≤6*p+v-3*r-2*i+25*l-17*j+y+3*u:=by
 by_contra! g
 have f0:0 ≤ (-l)\/0 ≤ l+(-1):= by clear*-f il;omega
 have f1:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/(0 ≤ (max 0 (-(a+2*r)))+(-2)/\0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r))))):= by clear*-b;omega
 have f2:0 ≤ v+-4*j+(4)*l\/0 ≤ (max 0 (-(a+2*r)))+(-2):= by clear*-fv ev;omega
 have f3:0 ≤ (-p)\/0 ≤ p+(-1):= by clear*-b;omega
 have f4:= ajO ((-1)+(-u))
 have f5:= ajO ((-1)+(-(z/2)))
 have f6:0 ≤ (2)*z+(-k)+(-o)+(-v)+-3*r+(3)*p\/0 ≤ (2)*z+-2*a+-5*r+p:= by clear*-zz;omega
 have f7:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-b;omega
 have f8:0 ≤ o+(2)*r+(-v)+k\/0 ≤ o+(2)*r+(-q)+-2*p+(2)*k:= by clear*-t1;omega
 have f9:0 ≤ l+(-i):= by clear*-il;omega
 have m:0 ≤ j:= by clear*-hj;omega
 have n:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-b;omega
 have s:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-fv;omega
 have t:0 ≤ (2)*o+(2)+(-a):= by clear*-e;omega
 have x:(0 ≤ (2)*c+o+-2*p+-2*h/\0 ≤ (-2)*c+(-o)+(2)*p+(2)*h):= by clear*-hh;omega
 have A:0 ≤ c+(-i)+(8)*l+-8*j:= by clear*-co;omega
 have B:0 ≤ y+(-h)+(1):= by clear*-dy;omega
 have C:0 ≤ (-1)+-6*p+(-v)+(3)*r+(2)*i+-25*l+(17)*j+(-y)+-3*u:= by clear*-g;omega
 have D:0 ≤ u+(-z)+(1):= by clear*-dd;omega
 have H:0 ≤ (2)*(z/2)+(1)+(-z):= by clear*-b;omega
 have J:0 ≤ (2)*c+(-k)+-2*o+-3*v\/0 ≤ (2)*c+-2*a+-4*p+(-v)\/0 ≤ (2)*c+-2*a+-2*p+(-o)+-2*r+-2*v:= by clear*-cc;omega
 have M:0 ≤ q+v+-2*k\/0 ≤ q+v+(-k)+-2*a+-4*r:= by clear*-tk;omega
 have N:0 ≤ p+-4*j+(3)*l:= by clear*-hp;omega
 have O:0 ≤ q:= by clear*-hq w7;omega
 have P:0 ≤ a:= by clear*-b;omega
 have Q:0 ≤ l:= by clear*-f il;omega
 have R:0 ≤ o:= by clear*-ho;omega
 have S:0 ≤ q+(2)*p+(-k)+(-v)\/0 ≤ q+(2)*p+-2*k+(-o)+-2*r:= by clear*-t2;omega
 have T:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-t3;omega
 have U:0 ≤ a+(2)*r\/0 ≤ (-1)+(-a)+-2*r:= by clear*-b;omega
 have V:0 ≤ (max 0 (-(a+2*r))):= by clear*-b;omega
 have W:0 ≤ k+(2)*l:= by clear*-hk;omega
 have F:0 ≤ u+-2*(z/2):= by clear*-dd;omega
 have wa:= ajO ((-1)+(-(h/2)))
 have wb:0 ≤ i:= by clear*-f;omega
 have wc:0 ≤ (2)*(h/2)+(1)+(-h):= by clear*-b;omega
 have wd:= ajO ((-r))
 have we:0 ≤ y+-2*(h/2):= by clear*-dy;omega
 have wf:= ajO ((-((r+p)/2)))
 have wg:(0 ≤ (2)*((r+p)/2)+(-r)+(-p)/\0 ≤ (-2)*((r+p)/2)+r+p):= by clear*-rp;omega
 have wh:0 ≤ (2)*v+(8)*l+a+(-i)+-8*j:= by clear*-hv;omega
 have wi:0 ≤ k+o+v+-2*z+(3)*r+-3*p\/0 ≤ k+o+v+-2*a+-2*r+-2*p:= by clear*-zu;omega
 have wj:0 ≤ v+(-k)+(-o)+-2*r\/0 ≤ v+k+(-q)+-2*p:= by clear*-tv;omega
 have wk:= ajO ((-j))
 have wl:0 ≤ y+r+p+(-w)+(1)\/0 ≤ y+r+-2*p+(-a)+(1):= by clear*-cv;omega
 have wm:(0 ≤ (2)*c+(2)*p+(-v)+-2*w/\0 ≤ (-2)*c+-2*p+v+(2)*w):= by clear*-jw;omega
 have wn:0 ≤ a+(2)*l+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have wo:= ajO ((-(w/2)))
 have wp:0 ≤ (2)*(w/2)+(1)+(-w):= by clear*-b;omega
 have wq:0 ≤ y+r+p+-2*(w/2)\/0 ≤ y+r+(-p)+-2*((a+p)/2):= by clear*-cv;omega
 have wr:0 ≤ (2)*((a+p)/2)+(1)+(-a)+(-p):= by clear*-b;omega
 have ws:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))):= by clear*-po;omega
 have wt:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-hq;omega
 have wu:0 ≤ (2)*a+(2)*r+(2)*p+(-k)+(-o)+(-v)\/(0 ≤ (2)*a+(5)*r+(-p)+-2*z/\0 ≤ (-2)*a+-5*r+p+(2)*z):= by clear*-zz zu zv;omega
 have wv:= ajO ((5)+(-a))
 have ww:= ajO ((-4)+(-r))
 have wx:= ajO ((1)+(-(k/2)))
 have wy:(0 ≤ (2)*(k/2)+(-k)/\0 ≤ (-2)*(k/2)+k):= by clear*-ek;omega
 have wz:= ajO ((2)+(-o))
 have wA:= ajO ((1)+(-(o/2)))
 have wB:(0 ≤ (2)*(o/2)+(-o)/\0 ≤ (-2)*(o/2)+o):= by clear*-w6;omega
 have wC:= ajO ((-2)+(-(v/2)))
 have wD:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-ev;omega
 have wE:= ajO ((2)+(-(max 0 (-(a+2*r)))))
 have wF:= ajO ((-2)+(-((r+p)/2)))
 have wG:= ajO ((3)+(-(k/2)))
 have wH:= ajO ((4)+(-(max 0 (-(a+2*r)))))
 have wI:= ajO ((6)+(-o))
 have wJ:= ajO ((3)+(-(o/2)))
 have wK:= ajO ((1)+(-(w/2)))
 have wL:= ajO ((-3)+(-(v/2)))
 have wM:(0 ≤ (2)*k+(-q)+(-v)/\0 ≤ (-2)*k+q+v)\/(0 ≤ (2)*a+(4)*r+(-k)/\0 ≤ (-2)*a+-4*r+k)\/(0 ≤ (2)*a+(4)*r+(-q)+(-v)+k/\0 ≤ (-2)*a+-4*r+q+v+(-k)):= by clear*-tk t3 w8;omega
 have wN:0 ≤ p+(3)*l+-4*j+(-1)\/(0 ≤ (4)*j+(-p)+-3*l/\0 ≤ (-4)*j+p+(3)*l):= by clear*-hp;omega
 have wO:0 ≤ (1)+(-l):= by clear*-hl;omega
 have wP:= ajO ((-4)+(-(w/2)))
 have wQ:= ajO ((-5)+(-(w/2)))
 have wR:= ajO ((-3)+(-(h/2)))
 have wS:0 ≤ w+-2*(w/2):= by clear*-b;omega
 have wT:= ajO ((-1)+(-r))
 have wU:= ajO ((-z))
 have wV:0 ≤ (-i)\/0 ≤ i+(-1):= by clear*-f;omega
 have wW:= ajO ((-a))
 have wX:0 ≤ k+(4)+-2*(max 0 (-(a+2*r))):= by clear*-d;omega
 have wY:= ajO ((3)+(-o))
 have wZ:= ajO ((3)+(-(max 0 (-(a+2*r)))))
 have w0:= ajO ((-4)+(-(v/2)))
 have w1:= ajO ((-7)+(-r))
 have w2:= ajO ((5)+(-(max 0 (-(a+2*r)))))
 have w3:= ajO ((-4)+(-((r+p)/2)))
 have w4:= ajO ((7)+(-o))
 have w5:= ajO ((-3)+(-(w/2)))
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf l) (.branch 2 (.leaf (max 0 (-(a+2*r)))) (.leaf a))) (.branch 4 (.leaf r) (.branch 5 (.leaf v) (.leaf j)))) (.branch 9 (.branch 7 (.leaf p) (.branch 8 (.leaf u) (.leaf (z/2)))) (.branch 10 (.leaf z) (.branch 11 (.leaf k) (.leaf o))))) (.branch 18 (.branch 15 (.branch 13 (.leaf q) (.branch 14 (.leaf i) (.leaf c))) (.branch 16 (.leaf h) (.branch 17 (.leaf y) (.leaf (h/2))))) (.branch 21 (.branch 19 (.leaf ((r+p)/2)) (.branch 20 (.leaf w) (.leaf (w/2)))) (.branch 23 (.branch 22 (.leaf ((a+p)/2)) (.leaf (k/2))) (.branch 24 (.leaf (o/2)) (.leaf (v/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,m⟩⟩⟩⟩,⟨⟨⟨n,s⟩,⟨t,⟨x,A⟩⟩⟩,⟨⟨B,⟨C,D⟩⟩,⟨H,⟨J,M⟩⟩⟩⟩⟩,⟨⟨⟨⟨N,O⟩,⟨P,⟨Q,R⟩⟩⟩,⟨⟨S,⟨T,U⟩⟩,⟨V,⟨W,F⟩⟩⟩⟩,⟨⟨⟨wa,⟨wb,wc⟩⟩,⟨wd,⟨we,wf⟩⟩⟩,⟨⟨wg,⟨wh,wi⟩⟩,⟨wj,⟨wk,wl⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨wm,wn⟩,⟨wo,⟨wp,wq⟩⟩⟩,⟨⟨wr,⟨ws,wt⟩⟩,⟨wu,⟨wv,ww⟩⟩⟩⟩,⟨⟨⟨wx,⟨wy,wz⟩⟩,⟨wA,⟨wB,wC⟩⟩⟩,⟨⟨wD,⟨wE,wF⟩⟩,⟨wG,⟨wH,wI⟩⟩⟩⟩⟩,⟨⟨⟨⟨wJ,wK⟩,⟨wL,⟨wM,wN⟩⟩⟩,⟨⟨wO,⟨wP,wQ⟩⟩,⟨wR,⟨wS,wT⟩⟩⟩⟩,⟨⟨⟨wU,⟨wV,wW⟩⟩,⟨wX,⟨wY,wZ⟩⟩⟩,⟨⟨w0,⟨w1,w2⟩⟩,⟨w3,⟨w4,w5⟩⟩⟩⟩⟩⟩⟩
end fPD

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900

lemma ikE {a k p v r i l j o z u:ℤ}
 (f:0≤a) (m:-2*l≤k) (d:v%2=0) (t:0≤ l) (n:l≤1) (g:0≤ i) (h:0≤ j)
 (q:4*j-3*l≤p) (s:i+8*j≤2*v+8*l+a) (e:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (w:(r+p)%2=0) (b:a≤2*o+2)
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (c:z-z%2≤u):
 0≤a+4*p-2*r+10*l-j-a%2+2*u/\0≤a+2*p+v-r+9*l-5*j-a%2+u:=by
 lia

lemma in8 (d:Data) {H W:E}
   (p:rationalDerivative (d.R*d.T)=0)
   (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4) (q:H≠0)
   (r:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
   (t:rationalDerivative W≠0):
   8*jO (rationalDerivative W) ≤ jO H-jO d.a-6291456-4*jO d.T ∨
   8*jO (rationalDerivative W) ≤ 15 ∨
   2*jO (rationalDerivative W) ≤ jO d.R+2*jO d.V-3*jO d.P:=by
 have s:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←TA,p,zero_div]
 obtain⟨w,m⟩:=(uh9 _).mp s
 let B:=W+w
 have f:B^2=d.R*d.V^2/d.P^3:=by
  have o:d.k*d.R/d.P=d.R/d.T:=by
   unfold P
   field_simp [d.kn,d.tn]
  unfold B
  rw[add_pow_char _ _ 2,r,o,←m,add_comm (d.R/d.T),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have n:B≠0:=fun z=>div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)
   (by rw[←f,z,zero_pow (by decide)])
 have b:=congrArg jO f
 rw[El n,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
  EU d.rn (pow_ne_zero _ d.vn),El d.vn,El d.pn] at b
 have c:rationalDerivative W=rationalDerivative B+rationalDerivative w:=by
  unfold B;rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases l:rationalDerivative w=0
 ·rw[l,add_zero] at c
  have j:=ujh B (by rwa[←c])
  rw[←c] at j
  clear*-j b;omega
 have g:=d.fUC norm q m.symm l
 by_cases e:rationalDerivative B=0
 ·rw[e,zero_add] at c
  rw[c]
  clear*-g;omega
 have h:=ukm (show rationalDerivative B+rationalDerivative w≠0 by rwa[←c])
 rw[←c] at h
 have j:=ujh B e
 clear*-h j g b;omega

private lemma iIC {a k p v r o q c h z y b n:ℤ}
 (B:0≤a) (x:0≤o) (O:0≤q) (e:a≤2*o+2)
 (A:4≤k) (t:4≤p) (C:8≤2*v+a) (j:4≤v+max 0 (-(a+2*r)))
 (R:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (N:2*h=2*c+o-2*p) (H:8≤c)
 (l:min (o+2*r) (q+2*(p-k))≤v-k) (u:min k (2*a+4*r)≤q+(v-k))
 (w:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (m:2*b=o+v+3*p-5*r) (f:b-b%2≤n) (bd:y=n+z) (g:h-h%2≤y):
 0≤ -p+v+2*r-2+n:=by
 have J:h-1≤y:=by clear*-g;omega
 have s:b-1≤n:=by clear*-f;omega
 by_contra! P
 have d:-p+v+2*r+n≤1:=by clear*-P;omega
 have M:4≤v\/4≤v-a-2*r:=by clear*-j;omega
 rcases M with j|j
 ·rcases min_le_iff.mp l with l|l
  ·linarith only[A,d,m,x,l,s,j,t]
  rcases min_le_iff.mp u with u|u
  ·rcases min_le_iff.mp w with w|w
   ·linarith only[w,bd,d,H,t,J,x,s,l,N,m,A,u]
   linarith only[w,l,x,d,u,s,m,B,A,t]
  linarith only[x,u,j,m,t,d,l,s,B]
 by_cases D:a+2*r< -1
 ·linarith only[e,d,m,s,R D,j,O,C,t]
 have Q:-1≤a+2*r:=le_of_not_gt D
 linarith only[m,j,Q,d,s,e,C,t]

set_option maxHeartbeats 4000000 in
private lemma eu81 {a k p v r i l j o q c h z y b n:ℤ}
 (d:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (wx:q%2=0) (ww:o%2=0) (e:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (f:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (wy:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (wz:z%2=0)
 (bs:2*b=o+v+3*p-5*r) (db:b-b%2≤n) (bd:y=n+z)
 (dj:l=0∨j=0) (jj:j≤1) (hk3:4*j-3*l≤k) (reg:i=1→a=1→v= -4→0≤r)
 (qord:a-a%2≤2*q) (neg:i=1→a+2*r< -1→a+2*r-2≤v):
 0≤a-a%2-3*p+v+5*r-2*i+8*l-8*j+2*n:=by
 by_contra! g
 have e0:a-a%2+o+2*v-2*i+8*l-8*j<2:=by clear*-g bs db;omega
 have LO:o=0∨o=2:=by clear*-ho ww e0 hi hv il hl;omega
 have LV:v=4*j-4*l∨v=4*j-4*l-2:=by clear*-LO ev d f e0 hv hi il hl;omega
 have L0:v=4*j-4*l → i=0 → o=0∧a≤1:=by clear*-d ho e0 ww;omega
 have L1:v=4*j-4*l → i=1 → (o=0∧(a=1∨a=2))∨(o=2∧a=1):=by clear*-LO e0 hv f;omega
 have L2:v=4*j-4*l-2 → o=2∧a=5∧i=1:=by clear*-LO e0 hv f il hl hi;omega
 have s0:l=0∧i=0∨l=1∧j=0∧(i=0∨i=1):=by clear*-hi hl il dj;omega
 have alt:(a≤1∧o=0∧v=4*j∧i=0∧l=0)∨
   (a=0∧o=0∧v= -4∧i=0∧l=1∧j=0)∨
   (a=1∧o=0∧v= -4∧i=0∧l=1∧j=0)∨
   (a=1∧o=0∧v= -4∧i=1∧l=1∧j=0)∨
   (a=1∧o=2∧v= -4∧i=1∧l=1∧j=0)∨
   (a=2∧o=0∧v= -4∧i=1∧l=1∧j=0)∨
   (a=5∧o=2∧v= -6∧i=1∧l=1∧j=0):=by
  rcases LV with V|V
  ·rcases s0 with ⟨ll,ii⟩|⟨ll,jj,ii|ii⟩
   ·left;have q:=L0 V ii;clear*-V ll ii q;omega
   ·right;have q:=L0 V ii;by_cases aa:a=0
    ·left;clear*-V ll jj ii q aa;omega
    ·right;left;clear*-V ll jj ii q aa d;omega
   ·right;right;right;rcases L1 V ii with ⟨oo,aa|aa⟩|⟨oo,aa⟩
    ·left;clear*-V ll jj ii oo aa;omega
    ·right;right;left;clear*-V ll jj ii oo aa;omega
    ·right;left;clear*-V ll jj ii oo aa;omega
  ·right;right;right;right;right;right;have q:=L2 V;clear*-V q s0;omega
 rcases alt with w|w|w|w|w|w|w
 ·have pr:r≥0∧k≥v∧p≥v:=by clear*-w fj hk3 hp d;omega
  have a1:r=0∧k=v∨p=v∧(k=0∨r=0):=by clear*-w pr tk tv hj d;omega
  have a2:2*z=k+v+3*(r-p)∨p=v∧r=0:=by clear*-a1 w pr zu zz hj d;omega
  have a3:b%2=0:=by clear*-a2 a1 w pr wz bs;omega
  clear*-a3 w g db bs d;omega
 ·clear*-w g hk3 hp rp fj tk tv zu cc hh dy bd;omega
 ·clear*-w g hk3 hp fj tk tv zu zz bs wz db;omega
 ·have pr:r≥0:=by clear*-w reg;omega
  have a1:p= -3∧k= -2:=by clear*-w pr hk tk tv hp;omega
  have a2:2*z≤3*r+3:=by clear*-a1 pr w zu;omega
  have a3:-4≤y:=by clear*-pr a1 w cc hh dy;omega
  clear*-a3 a2 w g a1 pr bd;omega
 ·clear*-w g hk3 hp rp reg tk tv zu cc hh dy bd;omega
 ·clear*-w g hk3 hp qord fj t3 wy tk tv bs db;omega
 ·clear*-w g fj neg fv;omega
set_option maxHeartbeats 3400000 in
lemma ikF (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0\/j=0)
  (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
  (J:ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) i l)
  (po:jT x d.a+2*jT x d.R< -1->jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (N:d.aux≠0)
  {C O H W:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (c:∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P)):
  let a:=jT x d.a
  let p:=jT x d.P
  let v:=jT x d.V
  let r:=jT x d.R
  let z:=jT x W
  let y:=jT x (rationalDerivative H)
  (∀ b n:ℤ,z%2=0->2*b=jT x d.o+v+3*p-5*r->b-b%2≤n->y=n+z->0≤ -p+v+2*r+7*l-2*j+n ∧ 0≤a-a%2-3*p+v+5*r-2*i+8*l-8*j+2*n) ∧
  (∀u:ℤ,z-z%2≤u->0≤6*p+v-3*r-2*i+25*l-17*j+y+3*u ∧
   0≤a+4*p-2*r+10*l-j-a%2+2*u/\0≤a+2*p+v-r+9*l-5*j-a%2+u):=by
 dsimp only
 have M:=s.lo
 have wa:0≤l:=by clear*-M;omega
 have q:l≤1:=by clear*-M;omega
 have D:0≤ i:=by have m:=s.one;clear*-m;omega
 have jj:0≤ j:=by clear*-OT;omega
 have F:4*j-3*l≤jT x d.P:=by have ht:=s.ht;clear*-ht OT;omega
 have fv:4*j-4*l≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
  have g:=s.v0;clear*-M OT g;omega
 have hv:i+8*j≤2*jT x d.V+8*l+jT x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear*-M OT g f il;omega
 have rp:(jT x d.R+jT x d.P)%2=0:=by
  rw[←Gf x d.rn d.pn]
  exact adL x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (jT x) cc
 rw[Mv x cn,Gf x d.vn N] at t
 have xh:=congrArg (jT x) eq
 rw[Gf x hn d.pn,Gf x cn on] at xh
 have yo:=congrArg (jT x) oo
 rw[Mv x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have U:2*jT x H=2*jT x C+jT x d.o-2*jT x d.P:=by clear*-xh yo;omega
 have S:i-8*l+8*j≤jT x C:=by
  have b:=d.bound x s dn N j OT
  clear*-b t;omega
 have ce:jT x d.k+2*jT x d.o+3*jT x d.V≤2*jT x C ∨
     2*jT x d.a+4*jT x d.P+jT x d.V≤2*jT x C ∨
     2*jT x d.a+2*jT x d.P+jT x d.o+2*jT x d.R+2*jT x d.V≤2*jT x C:=by
  obtain⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn N
  clear*-dg au t;omega
 obtain⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.aG9 x
 have zz:=(ayk d x wn hw).1
 have zu:=(ayk d x wn hw).2.1
 have zv:=(ayk d x wn hw).2.2
 have T:=zls x hn dh
 obtain⟨w,jw,cv⟩:=c
 constructor
 ·intro b n wz bs db bd
  refine ⟨?_,eu81 s.ha s.hk s.ek s.ev q D s.sub jj F hv fv rp s.ho J.1.2 po u2 u3 v3
    (adL x d.qn qd) (adL x d.onz d.od) J.1.1 s.fj s.keep71 U ce T S u1 v1 zz zu v2 zv wz bs db bd dj (by clear*-OT;omega) (by have g:=s.hk;clear*-g OT wa;omega) s.reg s.qord s.neg⟩
  rcases OT with A|⟨A,hk,h,e⟩
  ·have wb:=fPC.row s.ha s.hk s.ek s.ev q D s.sub jj F hv fv rp s.ho J.1.2 po u2 u3 v3
    (adL x d.qn qd) (adL x d.onz d.od) J.1.1 s.fj s.keep71 U ce T S u1 v1 zz zu v2 zv wz bs db bd
   linarith only[wb,A]
  have B:l=0:=dj.resolve_right (by clear*-A;omega)
  have wc:=iIC (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) s.ha s.ho s.hq s.keep71 (by linarith only[hk,B])
    (by linarith only[h,B]) (by linarith only[hv,D,B,A]) e po U
    (by linarith only[S,D,B,A]) u1 v1 zu bs db bd T
  linarith only[wc,B,A]
 intro u dd
 exact⟨fPD.row s.ha s.hk s.ek s.ev q D s.sub jj F hv fv rp s.ho J.1.2 po u2 u3 v3
   (adL x d.qn qd) (adL x d.onz d.od) J.1.1 s.fj s.keep71 U ce T S u1 v1 zz zu v2 zv jw cv dd,
   ikE s.ha s.hk s.ev wa q D jj F hv s.fj rp s.keep71 zz dd⟩

namespace fR1
open tW
set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
private lemma ajO (a:ℤ):0≤a\/0≤ -a-1:=by omega
private def VS:Lean.RArray jE:= (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.mulL (-2) (.var 3)))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.mulL (-2) (.var 4)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 5))) (.var 6))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-1)) (.neg (.var 5))) (.var 6))) (.num 1)))))) (.branch 3 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.var 7) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (-2) (.var 10))) (.mulL (-3) (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 2))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 2))) (.neg (.var 10))) (.mulL (-2) (.var 1))) (.mulL (-2) (.var 11))))))))) (.branch 6 (.branch 5 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (-1)) (.neg (.var 3))) (.var 13)) (.var 6)) (.mulL (-3) (.var 14)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (-1)) (.neg (.var 3))) (.var 13)) (.var 6)) (.mulL (-3) (.var 14)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.add (.neg (.var 12)) (.mulL (-2) (.var 1))) (.neg (.var 15))))))) (.branch 7 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 11) (.neg (.var 9))) (.neg (.var 10))) (.mulL (-2) (.var 1)))) (.le (.num 0) (.add (.add (.add (.var 11) (.var 9)) (.neg (.var 16))) (.mulL (-2) (.var 2)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.mulL (2) (.var 9)) (.neg (.var 16))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.var 9) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 1))))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 12)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 14)) (.neg (.var 11)))) (.le (.num 0) (.add (.mulL (-2) (.var 14)) (.var 11)))))) (.branch 11 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.add (.add (.add (.var 11) (.var 15)) (.mulL (-4) (.var 17))) (.mulL (4) (.var 7))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 13)) (.neg (.var 1))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 13)) (.var 1)) (.var 2))))) (.leaf (.le (.num 0) (.var 10)))) (.branch 15 (.leaf (.le (.num 0) (.var 18))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 16)) (.neg (.var 12))) (.var 18)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (2) (.var 2))) (.neg (.var 11))) (.mulL (-2) (.var 19)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 8)) (.mulL (-2) (.var 2))) (.var 11)) (.mulL (2) (.var 19))))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.neg (.var 12))) (.var 18))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.var 12)) (.neg (.var 18)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.num (1))) (.neg (.var 19)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.var 11) (.neg (.var 9)))) (.le (.num 0) (.add (.add (.var 9) (.neg (.var 11))) (.num (-2)))))) (.leaf (.le (.num 0) (.add (.var 7) (.neg (.var 20))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 10)) (.num (2))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.var 6)) (.mulL (-3) (.var 14))) (.mulL (-12) (.var 7))) (.mulL (2) (.var 20))) (.mulL (6) (.var 17)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 10) (.mulL (2) (.var 1))) (.neg (.var 11))) (.var 9))) (.le (.num 0) (.add (.add (.add (.add (.var 10) (.mulL (2) (.var 1))) (.neg (.var 16))) (.mulL (-2) (.var 2))) (.mulL (2) (.var 9)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.var 2) (.mulL (-4) (.var 17))) (.mulL (3) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 16) (.var 11)) (.mulL (-2) (.var 9)))) (.le (.num 0) (.add (.add (.add (.add (.var 16) (.var 11)) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 1)))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.both (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.var 10)) (.mulL (-2) (.var 2))) (.mulL (-2) (.var 21)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 8)) (.neg (.var 10))) (.mulL (2) (.var 2))) (.mulL (2) (.var 21)))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.neg (.var 21))) (.num (1)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 5)) (.num (1))) (.neg (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 11) (.mulL (-4) (.var 17))) (.mulL (4) (.var 7)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.add (.mulL (4) (.var 10)) (.mulL (4) (.var 1))) (.num (7))) (.neg (.var 16))) (.neg (.var 15)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 12)) (.mulL (4) (.var 1))) (.neg (.var 16))) (.neg (.var 11))) (.var 9))) (.le (.num 0) (.add (.add (.mulL (2) (.var 12)) (.mulL (4) (.var 1))) (.neg (.var 9))))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 11)) (.mulL (8) (.var 7))) (.var 12)) (.mulL (-8) (.var 17))) (.neg (.var 20))))) (.branch 34 (.leaf (.le (.num 0) (.add (.var 9) (.mulL (2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 12) (.neg (.var 18))) (.mulL (2) (.var 7))) (.mulL (-2) (.var 15))))))))))) (.branch 52 (.branch 43 (.branch 39 (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 7)))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 20))) (.mulL (8) (.var 7))) (.mulL (-8) (.var 17))))) (.leaf (.le (.num 0) (.var 12))))) (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.var 20))) (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 12)) (.mulL (2) (.var 1)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.neg (.var 2))) (.var 14)) (.mulL (2) (.var 3)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 8)) (.neg (.var 2))) (.var 14)) (.mulL (2) (.var 3)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 3))) (.var 8))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-1)) (.neg (.var 3))) (.var 8))) (.num 1)))))))) (.branch 47 (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 6)) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 7)))))) (.branch 46 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-4)) (.neg (.var 3))) (.var 4))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-4)) (.neg (.var 3))) (.var 4))) (.num 1))))))) (.branch 49 (.branch 48 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.var 12) (.var 2)) (.mulL (-2) (.var 4)))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.var 13))) (.le (.num 0) (.sub (.neg (.add (.neg (.var 4)) (.var 13))) (.num 1))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.var 9) (.num (4))) (.mulL (-2) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 4)) (.num (1))) (.neg (.var 12))) (.neg (.var 2)))))))))) (.branch 61 (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.sub (.neg (.neg (.var 22))) (.num 1))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 22)) (.neg (.var 16)))) (.le (.num 0) (.add (.mulL (-2) (.var 22)) (.var 16)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (1)) (.neg (.var 6))) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (1)) (.neg (.var 6))) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (1)) (.neg (.var 4))) (.var 13))) (.le (.num 0) (.sub (.neg (.add (.add (.num (1)) (.neg (.var 4))) (.var 13))) (.num 1))))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.add (.num (-2)) (.neg (.var 23))) (.var 15))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-2)) (.neg (.var 23))) (.var 15))) (.num 1))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 23)) (.neg (.var 9)))) (.le (.num 0) (.add (.mulL (-2) (.var 23)) (.var 9)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.add (.num (-3)) (.neg (.var 5))) (.var 6))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-3)) (.neg (.var 5))) (.var 6))) (.num 1))))) (.branch 60 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-2) (.var 5))))) (.leaf (.le (.num 0) (.add (.var 21) (.mulL (-2) (.var 5))))))))) (.branch 65 (.branch 63 (.branch 62 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 6)) (.var 15))) (.le (.num 0) (.sub (.neg (.add (.neg (.var 6)) (.var 15))) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.var 16)) (.neg (.var 15)))))) (.branch 64 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.num (-1)) (.neg (.var 4)))) (.num 1))))))) (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 16)) (.num (1))) (.neg (.var 12)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.add (.num (2)) (.neg (.var 3))) (.var 8))) (.le (.num 0) (.sub (.neg (.add (.add (.num (2)) (.neg (.var 3))) (.var 8))) (.num 1))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 16) (.mulL (2) (.var 2))) (.neg (.var 9))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.add (.var 16) (.mulL (2) (.var 2))) (.mulL (-2) (.var 9))) (.neg (.var 10))) (.mulL (-2) (.var 1)))))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 Ci c VS
  (.step 0 (.step 1 (.step 2 (.step 3 (.step 4 (.step 5 (.step 6 (.step 7 (.step 8 (.sum 18 17 0xc1e04018100c040381421060401c1c09064242309090341a100206412200288416800120414) (.step 19 (.sum 16 16 0x806080c0c211419141e142314241c1a2008200e280a2c1630263412a004a414) (.sum 16 17 0x8101006100c141c142114231c2a200020262424242c341240044428600a6416c414))) (.step 23 (.sum 18 16 0x20b80c1a04038142a060181c210d064341c0d08c342418020941232028cc16c80132414) (.sum 20 18 0xc1e0102e0241a024300300e03c2a050060542109c1c0a4190a4230a424140081e4122800a28416a6004a8414))) (.step 25 (.sum 18 16 0x90e04002120184c35170785c231a0c8742c1d0d880042b048dc1a390a1180c690c3e414) (.sum 18 18 0x20c80c1e030a81006050681421060301c1c09064242309090343010020600a190486416840124414))) (.step 23 (.step 29 (.sum 17 15 0x2018105c0c1a061084028282c14190a0e0508c284820081a090e0ea40092414) (.step 30 (.sum 12 2 0x83a83c) (.step 31 (.sum 17 18 0x1838103c0e0f08018407c242112118f1008000403a2212110b090084c282a0b1904900158414) (.sum 13 5 0x83e621401201503a)))) (.step 6 (.step 29 (.sum 19 18 0x60f00c2a0205c08018120d02421048600c0281a0b03c1c088321108c22120800818824340ea300248414) (.step 30 (.sum 12 2 0x83a83c) (.sum 15 19 0x2018405083c18383084611900020085078a12142c288860b8e0924285018c0e9a186414))) (.step 30 (.step 29 (.sum 17 21 0xc350a0f050e030141c1c0e10871184004200610060b08c600034241a160d0c098244c1a32141c010e0756414) (.sum 12 2 0x83a83c)) (.step 29 (.sum 18 21 0x141e050c01c35080b82c210d0e04006120284c1613070500015090542c1708c60021f0487c1a290a0c83a54012a414) (.sum 17 19 0x20101838103c0a0b07078400c200c12108908c788040002005100e88848442c2218130a0c8258414)))))) (.step 5 (.step 6 (.step 7 (.sum 19 19 0x60280e0b01c1e048340907012150300e0784615060300606421140102b04862120c44a22000450b0b21450448) (.sum 18 18 0x3130180a06030180e070581c1a0b0702c23110604c211f048800825090944a34000d42c450a3d448)) (.sum 16 19 0x1c1e20002418241a242c3006300a300c3413341634353c1c3c2a40084428542364388448c002)) (.sum 20 18 0x480604c420544006c1c06c230941a0a4180b80a0bc160bc210e44a13c121400817424210002142c2f4288e448))) (.step 3 (.sum 16 12 0xc2a0c400c4e10061435241c2423243024384002a004c414) (.step 5 (.sum 16 19 0xc210c350c50100010061424142c143014381c121c1a1c1c1c23200224283416380a5004a414) (.step 29 (.sum 17 19 0x3110286a14500e10890e0500c30001a120d0b068603c1a1e119000888384c123214200e98009a414) (.step 30 (.sum 12 2 0x83a83c) (.step 41 (.sum 18 16 0x3078103c06010200a0d0583c1c1001844231b1008000201488412210b08430270a30414) (.step 42 (.sum 15 13 0x80a182c30706119000284250b0a181c1240a890912145448) (.sum 18 12 0x30780c44040f0245010018441219100644e201490054c10531004)))))))) (.step 3 (.step 6 (.step 43 (.step 44 (.step 5 (.sum 15 10 0x6110c2a18b440288061056288451410024058) (.step 29 (.step 46 (.sum 16 16 0x80a0c220c460c5a10001421142c14601c122056205c2424244a283a645ec414) (.step 49 (.sum 17 13 0x241912330b1906844345a1e2110188a8a0600c302b1906a20098058) (.sum 15 10 0x8001056283050b0e09205c40c490a141d4004))) (.sum 15 10 0x6110c2a18b4403081d105628a051920024058))) (.sum 12 2 0x804858)) (.step 29 (.step 23 (.step 44 (.step 7 (.step 52 (.sum 16 17 0x1006100c100e14211c2a1c4c20002424242c34123c1e3c2344285056646a8414c068) (.step 31 (.sum 16 18 0x103e20042006241c24212423280e3c6b4000400c4424442a442c641270688428983ae414) (.sum 16 18 0x103e20042006241c24212423380e3c6b4000400c4424442a442c641270688428983ae414))) (.step 54 (.step 55 (.step 8 (.sum 16 16 0x82e100e18061c21245e2c1a30003424342c38104c125c1c5c2364288056e414) (.sum 16 12 0xc220c5a100c100e106c141a40044058641964668810c06e)) (.sum 19 17 0x380e0a05c190a8440308c211a8303518088001106c22848450b0a22f19c12340dc890a2041d58414)) (.sum 17 16 0x81708038585430061a1091178c000642432161b070d846706c481d250498851c414))) (.sum 12 2 0x804858)) (.step 56 (.step 5 (.sum 13 5 0xc42639402a0e145e) (.sum 17 20 0xa3907078400c200a1038090844854300c1817100008838442422161708cc8246430322f1c1590851c414)) (.sum 16 20 0xc5a147318061c211c231c2a2070241e245030003424342c3c1a402e4c1260046428780c8430e414))) (.step 30 (.sum 12 2 0x83a83c) (.step 44 (.sum 16 18 0xc1c0c1e0c2a1006103c14211423200024162424242c300c3412405844284464703ac004) (.sum 12 2 0x804858))))) (.step 25 (.step 58 (.sum 18 16 0x90e04074120184c35170785c231a0c8742c1d0d8845e2b048dc1a390a1180c690c3e414) (.sum 16 14 0xc1e103214221c4c1c5a200c242c2476341240744414442844308004)) (.step 30 (.step 58 (.step 8 (.sum 16 16 0xc1e10061032143518101c1c200c203c2423243024382450341a4074645e8414) (.step 56 (.sum 17 20 0x80304040283c14210a118517828e418321000081c0483424241216091406824380c201e110a0e8610414) (.sum 16 19 0x1006141c1421142314732000203c2070241a2424242c280c2832341244284450500454308414))) (.sum 16 14 0x80c0832103c1422143014401450145a242c2476341234284074a004)) (.step 58 (.step 8 (.sum 18 16 0xb078442c110d85006140305435170706412190e0842321100c07436040f41a4117a8414) (.step 29 (.sum 17 19 0x30702008103c0a2807078400c242112118a0c8607438102000110908858480c3209210a128618414) (.sum 18 19 0x1c1e080f02c1c0d1904006100c844211108c500c171008000200e88424210b0a4302b0a0b8043104a4414))) (.sum 18 21 0x100605190243409140280c0a0c83421111e05422151686000190908440211d89430390b10414510a15412601d39004))))) (.step 3 (.step 58 (.step 43 (.step 5 (.sum 16 15 0x1006141a142c143514361438180a1c121c162074243024403056445ec414) (.sum 19 18 0xa1b02c1a0586a0c0281a108344608870160183000064240e858201d056090e4401e0ac450c09a2f4e414)) (.step 7 (.step 6 (.sum 17 17 0xc1e0807080184018241a12109000088384424221611178984650563209210a10861c414) (.step 25 (.sum 17 16 0x60f040c8400c200c120d090d48838442c221b11178984650563209210a10861c414) (.sum 17 18 0x101808320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414))) (.step 25 (.step 6 (.sum 17 18 0x1018080e061a85068286c1c2110030c0006848442c2a0e1508ca8bc605632091d0c10851c414) (.sum 17 19 0x2030101c08320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414)) (.step 6 (.sum 17 18 0x1018080e061a85068286c1c2110030c0006848442c2a0e1508ca8bc605632091d0c10851c414) (.sum 17 18 0x101808320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414))))) (.step 5 (.sum 15 11 0x202860b0c2218803168a161476382470a103a4804) (.sum 16 17 0x806080a0c160c210c220c5a10001424243024402476342c407444284c1280048414))) (.step 5 (.step 6 (.step 7 (.sum 16 19 0xc1e1004100e141c18061c211c23200c245030003424342c34303c1a4c1254166428700ae414) (.sum 15 18 0x403080c101c30706108c2320004010a0d1424285850c0e091c1638a090a18054414)) (.step 25 (.sum 18 18 0x707028040b0782c4010018400a1108c443511140503221068842c210d8a00c31048dc28510c34414) (.sum 16 16 0x1006141c14231435241a242c2436280c28323412442850045430600a64508414))) (.step 25 (.step 6 (.step 7 (.step 29 (.step 58 (.step 61 (.step 23 (.step 31 (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 17 18 0x1834102e0819040f8300c1c2118000c02860f434241a160d0c080204c1232141c0e8e8bd6414)) (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 17 17 0xc1a0817040f8300c1c2118000c02860f434241a160d0c080204c1232141c0e8e8bd6414))) (.sum 18 16 0x30780c50031f0300c1001844351306850321a0b87c1c2108c8438350c100749d17b4414)) (.sum 16 19 0xc1e1006100e14211c1c1c2a20002004200c207a24232424242c24302450303a341244288414)) (.sum 16 17 0x80c0c210c340c4210001422142414301440145a14761478242c3412342840749004)) (.step 30 (.sum 12 2 0x83a83c) (.sum 15 18 0x4030832107830706108c2318a04000a12142c28606030e09242848fcb19281d7004))) (.step 30 (.step 58 (.step 29 (.step 43 (.sum 14 12 0x201880c30d4c6450e1450706a05681d2414917a83a) (.step 64 (.step 65 (.sum 16 19 0xc35142c14361c1224282c213006303c341c342334503c1a5000505650825424a080a45ee414) (.sum 19 17 0x14350486c0912814060280e078343c2087a331142c288385108ca22f1705633824710c1021476414)) (.sum 15 16 0x185430c0803141c2842508ce302000484890b14023080682500ea2146414))) (.sum 12 2 0x83a83c)) (.sum 15 11 0x20f060b0c2218803168a161476382470a103a4804)) (.step 29 (.step 43 (.step 58 (.sum 16 13 0xc220c4410061435144c1450241a243840745056703a8414945e) (.sum 15 10 0x6110c4c18b450b0a3b183a382481d12144004)) (.sum 20 19 0xc1e030320403c044500600e0c03a10006104211445e20000204242042c204302841c28c23304123105640428b4414)) (.sum 15 18 0x403083c182c30706108c2318a031f08001424285850c0c061c1238c890a181d5004)))) (.step 58 (.step 23 (.sum 19 16 0x18c8050780a280502e0c00c190d43a0d07832130182d07062118c43826860601d1ca2f4c414) (.sum 19 16 0x18c8050780a280480c0a05c18018321a8741a0f0642d07062118c43826860601d1ca2f4c414)) (.sum 18 14 0x32101032080304414110884430111684c40210b084762f0a0c412401d24804))) (.step 6 (.step 44 (.step 29 (.step 7 (.step 58 (.step 30 (.step 31 (.step 8 (.sum 15 14 0x403080a186a3118a0f14232870510901f207448bca041806441a) (.step 55 (.sum 16 19 0xc1c0c210c231000100c100e1032141a14241428142c144a1c1224143004541954666810a06e) (.sum 16 19 0x83c0c2a0c5010061418141c1421142314602000206e2424242c2430245e3412403a4428c414))) (.step 8 (.sum 16 13 0x100614351c42241e24232438345e383e400e40745010600c841a) (.step 23 (.step 64 (.step 65 (.sum 16 13 0x82e083e141a18061c212010203a30003082342460808414845e) (.sum 17 16 0x60f040383838200c120d0908c5020408222161117888cc503a3209210a10861c414)) (.sum 15 16 0x1008201860d0c1c1842308c6180c6020004200a12142c382480e92144414)) (.sum 17 18 0x2020103a081f05178300c1c1e0e108708c6000302e1a120d0b078344c122806190a128616414)))) (.step 23 (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 19 19 0x20b808070183c038a00a0c8340306c1c0d8421b08c4a2f0a0101a000350906a160d43027824640e8d2144a414)) (.step 31 (.step 8 (.sum 15 14 0x403080a186a3118a0f14232870510901f207448bca041806441a) (.sum 17 18 0x105c083c0628040c8500c2c1c16108b08c8020445e280015090a85864303e09240e94851e414)) (.sum 19 18 0x2215064381300c270d45c1f0c0741983c3308c6a160d4362782451178c60d1902e348509a03192187a414)))) (.sum 17 18 0x10180c21061a03190200014160a12050c028f0242212200916868ec442c3209190a100e93004)) (.step 65 (.step 43 (.step 58 (.sum 16 16 0x8060c210c351000141a1424142c14381440144a1c122074303a3056445ea414) (.sum 15 15 0x203060d0c2118844000a12144a28ec80e903a242c6824d0a20024414)) (.step 64 (.step 30 (.sum 16 19 0xc35142c14361c1224282c213006303c341c342334503c1a5000505650825424a080a45ee414) (.sum 18 19 0x83c031f01450090684006102084421110b0443019048741c1d08c8000202008424210a0a0563117a0414)) (.sum 15 16 0x1008201860d0c1c1842308c6180c6020004200a12142c382480e92144414))) (.step 8 (.step 49 (.sum 16 19 0xc641450341c34213423441944665c426000600c641a64246428642c644a700480629412c414) (.sum 15 17 0x141c28467108e322082483090b180634126834d1420084062882910a22185004)) (.sum 17 15 0x2030101c0c1a0e0e0708c502030821a160d1988074445e2609190a0c8616414)))) (.step 30 (.sum 12 2 0x83a83c) (.sum 18 19 0x144a07070241e0c0183c210f08c403c1314064301c00074241d0b0a0582b048d00c350a0d464660ead004))) (.sum 12 2 0x804858)) (.step 30 (.step 8 (.step 43 (.step 58 (.sum 15 14 0x4030c3518985068a1c145e301860c902b20746860e0f1e284414) (.sum 16 14 0x1422144c145a180c1832242c2476303c34123430345040744428b004)) (.sum 16 14 0x1006103c14351450241a242c2436281034123c1c3c23442850568414)) (.step 65 (.step 55 (.sum 16 20 0x141c1423242a242c34123430380c383240064421442860826419703c7450800084249010b004c06e) (.sum 16 20 0xc2a10061418141c14211423146020002004200c2032206e2424242c34124428483c4c506430c414)) (.sum 17 15 0x50702846145e0c06060c84020203c1041090b048a024661a09110a0e8610414))) (.step 8 (.step 43 (.step 58 (.sum 18 18 0x30680c35050e0145e080302032081d030100d0c044211d100800021090842c25128a0563104b4414) (.sum 16 16 0x80c0832101014211430200024242440244a247640744428442c64129004c414)) (.sum 16 15 0xc44100614351450145e241a242c2436301034123c23441c442850568414)) (.step 29 (.sum 18 19 0xc1e040f014500603018320f0704006110844423151786810200008424210b0b43031048d03a410a30414) (.step 31 (.step 43 (.step 56 (.step 67 (.sum 16 18 0x80c141e14231440183e20002421242c24723412342834304004400a4070408644248414) (.sum 18 17 0x80c020c80c1e040f01450070701c280908c400010018442c150c064121b10080865317b0414)) (.step 67 (.sum 16 13 0x80c08321440200020562421242c34123428343040864424c004) (.sum 18 18 0x2030103c051cc1832081c0241c0908c24280d140400010018442c150c064121910080864517ac414))) (.sum 18 18 0x3210103c05140180c060c8400611084545e200008424210b0ac1c2b08cb43031048d056410a30414)) (.sum 13 5 0x83e621402a07545e))))))))))) (.step 3 (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 20 0x8060c421434180a1c211c221c401c44243024762478300034244c16542c7c12800284148c28bc48)) (.step 3 (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 17 0x806080a0c210c220c44100014241c161c4024302476342c40024c124c286c488414)) (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 19 0x806080a0c220c340c441421147614781c161c40200024242430342c40024c124c286c488414))))) (.step 5 (.step 1 (.step 6 (.step 2 (.sum 17 19 0x30d4201814380a210512838342000100108028482c241c1211890b048cc34121a140d0c0c0090414) (.step 7 (.sum 14 17 0xc1a3078c233109000403942a50b1466704a00a905242890c2450a033004) (.sum 15 16 0x183430706118c2a200050b0a33180c301c704920a2428486100120054450))) (.step 25 (.step 3 (.step 58 (.sum 18 16 0x90e04074120184c35170785c231a0c8742c1d0d8845e2b048dc1a390a1180c690c3e414) (.step 2 (.sum 18 16 0x90e04002120184c35170785c231a0c8742c1d0d880042b048dc1a390a1180c690c3e414) (.sum 16 16 0xc1e0c231006100c1435147620742436341a342c40044c126428680a6c168414))) (.step 3 (.step 58 (.sum 19 17 0x142c0286c070480e0f0244a06064180303c0308c1a1186a3d070821c10c2332860801d27a2f6e414) (.step 2 (.sum 15 12 0x100c202860b0c1a186a5070a1194302870800a8026414) (.sum 15 11 0x202860b0c2218803168a161476382470a103a4804))) (.sum 21 19 0x150e01400410c1c0a22005b0784900c2480a1261a8931404e8462d032222161110d8928345a00c332091d10a168861d8414))) (.sum 20 19 0x54380a0020bc1a0bc350e0000e466124361541c154231744a1800c180322042c2900a29428294503041235430cc414))) (.sum 15 11 0x202860b0c2218803168a161476382470a10014c48)) (.step 1 (.step 2 (.sum 18 18 0x30680c35050e0144a08008200a09118341c0d08c3440100004428110b04466190487430240124414) (.step 3 (.step 6 (.step 7 (.step 49 (.sum 18 20 0x80002006090d42450091f0341e0d08c443613100642c1f0a0800e25048e00c47131441a59065846672012c062) (.step 29 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414))) (.step 49 (.sum 17 19 0x2018186a14361a0e0d08c68c844192800190b0c8a080624221250492860946654063106988511004) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)))) (.step 29 (.step 8 (.step 43 (.step 49 (.sum 18 17 0xc2808000241a090d4280a0b11834190e0104436111285466181586062190b07c402504a0414) (.sum 18 15 0xc280800024180906824350e0104062110d8444a18158642c1e0407c402504a0414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 25 (.sum 17 16 0x60e03078201410320a11851184000200c1216091985020341222141117908614414) (.sum 17 14 0x101808320a0e0508c40002010101d090b048cc34121a2f110a0a8610414))) (.sum 19 18 0x40300c35018c8050d80e0d0400a098381308c281d07c400f8bc2000042330942c15850370487a1842414))) (.step 3 (.step 30 (.step 49 (.step 6 (.sum 18 18 0xa018380c0f108541c1508c54351512874191d1007466210a08c1a24010a42c290d8e0623d04a4414) (.step 25 (.step 68 (.sum 18 18 0x6018341c0f0786c231c0c870881d064942829068a4352c010d42c38030e062451293c12510dba414) (.step 43 (.sum 18 16 0x30680c35050d8144a0a0282c460b1783c2814220546618158642c1f1009412250c2c414) (.sum 18 17 0xc1a030d4143605128280a0b118508815198642c1f0707c23241589412250c0a45e2d0a2c414))) (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414))) (.step 6 (.step 7 (.step 29 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 12 2 0x83a83c)) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 12 2 0x83a83c))) (.step 25 (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414) (.sum 18 16 0x9198341c0d08c345e11060480c120c86000190b0803c20188845025048c428550c30414)))) (.step 25 (.step 49 (.step 6 (.sum 18 18 0xa018380c0f108541c1508c54351512874191d1007466210a08c1a24010a42c290d8e0623d04a4414) (.step 68 (.sum 18 18 0x6018341c0f0786c231c0c870881d064942829068a4352c010d42c38030e062451293c12510dba414) (.step 43 (.sum 17 13 0xc4c08050511838501c5e102b082204858246616200d04888610414) (.sum 17 14 0x1898100a0a230822048582466160e0b08c60ac34122214110c088bd0414)))) (.step 7 (.step 29 (.step 6 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414)) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)) (.step 6 (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)) (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414)))) (.step 7 (.step 49 (.step 6 (.sum 20 19 0x380c0380e03832088061141c11423114351144a14c1a154191546617428190041c4402242c224362a062334129c414) (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414)) (.step 29 (.sum 19 20 0x101c020f0062801032028cc08018121a844360d8381b08c420c090001a858401889e091445e2a074590c0d2145e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414))) (.step 6 (.step 31 (.step 29 (.step 8 (.step 49 (.sum 15 19 0x30d48001419283c508ca1814362894804101f206248589199a093428688500128065c1a) (.sum 16 17 0x8040c40141e14232000203e2418242c244234123c28400c4062441a443048108414)) (.sum 17 15 0x2030101c0c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414)) (.sum 17 17 0x80c041f0306818f8141c0a118602838802000101d090b048cc2c28162f0d04888610414)) (.step 49 (.sum 18 19 0x344018018641c1908c64351b190a41929198bc42310b0c430310d8d4504803124125018954286106a8004) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 13 5 0x83e621402a07545e)))) (.step 31 (.step 49 (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414) (.step 69 (.step 29 (.sum 18 15 0x80c020c824660d0703423110606000190b0803a2018894122d178c428350c30414) (.sum 17 15 0x20f81114141c0a11880004014203a1214090b0488024661a090d0c068bd0414)) (.sum 19 17 0x144008830120f83a0f07423100c42117852330e0001c114390687216154122f0186d0a17a1870414))) (.step 49 (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414) (.sum 21 16 0x3233021078128381003e08a118460c8388302180c110000890b0668243806220a2f1110a10e86150414))))))) (.step 25 (.step 6 (.step 8 (.step 43 (.step 49 (.sum 16 16 0x100614351c28200c2056242c243624422c403412441a5c4c641964666804c062) (.sum 17 12 0xe140717840002056120c090b050202c401a091018888610414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 7 (.step 29 (.sum 17 16 0x60f040383838200c120d0908c5020400022161117888cc503a3209210a10861c414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)) (.step 29 (.sum 17 15 0x2030101c0c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)))) (.step 49 (.sum 16 16 0xc4c1006141c142314351c282419241a242c2436246628042c40341240628414) (.sum 18 20 0x50781806070701c35071401c7c0800024180b08c341a0d0d8383210188445e150b0700c1f048a428490c2a414))) (.step 7 (.step 6 (.step 29 (.step 8 (.step 49 (.sum 15 18 0x60e0c23200050b0a26180e38247140e3e2414483290a1218300c6834d19a0024062) (.sum 17 13 0x141c0a11871004000241812160a04058502c5e1a091018888610414)) (.sum 17 16 0x4060203810640c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414)) (.sum 17 14 0x1888100a0a118707038802000101d090b048cc2c281a090f17888610414)) (.step 8 (.step 43 (.step 49 (.sum 18 17 0xc220311014500d0a070061d0d4c41931198e41a390b0e4363c1595412600118062651038414) (.sum 17 12 0xe140717840002056120c090b050202c401a091018888610414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 29 (.sum 17 14 0x101808320a0e0508c40002010101d090b048cc34121a2f110a0a8610414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)))) (.step 43 (.step 49 (.sum 16 15 0xc280c4c1006143520562419241a242c24362466341238043c4040628414) (.step 6 (.sum 19 15 0x906014060280e0583410188222f0e4281e8cc44000882b1142c288806704912187e414) (.sum 19 14 0x1406028320883020188422f0a4661a85038000702b0e42c1e880550490a1870414))) (.step 6 (.sum 19 17 0x14350486c0912814060280e078343c0007a331142c288385108ca22f1705633824710c1021476414) (.sum 19 17 0x241a0486a0a030141904436088942800052330e42c1e8383d08c7a2f100562a824550c0c21460414)))))))) (.sum 17 14 0x1898100a0a0b0800048cc2476162010008885844302e1419048d8910414))))
  h (by decide +kernel)
lemma row {a k p v r i l j o q c h w y z u:ℤ}
 (b:0≤a) (hk:-2*l≤k) (ek:k%2=0) (f:v%2=0) (hl:l≤1) (g:0≤ i) (m:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (wN:q%2=0) (wP:o%2=0) (d:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (e:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (wO:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (jw:2*w=2*c+2*p-v)
 (cv:w-w%2≤y+r+p\/2*p+(a+p-(a+p)%2)≤y+r+p)
 (dd:z-z%2≤u)
 (qq:a-a%2≤2*q) (dj:l=0\/j=0) (jj:j=0\/j=1):
 a-a%2≤2*y+3*v+24*l-4*i-11*j:=by
 by_contra! n
 have f0:0 ≤ y+r+p+-2*(w/2)\/0 ≤ y+r+(-p)+-2*((a+p)/2):= by clear*-cv;omega
 have f1:= ajO ((-1)+(-(h/2))+(a/2))
 have f2:0 ≤ (-l)\/0 ≤ l+(-1):= by clear*-hl g m;omega
 have f3:0 ≤ (2)*c+(-k)+-2*o+-3*v\/0 ≤ (2)*c+-2*a+-4*p+(-v)\/0 ≤ (2)*c+-2*a+-2*p+(-o)+-2*r+-2*v:= by clear*-cc;omega
 have f4:= ajO ((-1)+(-(w/2))+((r+p)/2)+(a/2)+-3*(v/2))
 have f5:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-b;omega
 have f6:0 ≤ v+(-k)+(-o)+-2*r\/0 ≤ v+k+(-q)+-2*p:= by clear*-tv;omega
 have f7:0 ≤ (2)*k+(-q)+(-v)\/0 ≤ k+-2*a+-4*r:= by clear*-wO;omega
 have f8:0 ≤ (1)+(-a)\/0 ≤ a+(-2):= by clear*-b;omega
 have f9:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-f;omega
 have s:0 ≤ j:= by clear*-hj;omega
 have t:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-fv;omega
 have x:(0 ≤ (2)*((r+p)/2)+(-r)+(-p)/\0 ≤ (-2)*((r+p)/2)+r+p):= by clear*-rp;omega
 have A:0 ≤ o:= by clear*-ho;omega
 have B:0 ≤ (a%2):= by clear*-b;omega
 have C:0 ≤ (2)*q+(-a)+(a%2):= by clear*-qq;omega
 have D:(0 ≤ (2)*c+(2)*p+(-v)+-2*w/\0 ≤ (-2)*c+-2*p+v+(2)*w):= by clear*-jw;omega
 have H:(0 ≤ (2)*(a/2)+(-a)+(a%2)/\0 ≤ (-2)*(a/2)+a+(-(a%2))):= by clear*-b;omega
 have J:0 ≤ (2)*(w/2)+(1)+(-w):= by clear*-b;omega
 have M:0 ≤ v+(-k)\/0 ≤ k+(-v)+(-2):= by clear*-ek f;omega
 have N:0 ≤ l+(-i):= by clear*-m;omega
 have O:0 ≤ (2)*o+(2)+(-a):= by clear*-e;omega
 have P:0 ≤ (-1)+(-y)+(a/2)+-3*(v/2)+-12*l+(2)*i+(6)*j:= by clear*-n f hj;omega
 have Q:0 ≤ o+(2)*r+(-v)+k\/0 ≤ o+(2)*r+(-q)+-2*p+(2)*k:= by clear*-t1;omega
 have R:0 ≤ p+-4*j+(3)*l:= by clear*-hp;omega
 have S:0 ≤ q+v+-2*k\/0 ≤ q+v+(-k)+-2*a+-4*r:= by clear*-tk;omega
 have T:(0 ≤ (2)*c+o+-2*p+-2*h/\0 ≤ (-2)*c+(-o)+(2)*p+(2)*h):= by clear*-hh;omega
 have U:0 ≤ y+(-h)+(1):= by clear*-dy;omega
 have V:0 ≤ (2)*(h/2)+(1)+(-h):= by clear*-b;omega
 have W:0 ≤ v+-4*j+(4)*l\/0 ≤ (max 0 (-(a+2*r)))+(-2):= by clear*-fv f;omega
 have F:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))):= by clear*-po;omega
 have wa:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-t3;omega
 have wb:0 ≤ (2)*v+(8)*l+a+-8*j+(-i):= by clear*-hv;omega
 have wc:0 ≤ k+(2)*l:= by clear*-hk;omega
 have wd:0 ≤ a+(-(a%2))+(2)*l+-2*(max 0 (-(a+2*r))):= by clear*-fj;omega
 have we:0 ≤ (max 0 (-(a+2*r))):= by clear*-b;omega
 have wf:0 ≤ l:= by clear*-hl g m;omega
 have wg:0 ≤ c+(-i)+(8)*l+-8*j:= by clear*-co;omega
 have wh:0 ≤ a:= by clear*-b;omega
 have wi:0 ≤ i:= by clear*-g;omega
 have wj:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-b;omega
 have wk:= ajO ((-c)+(-p)+(v/2)+(2)*(w/2))
 have wl:= ajO ((-1)+(-(w/2))+c)
 have wm:= ajO ((-(a/2))+(-v)+-4*l+(4)*j)
 have wn:0 ≤ (-j)\/0 ≤ (-l):= by clear*-dj;omega
 have wo:0 ≤ (1)+(-(a%2)):= by clear*-b;omega
 have wp:= ajO ((-4)+(-(w/2))+((a+p)/2))
 have wq:0 ≤ (1)+(-l):= by clear*-hl g m;omega
 have wr:0 ≤ a+p+-2*((a+p)/2):= by clear*-b;omega
 have ws:= ajO ((-((a+p)/2))+((r+p)/2))
 have wt:0 ≤ k+(4)+-2*(max 0 (-(a+2*r))):= by clear*-d;omega
 have wu:0 ≤ (2)*((a+p)/2)+(1)+(-a)+(-p):= by clear*-b;omega
 have wv:= ajO ((-(q/2)))
 have ww:(0 ≤ (2)*(q/2)+(-q)/\0 ≤ (-2)*(q/2)+q):= by clear*-wN;omega
 have wx:= ajO ((1)+(-(a/2))+(-v)+-4*l+(4)*j)
 have wy:= ajO ((1)+(-((a+p)/2))+((r+p)/2))
 have wz:= ajO ((-2)+(-(k/2))+(max 0 (-(a+2*r))))
 have wA:(0 ≤ (2)*(k/2)+(-k)/\0 ≤ (-2)*(k/2)+k):= by clear*-ek;omega
 have wB:= ajO ((-3)+(-(h/2))+(a/2))
 have wC:0 ≤ y+-2*(h/2):= by clear*-dy;omega
 have wD:0 ≤ h+-2*(h/2):= by clear*-b;omega
 have wE:= ajO ((-(a/2))+(max 0 (-(a+2*r))))
 have wF:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-hq;omega
 have wG:0 ≤ (1)+(-j):= by clear*-jj;omega
 have wH:= ajO ((-1)+(-((a+p)/2)))
 have wI:= ajO ((-1)+(-y)+(-r)+p+(2)*((a+p)/2))
 have wJ:0 ≤ (2)*q+(1)+(-a):= by clear*-qq;omega
 have wK:= ajO ((2)+(-(w/2))+c)
 have wL:= ajO ((-y)+(-r)+p+(2)*((a+p)/2))
 have wM:0 ≤ q+(2)*p+(-k)+(-v)\/0 ≤ q+(2)*p+-2*k+(-o)+-2*r:= by clear*-t2;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf y) (.branch 2 (.leaf r) (.leaf p))) (.branch 4 (.leaf (w/2)) (.branch 5 (.leaf ((a+p)/2)) (.leaf (h/2))))) (.branch 9 (.branch 7 (.leaf (a/2)) (.branch 8 (.leaf l) (.leaf c))) (.branch 10 (.leaf k) (.branch 11 (.leaf o) (.leaf v))))) (.branch 18 (.branch 15 (.branch 13 (.leaf a) (.branch 14 (.leaf ((r+p)/2)) (.leaf (v/2)))) (.branch 16 (.leaf (max 0 (-(a+2*r)))) (.branch 17 (.leaf q) (.leaf j)))) (.branch 21 (.branch 19 (.leaf (a%2)) (.branch 20 (.leaf w) (.leaf i))) (.branch 22 (.leaf h) (.branch 23 (.leaf (q/2)) (.leaf (k/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨s,t⟩⟩,⟨⟨x,A⟩,⟨B,⟨C,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨H,J⟩,⟨M,N⟩⟩,⟨⟨O,P⟩,⟨Q,⟨R,S⟩⟩⟩⟩,⟨⟨⟨T,U⟩,⟨V,W⟩⟩,⟨⟨F,wa⟩,⟨wb,⟨wc,wd⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨we,wf⟩,⟨wg,wh⟩⟩,⟨⟨wi,wj⟩,⟨wk,wl⟩⟩⟩,⟨⟨⟨wm,wn⟩,⟨wo,wp⟩⟩,⟨⟨wq,wr⟩,⟨ws,⟨wt,wu⟩⟩⟩⟩⟩,⟨⟨⟨⟨wv,ww⟩,⟨wx,wy⟩⟩,⟨⟨wz,wA⟩,⟨wB,⟨wC,wD⟩⟩⟩⟩,⟨⟨⟨wE,wF⟩,⟨wG,wH⟩⟩,⟨⟨wI,wJ⟩,⟨wK,⟨wL,wM⟩⟩⟩⟩⟩⟩⟩
end fR1

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900

namespace fKt
open tW
private lemma ajO (a:ℤ):0≤a\/0≤ -a-1:=by omega
private def VS:Lean.RArray jE:= (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 2))) (.var 3))) (.le (.num 0) (.add (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 4))) (.mulL (-2) (.var 5))) (.mulL (2) (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 3))) (.mulL (-2) (.var 0))) (.mulL (-3) (.var 2)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-4) (.var 5))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-2) (.var 5))) (.neg (.var 0))) (.mulL (-2) (.var 1))) (.mulL (-2) (.var 2)))))))) (.branch 3 (.leaf (.alt (.le (.num 0) (.add (.add (.var 2) (.mulL (-4) (.var 8))) (.mulL (4) (.var 9)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.var 3) (.mulL (2) (.var 9))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.neg (.var 11))) (.mulL (8) (.var 9))) (.mulL (-8) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.neg (.var 9))) (.neg (.var 8)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-2) (.var 6))) (.var 2)) (.neg (.var 1))) (.mulL (-11) (.var 9))) (.mulL (12) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.mulL (-2) (.var 1))) (.neg (.var 10))))))) (.branch 11 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 7)) (.mulL (4) (.var 1))) (.neg (.var 4))) (.neg (.var 2))) (.var 3))) (.le (.num 0) (.add (.add (.mulL (2) (.var 7)) (.mulL (4) (.var 1))) (.neg (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.mulL (4) (.var 0)) (.mulL (4) (.var 1))) (.num (7))) (.neg (.var 4))) (.neg (.var 10)))))))) (.branch 14 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (-1)) (.neg (.var 12)))) (.num 1))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 15 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 9))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 12)) (.neg (.var 3)))) (.le (.num 0) (.add (.mulL (-2) (.var 12)) (.var 3))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 2) (.var 10)) (.mulL (-4) (.var 8))) (.mulL (4) (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.var 4)) (.neg (.var 10)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 2)) (.mulL (8) (.var 9))) (.var 7)) (.neg (.var 11))) (.mulL (-8) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 4) (.mulL (2) (.var 5))) (.neg (.var 3))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.add (.add (.var 4) (.mulL (2) (.var 5))) (.mulL (-2) (.var 3))) (.neg (.var 0))) (.mulL (-2) (.var 1)))))))) (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.sub (.neg (.neg (.var 9))) (.num 1))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 5) (.mulL (-4) (.var 8))) (.mulL (3) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num (-2)) (.neg (.var 13)))) (.le (.num 0) (.sub (.neg (.add (.num (-2)) (.neg (.var 13)))) (.num 1)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 13)) (.neg (.var 1))) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 13)) (.var 1)) (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 7)) (.mulL (2) (.var 1)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 10)))) (.both (.le (.num 0) (.add (.var 10) (.num (-2)))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.mulL (-2) (.var 1))) (.neg (.var 10))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-3)) (.neg (.var 14)))) (.le (.num 0) (.sub (.neg (.add (.num (-3)) (.neg (.var 14)))) (.num 1))))))) (.branch 30 (.branch 29 (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 14)) (.neg (.var 2)))) (.le (.num 0) (.add (.mulL (-2) (.var 14)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (1)) (.neg (.var 12)))) (.num 1)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.neg (.neg (.var 8))) (.num 1))))) (.branch 32 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.add (.num (3)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (3)) (.neg (.var 12)))) (.num 1)))))))))))
private lemma cert (c:Int.Internal.Linear.Context) (h:present c VS):False:=
 Ci c VS
  (.step 0 (.step 1 (.step 2 (.sum 15 9 0xc0830008009203240c481cb029a084804) (.step 9 (.sum 12 2 0x804812) (.step 10 (.step 11 (.sum 12 2 0x804816) (.step 12 (.sum 14 9 0x8143078c2030890044049018906a41c) (.sum 16 13 0xc1f101820162406240e24243814400244105c227c2090049012))) (.sum 13 5 0x814604401202541c)))) (.step 1 (.step 10 (.step 19 (.step 20 (.sum 15 10 0x40a0826200450a9203240c4820c0a1a16441a) (.step 23 (.sum 17 11 0x4050204c14060a120600838202c3028171b0b16839041a) (.sum 13 7 0x2009820c3181440ba855c2c))) (.step 23 (.sum 17 14 0x104c0c0606050308818480c32080a0600838202c3028171f0b14839041a) (.sum 16 13 0xc060c24101410261408140a1431202e300234103c2a441a942c))) (.step 20 (.sum 16 8 0x8140c08200224103028342a841a842c) (.step 23 (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a) (.sum 13 7 0x2009820c3181440ba855c2c)))) (.step 10 (.step 19 (.step 26 (.step 2 (.sum 13 11 0x205104c8346033091865002802502a82142c) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.step 27 (.sum 15 14 0x40a0816104c3088a191438400480d920324104848d071a16441a) (.step 20 (.step 29 (.sum 14 9 0x8143078c20308903440d503a80a241a) (.step 30 (.sum 15 13 0x1016283e50c8c0a203a504cd0b1a1f40028079101a2084424) (.step 32 (.sum 14 9 0x8143078c20308903440d504080a203c) (.sum 15 13 0x1016283e50c8c0a2040504cd0b20014406881d1042212743e)))) (.sum 17 12 0xa0305090285818140c1308008481424101a1c980d9881d7028))))) (.step 26 (.step 2 (.sum 15 12 0x180c3090a1f1826384470c980a4002882150b2e056004) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.sum 15 12 0x106a4058813143e402890896032c246004d041c1a442c)))) (.sum 15 9 0x140628385090c0a1c0840049029208442c)))) (.step 9 (.step 1 (.sum 14 8 0x2000c22400941050b1812702a420) (.step 1 (.step 23 (.sum 16 9 0x8020c10101214321c30302e3c2c541c841a) (.sum 15 9 0x812186230c881718023820b0aa20d5c2c)) (.sum 14 9 0xc2a400940a504142050f9c3290b2812))) (.step 1 (.step 2 (.sum 13 8 0x4003081845002a0850b3009c0a) (.step 11 (.sum 12 2 0x804816) (.sum 15 11 0x605900024206024d019a123c22800510422166004))) (.step 1 (.step 19 (.step 23 (.step 10 (.sum 17 11 0x4050204c14060a120600838202c3028171b0b16839041a) (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a)) (.step 10 (.sum 16 11 0x81408260c060c241c31302e38023c105c2a841abc2c) (.sum 16 9 0x8140c081c31302e38023c10642a841acc2c))) (.step 10 (.step 23 (.sum 17 14 0x104c0c0606050308818480c32080a0600838202c3028171f0b14839041a) (.sum 17 14 0x104c0c0606050308818480c32080a0b0c4a05c68023608290aa08356c2c)) (.step 20 (.sum 16 8 0x8140c08200224103028342a841a842c) (.step 23 (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a) (.sum 13 7 0x2009820c3181440ba855c2c))))) (.step 10 (.step 19 (.step 26 (.step 2 (.sum 13 11 0x205104c8346033091865002802502a82142c) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.step 27 (.sum 15 14 0x40a0816104c3088a191438400480d920324104848d071a16441a) (.step 20 (.step 29 (.sum 14 9 0x8143078c20308903440d503a80a241a) (.step 30 (.sum 15 13 0x1016283e50c8c0a203a504cd0b1a1f40028079101a2084424) (.step 32 (.sum 14 9 0x8143078c20308903440d504080a203c) (.sum 15 13 0x1016283e50c8c0a2040504cd0b20014406881d1042212743e)))) (.sum 16 14 0x8160c081035181418341c39200220262406241024243036840ed028))))) (.step 26 (.step 2 (.sum 15 12 0x180c3090a1f1826384470c980a4002882150b2e056004) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.sum 15 12 0x302c80992103035680cd091e114002802910422166034)))) (.sum 15 9 0x140628385090c0a1c0840049029208442c))))))
  h (by decide +kernel)
lemma row {a k p v r i l j o q c h:ℤ}
 (b:0≤a) (hk:-2*l≤k) (W:k%2=0) (R:v%2=0) (hl:l≤1) (T:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (S:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (wa:o%2=0) (hh:2*h=2*c+o-2*p)
 (U:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (V:i-8*l+8*j≤c) (lj:l+j≤1)
 :
 0≤2*c-v+r+11*l-12*j:=by
 by_contra! d
 have F:0 ≤ o+(2)*r+(-v)+k\/0 ≤ o+(2)*r+(-q)+-2*p+(2)*k:= by clear*-t1;omega
 have f1:0 ≤ (2)*c+(-k)+-2*o+-3*v\/0 ≤ (2)*c+-2*a+-4*p+(-v)\/0 ≤ (2)*c+-2*a+-2*p+(-o)+-2*r+-2*v:= by clear*-U;omega
 have f2:0 ≤ v+-4*j+(4)*l\/0 ≤ (max 0 (-(a+2*r)))+(-2):= by clear*-S R;omega
 have f3:0 ≤ i:= by clear*-T;omega
 have f4:0 ≤ k+(2)*l:= by clear*-hk;omega
 have f5:0 ≤ o:= by clear*-ho;omega
 have f6:0 ≤ c+(-i)+(8)*l+-8*j:= by clear*-V;omega
 have f7:0 ≤ (1)+(-l)+(-j):= by clear*-lj;omega
 have f8:0 ≤ (-1)+-2*c+v+(-r)+-11*l+(12)*j:= by clear*-d;omega
 have f9:0 ≤ (-(max 0 (-(a+2*r))))\/0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r)))):= by clear*-b;omega
 have e:0 ≤ (2)*a+(4)*r+(-q)+(-v)+k\/0 ≤ (2)*a+(4)*r+(-k):= by clear*-t3;omega
 have f:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))):= by clear*-po;omega
 have g:= ajO ((-1)+(-(k/2)))
 have m:0 ≤ j:= by clear*-hj;omega
 have n:0 ≤ (1)+(-l):= by clear*-hl;omega
 have s:(0 ≤ (2)*(k/2)+(-k)/\0 ≤ (-2)*(k/2)+k):= by clear*-W;omega
 have t:0 ≤ v+(max 0 (-(a+2*r)))+-4*j+(4)*l:= by clear*-S;omega
 have u:0 ≤ (1)+q+(-(max 0 (-(a+2*r)))):= by clear*-hq;omega
 have w:0 ≤ (2)*v+(8)*l+a+(-i)+-8*j:= by clear*-hv;omega
 have x:0 ≤ q+(2)*p+(-k)+(-v)\/0 ≤ q+(2)*p+-2*k+(-o)+-2*r:= by clear*-t2;omega
 have y:= ajO ((-l))
 have z:0 ≤ a:= by clear*-b;omega
 have A:0 ≤ p+-4*j+(3)*l:= by clear*-hp;omega
 have B:= ajO ((-2)+(-((r+p)/2)))
 have C:(0 ≤ (2)*((r+p)/2)+(-r)+(-p)/\0 ≤ (-2)*((r+p)/2)+r+p):= by clear*-rp;omega
 have D:0 ≤ (max 0 (-(a+2*r)))+a+(2)*r:= by clear*-b;omega
 have H:0 ≤ (1)+(-(max 0 (-(a+2*r))))\/(0 ≤ (max 0 (-(a+2*r)))+(-2)/\0 ≤ (-a)+-2*r+(-(max 0 (-(a+2*r))))):= by clear*-b;omega
 have J:= ajO ((-3)+(-(v/2)))
 have M:(0 ≤ (2)*(v/2)+(-v)/\0 ≤ (-2)*(v/2)+v):= by clear*-R;omega
 have N:= ajO ((1)+(-(k/2)))
 have O:= ajO ((-j))
 have P:0 ≤ l:= by clear*-T il;omega
 have Q:= ajO ((3)+(-(k/2)))
 exact cert (.branch 7 (.branch 3 (.branch 1 (.leaf o) (.branch 2 (.leaf r) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf q)) (.branch 6 (.leaf p) (.leaf c)))) (.branch 11 (.branch 9 (.branch 8 (.leaf a) (.leaf j)) (.branch 10 (.leaf l) (.leaf (max 0 (-(a+2*r)))))) (.branch 13 (.branch 12 (.leaf i) (.leaf (k/2))) (.branch 14 (.leaf ((r+p)/2)) (.leaf (v/2)))))) ⟨⟨⟨⟨⟨F,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨e,f⟩⟩,⟨⟨g,m⟩,⟨n,s⟩⟩⟩⟩,⟨⟨⟨⟨t,u⟩,⟨w,x⟩⟩,⟨⟨y,z⟩,⟨A,B⟩⟩⟩,⟨⟨⟨C,D⟩,⟨H,J⟩⟩,⟨⟨M,N⟩,⟨O,⟨P,Q⟩⟩⟩⟩⟩⟩
end fKt

private lemma iNo {a k p v r i l j o q c h b n:ℤ}
 (J:0≤a) (O:-2*l≤k) (C:k%2=0) (s:v%2=0) (P:l≤1) (M:0≤ i) (T:i≤ l) (N:0≤ j)
 (m:4*j-3*l≤p) (S:i+8*j≤2*v+8*l+a) (H:4*j-4*l≤v+max 0 (-(a+2*r)))
 (y:(r+p)%2=0) (Q:0≤o) (R:max 0 (-(a+2*r))≤1+q)
 (W:a+2*r< -1->q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (d:o%2=0) (t:2*h=2*c+o-2*p)
 (A:k+2*o+3*v≤2*c\/2*a+4*p+v≤2*c\/2*a+2*p+o+2*r+2*v≤2*c)
 (B:i-8*l+8*j≤c) (U:l+j≤1)
 (z:2*b=o+v+3*p-5*r) (f:h+b-(h+b)%2≤n):
 0≤ -o-v+3*r+7*l-8*j+n:=by
 have w:=fKt.row J O C s P M T N m S H y Q R W t1 t2 t3 d t A B U
 have x:2*(o+v-3*r-7*l+8*j)+(p+3*l-4*j)≤2*(h+b):=by
  linarith only[w,t,z]
 have u:o+v-3*r-7*l+8*j≤h+b:=by clear*-x m;omega
 rcases u.lt_or_eq with V|g
 ·clear*-V f;omega
 have F:p=4*j-3*l:=by clear*-x m g;omega
 have e:h+b=2*(o/2+v/2-3*((r+p)/2)+10*j-8*l):=by
  clear*-g F y s d;omega
 have D:(h+b)%2=0:=by rw[e];omega
 rw[D,sub_zero] at f
 linarith only[g,f]

set_option maxHeartbeats 4800000 in
private lemma contactHBSite79 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0\/j=0)
  (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
  (z:ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) i l)
  (po:jT x d.a+2*jT x d.R< -1->jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (y:d.aux≠0)
  {C O H W B:E} (S:C≠0) (on:O≠0) (q:H≠0) (v:W≠0) (p:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (D:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (J:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (U:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (e:∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P)):
  (rationalDerivative (H*B)=0->0≤ -jT x d.a-jT x d.o+5*jT x d.P-3*jT x d.R+24*l-4*i-11*j+jT x d.a%2+2*jT x (rationalDerivative W)+2*jT x H) ∧
  (rationalDerivative (H*B)≠0->0≤ -jT x d.o-jT x d.V+3*jT x d.R+7*l-8*j+jT x (rationalDerivative (H*B))):=by
 have u:=s.lo
 have wa:0≤l:=by clear*-u;omega
 have n:l≤1:=by clear*-u;omega
 have ii:0≤ i:=by have m:=s.one;clear*-m;omega
 have jj:0≤ j:=by clear*-OT;omega
 have hp:4*j-3*l≤jT x d.P:=by have ht:=s.ht;clear*-ht OT;omega
 have fv:4*j-4*l≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
  have g:=s.v0;clear*-u OT g;omega
 have hv:i+8*j≤2*jT x d.V+8*l+jT x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear*-u OT g f il;omega
 have rp:(jT x d.R+jT x d.P)%2=0:=by
  rw[←Gf x d.rn d.pn]
  exact adL x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (jT x) cc
 rw[Mv x S,Gf x d.vn y] at t
 have xh:=congrArg (jT x) eq
 rw[Gf x q d.pn,Gf x S on] at xh
 have M:=congrArg (jT x) oo
 rw[Mv x on] at M
 norm_num only[Nat.cast_ofNat] at t M
 have hh:2*jT x H=2*jT x C+jT x d.o-2*jT x d.P:=by clear*-xh M;omega
 have T:i-8*l+8*j≤jT x C:=by
  have b:=d.bound x s dn y j OT
  clear*-b t;omega
 have N:jT x d.k+2*jT x d.o+3*jT x d.V≤2*jT x C ∨
     2*jT x d.a+4*jT x d.P+jT x d.V≤2*jT x C ∨
     2*jT x d.a+2*jT x d.P+jT x d.o+2*jT x d.R+2*jT x d.V≤2*jT x C:=by
  obtain⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn y
  clear*-dg au t;omega
 obtain⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.aG9 x
 have zz:=(ayk d x v D).1
 have zu:=(ayk d x v D).2.1
 have zv:=(ayk d x v D).2.2
 have dy:=zls x q dh
 obtain⟨w,jw,cv⟩:=e
 have c:j=0\/j=1:=by clear*-OT;omega
 have lj:l+j≤1:=by clear*-c n dj;omega
 have r:=congrArg (jT x) bs
 rw[Mv x p,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    Gf x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),Gf x d.onz d.vn,Mv x d.pn,Mv x d.rn] at r
 norm_num only[Nat.cast_ofNat] at r
 constructor
 ·intro A
  have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
   rw[A,zero_mul] at U
   exact add_right_cancel (U.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have h:=congrArg (jT x) db
  rw[Gf x (mul_ne_zero J p) q,Gf x J p,
     Gf x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
     zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
     Gf x d.onz (pow_ne_zero _ d.vn),Mv x d.vn,Gf x d.rn d.pn] at h
  norm_num only[Nat.cast_ofNat] at h
  have ez:=fR1.row s.ha s.hk s.ek s.ev n ii s.sub jj hp hv fv rp s.ho z.1.2 po u2 u3 v3
   (adL x d.qn qd) (adL x d.onz d.od) z.1.1 s.fj s.keep71 hh N dy T u1 v1 zz zu v2 zv jw cv (zls x v J) s.qord dj c
  linarith only[h,r,ez]
 intro A
 have F:=zls x (mul_ne_zero q p) A
 rw[Gf x q p] at F
 exact iNo s.ha s.hk s.ek s.ev n ii s.sub jj hp hv fv rp s.ho z.1.2 po u2 u3 v3
  (adL x d.onz d.od) hh N T lj r F

def eog (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤8*(-a+5*p-4*r-4*i+19*l-8*j+z)+3*(t+4*ε-a-2097156-4*T)+4*(4*p+t+o-4*r) ∨
 0≤8*(2*p-r+5*l-131072)+(t+4*ε-a-2097156-4*T) ∨
 0≤2*(10*p-v-7*r-6*i+25*l-14*j)+(t+4*ε-a-2097156-4*T)+(o+3*v+3*r-5*p) ∨
 0≤4*(a+6*p-4*r+14*l-9*j-z-262144)+(t+4*ε-a-2097156-4*T)+4*(o+3*v+3*r-5*p) ∨
 0≤8*(a+3*p+v-2*r+11*l-9*j-z-131072)+(t+4*ε-a-2097156-4*T)+4*(o+3*v+3*r-5*p) ∨
 0≤8*(7*p+v-6*r+19*l-14*j+131072)+3*(t+4*ε-a-2097156-4*T)+2*(o+3*v+3*r-5*p)

def DualPay81 (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤16*(3*p-v-3*r+2*l)+4*(t+4*ε-a-2097156-4*T) ∨
 0≤16*(10*p-2*v-6*r+16*l-13*j)+16*(r+2*v-3*p)+8*(t+4*ε-a-2097156-4*T)+4*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-v-6*r+17*l-15*j)+32*(r+2*v-3*p)+8*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-v-6*r+17*l-15*j)+6*(t+4*ε-a-2097156-4*T)+(4*(o+3*v+3*r-5*p)+4*t-4*o)+4*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-v-6*r+17*l-15*j)+9*(t+4*ε-a-2097156-4*T)+4*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-v-6*r+17*l-15*j)+4*(t+4*ε-a-2097156-4*T)+16*131072+8*(r+2*v-3*p)+(4*(o+3*v+3*r-5*p)+4*t-4*o) ∨
 0≤16*(9*p-v-6*r+17*l-15*j)+7*(t+4*ε-a-2097156-4*T)+16*131072+8*(r+2*v-3*p) ∨
 0≤16*(5*p-2*v-3*r+4*l-j)+2*(t+4*ε-a-2097156-4*T)+8*(r+2*v-3*p)-16*131072+(4*(o+3*v+3*r-5*p)+4*t-4*o)+4*(o+3*v+3*r-5*p) ∨
 0≤16*(5*p-2*v-3*r+4*l-j)+5*(t+4*ε-a-2097156-4*T)+8*(r+2*v-3*p)-16*131072+4*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-2*v-6*r+13*l-8*j)+6*(t+4*ε-a-2097156-4*T)+8*(r+2*v-3*p)-16*131072+(4*(o+3*v+3*r-5*p)+4*t-4*o)+8*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-2*v-6*r+13*l-8*j)+9*(t+4*ε-a-2097156-4*T)+8*(r+2*v-3*p)-16*131072+8*(o+3*v+3*r-5*p) ∨
 0≤16*(9*p-2*v-6*r+13*l-8*j)+10*(t+4*ε-a-2097156-4*T)+8*(r+2*v-3*p)-16*131072+4*(o+3*v+3*r-5*p) ∨
 0≤16*(6*p-3*v-3*r+3*l)+24*(r+2*v-3*p)+2*(t+4*ε-a-2097156-4*T) ∨
 0≤16*(4*p-4*r+8*l-6*j)+4*(t+4*ε-a-2097156-4*T)+16*131072 ∨
 0≤16*(5*p-2*v-3*r+4*l)+4*(t+4*ε-a-2097156-4*T)+12*(o+3*v+3*r-5*p)-32*131072 ∨
 0≤16*(3*p-v-2*r+3*l)+(4*(o+3*v+3*r-5*p)+4*t-4*o)+4*(o+3*v+3*r-5*p)-16*131072 ∨
 0≤16*(3*p-v-2*r+3*l)+3*(t+4*ε-a-2097156-4*T)+4*(o+3*v+3*r-5*p)-16*131072 ∨
 0≤16*(-4*a+25*p-5*v-19*r+36*l-23*j+4*z)+96*131072+16*(t+4*ε-a-2097156-4*T)+16*(r+2*v-3*p) ∨
 0≤16*(3*a+15*p-v-7*r+34*l-33*j-3*z)+6*(t+4*ε-a-2097156-4*T)+5*(4*(o+3*v+3*r-5*p)+4*t-4*o)+12*(o+3*v+3*r-5*p)-80*131072 ∨
 (4*(o+3*v+3*r-5*p)+4*t-4*o≤3*(t+4*ε-a-2097156-4*T) ∧ 0≤16*(3*a+15*p-v-7*r+34*l-33*j-3*z)+15*(t+4*ε-a-2097156-4*T)+52*(o+3*v+3*r-5*p)-144*131072) ∨
 0≤16*(3*a+15*p-v-7*r+34*l-33*j-3*z)+18*(t+4*ε-a-2097156-4*T)+64*(o+3*v+3*r-5*p)-240*131072
def enc (a o k p v r l i j z T t ε:ℤ):Prop:=
 k+r-p=524288->o+3*v+3*r-5*p<524288 →
 r+2*v-3*p≤o+3*v+3*r-5*p->31≤4*(o+3*v+3*r-5*p) →
 t+4*ε-a-2097156-4*T≤4*(o+3*v+3*r-5*p) →
 4*(r+2*v-3*p)≤t+4*ε-a-2097156-4*T->127≤t+4*ε-a-2097156-4*T →
 127+2*o≤2*t→6*v-8*p≤2*t→
 eog a o k p v r l i j z T t ε ∨ DualPay81 a o k p v r l i j z T t ε
def dyh (a o k p v r l i j z T t ε:ℤ):Prop:=
 8*(o+v-3*r-7*l+8*j)≤(t+4*ε-a-2097156-4*T)+4*(o+v+3*p-5*r)+8*(a+2*p-r)-4*(k+r-p) ∨
 2*(o+v-3*r-7*l+8*j)≤2*(o+2*v-r-p)+(4*p+t+o-4*r)-(k+r-p) ∨
 0≤4*(-a-o+5*p-3*r+24*l-4*i-11*j+z)+(t+4*ε-a-2097156-4*T)+8*(a+2*p-r) ∧
 enc a o k p v r l i j z T t ε
def cQZ (a o k p v r l i j z T t ε:ℤ):Prop:=
 2*v=k+2*p ∨
 (0≤3*p+2*v+14*l-4*j+t+o-k-r ∧ 0≤a-z+2*p+v-k-2*i+8*l-8*j+t+o) ∨
 (0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*(t+4*ε-a-2097156-4*T)/\dyh a o k p v r l i j z T t ε) ∨
 0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*15 ∨
 0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*(4*(r+2*v-3*p))

private lemma irE (d:Data) {C O H W:E}
    (m:C^2=d.V*d.aux) (u:O^2=d.o) (n:H*d.P=C*O)
    (s:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (w:W≠0) (q:rationalDerivative (d.R*d.P)=0):
    ∃ B:E,B≠0/\B^2=d.o*d.V*d.P^3/d.R^5/\W*B=H+d.o*d.V^2/(d.R*d.P) ∧
     rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
 have p:=d.pn
 have r:=d.rn
 let t:=d.o*d.V^2/(d.R*d.P)
 let B:=(H+t)/W
 have h:=d.dxq m u n s
 have c:H*(d.R/d.P)+d.o*d.V^2/d.P^2=(H+t)*(d.R/d.P):=by
  unfold t
  field_simp
  <;>ring
 rw[c,mul_pow,div_pow] at h
 have f:B^2=d.o*d.V*d.P^3/d.R^5:=by
  unfold B
  rw[div_pow]
  field_simp at h ⊢
  <;>linear_combination -h
 have l:B≠0:=fun e=>div_ne_zero (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 p))
    (pow_ne_zero 5 r) (by rw[←f,e,zero_pow (by decide)])
 have v:rationalDerivative t=0:=by
  unfold t
  rw[uv7 _ _ (mul_ne_zero r p),TA,d.od,uhJ,q]
  ring
 have g:W*B=H+t:=by rw[mul_comm];exact div_mul_cancel₀ _ w
 refine⟨B,l,f,g,?_⟩
 change rationalDerivative (H*B)*W=rationalDerivative W*B*H+t*rationalDerivative H
 have b:H*B*W=H^2+t*H:=by rw[show H*B*W=H*(W*B) by ring,g];ring
 have j:=congrArg rationalDerivative b
 rw[TA,ufR,uhJ,zero_add,TA t,v,zero_mul,zero_add] at j
 rw[←j,show rationalDerivative W*B*H=H*B*rationalDerivative W by ring,
   ←add_assoc,add_comm (H*B*rationalDerivative W) (rationalDerivative (H*B)*W),
   add_assoc,CharTwo.add_self_eq_zero,add_zero]

private lemma icz (d:Data) {C O H W B:E}
    (p:C≠0) (on:O≠0) (f:H≠0) (m:W≠0) (b:B≠0)
    (t:O^2=d.o) (r:H*d.P=C*O)
    (s:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
    (n:B^2=d.o*d.V*d.P^3/d.R^5)
    (k:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (q:rationalDerivative H≠0) (h:rationalDerivative W≠0) (l:rationalDerivative (H*B)≠0):
    2*(jO (rationalDerivative (H*B))+jO W)≤
      2*jO (rationalDerivative W)+(jO d.o+jO d.V+3*jO d.P-5*jO d.R)+
      2*(jO d.a+2*jO d.P-jO d.R) ∨
    jO (rationalDerivative (H*B))+jO W≤
      jO d.o+2*jO d.V-jO d.R-jO d.P+jO (rationalDerivative H):=by
 have w:=mul_ne_zero l m
 have v:=mul_ne_zero (mul_ne_zero h b) f
 have u:=div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)
 have e:=ukm (show rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H≠0 by rwa[←k])
 rw[←k,EU l m,EU (mul_ne_zero h b) f,EU h b,
    EU u q,ufz (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn),
    EU d.onz (pow_ne_zero 2 d.vn),El d.vn,EU d.rn d.pn] at e
 have c:=congrArg jO n
 rw[El b,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 d.pn)) (pow_ne_zero 5 d.rn),
    EU (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 d.pn),EU d.onz d.vn,El d.pn,El d.rn] at c
 have g:=congrArg jO t
 rw[El on] at g
 have j:=congrArg jO r
 rw[EU f d.pn,EU p on] at j
 norm_num only[Nat.cast_ofNat] at e c g
 clear*-e c g j s
 omega

private lemma nXv {a o k p v r l i j u:ℤ}
   (h:0≤a+2*p+v-r+9*l-5*j-a%2+u):
   0≤1*a+0*o+0*k+2*p+1*v+-1*r+9*l+0*i+-5*j+-1*(a%2)+1*u:=by omega
private lemma nXw {a o k p v r l i j u:ℤ}
   (h:0≤a+4*p-2*r+10*l-j-a%2+2*u):
   0≤1*a+0*o+0*k+4*p+0*v+-2*r+10*l+0*i+-1*j+-1*(a%2)+2*u:=by omega
private lemma nXn {a o k p v r l i j z u:ℤ}
   (h:0≤1*a+0*o+0*k+2*p+1*v+-1*r+9*l+0*i+-5*j+-1*z+1*u) (b:8*u≤15):
   0≤8*(a+2*p+v-r+9*l-5*j-z)+15:=by omega
private lemma nXo {a o k p v r l i j z u:ℤ}
   (h:0≤1*a+0*o+0*k+4*p+0*v+-2*r+10*l+0*i+-1*j+-1*z+2*u) (b:2*u≤r+2*v-3*p):
   0≤a+4*p-2*r+10*l-j-z+(r+2*v-3*p):=by omega

private lemma iF4 {a b c d:E} (e:a+b+c+d≠0) (f:a≠0) (g:b≠0):
 jO (a+b+c+d)≤max (max (jO a) (jO b)) (max (jO c) (jO d)):=by
 rw[add_assoc (a+b)] at e ⊢
 by_cases r:a+b=0
 ·rw[r,zero_add] at e ⊢
  exact(ukm e).trans (le_max_right _ _)
 by_cases s:c+d=0
 ·rw[s,add_zero]
  exact(ukm r).trans (le_max_left _ _)
 exact(ukm e).trans (max_le_max (ukm r) (ukm s))

private lemma fS8 (d:Data) {N w c F g:E}
    (norm:N/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (x:N≠0) (J:w^2=d.R/d.T) (D:c≠0) (A:F≠0) (C:g^2=w+c+F) (B:rationalDerivative g≠0):
    16*jO (rationalDerivative g) ≤
    max (max (jO N-jO d.a-6291456-4*jO d.T) 31)
      (max (8*jO c) (8*jO F)):=by
 obtain⟨l,j,H,t,_,o⟩:=usP 5 (by decide)
 change l.natDegree<32 at t
 change jF=l+j^32 at o
 have m:ji l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at H;omega)
 let M:=ji jF
 have v:M≠0:=Mn
 have y:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 have b:N/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,J,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have n:w^8+M≠0:=by intro z;exact div_ne_zero x d.an (by rw[b,z,zero_mul,mul_zero])
 have p:=congrArg jO b
 rw[ufz x d.an,EU (pow_ne_zero _ v) (mul_ne_zero n (pow_ne_zero _ d.tn)),El v,y,
   EU n (pow_ne_zero _ d.tn),El d.tn] at p
 let h:=g+(ji j)^2
 have k:rationalDerivative h=rationalDerivative g:=by unfold h;rw[ufR,uhJ,add_zero]
 have r:h≠0:=by intro z;exact B (by rw[←k,z,umm])
 have q:h^16=w^8+M+ji l+c^8+F^8:=by
  have e:M=ji l+(ji j)^32:=by unfold M;rw[o,map_add,map_pow]
  have f:g^16=w^8+c^8+F^8:=by
   rw[show 16=2*8 by rfl,pow_mul,C,show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  unfold h
  rw[show 16=(2:ℕ)^4 by decide,add_pow_char_pow _ _ 2,←pow_mul,e]
  change g^16+(ji j)^32=_
  rw[f]
  linear_combination -ji l*CharTwo.two_eq_zero (R:=E)
 have u:=ujh h (by rwa[k])
 have s:=iF4 (show w^8+M+ji l+c^8+F^8≠0 by rw[←q];exact pow_ne_zero _ r) n m
 rw[←q,El r,spatialDegree_algebraMap,El D,El A] at s
 rw[k] at u
 clear*-p s u t
 omega

private lemma dx7 {a b c:E} (e:a+b+c≠0):
 jO (a+b+c) ≤ max (max (jO a) (jO b)) (jO c):=by
 by_cases d:a+b=0
 ·rw[d,zero_add];exact le_max_right _ _
 exact(ukm e).trans (max_le_max (ukm d) le_rfl)

lemma iHR (d:Data) {N H W B:E}
    (norm:N/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (nn:N≠0) (hn:H≠0) (j:B≠0)
    (fl:rationalDerivative (d.R*d.T)=0)
    (v:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (hb:rationalDerivative (H*B)=0)
    (m:jO d.k+jO d.R-jO d.P=524288)
    (EV:jO d.o+3*jO d.V+3*jO d.R-5*jO d.P<524288)
    (l:jO d.R+2*jO d.V-3*jO d.P≤
      jO d.o+3*jO d.V+3*jO d.R-5*jO d.P)
    (h:31≤4*(jO d.o+3*jO d.V+3*jO d.R-5*jO d.P))
    (cap:jO N-jO d.a-6291456-4*jO d.T≤
      4*(jO d.o+3*jO d.V+3*jO d.R-5*jO d.P)):
    ∃ c b F g:E,c≠0/\b≠0/\F≠0/\g≠0/\c^2=d.R/d.T ∧
      b^2=d.R*d.V^2/d.P^3/\W=c+b/\F=d.o*d.V^2/(d.R*d.P)/B ∧
      g^2=H/B/\g^2=W+F ∧
      2*jO c=524288/\2*jO b=jO d.R+2*jO d.V-3*jO d.P ∧
      2*jO F=jO d.o+3*jO d.V+3*jO d.R-5*jO d.P ∧
      4*jO g=524288 ∧
      (rationalDerivative g≠0->4*jO (rationalDerivative g)≤
       jO d.o+3*jO d.V+3*jO d.R-5*jO d.P):=by
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←TA,fl,zero_div]
 obtain⟨c,n⟩:=(uh9 _).mp wr
 have A:=n.symm
 have z:c≠0:=fun x=>div_ne_zero d.rn d.tn (by rw[n,x,zero_pow (by decide)])
 have i:c^2=d.k*d.R/d.P:=by
  rw[A];unfold P
  field_simp [d.kn,d.tn]
 let b:=W+c
 have S:W=c+b:=by unfold b;rw[←add_assoc,add_comm c W,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have y:b^2=d.R*d.V^2/d.P^3:=by
  unfold b
  rw[add_pow_char _ _ 2,v,i,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have Q:=mul_ne_zero d.rn (pow_ne_zero 2 d.vn)
 have w:b≠0:=fun x=>div_ne_zero Q (pow_ne_zero 3 d.pn) (by rw[←y,x,zero_pow (by decide)])
 let F:=d.o*d.V^2/(d.R*d.P)/B
 have t:=mul_ne_zero d.onz (pow_ne_zero 2 d.vn)
 have J:F≠0:=div_ne_zero (div_ne_zero t (mul_ne_zero d.rn d.pn)) j
 have rh:rationalDerivative (H/B)=0:=by rw[uv7 _ _ j,←TA,hb,zero_div]
 obtain⟨g,u⟩:=(uh9 _).mp rh
 have q:g≠0:=fun x=>div_ne_zero hn j (by rw[u,x,zero_pow (by decide)])
 have M:g^2=W+F:=by
  have e:=congrArg (fun a:E=>a/B) be
  rw[mul_div_cancel_right₀ _ j,add_div] at e
  rw[e,add_assoc,show d.o*d.V^2/(d.R*d.P)/B=F from rfl,CharTwo.add_self_eq_zero,add_zero,u]
 have D:=congrArg jO i
 rw[El z,ufz (mul_ne_zero d.kn d.rn) d.pn,EU d.kn d.rn] at D
 have s:=congrArg jO y
 rw[El w,ufz Q (pow_ne_zero _ d.pn),EU d.rn (pow_ne_zero _ d.vn),El d.vn,El d.pn] at s
 have C:=congrArg jO bs
 rw[El j,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
   EU (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),EU d.onz d.vn,El d.pn,El d.rn] at C
 have r:2*jO F=jO d.o+3*jO d.V+3*jO d.R-5*jO d.P:=by
  unfold F
  rw[ufz (div_ne_zero t (mul_ne_zero d.rn d.pn)) j,ufz t (mul_ne_zero d.rn d.pn),
   EU d.onz (pow_ne_zero _ d.vn),El d.vn,EU d.rn d.pn]
  clear*-C
  omega
 have p:g^2=c+b+F:=M.trans (congrArg (·+F) S)
 have dg:4*jO g=524288:=by
  have U:c=g^2+F+b:=by rw[p,add_assoc (c+b),CharTwo.add_self_eq_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have O:=dx7 (show c+b+F≠0 by rw[←p];exact pow_ne_zero 2 q)
  have f:=dx7 (show g^2+F+b≠0 by rw[←U];exact z)
  rw[←p,El q] at O
  rw[←U,El q] at f
  clear*-O f r s D m EV l
  omega
 refine⟨c,b,F,g,z,w,J,q,A,y,S,rfl,u.symm,M,by omega,by omega,r,dg,?_⟩
 intro gd
 have du:=fS8 d norm nn A w J p gd
 clear*-du s r cap l h
 omega
private lemma apn (x:L) {a:E} (b:a≠0) (h:jT x a%2=1):
 jT x (rationalDerivative a)=jT x a-1:=by
 unfold jT
 rw[←uh8]
 exact(uq2 x (abo b) h).2

private lemma asM (x:L) {a:E} (b:rationalDerivative a≠0):
 jT x (rationalDerivative a)%2=0:=by
 apply adL x b
 exact uhJ (Hj a)

local notation "δ" => rationalDerivative
private lemma dz0 (k:G) (a:k=0) : δ k=0:=by
 rw[a,show (0:G)=(0:G)^2 by simp,uhJ,zero_pow (by decide)]
private lemma atEven81 (x:L) {z a b:G} (zn:z≠0) (zo:ord x z=1)
    (an:a≠0) (p:b^2=a+z*δ a) (e:δ b≠0):
  ord x a+ord x a%2-(ord x a+ord x a%2)%4 ≤ 2*ord x (δ b):=by
 have bn:b≠0:=fun r=>e (dz0 _ r)
 have w:ord x a≤ord x (b^2):=by
  by_cases y:δ a=0
  ·rw[p,y,mul_zero,add_zero]
  have h:=ulG x an (mul_ne_zero zn y) (show a+z*δ a≠0 by rw[←p];exact pow_ne_zero _ bn)
  rw[←p,sC x zn y,zo] at h
  have lo:=ugV x an y
  clear * - h lo
  omega
 rw[tI x bn] at w
 have r:=ugV x bn e
 norm_num only[Nat.cast_ofNat] at w
 clear * - w r
 omega
private lemma step81 (x:L) {g W D A t:G} (gn:g≠0) (wn:W≠0) (an:A≠0)
 (e:W=D^2+g*A^2) (j:t=(δ D)^2+g*(δ A)^2) (tn:t≠0):
 ord x t%2=1∨ord x W+ord x W%2-(ord x W+ord x W%2)%4≤ord x t ∨
 ord x g+ord x g%2-(ord x g+ord x g%2)%4+2*ord x A≤ord x t:=by
 by_cases p:ord x t%2=1
 ·exact .inl p
 right
 let z:G:=algebraMap L[X] G (Polynomial.X-C x)
 have zn:z≠0:=fun h=>X_sub_C_ne_zero x ((IsFractionRing.injective L[X] G) (by rw[map_zero];exact h))
 have zo:ord x z=1:=by unfold z;rw[ord_algebraMap,rootMultiplicity_X_sub_C];simp
 have dz:δ z=1:=by unfold z;rw[ufU,derivative_sub,derivative_X,derivative_C,sub_zero,map_one]
 obtain⟨B,b⟩:=(uh9 _).mp (show δ (g+z*δ g)=0 by
  rw[ufR,TA,dz,show δ (δ g)=0 from uhJ (Hj g),mul_zero,one_mul,add_zero,CharTwo.add_self_eq_zero])
 have u:(D+B*A)^2=W+z*δ W:=by
  rw[e,ufR,uhJ,TA,uhJ,mul_zero,add_zero,zero_add,add_pow_char _ _ 2,mul_pow,←b];ring
 have k:(δ (D+B*A))^2+(δ B)^2*A^2=t+z*δ t:=by
  rw[j,ufR ((δ D)^2),uhJ,TA g,uhJ,mul_zero,add_zero,zero_add,ufR,TA,
    add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,←b]
  linear_combination (δ B)^2*A^2*CharTwo.two_eq_zero (R:=G)
 have a0:t+z*δ t≠0∧ord x (t+z*δ t)=ord x t:=by
  by_cases f:δ t=0
  ·simpa [f] using tn
  have w:=ugV x tn f
  have zt:=mul_ne_zero zn f
  have l:ord x t<ord x (z*δ t):=by rw[sC x zn f,zo];clear * - p w;omega
  exact uiJ x tn zt l
 rw[←k] at a0
 obtain⟨nn,no⟩:=a0
 by_cases aa:δ B=0
 ·left
  rw[aa,zero_pow (by decide),zero_mul,add_zero] at nn no
  have r:δ (D+B*A)≠0:=fun h=>nn (by rw[h,zero_pow (by decide)])
  rw[tI x r] at no
  norm_num only[Nat.cast_ofNat] at no
  exact (atEven81 x zn zo wn u r).trans no.le
 have h:=atEven81 x zn zo gn b.symm aa
 have y:=mul_ne_zero (pow_ne_zero 2 aa) (pow_ne_zero 2 an)
 have r:=sC x (pow_ne_zero 2 aa) (pow_ne_zero 2 an)
 rw[tI x aa,tI x an] at r
 norm_num only[Nat.cast_ofNat] at r
 by_cases m:δ (D+B*A)=0
 ·rw[m,zero_pow (by decide),zero_add] at no
  right;linarith only[h,r,no]
 have i:=ulG x (pow_ne_zero 2 m) y nn
 rw[no,tI x m,r] at i
 norm_num only[Nat.cast_ofNat] at i
 rcases min_le_iff.mp i with q|q
 ·exact .inl ((atEven81 x zn zo wn u m).trans q)
 exact .inr (by linarith only[q,h])
private lemma s81 {a b:E} {h:ℤ}
 (u:a≠0→jO a≤h) (v:b≠0→jO b≤h)
 (w:a+b≠0):jO (a+b)≤h:=by
 by_cases r:a=0
 ·rw[r,zero_add] at w ⊢;exact v w
 by_cases t:b=0
 ·rw[t,add_zero] at w ⊢;exact u w
 exact (ukm w).trans (max_le (u r) (v t))
private lemma approx81 (d:Data) {N W f g p t:E} {y:ℤ}
    (norm:N/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (nn:N≠0) (pp:p^2=d.R/d.T) (tn:t≠0) (wf:W=p+t)
    (fn:f≠0) (e:g^2=W+f)
    (cn:jO N-jO d.a-6291456-4*jO d.T≤y)
    (j:127≤y) (a:8*jO t≤y) (b:y≤8*jO f):
    ∃c n:E,ji jF=n+c^128 ∧ n≠0 ∧ jO n≤127 ∧
     (W+c^16≠0→8*jO (W+c^16)≤y) ∧
     (g+c^8≠0→2*jO (g+c^8)≤jO f):=by
 obtain⟨l,i,H,h,_,o⟩:=usP 7 (by decide)
 change l.natDegree<128 at h
 change jF=l+i^128 at o
 let c:=ji i
 let M:=ji jF
 have m:ji l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at H;omega)
 have v:M≠0:=Mn
 have y0:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 have B:N/d.a=M^3*((p^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,pp,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have pn:p^8+M≠0:=fun z=>div_ne_zero nn d.an (by rw[B,z,zero_mul,mul_zero])
 have z:=congrArg jO B
 rw[ufz nn d.an,EU (pow_ne_zero _ v) (mul_ne_zero pn (pow_ne_zero _ d.tn)),El v,y0,
   EU pn (pow_ne_zero _ d.tn),El d.tn] at z
 have q:(p+c^16)^8=p^8+M+ji l:=by
  have m0:M=ji l+c^128:=by unfold M c;rw[o,map_add,map_pow]
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,←pow_mul,m0]
  change p^8+c^128=p^8+(ji l+c^128)+ji l
  rw[add_comm (ji l),add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have P(pv:p+c^16≠0):jO (p+c^16)≤y/8:=by
  have w:=ukm (show p^8+M+ji l≠0 by rw[←q];exact pow_ne_zero _ pv)
  rw[←q,El pv,spatialDegree_algebraMap] at w
  clear * - z cn w j h
  omega
 have w (wn:W+c^16≠0):jO (W+c^16)≤y/8:=by
  rw[wf,add_right_comm] at wn ⊢
  exact s81 P (fun _=>by clear * - a;omega) wn
 refine ⟨c,ji l,by unfold c;rw[o,map_add,map_pow],m,
    by rw[spatialDegree_algebraMap];clear * - h;omega,fun h=>by have r:=w h;clear * - r;omega,?_⟩
 intro n
 have q0:(g+c^8)^2=W+c^16+f:=by rw[add_pow_char _ _ 2,e,←pow_mul,add_right_comm]
 have r:=s81 (h:=jO f) (fun k=>by have o:=w k;clear * - o b;omega)
   (fun _=>le_refl _) (show W+c^16+f≠0 by rw[←q0];exact pow_ne_zero _ n)
 rw[←q0,El n] at r
 exact r
private lemma mix81 {W g f D A c:E} {y:ℤ} {s:ℕ} (ex:s=2∨s=4)
    (a:A≠0) (gd:δ g≠0) (wd:δ W≠0)
    (eq:W=D^s+g*A^s) (d:δ W=δ g*A^s)
    (cw:W+c^16≠0→8*jO (W+c^16)≤y)
    (cg:g+c^8≠0→2*jO (g+c^8)≤jO f)
    (dw:8*jO (δ W)≤y) (dg:2*jO (δ g)≤jO f)
    (nn:(δ D)^s+g*(δ A)^s≠0):
    8*(jO ((δ D)^s+g*(δ A)^s)+jO (δ g))≤y+4*jO f:=by
 let m:ℤ:=(y+4*jO f)/8-jO (δ g)
 have sn:0<s:=by clear * - ex;omega
 have p8:(c^(8/s))^s=c^8:=by rcases ex with rfl|rfl<;>rw[←pow_mul]<;>rfl
 have lH:(c^(16/s))^s=c^16:=by rcases ex with rfl|rfl<;>rw[←pow_mul]<;>rfl
 have pp (x z:E):(x+z)^s=x^s+z^s:=by
  rcases ex with rfl|rfl
  ·exact add_pow_char _ _ 2
  exact add_pow_char_pow _ _ 2 2
 have dp:δ (c^(8/s))=0:=by
  rcases ex with rfl|rfl
  ·exact u5L _
  exact uhJ _
 have dq:δ (c^(16/s))=0:=by
  rcases ex with rfl|rfl
  ·change δ (c^(4*2))=0;rw[pow_mul,uhJ]
  exact u5L _
 rw[d,EU gd (pow_ne_zero _ a),El a] at dw
 have P (q:E) (cap:jO q≤jO A) (n:(g+c^8)*q^s≠0):
     jO ((g+c^8)*q^s)≤m:=by
  have u:=left_ne_zero_of_mul n
  have v:q≠0:=fun z=>n (by rw[z,zero_pow sn.ne',mul_zero])
  rw[EU u (pow_ne_zero _ v),El v]
  have t:=mul_le_mul_of_nonneg_left cap (Int.ofNat_nonneg s)
  have h:=cg u
  unfold m
  clear * - t h dw
  omega
 let r:=D+c^(16/s)+c^(8/s)*A
 have b:r^s=W+c^16+(g+c^8)*A^s:=by
  unfold r;rw[pp,pp,lH,mul_pow,p8,eq]
  linear_combination -(g*A^s)*CharTwo.two_eq_zero (R:=E)
 have dr:δ r=δ D+c^(8/s)*δ A:=by unfold r;rw[ufR,ufR,TA,dp,dq,add_zero,zero_mul,zero_add]
 have w:(δ r)^s+(g+c^8)*(δ A)^s=(δ D)^s+g*(δ A)^s:=by
  rw[dr,pp,mul_pow,p8]
  linear_combination (c^8*(δ A)^s)*CharTwo.two_eq_zero (R:=E)
 have l:jO ((δ D)^s+g*(δ A)^s)≤m:=by
  rw[←w] at nn ⊢
  refine s81 ?_ ?_ nn
  ·intro p
   have u:δ r≠0:=fun h=>p (by rw[h,zero_pow sn.ne'])
   have v:r≠0:=fun h=>u (by rw[h,umm])
   have t:=s81 (h:=m) (fun n=>by have o:=cw n;unfold m;clear * - o dg;omega)
     (P A le_rfl) (show W+c^16+(g+c^8)*A^s≠0 by rw[←b];exact pow_ne_zero _ v)
   rw[←b,El v] at t
   rw[El u]
   exact le_trans (mul_le_mul_of_nonneg_left ((ujh _ u).trans (by omega)) (Int.ofNat_nonneg s)) t
  ·intro p
   have u:δ A≠0:=fun h=>p (by rw[h,zero_pow sn.ne',mul_zero])
   exact P _ ((ujh _ u).trans (by omega)) p
 unfold m at l
 clear * - l
 omega

private lemma dummy81 {i t u g d:ℤ} (h:i%2=0) (e:t=2*u):
    ∃b:ℤ,i-i%2≤b∧b%2=0∧(i%2=1→b=i-1)∧
    (min (2*u) (g+2*b)≤t∧min t (g+2*b)≤2*u∧min t (2*u)≤g+2*b)∧
    t-t%2≤d+2*b∧(t%2=1→d+2*b=t-1):=by
 let w:=max 0 (max i (max (t-g) (t-d)))
 have j:0≤w:=le_max_left _ _
 have v:max i (max (t-g) (t-d))≤w:=le_max_right _ _
 have p:=max_le_iff.mp v
 have q:=max_le_iff.mp p.2
 exact ⟨2*w,by omega⟩
private lemma n0div81 {i:ℤ} (e:i%2=0): (2*i)%4=0:=by omega
private lemma n1div81 {i:ℤ} (d:ℤ) (e:i%2=0): (d+2*(2*i)-d)%8=0:=by omega
set_option maxHeartbeats 12000000
private lemma core81 (d:Data) {C O H W:E}
    (g:C^2=d.V*d.aux) (p:O^2=d.o) (h:H*d.P=C*O)
    
    (l:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    d.o*(W^2+(d.R/d.P)^2*(H/d.o))^2=d.Q+d.V^3/d.P^4:=by
 have b:=d.pivot
 have pn:=d.pn
 have on:=d.onz
 have c:d.o*d.P^2*(H/d.o)^2=d.V*d.aux:=by
  
  have f:=congrArg (·^2) h
  simp only[mul_pow,p,g] at f
  field_simp
  linear_combination f
 have e:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
  rw[l]
  unfold den at b
  field_simp
  linear_combination -(d.R)*b + (d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)
 have n:d.aux*d.R^4=d.k*d.P^4+d.V^2*d.den:=by
  unfold aux
  rw[show (d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den)*d.R^4=
   d.k*d.o^2*d.V^2*d.R^4+(d.lam*d.a^2*d.R^4*d.P^2)*d.den by ring]
  have q:d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den+d.V^2:=by
   rw[←b,add_comm (d.V^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[q,add_mul,show d.k*d.den*d.den=d.k*d.den^2 by ring,den,add_pow_char _ _ 2]
  linear_combination (d.k*d.o^2*d.V^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have v:d.k^2*d.o*d.R^2+d.k*d.V=d.Q*d.P^2:=by
  unfold V P
  rw[d.rel]
  linear_combination (d.k^2*d.o*d.R^2)*CharTwo.two_eq_zero (R:=E)
 generalize H/d.o=J0 at c ⊢
 rw[add_pow_char _ _ 2,mul_pow,e,add_pow_char _ _ 2]
 field_simp
 have m:d.V^2*d.den=d.V^2*d.P^2+d.o*d.R^2*d.V^3:=by unfold den;ring
 linear_combination d.P^4*v + d.R^4*c + d.V*n + d.V*m +
    (d.o*d.R^2*d.V^4)*CharTwo.two_eq_zero (R:=E)

private lemma pair81 {g:E} (gd:δ g≠0) (X0:E):
 ∃S U:E,X0=S^2+g*U^2 ∧ δ X0=δ g*U^2:=by
 obtain⟨U,u⟩:=(uh9 _).mp (show δ (δ X0/δ g)=0 by
   rw[uv7 _ _ gd,show δ (δ X0)=0 from uhJ (Hj _),show δ (δ g)=0 from uhJ (Hj _)]
   ring)
 have d:δ X0=δ g*U^2:=by rw[←u,mul_div_cancel₀ _ gd]
 obtain⟨S,s⟩:=(uh9 _).mp (show δ (X0+g*U^2)=0 by
   rw[ufR,TA,uhJ,d,mul_zero,add_zero,CharTwo.add_self_eq_zero])
 exact ⟨S,U,by rw[←s,add_assoc,CharTwo.add_self_eq_zero,add_zero],d⟩

private lemma pow4c81 (a b:E):(a+b)^4=a^4+b^4:=add_pow_char_pow _ _ 2 2
private lemma coef81 (d:Data) {A b c n:E} {t:ℤ} (e:d.o*A^2=d.Q+d.V^3/d.P^4)
 (q:d.Q^2=d.lam*b+ji jF*d.o^2) (bn:b≠0) (bd:jO b≤2*t)
 (w:6*jO d.V-8*jO d.P≤2*t)
 (m:ji jF=n+c^128) (nn:n≠0) (nd:jO n+2*jO d.o≤2*t)
 (r:A+c^32≠0):4*jO (A+c^32)+2*jO d.o≤2*t:=by
 have k:d.o^2*(A+c^32)^4=d.lam*b+(d.V^3/d.P^4)^2+n*d.o^2:=by
  have j:=congrArg (·^2) e
  rw[mul_pow,←pow_mul,add_pow_char _ _ 2,q,m] at j
  rw[pow4c81,←pow_mul,mul_add]
  change d.o^2*A^4+d.o^2*c^128=_
  rw[j]
  linear_combination (c^128*d.o^2)*CharTwo.two_eq_zero (R:=E)
 have h:=s81 (h:=2*t)
    (s81 (fun _=>by rw[EU d.ln bn,d.ld];linarith only[bd])
      (fun _=>by
       rw[El (div_ne_zero (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn)),
         ufz (pow_ne_zero _ d.vn) (pow_ne_zero _ d.pn),El d.vn,El d.pn]
       norm_num only[Nat.cast_ofNat]
       linarith only[w]))
    (fun _=>by rw[EU nn (pow_ne_zero _ d.onz),El d.onz];exact nd)
    (show d.lam*b+(d.V^3/d.P^4)^2+n*d.o^2≠0 by rw[←k];exact mul_ne_zero (pow_ne_zero _ d.onz) (pow_ne_zero _ r))
 rw[←k,EU (pow_ne_zero _ d.onz) (pow_ne_zero _ r),El d.onz,El r] at h
 exact (add_comm _ _).trans_le h
private lemma contact81 (d:Data) {b c n O C H B W X0 l f g:E} {t y m:ℤ}
 (q:d.Q^2=d.lam*b+ji jF*d.o^2) (bn:b≠0) (bd:jO b≤2*t)
 (w:6*jO d.V-8*jO d.P≤2*t)
 (mc:ji jF=n+c^128) (nn:n≠0) (nd:jO n+2*jO d.o≤2*t)
 (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
 (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
 (wx:W=X0+l) (gg:g^2=W+f) (gg1:g^2=H/B)
 (fe:f=d.o*d.V^2/(d.R*d.P)/B) (bs:B^2=d.o*d.V*d.P^3/d.R^5)
 (le:l^2=d.R*d.V^2/d.P^3) (B0:B≠0) (fn:f≠0)
 (cw:W+c^16≠0→8*jO (W+c^16)≤y)
 (m1:8*jO f+4*t-4*jO d.o≤m) (m2:3*y≤m)
 (r:g*(X0+c^16)+c^8*(W+c^16)≠0):
 16*jO (g*(X0+c^16)+c^8*(W+c^16))≤m:=by
 let R:=W+c^16
 let A:=W^2+(d.R/d.P)^2*(H/d.o)
 let Z0:=g*(X0+c^16)+c^8*R
 have k:g^2*l^2=(d.R/d.P)^2*(H/d.o)*f:=by
  have on:=d.onz
  have pn:=d.pn
  have rn:=d.rn
  rw[gg1,le,fe]
  field_simp
 have e:Z0^2=(A+c^32)*f+R^3:=by
  have j:X0+c^16=R+l:=by unfold R;rw[wx,add_right_comm X0 l,add_assoc (X0+c^16),CharTwo.add_self_eq_zero,add_zero]
  have j2:R^2=W^2+c^32:=by unfold R;rw[add_pow_char _ _ 2,←pow_mul]
  unfold Z0
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,j,add_pow_char _ _ 2,mul_add,k,gg,←pow_mul]
  change (W+f)*R^2+_+c^16*R^2=_
  unfold A
  have r0:W+c^16=R:=rfl
  linear_combination f*j2+R^2*r0
 have en:=d.core81 cc oo eq hw
 have j:=s81 (h:=m/8)
    (fun v=>by
      have h:=left_ne_zero_of_mul v
      have a:=d.coef81 en q bn bd w mc nn nd h
      unfold A at h ⊢;rw[EU h fn];clear * - a m1;omega)
    (fun u=>by
      have h:R≠0:=fun v=>u (by rw[v];ring)
      rw[El h]
      have k:8*jO R≤y:=cw h
      clear * - k m2;omega)
    (show (A+c^32)*f+R^3≠0 by rw[←e];exact pow_ne_zero _ r)
 rw[←e,El (show Z0≠0 from r)] at j
 change 16*jO Z0≤m
 clear * - j;omega

private def DualLoc81 (a o k p v r i l j q b u d g z:ℤ):Prop:=
 (∀ x0 ll vv xx cc ss jg:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(g+ll-(g+ll)%2≤d+2*cc)→(min (g+2*vv) (2*cc)≤ll∧min (ll) (2*cc)≤g+2*vv∧min (ll) (g+2*vv)≤2*cc)→(x0-x0%2≤d+2*xx)→(min (g+2*xx) (2*ss)≤x0∧min (x0) (2*ss)≤g+2*xx∧min (x0) (g+2*xx)≤2*ss)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(cc+vv-(cc+vv)%2≤jg)→(jg%2=0)→(cc-cc%2+vv≤jg∨vv-vv%2+cc≤jg)→(ss-ss%2+vv≤jg∨xx-xx%2+cc≤jg)→
   0≤10*p-2*v-6*r+16*l-13*j+4*u+2*jg+2*d) ∧
 (∀ x0 ll:ℤ,
   ((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(x0%2=1→(x0-1-d)%4=0)→(ll%2=1→(ll-1-d)%4=0)→
   0≤3*p-v-3*r+2*l+2*u) ∧
 (∀ x0 ll vv xx cc ss:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(g+ll-(g+ll)%2≤d+2*cc)→(min (g+2*vv) (2*cc)≤ll∧min (ll) (2*cc)≤g+2*vv∧min (ll) (g+2*vv)≤2*cc)→(x0-x0%2≤d+2*xx)→(min (g+2*xx) (2*ss)≤x0∧min (x0) (2*ss)≤g+2*xx∧min (x0) (g+2*xx)≤2*ss)→(min (2*ss) (2*z)≤2*cc∧min (2*cc) (2*z)≤2*ss∧min (2*cc) (2*ss)≤2*z)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→((cc+vv)%2=0)→
   0≤9*p-v-6*r+17*l-15*j+4*u+2*d) ∧
 (∀ x0 ll vv xx cc ss:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(g+ll-(g+ll)%2≤d+2*cc)→(min (g+2*vv) (2*cc)≤ll∧min (ll) (2*cc)≤g+2*vv∧min (ll) (g+2*vv)≤2*cc)→(x0-x0%2≤d+2*xx)→(min (g+2*xx) (2*ss)≤x0∧min (x0) (2*ss)≤g+2*xx∧min (x0) (g+2*xx)≤2*ss)→(min (2*ss) (2*z)≤2*cc∧min (2*cc) (2*z)≤2*ss∧min (2*cc) (2*ss)≤2*z)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→((cc+vv)%2=0)→
   0≤9*p-v-6*r+17*l-15*j+3*u+2*d+2*cc) ∧
 (∀ x0 ll t0 e vv xx vx gu:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(x0%2=1→d+2*xx=x0-1)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vv%2=1→vx=vv-1)→(xx%2=1→vx=xx-1)→(u-d=4*e)→(z=2*t0)→(g+xx-(g+xx)%2≤gu)→(min (g+vx) (d+xx)≤gu∧min (gu) (d+xx)≤g+vx∧min (gu) (g+vx)≤d+xx)→
   0≤5*p-2*v-3*r+4*l-j+u+2*vv+2*gu+d) ∧
 (∀ x0 ll t0 e vv xx vx a0 tt:ℤ,
   (2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(ll%2=1→d+2*vv=ll-1)→(x0%2=1→d+2*xx=x0-1)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vx%2=0)→(vv%2=1→vx=vv-1)→(xx%2=1→vx=xx-1)→(g+vv-(g+vv)%2≤d+2*e)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(min (a0) (t0+e)≤tt∧min (tt) (t0+e)≤a0∧min (tt) (a0)≤t0+e)→
   0≤9*p-2*v-6*r+13*l-8*j+3*u+2*vv+4*tt+2*d) ∧
 (∀ x0 ll t0 e vv xx vx a0 tt:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(ll%2=1→d+2*vv=ll-1)→(x0%2=1→d+2*xx=x0-1)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vx%2=0)→(vv%2=1→vx=vv-1)→(xx%2=1→vx=xx-1)→(g+vv-(g+vv)%2≤d+2*e)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(min (a0) (t0+e)≤tt∧min (tt) (t0+e)≤a0∧min (tt) (a0)≤t0+e)→
   0≤6*p-3*v-3*r+3*l+4*vv+4*tt+3*d) ∧
 (∀ x0 ll t0 e vv xx vx a0 q1:ℤ,
   (2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(x0%2=1→d+2*xx=x0-1)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vv%2=1→vx=vv-1)→(xx%2=1→vx=xx-1)→(g+vv-(g+vv)%2≤d+2*e)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(a0=t0+e)→(g+t0-(g+t0)%2≤q1)→(q1%2=0)→((g+t0)%2=1→q1=g+t0-1)→
   0≤4*p-4*r+8*l-6*j-4*g+u+4*q1+d) ∧
 (∀ x0 ll t0 e vv xx vx a0 yy q1:ℤ,
   (z%2=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(x0%2=1→d+2*xx=x0-1)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(xx%2=1→vx=xx-1)→(g+vv-(g+vv)%2≤d+2*e)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(a0=t0+e)→(g+t0-(g+t0)%2≤q1)→(q1%2=0)→((g+t0)%2=1→q1=g+t0-1)→(2*yy=g+ll-4*e)→(min (o+2*v-r-p-b) (g+4*e)≤2*yy∧min (2*yy) (g+4*e)≤o+2*v-r-p-b∧min (2*yy) (o+2*v-r-p-b)≤g+4*e)→(min (g) (z)≤yy∧min (yy) (z)≤g∧min (yy) (g)≤z)→(yy%2=1→d=yy-1)→
   0≤5*p-2*v-3*r+4*l+2*u-d-4*g+4*q1) ∧
 (∀ x0 ll t0 e vv xx vx a0 yy de:ℤ,
   (z%2=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vx%2=0)→(vv%2=1→vx=vv-1)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(a0=t0+e)→(2*yy=g+ll-4*e)→(min (o+2*v-r-p-b) (g+4*e)≤2*yy∧min (2*yy) (g+4*e)≤o+2*v-r-p-b∧min (2*yy) (o+2*v-r-p-b)≤g+4*e)→(yy-yy%2≤d)→(yy%2=1→d=yy-1)→(t0-t0%2≤t0+d-g)→(e-e%2≤de)→(e%2=1→de=e-1)→
   0≤3*p-v-2*r+3*l+2*d+4*de) ∧
 (∀ x0 ll t0 e vv xx vx a0 yy de:ℤ,
   (z%2=0)→((u-d)%4=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(ll-ll%2≤d+2*vv)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(ll%2=1→d+2*vv=ll-1)→(x0%2=1→d+2*xx=x0-1)→(vv-vv%2≤vx)→(vx%2=0)→(vv%2=1→vx=vv-1)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(a0=t0+e)→((g+t0)%2=0)→(2*yy=g+ll-4*e)→(min (o+2*v-r-p-b) (g+4*e)≤2*yy∧min (2*yy) (g+4*e)≤o+2*v-r-p-b∧min (2*yy) (o+2*v-r-p-b)≤g+4*e)→(min (g) (z)≤yy∧min (yy) (z)≤g∧min (yy) (g)≤z)→(yy-yy%2≤d)→(yy%2=1→d=yy-1)→(t0-t0%2≤t0+d-g)→(e-e%2≤de)→(e%2=1→de=e-1)→(de%2=0)→
   0≤-4*a+25*p-5*v-19*r+36*l-23*j+4*(a%2)+10*g+10*u+8*de-6*d) ∧
 (∀ x0 ll t0 e vv xx vx a0 yy:ℤ,
   (z%2=0)→(2*x0=k+r-p)→(2*ll=r+2*v-3*p)→(x0-x0%2≤d+2*xx)→(min (2*xx) (u-d)≤2*vv∧min (2*vv) (u-d)≤2*xx∧min (2*vv) (2*xx)≤u-d)→(ll=g+2*vv)→(min (g+2*xx) (2*z)≤x0∧min (x0) (2*z)≤g+2*xx∧min (x0) (g+2*xx)≤2*z)→(xx-xx%2≤vx)→(vv-vv%2≤vx)→(vv%2=1→vx=vv-1)→(g+vv-(g+vv)%2≤d+2*e)→(u-d=4*e)→(z=2*t0)→(2*a0=g+xx)→(g+vx=d+xx)→(a0=t0+e)→((g+t0)%2=0)→(2*yy=g+ll-4*e)→(min (o+2*v-r-p-b) (g+4*e)≤2*yy∧min (2*yy) (g+4*e)≤o+2*v-r-p-b∧min (2*yy) (o+2*v-r-p-b)≤g+4*e)→(yy-yy%2≤d)→(yy%2=1→d=yy-1)→(t0-t0%2≤t0+d-g)→(e%2=0)→
   0≤3*a+15*p-v-7*r+34*l-33*j-3*(a%2)+9*u+7*d-6*g)
private lemma in6 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (S:l=0\/j=0)
  (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
  (D:ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) i l)
  (po:jT x d.a+2*jT x d.R< -1->jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
  (qc2:jT x d.a+2*jT x d.R< -1→jT x d.Q-jT x d.a-2*jT x d.R≤jT x d.a)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (J:H≠0) (e:W≠0) (A:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (z:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (q:∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (n:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3):
  (rationalDerivative g=0->0≤ -jT x d.a+5*jT x d.P-4*jT x d.R-4*i+19*l-8*j+
    jT x d.a%2+3*jT x (rationalDerivative W)+jT x (rationalDerivative H)) ∧
  (rationalDerivative g≠0->rationalDerivative (W*g)=0 →
    0≤2*jT x d.P-jT x d.R+5*l+jT x (rationalDerivative g)) ∧
  (rationalDerivative g≠0 → ∀ U:E,U≠0->rationalDerivative (W*g)=rationalDerivative g*U^2 →
    ∀ I0:E,I0≠0→δ W=δ g*I0^2→W=U^2+g*I0^2→
    (δ U≠0→∀ t:E,t≠0→t=(δ U)^2+g*(δ I0)^2→
      0≤10*jT x d.P-jT x d.V-7*jT x d.R-6*i+25*l-14*j+2*jT x (δ W)+2*(jT x t+jT x (δ g))) ∧
    (δ U=0→δ I0≠0→
      0≤jT x d.a+6*jT x d.P-4*jT x d.R+14*l-9*j-jT x d.a%2+4*jT x (δ g)+4*jT x (δ I0)) ∧
    (∀ J0:E,J0≠0→4*jT x J0=jT x (δ W)-jT x (δ g)→δ J0≠0→jT x U%4=0→
      0≤jT x d.a+3*jT x d.P+jT x d.V-2*jT x d.R+11*l-9*j-jT x d.a%2+2*jT x (δ g)+4*jT x (δ J0)) ∧
    ((jT x (δ W)-jT x (δ g))%8=0→jT x U%4=0→
      0≤7*jT x d.P+jT x d.V-6*jT x d.R+19*l-14*j+jT x U+3*jT x (δ W)+jT x (δ g)) ∧
    DualLoc81 (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V) (jT x d.R) i l j (jT x d.Q) (jT x B) (jT x (δ W)) (jT x (δ g)) (jT x g) (jT x U)):=by
 have ll:=s.lo
 have u:0≤l:=by clear*-ll;omega
 have p:l≤1:=by clear*-ll;omega
 have ii:0≤ i:=by have m:=s.one;clear*-m;omega
 have jj:0≤ j:=by clear*-OT;omega
 have hp:4*j-3*l≤jT x d.P:=by have ht:=s.ht;clear*-ht OT;omega
 have fv:4*j-4*l≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
  have g:=s.v0;clear*-ll OT g;omega
 have hv:i+8*j≤2*jT x d.V+8*l+jT x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear*-ll OT g f il;omega
 have rp:(jT x d.R+jT x d.P)%2=0:=by
  rw[←Gf x d.rn d.pn]
  exact adL x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (jT x) cc
 rw[Mv x cn,Gf x d.vn an] at t
 have xh:=congrArg (jT x) eq
 rw[Gf x J d.pn,Gf x cn on] at xh
 have yo:=congrArg (jT x) oo
 rw[Mv x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*jT x H=2*jT x C+jT x d.o-2*jT x d.P:=by clear*-xh yo;omega
 have co:i-8*l+8*j≤jT x C:=by
  have b:=d.bound x s dn an j OT
  clear*-b t;omega
 have ce:jT x d.k+2*jT x d.o+3*jT x d.V≤2*jT x C ∨
     2*jT x d.a+4*jT x d.P+jT x d.V≤2*jT x C ∨
     2*jT x d.a+2*jT x d.P+jT x d.o+2*jT x d.R+2*jT x d.V≤2*jT x C:=by
  obtain⟨⟨c,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear*-c au t;omega
 obtain⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.aG9 x
 have zz:=(ayk d x e hw).1
 have zu:=(ayk d x e hw).2.1
 have zv:=(ayk d x e hw).2.2
 have dy:=zls x J dh
 obtain⟨w,jw,cv⟩:=q
 have r:j=0\/j=1:=by clear*-OT;omega
 have lj:l+j≤1:=by clear*-r p S;omega
 have N:=congrArg (jT x) bs
 rw[Mv x A,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    Gf x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),Gf x d.onz d.vn,Mv x d.pn,Mv x d.rn] at N
 norm_num only[Nat.cast_ofNat] at N
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have h:=congrArg (jT x) db
 rw[Gf x (mul_ne_zero z A) J,Gf x z A,
    Gf x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    Gf x d.onz (pow_ne_zero _ d.vn),Mv x d.vn,Gf x d.rn d.pn] at h
 norm_num only[Nat.cast_ofNat] at h
 have ca:4*j-2*l≤jT x d.k:=by have hk:=s.hk;clear*-hk OT S;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=adL x d.onz d.od
 have QE:=adL x d.qn qd
 have dw:=zls x e z
 have eu:=asM x z
 have ey:=asM x dh
 have uw:=apn x e
 have hy:=apn x J
 have F:=congrArg (jT x) gs
 rw[Mv x n,zlq x J A] at F
 have M:=zlw x (mul_ne_zero e A) J
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[Gf x e A,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    Gf x d.onz (pow_ne_zero _ d.vn),Mv x d.vn,Gf x d.rn d.pn] at M
 have tw:=zlw x (pow_ne_zero 2 e) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[Mv x e,zlq x (mul_ne_zero d.kn d.rn) d.pn,Gf x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    Gf x d.rn (pow_ne_zero _ d.vn),Mv x d.vn,Mv x d.pn] at tw
 norm_num only[Nat.cast_ofNat] at F M tw
 rw[sub_add_eq_sub_sub] at M h
 constructor
 ·intro c
  exact CV.ac9.SqCJ.jS s.ha s.ho s.hq u p ii s.sub jj lj s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po D.2.1 t1 t2 t3 hh ce co dw eu s.reg s.neg dy ey jw cv N h F M hy tw (adL x n c)
 constructor
 ·intro c zero
  have T:=zero
  rw[TA,show (0:E)=W*rationalDerivative g+W*rationalDerivative g from (CharTwo.add_self_eq_zero _).symm] at T
  have S:=congrArg (jT x) (add_right_cancel T)
  rw[Gf x z n,Gf x e c,add_comm (jT x W)] at S
  have gz:jT x (W*g)%2=0:=adL x (mul_ne_zero e n) zero
  rw[Gf x e n] at gz
  exact fII.row s.ha s.ho u p ii jj s.ek QE ca hp hv fv s.keep71 s.qord D.1.1 s.fj po t1 t2 t3 hh ce co dw dy ey jw cv N h F M hy tw (zls x n c) (asM x c) (apn x n) S
 intro c U y v I0 ii0 ei we
 have T:=v
 rw[TA,add_comm] at T
 have ht:=zlw x (mul_ne_zero c (pow_ne_zero 2 y)) (mul_ne_zero e c) (mul_ne_zero z n) T.symm
 rw[Gf x c (pow_ne_zero _ y),Mv x y,Gf x e c,Gf x z n,add_comm (jT x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero e n) (show rationalDerivative (W*g)≠0 by rw[v];exact mul_ne_zero c (pow_ne_zero _ y))
 rw[Gf x e n,v,Gf x c (pow_ne_zero _ y),Mv x y] at kt
 norm_num only[Nat.cast_ofNat] at ht kt
 have ie:2*jT x I0=jT x (δ W)-jT x (δ g):=by
  have r:=congrArg (jT x) ei
  rw[Gf x c (pow_ne_zero _ ii0),Mv x ii0] at r
  clear * - r;omega
 refine ⟨?_,?_,?_⟩
 ·intro ud t tn ht0
  have ch:=step81 x (abo n) (abo e) (abo ii0) (D:=ext U)
    (by rw[we,map_add,map_mul,map_pow,map_pow]) (t:=ext t)
    (by rw[ht0,map_add,map_mul,map_pow,map_pow,uh8,uh8]) (abo tn)
  change jT x t%2=1∨_≤jT x t∨_+2*jT x I0≤jT x t at ch
  rw[ie,←add_sub_assoc] at ch
  have aux:∃b:ℤ,jT x I0-jT x I0%2≤b∧b%2=0∧(jT x I0%2=1→b=jT x I0-1)∧
    (min (2*jT x (δ U)) (jT x g+2*b)≤jT x t∧min (jT x t) (jT x g+2*b)≤2*jT x (δ U)∧
      min (jT x t) (2*jT x (δ U))≤jT x g+2*b)∧
    jT x t-jT x t%2≤jT x (δ g)+2*b∧(jT x t%2=1→jT x (δ g)+2*b=jT x t-1):=by
   by_cases id:δ I0=0
   ·have IJ:=adL x ii0 id
    rw[id,zero_pow (by decide),mul_zero,add_zero] at ht0
    have rto:=congrArg (jT x) ht0
    rw[Mv x ud] at rto
    norm_num only[Nat.cast_ofNat] at rto
    exact dummy81 IJ rto
   have dt:δ t=δ g*(δ I0)^2:=by rw[ht0,ufR,uhJ,TA,uhJ,mul_zero,add_zero,zero_add]
   have nh:δ t≠0:=by rw[dt];exact mul_ne_zero c (pow_ne_zero _ id)
   have te:=zlw x tn (pow_ne_zero 2 ud) (mul_ne_zero n (pow_ne_zero 2 id)) ht0
   have tf:=zls x tn nh
   have tg:=apn x tn
   rw[Gf x n (pow_ne_zero _ id),Mv x id,Mv x ud] at te
   rw[dt,Gf x c (pow_ne_zero _ id),Mv x id] at tf tg
   exact ⟨_,zls x ii0 id,asM x id,apn x ii0,te,tf,tg⟩
  obtain⟨b1,ib,ic,id,ta,tb,tc⟩:=aux
  exact CV.ac9.SqCK.jS s.ha s.ho s.hq u p ii s.sub jj lj ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu s.neg dy ey jw cv N h F M uw hy tw (zls x n c) (asM x c) (apn x n) kt ht (zls x y ud) (asM x ud) (apn x y) ie ib id ta tb tc ch
 ·intro ua id
  exact CV.ac9.SqCU.jS s.ha s.ho s.hq u p ii s.sub jj lj OE s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 s.fj po t1 t2 t3 hh ce co dw eu dy ey jw cv N h F M uw hy tw (zls x n c) (asM x c) (apn x n) kt ht (adL x y ua) ie (zls x ii0 id) (asM x id) (apn x ii0)
 ·constructor
  ·intro J0 jn j0 jd ee
   exact CV.ac9.SqCV.jS s.ha s.ho s.hq u p ii s.sub jj lj s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 s.fj po t1 t2 t3 hh ce co dw s.neg dy jw N h F M uw hy tw (zls x n c) (asM x c) (apn x n) kt ht ee j0 (zls x jn jd) (apn x jn)
  constructor
  ·intro ee et
   exact CV.ac9.SqCP.jS s.ha s.ho s.hq u p ii jj lj ca hp hv fv s.keep71 s.qord D.1.1 s.fj po t1 t2 t3 hh ce co dw dy N h F M uw hy tw (zls x n c) (apn x n) kt ht (by clear * - et;omega) ee et
  have fresh81_dg1:=zls x n c
  have dg2:=asM x c
  have fresh81_dg3:=apn x n
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro x0 ll vv xx cc ss jg fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqg fresh81_jqh fresh81_jqi fresh81_jqj fresh81_jqk
   exact CV.ac9.SqCl.jS s.ha s.ho s.hq u p ii jj lj OE s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw dy ey N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqg fresh81_jqh fresh81_jqi fresh81_jqj fresh81_jqk
  ·intro x0 ll fresh81_jdd fresh81_jqx fresh81_jql fresh81_jxm fresh81_jlm
   exact CV.ac9.SqCZ.jS s.ha s.ho s.hq u p ii jj OE ca hp hv fv s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh dw eu dy jw cv N h F M uw hy tw dg2 fresh81_jdd fresh81_jqx fresh81_jql fresh81_jxm fresh81_jlm
  ·intro x0 ll vv xx cc ss fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqf fresh81_jqg fresh81_jvz
   exact CV.ac9.SqCac.jS s.ha s.ho s.hq u p ii s.sub jj lj OE s.ev ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw s.neg dy ey jw cv N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqf fresh81_jqg fresh81_jvz
  ·intro x0 ll vv xx cc ss fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqf fresh81_jqg fresh81_jvz
   exact CV.ac9.SqCad.jS s.ha s.ho s.hq u p ii s.sub jj lj s.ev ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu dy ey jw cv N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqb fresh81_jqc fresh81_jqd fresh81_jqe fresh81_jqf fresh81_jqg fresh81_jvz
  ·intro x0 ll t0 e vv xx vx gu fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jdvo jduo fresh81_jge fresh81_jd0 fresh81_jgu jgue
   exact CV.ac9.SqCba.jS s.ha s.ho s.hq u p ii jj lj ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu dy ey jw N h F M uw hy tw fresh81_dg1 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jdvo jduo fresh81_jge fresh81_jd0 fresh81_jgu jgue
  ·intro x0 ll t0 e vv xx vx a0 tt fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdu fresh81_jdv fresh81_jve jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jko
   exact CV.ac9.SqCbb.jS s.ha s.ho s.hq u p ii jj lj ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu dy ey jw cv N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdu fresh81_jdv fresh81_jve jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jko
  ·intro x0 ll t0 e vv xx vx a0 tt fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdu fresh81_jdv fresh81_jve jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jko
   exact CV.ac9.SqCbc.jS s.ha s.ho s.hq u p ii s.sub jj lj OE ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu dy jw N h F M uw hy tw fresh81_dg1 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdu fresh81_jdv fresh81_jve jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jko
  ·intro x0 ll t0 e vv xx vx a0 q1 fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jq0 fresh81_jq1 fresh81_jq2
   exact CV.ac9.SqCbd.jS s.ha s.ho s.hq u p ii s.sub jj lj ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw dy ey N h F M uw hy tw fresh81_dg1 fresh81_dg3 kt ht fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jdvo jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jq0 fresh81_jq1 fresh81_jq2
  ·intro x0 ll t0 e vv xx vx a0 yy q1 fresh81_jze fresh81_jqx fresh81_jql fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jq0 fresh81_jq1 fresh81_jq2 fresh81_jyt fresh81_jyf fresh81_jyg fresh81_jyo
   exact CV.ac9.SqCbe.jS s.ha s.ho s.hq u p ii jj lj s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw eu dy ey jw cv N h F M uw hy tw fresh81_dg1 fresh81_dg3 kt ht fresh81_jze fresh81_jqx fresh81_jql fresh81_jqd fresh81_jqg jle fresh81_jxe jderx fresh81_jdu fresh81_jdv jduo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jq0 fresh81_jq1 fresh81_jq2 fresh81_jyt fresh81_jyf fresh81_jyg fresh81_jyo
  ·intro x0 ll t0 e vv xx vx a0 yy de fresh81_jze fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe fresh81_jdu fresh81_jdv fresh81_jve jdvo fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jyt fresh81_jyf fresh81_jyd fresh81_jyo fresh81_jdk fresh81_jed jed1
   exact CV.ac9.SqCbf.jS s.ha s.ho s.hq u p ii jj lj OE ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh co dw dy ey N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe fresh81_jdu fresh81_jdv fresh81_jve jdvo fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jyt fresh81_jyf fresh81_jyd fresh81_jyo fresh81_jdk fresh81_jed jed1
  ·intro x0 ll t0 e vv xx vx a0 yy de fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdv fresh81_jve jdvo fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jqz fresh81_jyt fresh81_jyf fresh81_jyg fresh81_jyd fresh81_jyo fresh81_jdk fresh81_jed jed1 jed2
   exact CV.ac9.SqCbg.jS s.ha s.ho s.hq u p ii s.sub jj lj OE s.ev rp ca hp hv fv s.keep71 s.qord D.1.1 D.1.2 s.fj po t1 t2 t3 hh ce co dw dy jw N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jdd fresh81_jqx fresh81_jql fresh81_jqa fresh81_jqd fresh81_jqg jle fresh81_jxe jderl jderx fresh81_jdv fresh81_jve jdvo fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jqz fresh81_jyt fresh81_jyf fresh81_jyg fresh81_jyd fresh81_jyo fresh81_jdk fresh81_jed jed1 jed2
  ·intro x0 ll t0 e vv xx vx a0 yy fresh81_jze fresh81_jqx fresh81_jql fresh81_jqd fresh81_jqg jle fresh81_jxe fresh81_jdu fresh81_jdv jdvo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jqz fresh81_jyt fresh81_jyf fresh81_jyd fresh81_jyo fresh81_jdk jeven
   exact CV.ac9.SqCbi.jS s.ha s.ho s.hq u p ii jj lj OE ca hp hv fv s.keep71 s.qord D.1.1 s.fj po t1 t2 t3 hh co dw eu dy ey N h F M uw hy tw fresh81_dg1 dg2 fresh81_dg3 kt ht fresh81_jze fresh81_jqx fresh81_jql fresh81_jqd fresh81_jqg jle fresh81_jxe fresh81_jdu fresh81_jdv jdvo jgvd fresh81_jge fresh81_jd0 fresh81_jae fresh81_jvx fresh81_jke fresh81_jqz fresh81_jyt fresh81_jyf fresh81_jyd fresh81_jyo fresh81_jdk jeven qc2
private lemma flatMod81 (x:L) {X0 g U:E} (n:X0≠0) (gd:δ g≠0)
 (dx:δ X0=δ g*U^2) (du:δ U=0) (o:jT x X0%2=1):
 (jT x X0-1-jT x (δ g))%4=0:=by
 have u:U≠0:=by
  intro z
  rw[z,zero_pow (by decide),mul_zero] at dx
  have e:jT x X0%2=0:=adL x n dx
  clear * - e o;omega
 have t:=apn x n o
 have e:jT x U%2=0:=adL x u du
 rw[dx,Gf x gd (pow_ne_zero _ u),Mv x u] at t
 clear * - t e;omega

private lemma dualSite81 (x:L) {a o k p v r i l j q b:ℤ}
 {W g X0 R P J C S U V F:E}
 (loc:DualLoc81 a o k p v r i l j q b (jT x (δ W)) (jT x (δ g)) (jT x g) (2*jT x P))
 (fresh81_hqx:2*jT x X0=k+r-p) (fresh81_hql:2*jT x R=r+2*v-3*p)
 (fe:jT x F=o+2*v-r-p-b) (fn:F≠0)
 (gn:g≠0) (gd:δ g≠0) (xn:X0≠0) (rn:R≠0) (pn:P≠0) (jn:J≠0)
 (dw:δ W=δ g*J^4) (dr:δ R=δ g*V^2) (dx:δ X0=δ g*U^2)
 (er:R=C^2+g*V^2) (ex:X0=S^2+g*U^2) (su:S=C+P^2) (uv:U=V+J^2)
 (dp:δ P≠0) (yf:(g+P^2)^2=F+g*J^4):
 (δ V=0→0≤3*p-v-3*r+2*l+2*(jT x (δ W))) ∧
 (δ V≠0→
   (C≠0→ (δ (C*V)≠0→0≤10*p-2*v-6*r+16*l-13*j+4*(jT x (δ W))+2*(jT x (δ (C*V)))+2*(jT x (δ g))) ∧ (δ (C*V)=0→(0≤9*p-v-6*r+17*l-15*j+4*(jT x (δ W))+2*(jT x (δ g))) ∧ (0≤9*p-v-6*r+17*l-15*j+3*(jT x (δ W))+2*(jT x (δ g))+2*(jT x C)))) ∧
   (C=0→ (δ (g*U)≠0→0≤5*p-2*v-3*r+4*l-j+(jT x (δ W))+2*(jT x V)+2*(jT x (δ (g*U)))+(jT x (δ g))) ∧
    (δ (g*U)=0→∀ A:E,g*U=A^2→
     (∀ T:E,T=A+P*J→T≠0→(0≤9*p-2*v-6*r+13*l-8*j+3*(jT x (δ W))+2*(jT x V)+4*(jT x T)+2*(jT x (δ g))) ∧ (0≤6*p-3*v-3*r+3*l+4*(jT x V)+4*(jT x T)+3*(jT x (δ g)))) ∧
     (A=P*J→
       (δ (g*P)≠0→(0≤4*p-4*r+8*l-6*j-4*(jT x g)+(jT x (δ W))+4*(jT x (δ (g*P)))+(jT x (δ g))) ∧ (0≤5*p-2*v-3*r+4*l+2*(jT x (δ W))-(jT x (δ g))-4*(jT x g)+4*(jT x (δ (g*P))))) ∧
       (δ (g*P)=0→(δ J≠0→(0≤3*p-v-2*r+3*l+2*(jT x (δ g))+4*(jT x (δ J))) ∧ (0≤-4*a+25*p-5*v-19*r+36*l-23*j+4*(a%2)+10*(jT x g)+10*(jT x (δ W))+8*(jT x (δ J))-6*(jT x (δ g)))) ∧ (δ J=0→0≤3*a+15*p-v-7*r+34*l-33*j-3*(a%2)+9*(jT x (δ W))+7*(jT x (δ g))-6*(jT x g))))))):=by
 have fresh81_hze:(2*jT x P)%2=0:=by simp
 have hd0:2*jT x P=2*jT x P:=rfl
 have hge:jT x (δ W)-jT x (δ g)=4*jT x J:=by
  rw[dw,Gf x gd (pow_ne_zero _ jn),Mv x jn];norm_num only[Nat.cast_ofNat];abel
 have hdd:(jT x (δ W)-jT x (δ g))%4=0:=by rw[hge];simp
 have du:δ U=δ V:=by rw[uv,ufR,uhJ,add_zero]
 have ds:δ S=δ C:=by rw[su,ufR,uhJ,add_zero]
 constructor
 ·intro dv
  have fresh81_hxm:=flatMod81 x xn gd dx (du.trans dv)
  have fresh81_hlm:=flatMod81 x rn gd dr dv
  exact loc.2.1 (jT x X0) (jT x R) hdd fresh81_hqx fresh81_hql fresh81_hxm fresh81_hlm
 intro vd
 have ud:δ U≠0:=by rwa[du]
 have vn:V≠0:=fun h=>vd (by rw[h,umm])
 have un:U≠0:=fun h=>ud (by rw[h,umm])
 have rd:δ R≠0:=by rw[dr];exact mul_ne_zero gd (pow_ne_zero _ vn)
 have xd:δ X0≠0:=by rw[dx];exact mul_ne_zero gd (pow_ne_zero _ un)
 have hqa:=zls x rn rd
 have hderl:=apn x rn
 rw[dr,Gf x gd (pow_ne_zero _ vn),Mv x vn] at hqa hderl
 have fresh81_hqd:=zls x xn xd
 have hderx:=apn x xn
 rw[dx,Gf x gd (pow_ne_zero _ un),Mv x un] at fresh81_hqd hderx
 have hdu:=zls x un ud
 have hduo:=apn x un
 rw[du] at hdu hduo
 have hdv:=zls x vn vd
 have hdvo:=apn x vn
 have fresh81_hve:=asM x vd
 have fresh81_hqg:=zlw x (pow_ne_zero 2 vn) (pow_ne_zero 2 un) (pow_ne_zero 4 jn)
   (show V^2=U^2+J^4 by rw[uv,add_pow_char _ _ 2,←pow_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 rw[Mv x vn,Mv x un,Mv x jn] at fresh81_hqg
 norm_num only[Nat.cast_ofNat] at fresh81_hqg
 rw[←hge] at fresh81_hqg
 constructor
 ·intro cn
  have dg:δ (g*R)=δ g*C^2:=by
   rw[TA,dr,er,mul_add,mul_left_comm (δ g) g,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hqb:=zls x (mul_ne_zero gn rn) (show δ (g*R)≠0 by rw[dg];exact mul_ne_zero gd (pow_ne_zero _ cn))
  rw[Gf x gn rn,dg,Gf x gd (pow_ne_zero _ cn),Mv x cn] at hqb
  have fresh81_hqc:=zlw x rn (mul_ne_zero gn (pow_ne_zero 2 vn)) (pow_ne_zero 2 cn) (er.trans (add_comm _ _))
  rw[Gf x gn (pow_ne_zero _ vn),Mv x cn,Mv x vn] at fresh81_hqc
  have ze (sn:S≠0):=zlw x xn (mul_ne_zero gn (pow_ne_zero 2 un)) (pow_ne_zero 2 sn) (ex.trans (add_comm _ _))
  have nz:δ C≠0→S≠0:=fun h s=>h (by rw[←ds,s,umm])
  constructor
  ·intro cv
   have fresh81_hqh:=zls x (mul_ne_zero cn vn) cv
   rw[Gf x cn vn] at fresh81_hqh
   have fresh81_hqi:=asM x cv
   have ha:∃ss:ℤ,(min (jT x g+2*jT x U) (2*ss)≤jT x X0∧min (jT x X0) (2*ss)≤jT x g+2*jT x U∧min (jT x X0) (jT x g+2*jT x U)≤2*ss) ∧
      (δ C≠0→ss-ss%2≤jT x (δ C)):=by
    by_cases sn:S=0
    ·rw[sn,zero_pow (by decide),zero_add] at ex
     have t:=congrArg (jT x) ex
     rw[Gf x gn (pow_ne_zero _ un),Mv x un] at t
     exact ⟨max 0 (jT x X0),by clear * - t;omega,fun h=>False.elim (nz h sn)⟩
    have t:=ze sn
    rw[Gf x gn (pow_ne_zero _ un),Mv x un,Mv x sn] at t
    exact ⟨_,t,fun h=>by rw[←ds];exact zls x sn (by rwa[ds])⟩
   obtain⟨ss,fresh81_hqe,hs⟩:=ha
   have h0:=zlK x cv (TA C V)
   rw[Gf x cn vd] at h0
   have alt:jT x (δ (C*V))≥jT x C+jT x (δ V) ∨
       δ C≠0 ∧ jT x (δ C)+jT x V≤jT x (δ (C*V)):=by
    by_cases d:δ C=0
    ·left;rw[TA,d,zero_mul,zero_add,Gf x cn vd]
    rw[Gf x d vn] at h0
    exact (min_le_iff.mp h0).symm.imp_right (fun h=>⟨d,h⟩)
   have fresh81_hqj:jT x C-jT x C%2+jT x V≤jT x (δ (C*V))∨jT x V-jT x V%2+jT x C≤jT x (δ (C*V)):=by
    rcases alt with e|⟨d,t⟩
    ·right;linarith only[e,hdv]
    left;linarith only[t,zls x cn d]
   have fresh81_hqk:ss-ss%2+jT x V≤jT x (δ (C*V))∨jT x U-jT x U%2+jT x C≤jT x (δ (C*V)):=by
    rcases alt with e|⟨d,t⟩
    ·right;linarith only[e,hdu]
    left;linarith only[t,hs d]
   exact loc.1 (jT x X0) (jT x R) (jT x V) (jT x U) (jT x C) ss (jT x (δ (C*V))) fresh81_hze hdd fresh81_hqx fresh81_hql hqa hqb fresh81_hqc fresh81_hqd fresh81_hqe fresh81_hqg fresh81_hqh fresh81_hqi fresh81_hqj fresh81_hqk
  intro cv
  have fresh81_hvz:jT x (C*V)%2=0:=adL x (mul_ne_zero cn vn) cv
  rw[Gf x cn vn] at fresh81_hvz
  have sn:=nz (fun h=>mul_ne_zero cn vd (by rw[TA,h,zero_mul,zero_add] at cv;exact cv))
  let ss:=jT x S
  have fresh81_hqe:=ze sn
  rw[Gf x gn (pow_ne_zero _ un),Mv x un,Mv x sn] at fresh81_hqe
  have fresh81_hqf:=zlw x (pow_ne_zero 2 cn) (pow_ne_zero 2 sn) (pow_ne_zero 2 (pow_ne_zero 2 pn))
    (show C^2=S^2+(P^2)^2 by rw[su,add_pow_char _ _ 2,add_assoc,CharTwo.add_self_eq_zero,add_zero])
  rw[Mv x cn,Mv x sn,Mv x (pow_ne_zero _ pn),Mv x pn] at fresh81_hqf
  exact ⟨loc.2.2.1 (jT x X0) (jT x R) (jT x V) (jT x U) (jT x C) ss fresh81_hze hdd fresh81_hqx fresh81_hql hqa hqb fresh81_hqc fresh81_hqd fresh81_hqe fresh81_hqf fresh81_hqg fresh81_hvz,loc.2.2.2.1 (jT x X0) (jT x R) (jT x V) (jT x U) (jT x C) ss fresh81_hze hdd fresh81_hqx fresh81_hql hqa hqb fresh81_hqc fresh81_hqd fresh81_hqe fresh81_hqf fresh81_hqg fresh81_hvz⟩
 intro cz
 rw[cz,zero_pow (by decide),zero_add] at er
 rw[cz,zero_add] at su
 rw[su,add_comm] at ex
 have hle:=congrArg (jT x) er
 rw[Gf x gn (pow_ne_zero _ vn),Mv x vn] at hle
 have hxe:=zlw x xn (mul_ne_zero gn (pow_ne_zero 2 un)) (pow_ne_zero _ (pow_ne_zero 2 pn)) ex
 rw[Gf x gn (pow_ne_zero _ un),Mv x un,Mv x (pow_ne_zero _ pn),Mv x pn] at hxe
 have dv:δ (g*V)=δ g*J^2+δ (g*U):=by
  rw[TA,TA,du,uv,mul_add]
  linear_combination -(δ g*J^2)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·intro gn1
  have fresh81_hgu:=zls x (mul_ne_zero gn un) gn1
  rw[Gf x gn un] at fresh81_hgu
  have hgup:=asM x gn1
  have hgue:=zlw x gn1 (mul_ne_zero gn vd) (mul_ne_zero gd un)
    (by rw[TA,du,add_comm])
  rw[Gf x gn vd,Gf x gd un] at hgue
  exact loc.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x (δ (g*U))) fresh81_hze hdd fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hderx hdu hdv hdvo hduo hge hd0 fresh81_hgu hgue
 intro gu A ae
 have an:A≠0:=fun h=>mul_ne_zero gn un (by rw[ae,h,zero_pow (by decide)])
 rw[gu,add_zero] at dv
 have hgvd:=zls x (mul_ne_zero gn vn) (show δ (g*V)≠0 by rw[dv];exact mul_ne_zero gd (pow_ne_zero _ jn))
 rw[Gf x gn vn,dv,Gf x gd (pow_ne_zero _ jn),Mv x jn] at hgvd
 have hae:=congrArg (jT x) ae.symm
 rw[Mv x an,Gf x gn un] at hae
 rw[TA,du,add_comm] at gu
 have vx:=add_right_cancel (gu.trans (CharTwo.add_self_eq_zero (δ g*U)).symm)
 have fresh81_hvx:=congrArg (jT x) vx
 rw[Gf x gn vd,Gf x gd un] at fresh81_hvx
 constructor
 ·intro T et tn
  have fresh81_hko:=zlw x tn an (mul_ne_zero pn jn) et
  rw[Gf x pn jn] at fresh81_hko
  exact ⟨loc.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x T) fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hderl hderx hdu hdv fresh81_hve hdvo hduo hgvd hge hd0 hae fresh81_hvx fresh81_hko,loc.2.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x T) fresh81_hze hdd fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hderl hderx hdu hdv fresh81_hve hdvo hduo hgvd hge hd0 hae fresh81_hvx fresh81_hko⟩
 intro ap
 have fresh81_hke:=congrArg (jT x) ap
 rw[Gf x pn jn] at fresh81_hke
 let Y0:=g+P^2
 have yd:δ Y0=δ g:=by unfold Y0;rw[ufR,uhJ,add_zero]
 have yn:Y0≠0:=fun h=>gd (by rw[←yd,h,umm])
 have fresh81_hyd:=zls x yn (show δ Y0≠0 by rwa[yd])
 have fresh81_hyo:=apn x yn
 rw[yd] at fresh81_hyd fresh81_hyo
 have fresh81_hyg:=zlw x yn gn (pow_ne_zero 2 pn) (show Y0=g+P^2 from rfl)
 rw[Mv x pn] at fresh81_hyg
 have fresh81_hyf:=zlw x (pow_ne_zero 2 yn) fn (mul_ne_zero gn (pow_ne_zero 4 jn)) yf
 rw[Mv x yn,Gf x gn (pow_ne_zero _ jn),Mv x jn,fe] at fresh81_hyf
 have gy:g*V=Y0*J^2:=by
  rw[uv,mul_add,ap,mul_pow] at ae
  unfold Y0
  rw[add_mul,←ae]
  linear_combination -(g*J^2)*CharTwo.two_eq_zero (R:=E)
 have fresh81_hyt:2*jT x Y0=jT x g+jT x R-4*jT x J:=by
  have h:=congrArg (jT x) gy
  rw[Gf x gn vn,Gf x yn (pow_ne_zero _ jn),Mv x jn] at h
  clear * - h hle;omega
 constructor
 ·intro dn
  have hq0:=zls x (mul_ne_zero gn pn) dn
  have hq1:=asM x dn
  have hq2:=apn x (mul_ne_zero gn pn)
  rw[Gf x gn pn] at hq0 hq2
  exact ⟨loc.2.2.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x (δ (g*P))) fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hderx hdu hdv hdvo hduo hgvd hge hd0 hae fresh81_hvx fresh81_hke hq0 hq1 hq2,loc.2.2.2.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x Y0) (jT x (δ (g*P))) fresh81_hze fresh81_hqx fresh81_hql fresh81_hqd fresh81_hqg hle hxe hderx hdu hdv hduo hgvd hge hd0 hae fresh81_hvx fresh81_hke hq0 hq1 hq2 fresh81_hyt fresh81_hyf fresh81_hyg fresh81_hyo⟩
 intro dz
 have hqz:jT x (g*P)%2=0:=adL x (mul_ne_zero gn pn) dz
 rw[Gf x gn pn] at hqz
 rw[TA,add_comm] at dz
 have dk:=congrArg (jT x) (add_right_cancel (dz.trans (CharTwo.add_self_eq_zero (δ g*P)).symm))
 rw[Gf x gn dp,Gf x gd pn] at dk
 have fresh81_hdk:jT x P-jT x P%2≤jT x P+jT x (δ g)-jT x g:=by linarith only[dk,zls x pn dp]
 constructor
 ·intro jd
  have fresh81_hed:=zls x jn jd
  have hed1:=apn x jn
  have hed2:=asM x jd
  exact ⟨loc.2.2.2.2.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x Y0) (jT x (δ J)) fresh81_hze fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hdu hdv fresh81_hve hdvo hge hd0 hae fresh81_hvx fresh81_hke fresh81_hyt fresh81_hyf fresh81_hyd fresh81_hyo fresh81_hdk fresh81_hed hed1,loc.2.2.2.2.2.2.2.2.2.2.1 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x Y0) (jT x (δ J)) fresh81_hze hdd fresh81_hqx fresh81_hql hqa fresh81_hqd fresh81_hqg hle hxe hderl hderx hdv fresh81_hve hdvo hge hd0 hae fresh81_hvx fresh81_hke hqz fresh81_hyt fresh81_hyf fresh81_hyg fresh81_hyd fresh81_hyo fresh81_hdk fresh81_hed hed1 hed2⟩
 intro jz
 have heven:jT x J%2=0:=adL x jn jz
 exact loc.2.2.2.2.2.2.2.2.2.2.2 (jT x X0) (jT x R) (jT x P) (jT x J) (jT x V) (jT x U) (jT x (δ V)) (jT x A) (jT x Y0) fresh81_hze fresh81_hqx fresh81_hql fresh81_hqd fresh81_hqg hle hxe hdu hdv hdvo hgvd hge hd0 hae fresh81_hvx fresh81_hke hqz fresh81_hyt fresh81_hyf fresh81_hyd fresh81_hyo fresh81_hdk heven
private lemma dualSum81 (d:Data) (D:kA) (ad:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
 {W g X0 R P J C S U V F B:E}
 (loc:∀x:L,DualLoc81 (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V)
   (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x d.Q) (jT x B) (jT x (δ W)) (jT x (δ g)) (jT x g) (2*jT x P))
 (xs:X0^2=d.R/d.T) (ls:R^2=d.R*d.V^2/d.P^3)
 (fe:F=d.o*d.V^2/(d.R*d.P)/B) (fn:F≠0) (bn:B≠0)
 (gn:g≠0) (gd:δ g≠0) (xn:X0≠0) (rn:R≠0) (pn:P≠0) (jn:J≠0)
 (dw:δ W=δ g*J^4) (dr:δ R=δ g*V^2) (dx:δ X0=δ g*U^2)
 (er:R=C^2+g*V^2) (ex:X0=S^2+g*U^2) (su:S=C+P^2) (uv:U=V+J^2)
 (dp:δ P≠0) (yf:(g+P^2)^2=F+g*J^4):
 (δ V=0→0≤3*(jO d.P)-(jO d.V)-3*(jO d.R)+2*((D.n0+D.n1:ℕ):ℤ)+2*(jO (δ W))) ∧
 (δ V≠0→
   (C≠0→ (δ (C*V)≠0→0≤10*(jO d.P)-2*(jO d.V)-6*(jO d.R)+16*((D.n0+D.n1:ℕ):ℤ)-13*(D.n3:ℤ)+4*(jO (δ W))+2*(jO (δ (C*V)))+2*(jO (δ g))) ∧ (δ (C*V)=0→(0≤9*(jO d.P)-(jO d.V)-6*(jO d.R)+17*((D.n0+D.n1:ℕ):ℤ)-15*(D.n3:ℤ)+4*(jO (δ W))+2*(jO (δ g))) ∧ (0≤9*(jO d.P)-(jO d.V)-6*(jO d.R)+17*((D.n0+D.n1:ℕ):ℤ)-15*(D.n3:ℤ)+3*(jO (δ W))+2*(jO (δ g))+2*(jO C)))) ∧
   (C=0→ (δ (g*U)≠0→0≤5*(jO d.P)-2*(jO d.V)-3*(jO d.R)+4*((D.n0+D.n1:ℕ):ℤ)-(D.n3:ℤ)+(jO (δ W))+2*(jO V)+2*(jO (δ (g*U)))+(jO (δ g))) ∧
    (δ (g*U)=0→∀ A:E,g*U=A^2→
     (∀ T:E,T=A+P*J→T≠0→(0≤9*(jO d.P)-2*(jO d.V)-6*(jO d.R)+13*((D.n0+D.n1:ℕ):ℤ)-8*(D.n3:ℤ)+3*(jO (δ W))+2*(jO V)+4*(jO T)+2*(jO (δ g))) ∧ (0≤6*(jO d.P)-3*(jO d.V)-3*(jO d.R)+3*((D.n0+D.n1:ℕ):ℤ)+4*(jO V)+4*(jO T)+3*(jO (δ g)))) ∧
     (A=P*J→
       (δ (g*P)≠0→(0≤4*(jO d.P)-4*(jO d.R)+8*((D.n0+D.n1:ℕ):ℤ)-6*(D.n3:ℤ)-4*(jO g)+(jO (δ W))+4*(jO (δ (g*P)))+(jO (δ g))) ∧ (0≤5*(jO d.P)-2*(jO d.V)-3*(jO d.R)+4*((D.n0+D.n1:ℕ):ℤ)+2*(jO (δ W))-(jO (δ g))-4*(jO g)+4*(jO (δ (g*P))))) ∧
       (δ (g*P)=0→(δ J≠0→(0≤3*(jO d.P)-(jO d.V)-2*(jO d.R)+3*((D.n0+D.n1:ℕ):ℤ)+2*(jO (δ g))+4*(jO (δ J))) ∧ (0≤-4*(jO d.a)+25*(jO d.P)-5*(jO d.V)-19*(jO d.R)+36*((D.n0+D.n1:ℕ):ℤ)-23*(D.n3:ℤ)+4*(((sY.denominator (D.gj 2)).natDegree:ℤ))+10*(jO g)+10*(jO (δ W))+8*(jO (δ J))-6*(jO (δ g)))) ∧ (δ J=0→0≤3*(jO d.a)+15*(jO d.P)-(jO d.V)-7*(jO d.R)+34*((D.n0+D.n1:ℕ):ℤ)-33*(D.n3:ℤ)-3*(((sY.denominator (D.gj 2)).natDegree:ℤ))+9*(jO (δ W))+7*(jO (δ g))-6*(jO g))))))):=by
 have wd:δ W≠0:=by rw[dw];exact mul_ne_zero gd (pow_ne_zero _ jn)
 have row(x:L):=dualSite81 x (loc x)
   (X0:=X0) (by
    have e:=congrArg (jT x) xs
    rw[Mv x xn,zlq x d.rn d.tn] at e
    rw[show d.P=d.k*d.T from rfl,Gf x d.kn d.tn]
    clear * - e;omega)
   (R:=R) (by
    have e:=congrArg (jT x) ls
    rw[Mv x rn,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
      Gf x d.rn (pow_ne_zero _ d.vn),Mv x d.vn,Mv x d.pn] at e
    clear * - e;omega)
   (F:=F) (by
    rw[fe,zlq x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) bn,
       zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
       Gf x d.onz (pow_ne_zero _ d.vn),Mv x d.vn,Gf x d.rn d.pn]
    norm_num only[Nat.cast_ofNat];abel)
   fn gn gd xn rn pn jn dw dr dx er ex su uv dp yf
 constructor
 ·intro dv
  have t81:=d.aHj D ad cap _ (pow_ne_zero 2 wd) 0 0 0 3 (-1) (-3) 2 0 0 0 1 (fun x=>by
   rw[Mv x wd]
   norm_num only[Nat.cast_ofNat]
   linarith only[(row x).1 dv]) (by decide)
  rw[El wd] at t81
  norm_num only[Nat.cast_ofNat] at t81
  linarith only[t81]
 intro vd
 have vn:V≠0:=fun h=>vd (by rw[h,umm])
 constructor
 ·intro cn
  constructor
  ·intro cv
   have t81:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cv)) 0 0 0 10 (-2) (-6) 16 0 (-13) 0 1 (fun x=>by
    rw[Gf x (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cv),Gf x (pow_ne_zero 4 wd) (pow_ne_zero 2 gd),Mv x wd,Mv x gd,Mv x cv]
    norm_num only[Nat.cast_ofNat]
    linarith only[(((row x).2 vd).1 cn).1 cv]) (by decide)
   rw[EU (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cv),EU (pow_ne_zero 4 wd) (pow_ne_zero 2 gd),El wd,El gd,El cv] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
  intro cv
  constructor
  ·have t81:=d.aHj D ad cap _ (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 2 gd)) 0 0 0 9 (-1) (-6) 17 0 (-15) 0 1 (fun x=>by
    rw[Gf x (pow_ne_zero 4 wd) (pow_ne_zero 2 gd),Mv x wd,Mv x gd]
    norm_num only[Nat.cast_ofNat]
    linarith only[((((row x).2 vd).1 cn).2 cv).1]) (by decide)
   rw[EU (pow_ne_zero 4 wd) (pow_ne_zero 2 gd),El wd,El gd] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
  ·have t81:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cn)) 0 0 0 9 (-1) (-6) 17 0 (-15) 0 1 (fun x=>by
    rw[Gf x (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cn),Gf x (pow_ne_zero 3 wd) (pow_ne_zero 2 gd),Mv x wd,Mv x gd,Mv x cn]
    norm_num only[Nat.cast_ofNat]
    linarith only[((((row x).2 vd).1 cn).2 cv).2]) (by decide)
   rw[EU (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 cn),EU (pow_ne_zero 3 wd) (pow_ne_zero 2 gd),El wd,El gd,El cn] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
 intro cz
 constructor
 ·intro gu
  have t81:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 2 vn)) (pow_ne_zero 2 gu)) 0 0 0 5 (-2) (-3) 4 0 (-1) 0 1 (fun x=>by
   rw[Gf x (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 2 vn)) (pow_ne_zero 2 gu),Gf x (mul_ne_zero wd gd) (pow_ne_zero 2 vn),Gf x wd gd,Mv x vn,Mv x gu]
   norm_num only[Nat.cast_ofNat]
   linarith only[(((row x).2 vd).2 cz).1 gu]) (by decide)
  rw[EU (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 2 vn)) (pow_ne_zero 2 gu),EU (mul_ne_zero wd gd) (pow_ne_zero 2 vn),EU wd gd,El vn,El gu] at t81
  norm_num only[Nat.cast_ofNat] at t81
  linarith only[t81]
 intro gu A ae
 constructor
 ·intro T et tn
  constructor
  ·have t81:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 vn)) (pow_ne_zero 4 tn)) 0 0 0 9 (-2) (-6) 13 0 (-8) 0 1 (fun x=>by
    rw[Gf x (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 vn)) (pow_ne_zero 4 tn),Gf x (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 vn),Gf x (pow_ne_zero 3 wd) (pow_ne_zero 2 gd),Mv x wd,Mv x gd,Mv x vn,Mv x tn]
    norm_num only[Nat.cast_ofNat]
    linarith only[(((((row x).2 vd).2 cz).2 gu A ae).1 T et tn).1]) (by decide)
   rw[EU (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 vn)) (pow_ne_zero 4 tn),EU (mul_ne_zero (pow_ne_zero 3 wd) (pow_ne_zero 2 gd)) (pow_ne_zero 2 vn),EU (pow_ne_zero 3 wd) (pow_ne_zero 2 gd),El wd,El gd,El vn,El tn] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
  ·have t81:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 gd) (pow_ne_zero 4 vn)) (pow_ne_zero 4 tn)) 0 0 0 6 (-3) (-3) 3 0 0 0 1 (fun x=>by
    rw[Gf x (mul_ne_zero (pow_ne_zero 3 gd) (pow_ne_zero 4 vn)) (pow_ne_zero 4 tn),Gf x (pow_ne_zero 3 gd) (pow_ne_zero 4 vn),Mv x gd,Mv x vn,Mv x tn]
    norm_num only[Nat.cast_ofNat]
    linarith only[(((((row x).2 vd).2 cz).2 gu A ae).1 T et tn).2]) (by decide)
   rw[EU (mul_ne_zero (pow_ne_zero 3 gd) (pow_ne_zero 4 vn)) (pow_ne_zero 4 tn),EU (pow_ne_zero 3 gd) (pow_ne_zero 4 vn),El gd,El vn,El tn] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
 intro ap
 constructor
 ·intro pd
  constructor
  ·have t81:=d.aHj D ad cap _ (div_ne_zero (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn)) 0 0 0 4 0 (-4) 8 0 (-6) 0 1 (fun x=>by
    rw[zlq x (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn),Gf x (mul_ne_zero wd gd) (pow_ne_zero 4 pd),Gf x wd gd,Mv x gn,Mv x pd]
    norm_num only[Nat.cast_ofNat]
    linarith only[((((((row x).2 vd).2 cz).2 gu A ae).2 ap).1 pd).1]) (by decide)
   rw[ufz (mul_ne_zero (mul_ne_zero wd gd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn),EU (mul_ne_zero wd gd) (pow_ne_zero 4 pd),EU wd gd,El gn,El pd] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
  ·have t81:=d.aHj D ad cap _ (div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn)) gd) 0 0 0 5 (-2) (-3) 4 0 0 0 1 (fun x=>by
    rw[zlq x (div_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn)) gd,zlq x (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn),Gf x (pow_ne_zero 2 wd) (pow_ne_zero 4 pd),Mv x gn,Mv x wd,Mv x pd]
    norm_num only[Nat.cast_ofNat]
    linarith only[((((((row x).2 vd).2 cz).2 gu A ae).2 ap).1 pd).2]) (by decide)
   rw[ufz (div_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn)) gd,ufz (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 pd)) (pow_ne_zero 4 gn),EU (pow_ne_zero 2 wd) (pow_ne_zero 4 pd),El gn,El wd,El pd] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
 intro pd
 constructor
 ·intro jd
  constructor
  ·have t81:=d.aHj D ad cap _ (mul_ne_zero (pow_ne_zero 2 gd) (pow_ne_zero 4 jd)) 0 0 0 3 (-1) (-2) 3 0 0 0 1 (fun x=>by
    rw[Gf x (pow_ne_zero 2 gd) (pow_ne_zero 4 jd),Mv x gd,Mv x jd]
    norm_num only[Nat.cast_ofNat]
    linarith only[(((((((row x).2 vd).2 cz).2 gu A ae).2 ap).2 pd).1 jd).1]) (by decide)
   rw[EU (pow_ne_zero 2 gd) (pow_ne_zero 4 jd),El gd,El jd] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
  ·have t81:=d.aHj D ad cap _ (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 gn) (pow_ne_zero 10 wd)) (pow_ne_zero 8 jd)) (pow_ne_zero 6 gd)) (-4) 0 0 25 (-5) (-19) 36 0 (-23) 4 1 (fun x=>by
    rw[zlq x (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 gn) (pow_ne_zero 10 wd)) (pow_ne_zero 8 jd)) (pow_ne_zero 6 gd),Gf x (mul_ne_zero (pow_ne_zero 10 gn) (pow_ne_zero 10 wd)) (pow_ne_zero 8 jd),Gf x (pow_ne_zero 10 gn) (pow_ne_zero 10 wd),Mv x gn,Mv x wd,Mv x gd,Mv x jd]
    norm_num only[Nat.cast_ofNat]
    linarith only[(((((((row x).2 vd).2 cz).2 gu A ae).2 ap).2 pd).1 jd).2]) (by decide)
   rw[ufz (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 gn) (pow_ne_zero 10 wd)) (pow_ne_zero 8 jd)) (pow_ne_zero 6 gd),EU (mul_ne_zero (pow_ne_zero 10 gn) (pow_ne_zero 10 wd)) (pow_ne_zero 8 jd),EU (pow_ne_zero 10 gn) (pow_ne_zero 10 wd),El gn,El wd,El gd,El jd] at t81
   norm_num only[Nat.cast_ofNat] at t81
   linarith only[t81]
 intro jd
 have t81:=d.aHj D ad cap _ (div_ne_zero (mul_ne_zero (pow_ne_zero 9 wd) (pow_ne_zero 7 gd)) (pow_ne_zero 6 gn)) 3 0 0 15 (-1) (-7) 34 0 (-33) (-3) 1 (fun x=>by
  rw[zlq x (mul_ne_zero (pow_ne_zero 9 wd) (pow_ne_zero 7 gd)) (pow_ne_zero 6 gn),Gf x (pow_ne_zero 9 wd) (pow_ne_zero 7 gd),Mv x gn,Mv x wd,Mv x gd]
  norm_num only[Nat.cast_ofNat]
  linarith only[((((((row x).2 vd).2 cz).2 gu A ae).2 ap).2 pd).2 jd]) (by decide)
 rw[ufz (mul_ne_zero (pow_ne_zero 9 wd) (pow_ne_zero 7 gd)) (pow_ne_zero 6 gn),EU (pow_ne_zero 9 wd) (pow_ne_zero 7 gd),El gn,El wd,El gd] at t81
 norm_num only[Nat.cast_ofNat] at t81
 linarith only[t81]
private lemma alt81 {a b c:E} (n:a≠0) (e:a=b+c):
 (b≠0 ∧ jO a≤jO b) ∨ (c≠0 ∧ jO a≤jO c):=by
 by_cases p:b=0
 ·rw[p,zero_add] at e;exact .inr ⟨e ▸ n,e ▸ le_rfl⟩
 by_cases q:c=0
 ·rw[q,add_zero] at e;exact .inl ⟨e ▸ n,e ▸ le_rfl⟩
 rw[e] at n ⊢
 exact (le_max_iff.mp (ukm n)).imp (fun h=>⟨p,h⟩) (fun h=>⟨q,h⟩)

private lemma ch81 {a b c:E} (h:a=b+c):b=a+c:=by rw[h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
private lemma d881 (c:E):δ (c^8)=0:=by rw[show 8=4*2 by rfl,pow_mul,uhJ]
private lemma cn81 {c:E} (d:δ c≠0):c≠0:=fun h=>d (by rw[h,umm])
private lemma pn81 {c:E} {n:ℕ} (e:0<n) (h:c^n≠0):c≠0:=fun z=>h (by rw[z,zero_pow e.ne'])
private lemma cs81 {g:E} (c:E) (d:δ g≠0):g+c^8≠0:=cn81 (by rw[ufR,d881,add_zero];exact d)

private lemma center81 {W g X0 P J C S U c F:E} {m:ℤ}
 (gd:δ g≠0) (fd:2*jO (δ g)≤jO F)
 (cw:W=P^4+g*J^4) (ex:X0=S^2+g*U^2) (su:S=C+P^2)
 (cg:g+c^8≠0→2*jO (g+c^8)≤jO F)
 (cz:g*(X0+c^16)+c^8*(W+c^16)≠0→16*jO (g*(X0+c^16)+c^8*(W+c^16))≤m):
 (S+c^8+c^4*J^2≠0→16*(jO (δ g)+2*jO (S+c^8+c^4*J^2))≤m) ∧
 (g*U+c^4*C+c^8*J^2≠0→16*(jO (δ g)+2*jO (g*U+c^4*C+c^8*J^2))≤m+8*jO F):=by
 let R:=S+c^8+c^4*J^2
 let T:=g*U+c^4*C+c^8*J^2
 let Z0:=g*(X0+c^16)+c^8*(W+c^16)
 have e:Z0=T^2+(g+c^8)*R^2:=by
  unfold Z0 T R
  rw[ex,su,cw,add_pow_char C _ 2,add_pow_char (g*U+c^4*C) _ 2,
   add_pow_char (g*U) _ 2,add_pow_char (C+P^2+c^8) _ 2,add_pow_char (C+P^2) _ 2,
   add_pow_char C _ 2]
  linear_combination -(c^8*C^2+c^16*J^4)*CharTwo.two_eq_zero (R:=E)
 have r (n:R≠0):16*(jO (δ g)+2*jO R)≤m:=by
  have p:δ Z0=δ g*R^2:=by rw[e,ufR,uhJ,TA,uhJ,ufR,d881];ring
  have h:δ Z0≠0:=by rw[p];exact mul_ne_zero gd (pow_ne_zero _ n)
  have l:=ujh _ h
  rw[p,EU gd (pow_ne_zero _ n),El n] at l
  have j:16*jO Z0≤m:=cz (cn81 h)
  clear * - j l;omega
 refine ⟨r,?_⟩
 intro n
 change T≠0 at n
 change 16*(jO (δ g)+2*jO T)≤_
 rcases alt81 (pow_ne_zero 2 n) (ch81 e) with ⟨z,h⟩|⟨z,h⟩
 ·rw[El n] at h
  have j:16*jO Z0≤m:=cz z
  clear * - j h fd;omega
 have p:=pn81 (by decide:0<2) (right_ne_zero_of_mul z)
 have q:=cs81 c gd
 rw[El n,EU q (pow_ne_zero _ p),El p] at h
 have j:=r p
 have a:=cg q
 clear * - a h j;omega

private lemma cv81 {C V R g c F:E}
 (gd:δ g≠0) (vn:V≠0) (rn:R≠0)
 (dr:δ R=δ g*V^2) (er:R=C^2+g*V^2)
 (cg:g+c^8≠0→2*jO (g+c^8)≤jO F)
 (fd:2*jO (δ g)≤jO F)
 (cv:δ (C*V)≠0):
 4*jO (δ (C*V))+4*jO (δ g)≤4*jO R+jO F:=by
 let A:=C+c^4*V
 have da:δ (A*V)=δ (C*V):=by
  unfold A;rw[add_mul,mul_assoc,←sq,ufR,TA (c^4),u5L,uhJ];ring
 have n:δ (A*V)≠0:=by rwa[da]
 have an:=left_ne_zero_of_mul (cn81 n)
 have z:=ujh _ n
 rw[da,EU an vn] at z
 have rd:δ R≠0:=by rw[dr];exact mul_ne_zero gd (pow_ne_zero _ vn)
 have d:=ujh _ rd
 rw[dr,EU gd (pow_ne_zero _ vn),El vn] at d
 have e:A^2=R+(g+c^8)*V^2:=by
  unfold A;rw[add_pow_char _ _ 2,mul_pow,er]
  linear_combination -(g*V^2)*CharTwo.two_eq_zero (R:=E)
 have q:=cs81 c gd
 have u:=cg q
 have l:=ukm (show R+(g+c^8)*V^2≠0 by rw[←e];exact pow_ne_zero _ an)
 rw[←e,El an,EU q (pow_ne_zero _ vn),El vn] at l
 clear * - l z u d fd;omega
private lemma cancel81 {W g C V R S U P J c F:E} {m:ℤ}
 (gn:g≠0) (gd:δ g≠0) (vn:V≠0) (rn:R≠0) (jn:J≠0) (cn:C≠0)
 (dw:δ W=δ g*J^4) (dr:δ R=δ g*V^2) (er:R=C^2+g*V^2)
 (su:S=C+P^2) (uv:U=V+J^2) (cv:δ (C*V)=0)
 (cg:g+c^8≠0→2*jO (g+c^8)≤jO F)
 (r:S+c^8+c^4*J^2≠0→16*(jO (δ g)+2*jO (S+c^8+c^4*J^2))≤m)
 (t:g*U+c^4*C+c^8*J^2≠0→16*(jO (δ g)+2*jO (g*U+c^4*C+c^8*J^2))≤m+8*jO F):
 jO (δ W)≤jO R ∨
 16*(2*jO (δ g)+jO (δ W))≤m+8*jO F ∨
 16*(2*jO C+2*jO (δ g)+jO (δ W))≤m+16*(jO g+jO R):=by
 let A:=S+c^8+c^4*J^2
 let T:=g*U+c^4*C+c^8*J^2
 have da:δ A=δ C:=by unfold A;rw[su,ufR,ufR,ufR,uhJ,d881,TA,u5L,uhJ];ring
 have dt:δ T=δ g*(V+J^2)+g*δ V+c^4*δ C:=by
  unfold T;rw[uv,ufR,ufR,TA,ufR,TA (c^4),TA (c^8),uhJ,u5L,d881];ring
 have e:C*(δ g*J^2)=C*δ T+C*(δ g*V)+(g*V+c^4*C)*δ C:=by
  rw[TA] at cv
  rw[dt]
  linear_combination -g*cv - (C*(δ g*V)+c^4*C*δ C)*CharTwo.two_eq_zero (R:=E)
 have we:=congrArg jO dw
 rw[EU gd (pow_ne_zero _ jn),El jn] at we
 have nn:=mul_ne_zero cn (mul_ne_zero gd (pow_ne_zero 2 jn))
 have ee:=EU cn (mul_ne_zero gd (pow_ne_zero 2 jn))
 rw[EU gd (pow_ne_zero _ jn),El jn] at ee
 rcases alt81 nn e with ⟨n,h⟩|⟨n,h⟩
 ·rcases alt81 n rfl with ⟨a,b⟩|⟨a,b⟩
  ·right;left
   have p:=right_ne_zero_of_mul a
   have w:=ujh _ p
   have v:=t (cn81 p)
   rw[EU cn p] at b
   change 16*(_+2*jO T)≤_ at v
   clear * - we ee h b w v;omega
  left
  have d:=ujh _ (show δ R≠0 by rw[dr];exact mul_ne_zero gd (pow_ne_zero _ vn))
  rw[dr,EU gd (pow_ne_zero _ vn),El vn] at d
  rw[EU cn (mul_ne_zero gd vn),EU gd vn] at b
  clear * - we ee h b d;omega
 have k:=left_ne_zero_of_mul n
 have p:=right_ne_zero_of_mul n
 rw[EU k p] at h
 have l:δ A≠0:=by rwa[da]
 have w:=ujh _ l
 rw[da] at w
 have v:=r (cn81 l)
 change 16*(_+2*jO A)≤_ at v
 have q:=cs81 c gd
 have i:=cg q
 have j:(g*V+c^4*C)^2=g*R+(g+c^8)*C^2:=by
  rw[add_pow_char _ _ 2,er]
  linear_combination -(g*C^2)*CharTwo.two_eq_zero (R:=E)
 have y:=ukm (show g*R+(g+c^8)*C^2≠0 by rw[←j];exact pow_ne_zero _ k)
 rw[←j,El k,EU gn rn,EU q (pow_ne_zero _ cn),El cn] at y
 right
 rcases le_max_iff.mp y with y|y
 ·right;clear * - we ee h w v y;omega
 left;clear * - we ee h w v y i;omega

private lemma uv81 {W g U V J R:E}
 (gn:g≠0) (gd:δ g≠0) (vd:δ V≠0) (jn:J≠0)
 (dw:δ W=δ g*J^4) (er:R=g*V^2) (uv:U=V+J^2) (gu:δ (g*U)=0):
 jO (δ W)+jO (δ g)≤jO g+jO R:=by
 have vn:=cn81 vd
 have e:=congrArg jO dw
 rw[EU gd (pow_ne_zero _ jn),El jn] at e
 have f:=congrArg jO er
 rw[EU gn (pow_ne_zero _ vn),El vn] at f
 have du:δ U=δ V:=by rw[uv,ufR,uhJ,add_zero]
 have un:=cn81 (show δ U≠0 by rwa[du])
 rw[TA,du] at gu
 have y:=congrArg jO (add_right_cancel (gu.trans (CharTwo.add_self_eq_zero (g*δ V)).symm))
 rw[EU gd un,EU gn vd] at y
 have r:J^2=U+V:=by rw[uv,add_comm V,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have o:=ukm (show U+V≠0 by rw[←r];exact pow_ne_zero _ jn)
 rw[←r,El jn] at o
 have u:=ujh _ vd
 have d:=ujh _ gd
 clear * - e f y o u d;omega

private lemma kg81 {W g U J P c F A:E} {m y:ℤ}
 (gn:g≠0) (gd:δ g≠0) (jn:J≠0)
 (dw:δ W=δ g*J^4) (eq:W=P^4+g*J^4)
 (cw:W+c^16≠0→8*jO (W+c^16)≤y)
 (t:g*U+c^8*J^2≠0→16*(jO (δ g)+2*jO (g*U+c^8*J^2))≤m+8*jO F)
 (ae:g*U=A^2):
 (A+P*J≠0→
  16*(4*jO (A+P*J)+jO (δ g))≤m+8*jO F ∨
  8*(4*jO (A+P*J)+jO (δ g)-jO (δ W))≤y ∨
  4*jO (A+P*J)≤jO g+2*jO (δ W)-2*jO (δ g)) ∧
 (A=P*J→
  16*(jO g+2*jO (δ W)-jO (δ g))≤m+8*jO F ∨
  8*(jO g+jO (δ W)-jO (δ g))≤y):=by
 let T:=g*U+c^8*J^2
 have e:(A+P*J)^4=T^2+(W+c^16)*J^4+g*J^8:=by
  unfold T;rw[ae,eq,pow4c81,add_pow_char (A^2) _ 2]
  linear_combination -(c^16*J^4+g*J^8)*CharTwo.two_eq_zero (R:=E)
 have d:=congrArg jO dw
 rw[EU gd (pow_ne_zero _ jn),El jn] at d
 have v (n:T^2≠0):16*(jO (δ g)+jO (T^2))≤m+8*jO F:=by
  have u:=pn81 (by decide:0<2) n
  rw[El u];exact t u
 have w (n:(W+c^16)*J^4≠0):8*(jO ((W+c^16)*J^4)-4*jO J)≤y:=by
  have u:=left_ne_zero_of_mul n
  rw[EU u (pow_ne_zero _ jn),El jn]
  have h:=cw u;clear * - h;omega
 have k:=EU gn (pow_ne_zero 8 jn)
 rw[El jn] at k
 constructor
 ·intro n
  have z:=El (n:=4) n
  rcases alt81 (pow_ne_zero 4 n) e with ⟨h,o⟩|⟨h,o⟩
  ·rcases alt81 h rfl with ⟨h1,o1⟩|⟨h1,o1⟩
   ·left;have i:=v h1;clear * - i z o o1;omega
   right;left;have i:=w h1;clear * - i d z o o1;omega
  right;right;clear * - k d z o;omega
 intro az
 rw[az,CharTwo.add_self_eq_zero,zero_pow (by decide),add_comm] at e
 have b:g*J^8=T^2+(W+c^16)*J^4:=add_right_cancel (e.symm.trans (CharTwo.add_self_eq_zero _).symm)
 rcases alt81 (mul_ne_zero gn (pow_ne_zero _ jn)) b with ⟨h,o⟩|⟨h,o⟩
 ·left;have i:=v h;clear * - i d k o;omega
 right;have i:=w h;clear * - i d k o;omega

private lemma pdeg81 {W g V U R P J:E}
 (gn:g≠0) (gd:δ g≠0) (vn:V≠0) (pn:P≠0) (jn:J≠0)
 (er:R=g*V^2) (uv:U=V+J^2) (eq:W=P^4+g*J^4)
 (ae:g*U=(P*J)^2) (we:jO W=2*jO g) (lw:jO R<jO W):
 4*jO P=2*jO g:=by
 let J0:=g+P^2
 have n:J0≠0:=cn81 (by unfold J0;rw[ufR,uhJ,add_zero];exact gd)
 have gy:g*V=J0*J^2:=by
  rw[uv,mul_add,mul_pow] at ae
  unfold J0;rw[add_mul,←ae]
  linear_combination -(g*J^2)*CharTwo.two_eq_zero (R:=E)
 have a:=congrArg jO gy
 rw[EU gn vn,EU n (pow_ne_zero _ jn),El jn] at a
 have b:=congrArg jO er
 rw[EU gn (pow_ne_zero _ vn),El vn] at b
 by_contra h
 have y:jO g≤jO J0:=by
  have z:g=J0+P^2:=ch81 rfl
  have k:=ukm (show J0+P^2≠0 by rw[←z];exact gn)
  rw[←z,El pn] at k
  have i:P^2=J0+g:=by unfold J0;rw[add_comm g,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have t:=ukm (show J0+g≠0 by rw[←i];exact pow_ne_zero _ pn)
  rw[←i,El pn] at t
  clear * - k t h;omega
 have nw:W≠0:=by
  intro z
  have d:=congrArg rationalDerivative z
  rw[eq,ufR,u5L,TA,u5L,mul_zero,add_zero,zero_add,umm] at d
  exact mul_ne_zero gd (pow_ne_zero _ jn) d
 have i:=ukm (show P^4+g*J^4≠0 by rw[←eq];exact nw)
 rw[←eq,El pn,EU gn (pow_ne_zero _ jn),El jn] at i
 have z:=ukm (show W+g*J^4≠0 by rw[←ch81 eq];exact pow_ne_zero _ pn)
 rw[←ch81 eq,El pn,EU gn (pow_ne_zero _ jn),El jn] at z
 clear * - h a b we lw y i z;omega

private lemma gp81 {W g P J c:E} {y:ℤ}
 (gn:g≠0) (gd:δ g≠0) (pn:P≠0) (jn:J≠0) (dp:δ P≠0)
 (dw:δ W=δ g*J^4) (eq:W=P^4+g*J^4)
 (cw:W+c^16≠0→8*jO (W+c^16)≤y)
 (dd:8*jO (δ W)≤y)
 (pe:4*jO P=2*jO g)
 (h:δ (g*P)≠0):
 4*jO (δ (g*P))≤4*jO (δ g)+2*jO g ∨
 8*(4*jO (δ (g*P))+jO (δ g)-5*jO g)≤y:=by
 have a:=ukm (show δ g*P+g*δ P≠0 by rwa[←TA])
 rw[←TA,EU gd pn,EU gn dp] at a
 rcases le_max_iff.mp a with a|a
 ·left;clear * - a pe;omega
 right
 have e:(P+c^4)^4=W+c^16+g*J^4:=by rw[pow4c81,←pow_mul,eq,add_right_comm _ (g*J^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have n:δ (P+c^4)≠0:=by rwa[ufR,u5L,add_zero]
 have l:=ujh _ n
 rw[ufR,u5L,add_zero] at l
 have k:=ujh _ gd
 have w:=congrArg jO dw
 rw[EU gd (pow_ne_zero _ jn),El jn] at w
 rcases alt81 (pow_ne_zero 4 (cn81 n)) e with ⟨r,b⟩|⟨r,b⟩
 ·rw[El (cn81 n)] at b
  have v:=cw r
  clear * - a b k v l;omega
 rw[El (cn81 n),EU gn (pow_ne_zero _ jn),El jn] at b
 clear * - a b dd w l;omega

private lemma last81 {g P J c F:E} {m:ℤ}
 (gn:g≠0) (gd:δ g≠0) (pn:P≠0) (dp:δ P≠0)
 (pe:4*jO P=2*jO g)
 (cg:g+c^8≠0→2*jO (g+c^8)≤jO F)
 (fg:jO F<2*jO g)
 (r:P^2+c^8+c^4*J^2≠0→16*(jO (δ g)+2*jO (P^2+c^8+c^4*J^2))≤m)
 (pd:δ (g*P)=0):
 (δ J≠0→16*(4*jO (δ J)+jO (δ g)+jO g)≤m ∨
   4*jO (δ J)≤4*jO (δ g)-3*jO g) ∧
 (δ J=0→16*(5*jO (δ g)-2*jO g)≤m):=by
 rw[TA] at pd
 have b:=congrArg jO (add_right_cancel (pd.trans (CharTwo.add_self_eq_zero (g*δ P)).symm))
 rw[EU gd pn,EU gn dp] at b
 let A:=P+c^4+c^2*J
 have da:δ A=δ P+c^2*δ J:=by unfold A;rw[ufR,ufR,u5L,TA,uhJ];ring
 have a (dn:δ A≠0):16*(jO (δ g)+4*jO (δ A))≤m:=by
  have h:A^2=P^2+c^8+c^4*J^2:=by
   unfold A;rw[add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,←pow_mul,←pow_mul]
  have v:=r (by rw[←h];exact pow_ne_zero _ (cn81 dn))
  rw[←h,El (cn81 dn)] at v
  have z:=ujh _ dn
  clear * - z v;omega
 constructor
 ·intro jd
  have q:=cs81 c gd
  have w:=cg q
  have e:g=g+c^8+c^8:=ch81 rfl
  have cn:c≠0:=by
   intro z;rw[z,zero_pow (by decide),add_zero] at w
   clear * - w fg;omega
  have l:=ukm (show g+c^8+c^8≠0 by rwa[←e])
  rw[←e,El cn] at l
  have u:c^2*δ J=δ A+δ P:=by rw[da,add_comm (δ P),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rcases alt81 (mul_ne_zero (pow_ne_zero 2 cn) jd) u with ⟨d,h⟩|⟨_,h⟩
  ·rw[EU (pow_ne_zero _ cn) jd,El cn] at h
   have t:=a d
   left;clear * - l w fg h t;omega
  rw[EU (pow_ne_zero _ cn) jd,El cn] at h
  right;clear * - l w fg h b pe;omega
 intro jz
 rw[jz,mul_zero,add_zero] at da
 have v:=a (by rwa[da])
 rw[da] at v
 clear * - v b pe;omega
private lemma dualFinish81 (d:Data) (D:kA) (ad:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
 {W g X0 R P J F B c:E} {t ε y m:ℤ}
 (loc:∀x:L,DualLoc81 (jT x d.a) (jT x d.o) (jT x d.k) (jT x d.P) (jT x d.V)
   (jT x d.R) (TN D x) (Fb D x) (uk3 D x) (jT x d.Q) (jT x B) (jT x (δ W)) (jT x (δ g)) (jT x g) (2*jT x P))
 (xs:X0^2=d.R/d.T) (ls:R^2=d.R*d.V^2/d.P^3)
 (fe:F=d.o*d.V^2/(d.R*d.P)/B) (fn:F≠0) (bn:B≠0)
 (gn:g≠0) (gd:δ g≠0) (xn:X0≠0) (rn:R≠0) (pn:P≠0) (jn:J≠0)
 (dw:δ W=δ g*J^4) (eq:W=P^4+g*J^4) (wx:W=X0+R) (gw:g^2=W+F) (dp:δ P≠0)
 (cw:W+c^16≠0→8*jO (W+c^16)≤y)
 (cg:g+c^8≠0→2*jO (g+c^8)≤jO F)
 (cz:g*(X0+c^16)+c^8*(W+c^16)≠0→16*jO (g*(X0+c^16)+c^8*(W+c^16))≤m)
 (ye:y=t+4*ε-jO d.a-2097156-4*jO d.T)
 (ma:m=max (8*jO F+4*t-4*jO d.o) (3*y))
 (dd:8*jO (δ W)≤y)
 (fd:2*jO (δ g)≤jO F)
 (we:jO W=2*jO g) (ge:jO g=131072)
 (fg:jO F<2*jO g) (lw:jO R<jO W)
 (df:2*jO F=jO d.o+3*jO d.V+3*jO d.R-5*jO d.P)
 (dl:2*jO R=jO d.R+2*jO d.V-3*jO d.P):
 DualPay81 (jO d.a) (jO d.o) (jO d.k)
      (jO d.P) (jO d.V) (jO d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree (jO d.T) t ε:=by
 obtain⟨C,V,er,dr⟩:=pair81 gd R
 let S:=C+P^2
 let U:=V+J^2
 have ex:X0=S^2+g*U^2:=by
  have e:X0=W+R:=ch81 wx
  unfold S U;rw[e,eq,er,add_pow_char C _ 2,add_pow_char V _ 2];ring
 have dx:δ X0=δ g*U^2:=by rw[ex,ufR,uhJ,TA,uhJ,mul_zero,add_zero,zero_add]
 have yf:(g+P^2)^2=F+g*J^4:=by
  rw[add_pow_char _ _ 2,gw,eq]
  linear_combination P^4*CharTwo.two_eq_zero (R:=E)
 have s:=d.dualSum81 D ad cap loc xs ls fe fn bn gn gd xn rn pn jn dw dr dx er ex rfl rfl dp yf
 unfold DualPay81
 by_cases vd:δ V=0
 ·left;linarith only[s.1 vd,dd,ye]
 have vn:=cn81 vd
 have h:=s.2 vd
 have mc:m=8*jO F+4*t-4*jO d.o ∨
   m=3*y ∧ 8*jO F+4*t-4*jO d.o≤3*y:=by clear * - ma;omega
 obtain⟨r,w⟩:=center81 gd fd eq ex rfl cg cz
 by_cases cn:C=0
 case neg=>
  have l:=h.1 cn
  by_cases cv:δ (C*V)=0
  case neg=>
   have k:=cv81 gd vn rn dr er cg fd cv
   right;left;linarith only[l.1 cv,ye,dl,dd,k,df]
  obtain⟨ac,ax⟩:=l.2 cv
  rcases cancel81 gn gd vn rn jn cn dw dr er rfl rfl cv cg r w with z|z|z
  ·right;right;left;linarith only[z,ac,fd,dl,df]
  ·rcases mc with mm|⟨mm,_⟩
   ·right;right;right;left;linarith only[z,ac,ye,dd,mm,df]
   right;right;right;right;left;linarith only[z,ac,ye,dd,mm,df]
  rcases mc with mm|⟨mm,_⟩
  ·right;right;right;right;right;left;linarith only[z,ax,ye,dd,mm,df,dl,ge]
  right;right;right;right;right;right;left;linarith only[z,ax,ye,dd,mm,dl,ge]
 have k:=h.2 cn
 unfold S at r
 rw[cn,zero_add] at r
 rw[cn,mul_zero,add_zero] at w
 rw[cn,zero_pow (by decide),zero_add] at er
 have dv:=congrArg jO er
 rw[EU gn (pow_ne_zero _ vn),El vn] at dv
 norm_num only[Nat.cast_ofNat] at dv
 by_cases gu:δ (g*U)=0
 case neg=>
  have e:δ (g*U+c^8*J^2)=δ (g*U):=by rw[ufR,TA (c^8),d881,uhJ];ring
  have n:δ (g*U+c^8*J^2)≠0:=by rwa[e]
  have q:=ujh _ n
  rw[e] at q
  have a:=w (cn81 n)
  have ba:=k.1 gu
  rcases mc with mm|⟨mm,_⟩
  ·right;right;right;right;right;right;right;left;linarith only[ba,a,q,mm,ye,df,dd,dv,dl,ge]
  right;right;right;right;right;right;right;right;left;linarith only[ba,a,q,mm,ye,df,dd,dv,dl,ge]
 obtain⟨A,ae⟩:=(uh9 _).mp gu
 have l:=k.2 gu A ae
 have u:=uv81 gn gd vd jn dw er rfl gu
 have b:=kg81 gn gd jn dw eq cw w ae
 by_cases ap:A=P*J
 case neg=>
  have n:A+P*J≠0:=fun z=>ap (add_right_cancel (z.trans (CharTwo.add_self_eq_zero _).symm))
  obtain⟨bb,bc⟩:=l.1 _ rfl n
  rcases b.1 n with a|a|a
  ·rcases mc with mm|⟨mm,_⟩
   ·right;right;right;right;right;right;right;right;right;left;linarith only[bb,a,mm,ye,df,dd,dv,dl,ge,fd]
   right;right;right;right;right;right;right;right;right;right;left;linarith only[bb,a,mm,ye,df,dd,dv,dl,ge,fd]
  ·right;right;right;right;right;right;right;right;right;right;right;left;linarith only[bb,a,ye,df,dd,dv,dl,ge,fd]
  right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[bc,a,ye,dd,dv,dl,u]
 have pe:=pdeg81 gn gd vn pn jn er rfl eq (by rw[ae,ap]) we lw
 have p:=l.2 ap
 by_cases pd:δ (g*P)=0
 case neg=>
  obtain⟨bd,be⟩:=p.1 pd
  rcases gp81 gn gd pn jn dp dw eq cw dd pe pd with z|z
  ·right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,be,ye,dd,df,ge,fd]
  right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,bd,ye,dd,ge]
 have v:=p.2 pd
 have g0:=last81 gn gd pn dp pe cg fg r pd
 by_cases jd:δ J=0
 case neg=>
  obtain⟨bf,bg⟩:=v.1 jd
  rcases g0.1 jd with z|z
  ·rcases mc with mm|⟨mm,_⟩
   ·right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,bf,mm,df,ge,fd]
   right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,bf,mm,df,ge,fd,ye]
  right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,bg,ge,ye,dd,dl,u]
 have bi:=v.2 jd
 have z:=g0.2 jd
 rcases b.2 ap with a|a
 ·rcases mc with mm|⟨mm,sc⟩
  ·right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;linarith only[z,bi,a,ge,df,ye,dd,mm]
  right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;constructor
  ·linarith only[sc,df,ye]
  linarith only[bi,a,ge,df,ye,dd,mm,fd]
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;linarith only[bi,a,ge,df,ye,fd]

lemma ikC (d:Data) (D:kA) (ad:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
    (s:∀x:L,Site d x (TN D x) (Fb D x))
    (j:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
    (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
    (po:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
    (qc2:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤jT x d.a)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (t ε:ℤ) (nd:jO N≤t+4194300+4*ε)
    {b0:E} (qq:d.Q^2=d.lam*b0+ji jF*d.o^2) (fresh81_b0n:b0≠0) (b0d:jO b0≤2*t)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (z:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
    (wf:2*jO (rationalDerivative H)+4*jO d.R≤4*jO d.P+(t+jO d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P))
    {W B:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (h:rationalDerivative W≠0) (bn:B≠0)
    (dw:8*jO (rationalDerivative W)≤t+4*ε-jO d.a-2097156-4*jO d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (wa:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (hb:rationalDerivative (H*B)=0)
    (wb:jO d.k+jO d.R-jO d.P=524288)
    (EV:jO d.o+3*jO d.V+3*jO d.R-5*jO d.P<524288)
    (we:jO d.R+2*jO d.V-3*jO d.P≤
      jO d.o+3*jO d.V+3*jO d.R-5*jO d.P)
    (r:31≤4*(jO d.o+3*jO d.V+3*jO d.R-5*jO d.P))
    (J:t+4*ε-jO d.a-2097156-4*jO d.T≤
      4*(jO d.o+3*jO d.V+3*jO d.R-5*jO d.P))
    (u:4*(jO d.R+2*jO d.V-3*jO d.P)≤t+4*ε-jO d.a-2097156-4*jO d.T)
    (yy:127≤t+4*ε-jO d.a-2097156-4*jO d.T)
    (o2:127+2*jO d.o≤2*t) (v2:6*jO d.V-8*jO d.P≤2*t):
    eog (jO d.a) (jO d.o) (jO d.k)
      (jO d.P) (jO d.V) (jO d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree (jO d.T) t ε ∨
    DualPay81 (jO d.a) (jO d.o) (jO d.k)
      (jO d.P) (jO d.V) (jO d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree (jO d.T) t ε:=by
 have cN:jO N-jO d.a-6291456-4*jO d.T≤
       t+4*ε-jO d.a-2097156-4*jO d.T:=by linarith only[nd]
 obtain⟨y,v,F,b,xn,ln,fn,m,xs,ls,wx,fe,gs,gw,dx,dl,df,dg,S⟩:=
  d.iHR norm nn z bn fl wa bs be hb wb EV we r (cN.trans J)
 have ew:2*jO W=524288:=by
  have n:=ukm (show W+F≠0 by rw[←gw];exact pow_ne_zero 2 m)
  have fw:W=b^2+F:=by rw[gw,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have p:=ukm (show b^2+F≠0 by rwa[←fw])
  rw[←gw,El m] at n
  rw[←fw,El m] at p
  clear*-n p dg df EV
  omega
 have l (x:L):=d.in6 x (s x) (a5j D x) (j x) (extra x) (po x) (qc2 x)
   qd fr dn an cn on z wn bn cc oo eq hw dh h bs be de (cv x) hb m gs wa
 by_cases c:rationalDerivative b=0
 ·left;left
  have f:=d.aHj D ad cap _ (mul_ne_zero (pow_ne_zero 3 h) dh) (-1) 0 0 5 0 (-4) 19 (-4) (-8) 1 1 (fun x=>by
    rw[Gf x (pow_ne_zero _ h) dh,Mv x h]
    norm_num only[Nat.cast_ofNat]
    linarith only[(l x).1 c]) (by decide)
  rw[EU (pow_ne_zero _ h) dh,El h] at f
  norm_num only[Nat.cast_ofNat] at f
  linarith only[f,dw,wf]
 have gu:=S c
 by_cases wg:rationalDerivative (W*b)=0
 ·left;right;left
  have f:=d.aHj D ad cap _ c 0 0 0 2 0 (-1) 5 0 0 0 1 (fun x=>by
    linarith only[(l x).2.1 c wg]) (by decide)
  rw[TA,show (0:E)=W*rationalDerivative b+W*rationalDerivative b from (CharTwo.add_self_eq_zero _).symm] at wg
  have M:=congrArg jO (add_right_cancel wg)
  rw[EU h m,EU wn c] at M
  linarith only[f,ew,dg,M,dw]
 obtain⟨U,uu⟩:=(uh9 _).mp (show rationalDerivative (rationalDerivative (W*b)/rationalDerivative b)=0 by
   rw[uv7 _ _ c,show rationalDerivative (rationalDerivative (W*b))=0 from uhJ (Hj _),
     show rationalDerivative (rationalDerivative b)=0 from uhJ (Hj _)]
   ring)
 have un:U≠0:=by intro e;apply div_ne_zero wg c;rw[uu,e,zero_pow (by decide)]
 have wc:rationalDerivative (W*b)=rationalDerivative b*U^2:=by rw[←uu,mul_div_cancel₀ _ c]
 obtain⟨I0,it⟩:=(uh9 _).mp (show δ (δ W/δ b)=0 by
   rw[uv7 _ _ c,show δ (δ W)=0 from uhJ (Hj _),show δ (δ b)=0 from uhJ (Hj _)]
   ring)
 have i:I0≠0:=by intro e;apply div_ne_zero h c;rw[it,e,zero_pow (by decide)]
 have ei:δ W=δ b*I0^2:=by rw[←it,mul_div_cancel₀ _ c]
 have we0:=we
 have we:W=U^2+b*I0^2:=by
  rw[←uu,TA,ei,add_div,add_assoc,mul_div_cancel_right₀ _ c, mul_assoc (δ b),mul_div_cancel_left₀ _ c]
  linear_combination -(b*I0^2)*CharTwo.two_eq_zero (R:=E)
 have loc (x:L):=(l x).2.2 c U un wc I0 i ei we
 obtain⟨z0,n0,fresh81_mm0,nn0,fresh81_nd0,w0,g0⟩:=d.approx81 norm nn xs ln wx fn gw cN yy
    (by linarith only[u,dl]) (by linarith only[J,df])
 have mix:=mix81 (s:=2) (Or.inl rfl) i c h we ei w0 g0 dw (by linarith only[gu,df])
 by_cases A:δ U=0
 case neg=>
  left;right;right;left
  let t0:=(δ U)^2+b*(δ I0)^2
  have tn:t0≠0:=by
   by_cases id:δ I0=0
   ·unfold t0;rw[id,zero_pow (by decide),mul_zero,add_zero];exact pow_ne_zero _ A
   intro r
   have p:=congrArg rationalDerivative r
   unfold t0 at p
   rw[ufR,uhJ,TA,uhJ,mul_zero,add_zero,zero_add,umm] at p
   exact mul_ne_zero c (pow_ne_zero _ id) p
  have f:=d.aHj D ad cap _ (mul_ne_zero (mul_ne_zero h c) tn) 0 0 0 10 (-1) (-7) 25 (-6) (-14) 0 2 (fun x=>by
   rw[Gf x (mul_ne_zero h c) tn,Gf x h c]
   linarith only[(loc x).1 A t0 tn rfl]) (by decide)
  rw[EU (mul_ne_zero h c) tn,EU h c] at f
  have zt:=mix tn
  change 8*(jO t0+_)≤_ at zt
  linarith only[f,dw,zt,df]
 by_cases B0:δ I0=0
 case neg=>
  left;right;right;right;left
  have up:=mix (by rw[A,zero_pow (by decide),zero_add];exact mul_ne_zero m (pow_ne_zero _ B0))
  rw[A,zero_pow (by decide),zero_add,EU m (pow_ne_zero _ B0),El B0] at up
  have f:=d.aHj D ad cap _ (mul_ne_zero c B0) 1 0 0 6 0 (-4) 14 0 (-9) (-1) 4 (fun x=>by
    rw[Gf x c B0]
    linarith only[(loc x).2.1 A B0]) (by decide)
  rw[EU c B0] at f
  norm_num only[Nat.cast_ofNat] at up
  linarith only[f,dg,up,gu,df]
 obtain⟨K0,ke⟩:=(uh9 _).mp A
 obtain⟨J0,je⟩:=(uh9 _).mp B0
 have kn:K0≠0:=fun r=>un (by rw[ke,r,zero_pow (by decide)])
 have jn:J0≠0:=fun r=>i (by rw[je,r,zero_pow (by decide)])
 by_cases kk0:δ K0=0
 case neg=>
  right
  have w4:W=K0^4+b*J0^4:=by rw[we,ke,je,←pow_mul,←pow_mul]
  have e4:δ W=δ b*J0^4:=by rw[ei,je,←pow_mul]
  let y0:=t+4*ε-jO d.a-2097156-4*jO d.T
  let m0:=max (8*jO F+4*t-4*jO d.o) (3*y0)
  have cz:=d.contact81 (m:=m0) qq fresh81_b0n b0d v2 fresh81_mm0 nn0 (by linarith only[o2,fresh81_nd0])
    cc oo eq hw wx gw gs fe bs ls bn fn w0 (le_max_left _ _) (le_max_right _ _)
  have loc0 (x:L):= (loc x).2.2.2.2
  refine d.dualFinish81 D ad cap (P:=K0) (fun x=>?_) xs ls fe fn bn m c xn ln kn jn e4 w4 wx gw kk0
    w0 g0 cz rfl rfl dw (by linarith only[gu,df]) (by linarith only[ew,dg]) (by linarith only[dg])
    (by linarith only[EV,df,dg]) (by linarith only[dl,we0,EV,ew]) df dl
  have z1:=loc0 x
  rw[ke,Mv x kn] at z1
  exact z1
 left;right;right;right;right
 have ez (x:L):jT x U%4=0:=by
  rw[ke,Mv x kn]
  exact n0div81 (adL x kn kk0)
 by_cases jd:δ J0=0
 case neg=>
  left
  have w4:W=K0^4+b*J0^4:=by rw[we,ke,je,←pow_mul,←pow_mul]
  have e4:δ W=δ b*J0^4:=by rw[ei,je,←pow_mul]
  have up:=mix81 (s:=4) (Or.inr rfl) jn c h w4 e4 w0 g0 dw (by linarith only[gu,df])
    (by rw[kk0,zero_pow (by decide),zero_add];exact mul_ne_zero m (pow_ne_zero _ jd))
  rw[kk0,zero_pow (by decide),zero_add,EU m (pow_ne_zero _ jd),El jd] at up
  have f:=d.aHj D ad cap _ (mul_ne_zero c (pow_ne_zero 2 jd)) 1 0 0 3 1 (-2) 11 0 (-9) (-1) 2 (fun x=>by
    rw[Gf x c (pow_ne_zero _ jd),Mv x jd]
    norm_num only[Nat.cast_ofNat]
    have u4:4*jT x J0=jT x (δ W)-jT x (δ b):=by
      rw[e4,Gf x c (pow_ne_zero _ jn),Mv x jn];norm_num only[Nat.cast_ofNat];abel
    linarith only[(loc x).2.2.1 J0 jn u4 jd (ez x)]) (by decide)
  rw[EU c (pow_ne_zero _ jd),El jd] at f
  norm_num only[Nat.cast_ofNat] at f up
  linarith only[f,dg,up,gu,df]
 right
 have e:=mul_ne_zero c un
 have a0:=mul_ne_zero (pow_ne_zero 3 h) e
 have f:=d.aHj D ad cap _ a0 0 0 0 7 1 (-6) 19 0 (-14) 0 1 (fun x=>by
    rw[Gf x (pow_ne_zero _ h) e,Gf x c un,Mv x h]
    norm_num only[Nat.cast_ofNat]
    have ij:=adL x jn jd
    have kk:=adL x kn kk0
    have yy:=(loc x).2.2.2.1 (by rw[ei,Gf x c (pow_ne_zero _ i),Mv x i,je,Mv x jn];norm_num only[Nat.cast_ofNat];exact n1div81 _ ij)
      (by rw[ke,Mv x kn];norm_num only[Nat.cast_ofNat];exact n0div81 kk)
    linarith only[yy]) (by decide)
 rw[EU (pow_ne_zero _ h) e,EU c un,El h] at f
 have r0:=wc
 rw[TA] at r0
 have tz:=ukm (show δ W*b+W*δ b≠0 by rw[r0];exact mul_ne_zero c (pow_ne_zero _ un))
 rw[r0,EU c (pow_ne_zero _ un),El un,EU h m,EU wn c] at tz
 norm_num only[Nat.cast_ofNat] at f tz
 rcases le_max_iff.mp tz with tz|tz <;>linarith only[tz,f,J,dw,gu,EV,ew,dg]
set_option maxHeartbeats 4700000 in
lemma iVZ (d:Data) (D:kA) (U:d.a=ji (D.gj 2)) (cap:∀i,D.k i≤3)
    (j:∀x:L,Site d x (TN D x) (Fb D x))
    (f:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
    (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
    (po:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
    (qc2:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤jT x d.a)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (t ε:ℤ) (nd:jO N≤t+4194300+4*ε)
    {b0:E} (qq:d.Q^2=d.lam*b0+ji jF*d.o^2) (fresh81_b0n:b0≠0) (b0d:jO b0≤2*t)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (v:H≠0)
    (cc:C^2=d.V*d.aux) (A:O^2=d.o) (y:H*d.P=C*O) (r:rationalDerivative H≠0)
    (nc:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R)
    (c:2*jO (rationalDerivative H)+4*jO d.R≤4*jO d.P+(t+jO d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P)):
    cQZ (jO d.a) (jO d.o) (jO d.k)
      (jO d.P) (jO d.V) (jO d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree (jO d.T) t ε:=by
 unfold cQZ
 have S:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,kd,fl]
  ring
 obtain⟨W,hw,n⟩:=f4p d kd qd S gl
 by_cases ne:2*jO d.V=jO d.k+2*jO d.P
 ·exact .inl ne
 right
 have p:W≠0:=by
  intro hz
  rw[hz,zero_pow (by decide:2≠0)] at n
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=
   add_right_cancel (n.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have b:=congrArg jO h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,EU d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     EU d.rn (pow_ne_zero 2 d.vn),El d.vn,El d.pn] at b
  clear*-b ne;omega
 have wa (x:L):=d.ikF x (j x) (a5j D x) (f x) (extra x) (po x) qd S dn an
    cn on v p cc A y hw r (cv x)
 by_cases l:rationalDerivative W=0
 ·left
  have vd:rationalDerivative d.V=0:=by
   rw[V,d.rel,TA,kd,ufR,TA,TA d.Q,d.od,qd,uhJ,uhJ];ring
  obtain⟨B,J,db,F,M⟩:=d.ikD cc A y hw p l S vd r
  have loc (x:L):0≤ -jT x d.P+jT x d.V+2*jT x d.R+7*Fb D x-2*uk3 D x+jT x (rationalDerivative B) ∧
      0≤jT x d.a-jT x d.a%2-3*jT x d.P+jT x d.V+5*jT x d.R-2*TN D x+8*Fb D x-8*uk3 D x+2*jT x (rationalDerivative B):=by
   have o:=congrArg (jT x) F
   rw[Mv x J,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
      Gf x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),Gf x d.onz d.vn,Mv x d.pn,Mv x d.rn] at o
   norm_num only[Nat.cast_ofNat] at o
   have q:=congrArg (jT x) M
   rw[Gf x p db,add_comm] at q
   exact (wa x).1 _ _ (adL x p l) o (zls x J db) q
  have s:=d.aHj D U cap _ db 0 0 0 (-1) 1 2 7 0 (-2) 0 1 (fun x=>by linarith only[(loc x).1]) (by decide)
  have s2:=d.aHj D U cap _ db 1 0 0 (-3) 1 5 8 (-2) (-8) (-1) 2 (fun x=>by linarith only[(loc x).2]) (by decide)
  have e:=congrArg jO M
  rw[EU p db] at e
  have z:=d.enX n p ne
  exact ⟨by linarith only[c,s,e,z],by linarith only[c,s2,e,z]⟩
 right
 have sn:=mul_ne_zero r (pow_ne_zero 3 l)
 have s:=d.aHj D U cap _ sn 0 0 0 6 1 (-3) 25 (-2) (-17) 0 1 (fun x=>by
  have u:=((wa x).2 _ (zls x p l)).1
  rw[Gf x r (pow_ne_zero _ l),Mv x l,show ((3:ℕ):ℤ)=3 by rfl]
  linarith only[u]) (by decide)
 rw[EU r (pow_ne_zero _ l),El l] at s
 rw[show ((3:ℕ):ℤ)=3 by rfl] at s
 rcases d.in8 fl norm nn n l with b|b|b
 ·left
  refine⟨by linarith only[s,nd,b,c],?_⟩
  obtain⟨B,J,F,be,M⟩:=d.irE cc A y hw p S
  have m (x:L):=d.contactHBSite79 x (j x) (a5j D x) (f x) (extra x) (po x)
    qd S dn an cn on v p J cc A y hw r l F be M (cv x)
  have dw:8*jO (rationalDerivative W)≤t+4*ε-jO d.a-2097156-4*jO d.T:=by
   linarith only[nd,b]
  unfold dyh
  by_cases hb:rationalDerivative (H*B)=0
  ·right;right
   refine⟨?_,d.ikC D U cap j f extra po qc2 kd qd fl gl nn norm t ε nd qq fresh81_b0n b0d dn an cn on v cc A y r nc c cv S p l J dw hw M n F be hb⟩
   have wp:=mul_ne_zero l v
   have zz:=d.aHj D U cap _ wp (-1) (-1) 0 5 0 (-3) 24 (-4) (-11) 1 2 (fun x=>by
    rw[Gf x l v]
    linarith only[(m x).1 hb]) (by decide)
   rw[EU l v] at zz
   have oe:=congrArg jO A
   rw[El on,show ((2:ℕ):ℤ)=2 by rfl] at oe
   have ce:=congrArg jO y
   rw[EU v d.pn,EU cn on] at ce
   linarith only[zz,dw,nc,oe,ce]
  have zn:=d.aHj D U cap _ hb 0 (-1) 0 0 (-1) 3 7 0 (-8) 0 1 (fun x=>by
    linarith only[(m x).2 hb]) (by decide)
  have lw:=d.enX n p ne
  rcases d.icz cn on v p J A y nc F M r l hb with ha|wb
  ·left;linarith only[ha,zn,dw,lw]
  ·right;left;linarith only[wb,zn,c,lw]
 ·right;left;linarith only[s,b,c]
 ·right;right;linarith only[s,b,c]

end Data

def cu9 (a o k u r T b l i j z t ε:ℤ):Prop:=
 let p:=k+T
 let v:=k+u
 dy6 a o k p v r l i j z T t ε ∨
 ((2*k-4*r≤2*(t+o)/\b≤2*t/\7+2*o≤2*t) →
   (-5*v-28*l+4*i+20*j+2*r≤2*p+t+o ∧ ¬ dAd a o p v r l i j (t+o) (Data.cQ0 a o k p v r l i j z t) (Data.cQZ a o k p v r l i j z T t ε)))

namespace Data
variable (d:Data) (D:kA)
 (GA:∀x:L,Site d x (TN D x) (Fb D x))
 (cap:∀i,D.k i≤3)
 (bdx:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 (extra:∀x:L,ayg (jT x d.a) (jT x d.k) (jT x d.V) (jT x d.R) (jT x d.Q) (TN D x) (Fb D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include GA cap bdx extra kd qd fl gl gd

set_option maxHeartbeats 3200000
lemma iWK
    (p:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤4*jT x d.o+4*jT x d.R+7)
    (qc2:∀x:L,jT x d.a+2*jT x d.R< -1 →
      jT x d.Q-jT x d.a-2*jT x d.R≤jT x d.a)
    {b H:E} (f:d.Q^2=d.lam*b+ji jF*d.o^2) (g:b≠0)
    (m:H≠0) (norm:H/d.a=(ji jF)^3*d.R^4+(ji jF)^4*d.T^4)
    (t ε:ℤ) (l:jO H≤t+4194300+4*ε) (e:d.a=ji (D.gj 2)):
    cu9 (jO d.a) (jO d.o) (jO d.k) (jO d.u)
     (jO d.R) (jO d.T) (jO b) ((D.n0+D.n1:ℕ):ℤ)
     D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree t ε:=by
 unfold cu9
 dsimp only
 have s:jO d.P=jO d.k+jO d.T:=EU d.kn d.tn
 have v:jO d.V=jO d.k+jO d.u:=EU d.kn d.un
 rw[←s,←v]
 by_cases c:rationalDerivative (d.a*d.P)=0
 ·exact .inl (d.eLo D GA cap bdx extra kd qd fl gl gd m norm t ε l e c)
 right
 rintro⟨y,j,z⟩
 have q (h:rationalDerivative (d.a*d.P)≠0):
     2*jO (rationalDerivative (d.a*d.P))+2*jO d.R≤2*jO d.P+(t+jO d.o):=by
  have r:=d.iDH f g gl qd gd kd fl h
  clear*-y j z r
  omega
 have n:=d.iUP D GA cap bdx extra kd qd fl gl gd
 refine⟨by linarith only[n c,q c],?_⟩
 intro w
 apply c
 apply iQg d D GA cap bdx (fun x=>(extra x).1.1) kd qd fl gl (t+jO d.o)
   (d.i1E D e cap GA bdx extra kd qd fl gl f g j p)
   (d.iVZ D e cap GA bdx extra p qc2 kd qd fl gl m norm t ε l f g j)
 ·simpa only[Nat.cast_add] using w
 ·exact q
 ·exact n
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

lemma l5l {D:kA}
  (s:pX D) (p0:s.P0≠0)
  (p q r:K[X]) (w:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative) (t:r^2=(D.gj 1*D.gj 0).derivative)
  (On:Hj (St D)≠0)
  (qd:q.derivative=0) (m:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀i,D.k i≤3) (S:R≠0)
  (n: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  Bound ((D.gj 2).natDegree) (jO (Hj (St D)))
    (jO (PE p q r)) (jO (Uy s q r))
    (jO R) (jO T) (D.n0+D.n1) D.n1 (jO (St D)) (sY.denominator (D.gj 2)).natDegree D.n3
    (((D.W_F:ℤ)-5242874)+4*max 0 (jO (Ec s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*jO T) ∧
    (cPZ ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (jO (PE p q r))
       (jO T) ((D.n0+D.n1:ℕ):ℤ) (max 0 (jO (Ec s)-wY)) (sY.denominator (D.gj 2)).natDegree →
     cu9 (D.gj 2).natDegree (jO (Hj (St D)))
      (jO (PE p q r)) (jO (Uy s q r))
      (jO R) (jO T) (jO (St D))
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (sY.denominator (D.gj 2)).natDegree
      ((D.W_F:ℤ)-5242874) (max 0 (jO (Ec s)-wY))):=by
 have O:D.gj 1≠0:=fun z=> p0 (egZ s z)
 have bN:St D≠0:=div_ne_zero (nz _ (mul_ne_zero D.GV O)) Mn
 let k:=PE p q r
 let u:=Uy s q r
 let Q:=ji q
 let a:=ji (D.gj 2)
 let o:=Hj (St D)
 let v:=ji (C (jF.coeff 1))
 have kn:k≠0:=ukF s p q r p2 f t
 have un:u≠0:=ukT s p0 q r f t
 have qN:Q≠0:=nz _ w
 have W:a≠0:=nz _ D.GV
 have ln:v≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:jO v=0:=by unfold v;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have F:rationalDerivative Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:rationalDerivative o=0:=by
  change rationalDerivative (Q*o)=0 at m
  rw[TA,F,zero_mul,zero_add] at m
  exact(mul_eq_zero.mp m).resolve_left qN
 obtain⟨we,_,kd⟩:=u4w s p q r p2 f t R T norm
 have N:rationalDerivative k=0:=by
  change rationalDerivative k=umN D q*R^2 at kd
  rw[kd,m,zero_mul]
 have wg:u=o*R^2+Q*T^2:=by
  unfold u Uy
  rw[add_comm (ji r),we,mul_comm ((ji jF)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:rationalDerivative u=0:=by
  rw[wg,ufR,TA,TA,od,F,
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,v,W,qN,On,kn,un,S,Tn,ln,fun x=> uiZ x _,ld,
  wg,utn s p q r p2 f t R T norm,od⟩
 have vd:rationalDerivative d.V=0:=by
  change rationalDerivative (k*u)=0
  rw[TA,N,ud,mul_zero,zero_mul,zero_add]
 obtain⟨γ,γ4,wc⟩:=u0r s p q p2 f R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(ji (C γ)^2)^2=v:=by
  unfold v
  rw[←γ4,map_pow,map_pow];ring
 have qc2 (x:L) (hx:Data.jT x d.a+2*Data.jT x d.R< -1):
     Data.jT x d.Q-Data.jT x d.a-2*Data.jT x d.R≤Data.jT x d.a:=by
  change Data.jT x a+2*Data.jT x R< -1 at hx
  change Data.jT x Q-Data.jT x a-2*Data.jT x R≤Data.jT x a
  let U:=rationalDerivative (a*Ec s)
  let V:=rationalDerivative (a*ji p)
  let qcZ:=ji (C γ)
  have zn:qcZ≠0:=nz _ (C_ne_zero.mpr gn)
  have eq:ji jF*(a*qcZ*R)^2=Q*(a*Ec s)+a*ji p:=by
   calc
    _ = a*(ji jF*a*(qcZ*R)^2) := by ring
    _ = a*(Q*Ec s+ji p) := by rw[←wc]
    _ = _ := by ring
  have der:=congrArg rationalDerivative eq
  rw[TA,uhJ,mul_zero,add_zero,ufU,ue4.1,ufR,TA,F,zero_mul,zero_add] at der
  change v*(a*qcZ*R)^2=Q*U+V at der
  have wn:v*(a*qcZ*R)^2≠0:=mul_ne_zero ln (pow_ne_zero _ (mul_ne_zero (mul_ne_zero W zn) S))
  have wo:Data.jT x (v*(a*qcZ*R)^2)=2*(Data.jT x a+Data.jT x R):=by
   rw[Data.Gf x ln (pow_ne_zero _ (mul_ne_zero (mul_ne_zero W zn) S)),
      Data.Mv x (mul_ne_zero (mul_ne_zero W zn) S),
      Data.Gf x (mul_ne_zero W zn) S,Data.Gf x W zn]
   change ord x (ext v)+((2:ℕ):ℤ)*(Data.jT x a+ord x (ext qcZ)+Data.jT x R)=_
   have hz:ord x (ext qcZ)=0:=uiZ x _
   rw[hz]
   have hv:ord x (ext v)=0:=uiZ x _
   clear * - hv
   omega
  have bound (hn:V≠0):Data.jT x a-1≤Data.jT x V:=by
   have pn:ji p≠0:=by
    intro z
    apply hn
    dsimp only[V]
    rw[z,mul_zero,umm]
   have h:=Data.zls x (mul_ne_zero W pn) hn
   rw[Data.Gf x W pn] at h
   change Data.jT x a+Data.jT x (ji p)-(Data.jT x a+Data.jT x (ji p))%2≤Data.jT x V at h
   have hp:0≤Data.jT x (ji p):=by
    unfold Data.jT
    rw[LD]
    positivity
   clear * - h hp
   omega
  have un:U≠0:=by
   intro h
   rw[h,mul_zero,zero_add] at der
   have b:=bound (der ▸ wn)
   rw[←der,wo] at b
   clear * - b hx
   omega
  have hu:0≤Data.jT x U:=by
   unfold Data.jT U
   rw[←uh8,map_mul]
   exact u1m s 2 x
  have hq:Data.jT x Q≤2*(Data.jT x a+Data.jT x R):=by
   by_cases hn:V=0
   · rw[hn,add_zero] at der
     rw[der,Data.Gf x qN un] at wo
     clear * - wo hu
     omega
   · have h:=Data.zlK x wn der
     rw[wo,Data.Gf x qN un,min_le_iff] at h
     have b:=bound hn
     clear * - h b hx hu
     omega
  clear * - hq
  omega
 have c (x:L):Data.Site d x (TN D x) (Fb D x) ∧
    (uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤Data.jT x d.k/\4-3*Fb D x≤Data.jT x d.P ∧
     4≤Data.jT x d.V+max 0 (-(Data.jT x d.a+2*Data.jT x d.R))):=by
  let i:=TN D x
  let l:=Fb D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let b:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(ji (C γ)*R)^2:=by
    unfold ukS
    rw[wc,mul_assoc,mul_comm (ji jF),mul_div_cancel_right₀ _ Mn]
   have nn:=abo (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,sC x (abo W) (pow_ne_zero _ (mul_ne_zero nn (abo S))),
    tI x (mul_ne_zero nn (abo S)),sC x nn (abo S),uiZ]
   simp
  have fj:2*max 0 (-J)≤A-A%2+2*l:=frh s O p q r w p2 f t On qd m R T norm cap x
  have v0: -4*l≤b+max 0 (-J)+U:=(ft9 s p0 O p q r w p2 f t R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x≤b+3*l:=
   u7t s p0 O p q r w p2 f t R T Tn norm cap x
  have lo:l=0\/l=1:=by unfold l Fb;split<;>simp
  have io:i=0\/i=1:=by unfold i TN;split<;>simp
  have il:i≤l:=(u0v D x).2
  have ha:0≤A:=by unfold A a;rw[LD];positivity
  have hq:0≤ord x (ext Q):=by unfold Q;rw[LD];positivity
  have th:0≤uk3 D x:=by unfold uk3;split<;>omega
  have ek:b%2=0:=adL x kn N
  have wf (h:i=1):1≤2*b+2*U+8+A/\(A=1->b+U= -4->b= -2):=by
   have l1:l=1:=by clear*-il h lo;omega
   exact hKo s p0 p q r w p2 f t x l1 h R T norm cap (by change 2*max 0 (-J)≤A+2;clear*-fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have wd:uk3 D x=1:=if_pos tr
    have wj:4≤b+max 0 (-J)+U:=hHz s p0 O p q r w p2 f t cap n x tr
    refine .inr ⟨wd,?_,?_,?_⟩
    ·change 4-3*l≤b;clear*-t0 wd;omega
    ·rw[d.atP];change 4-3*l≤b+ord x (ext T);clear*-t0 wd;omega
    ·rw[d.atV];change 4≤b+U+max 0 (-(A+2*B));clear*-ja wj;omega
   exact .inl (if_neg tr)
  refine⟨lo,io,il,ha,hq,(hN9 O On od x).1,(hN9 O On od x).2,ek,adL x d.vn vd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l≤b;clear*-lo ek t0 th;omega
  ·rw[d.atP];change -3*l≤b+ord x (ext T);clear*-t0 th;omega
  ·rw[d.atV];change i≤2*(b+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear*-i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3≤b+(-J)+U:=flj s p0 p q r w p2 f t x l1 jp
     clear*-i0 l1 h fj;omega
    clear*-i0 l1 v0 ha jp;omega
   have h:=(wf i1).1
   clear*-h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l≤b+U+max 0 (-(A+2*B));clear*-ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact mjo (s:=s) γ gn wc w r p2 f t S x i1 a1 ((wf i1).2 a1 v4)
  ·have y:rationalDerivative (ext (ji (D.gj 2*D.gj 1)))=(ext Q)^2:=by
    rw[uh8,ufU,←f,map_pow,map_pow]
   have qq:=ugV x (abo (nz _ (mul_ne_zero D.GV O))) (y.symm ▸ pow_ne_zero 2 (abo qN))
   rw[y,tI x (abo qN),map_mul,map_mul,sC x (abo W) (abo (nz _ O)),LD x (D.gj 1)] at qq
   change A-A%2≤2*ord x (ext Q)
   unfold A
   clear*-qq
   omega
  ·intro h
   rw[d.atV]
   change A+2*B< -1->A+2*B-2≤b+U
   have hi:b+U< -4→ -2≤b+U+max 0 (-J):=(fT6 s p0 p q r w p2 f t R T norm x).2 h
   rw[ja] at hi
   clear*-hi
   omega
 let M:=ji jF
 let H:=(D.f1.map ji).eval (Ec s)
 have mn:M≠0:=Mn
 have md:rationalDerivative M=ji (C (jF.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have wh:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) W mn Tn wh mU norm).1
 have h:=eb9 s HN
 change jO H≤ ((D.W_F:ℤ)-5242874)+4194300+4*max 0 (jO (Ec s)-wY) at h
 let j:=(d.R/d.T)^4+M
 have he:H= (a*M^3*d.T^4)*j:=by
  have e:= (div_eq_iff W).mp norm
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at e
  unfold j
  rw[e,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.tn
  calc
   _= a*M^3*(d.R^4+M*d.T^4):= by ring
   _= a*M^3*(d.R^4/d.T^4*d.T^4+M*d.T^4):= by rw[div_mul_cancel₀ _ tt]
   _= _:= by ring
 have xn:j≠0:=by intro z;apply HN;rw[he,z,mul_zero]
 have e:=congrArg jO he
 have aa:jO a=((D.gj 2).natDegree:ℤ):=spatialDegree_algebraMap _
 have mm:jO M=2097152:=by unfold M;rw[spatialDegree_algebraMap,UZ];rfl
 rw[EU (mul_ne_zero (mul_ne_zero W (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn)) xn,
  EU (mul_ne_zero W (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn),EU W (pow_ne_zero 3 mn),El mn,El d.tn,aa,mm] at e
 have wi:jO j≤((D.W_F:ℤ)-5242874)+4*max 0 (jO (Ec s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*jO T:=by
  change jO H=(((D.gj 2).natDegree:ℤ)+3*2097152+4*jO T)+jO j at e
  clear*-h e
  omega
 have ht:=d.lVW D rfl (fun x=>(c x).1) cap (fun x=>(c x).2) (eiQ q f) bN gl N vd F xn wi
 change Bound (jO (ji (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 refine⟨ht,?_⟩
 intro g
 have fl:rationalDerivative (d.R*d.T)=0:=by
  apply i8l d D (fun x=> (c x).1) rfl N norm HN
  rw[Data.P,EU d.kn d.tn]
  change 4*(jO (PE p q r)+jO T+4*((D.n0+D.n1:ℕ):ℤ)+jO (ji (D.gj 2)))+
    max (jO H-jO (ji (D.gj 2))-6291456) (7+4*jO T)<4*((sY.denominator (D.gj 2)).natDegree:ℤ)
  rw[spatialDegree_algebraMap]
  unfold cPZ at g
  clear*-g h
  omega
 have wa (x:L):Data.ayg (Data.jT x d.a) (Data.jT x d.k) (Data.jT x d.V) (Data.jT x d.R)
       (Data.jT x d.Q) (TN D x) (Fb D x):=by
  let i:=TN D x
  let l:=Fb D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let b:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(ji (C γ)*R)^2:=by
    unfold ukS
    rw[wc,mul_assoc,mul_comm (ji jF),mul_div_cancel_right₀ _ Mn]
   have nn:=abo (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,sC x (abo W) (pow_ne_zero _ (mul_ne_zero nn (abo S))),
    tI x (mul_ne_zero nn (abo S)),sC x nn (abo S),uiZ]
   simp
  have hi:=fT6 s p0 p q r w p2 f t R T norm x
  unfold Data.ayg
  dsimp only
  rw[d.atV]
  change ((2*max 0 (-(A+2*B))≤b+4/\max 0 (-(A+2*B))≤1+ord x (ext Q)) ∧
    (TN D x=1->b+U< -4→ -2≤b+U+max 0 (-(A+2*B))) ∧
    (Fb D x=1->0<max 0 (-(A+2*B))→ -3≤b+U+max 0 (-(A+2*B))))
  rw[←ja]
  refine⟨hi.1,hi.2,?_⟩
  intro lo lt
  have jn:J<0:=by clear*-lt;omega
  have ge: -3≤b+ -J+U:=flj s p0 p q r w p2 f t x lo jn
  clear*-ge
  omega
 have wb:=d.iWK D (fun x=>(c x).1) cap (fun x=>(c x).2) wa N F fl gl (uhJ _)
    (iis s O p q w p2 f On qd R T S norm)
    qc2 (eiQ q f) bN HN norm ((D.W_F:ℤ)-5242874) (max 0 (jO (Ec s)-wY)) h rfl
 change cu9 (jO (ji (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ _ at wb
 rw[spatialDegree_algebraMap] at wb
 exact wb

