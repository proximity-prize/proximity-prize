import ProximityPrize.SubmissionBinaryLower.FlatRows80
import ProximityPrize.SubmissionBinaryLower.FlatLocalB78
import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
import ProximityPrize.SubmissionBinaryLower.P6Bill74x12
set_option Elab.async false
set_option linter.all false
private def _sR (a k:Nat):Nat:=Nat.shiftRight a k
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x148281e16a40e31261a54ed38a5e089360b2c768d0ee68aeb3c9
private def _h1:=0x218db9139d03cc88a6c044e5585
private def _h2:=0x66c4ed40f3b401951208718930d2a769ca2f9b07eb59f7859f10475589
private def _h3:=0x81e3f016a61a41254ed38730018a5545f360b2cdd03fc399e25bd93dd03ced02040314468be6c1658a6cca88a47e1c6785f0
private def _h4:=0x3b410308d00c9752092a752a6f6a7a9b07f959f6c59fbd85f4dc266fef22fba2cae1fd5
private def _h5:=0x15d020481ca9c1cdbc68be6c1659048ed06358967ea91d579378d
private def _h6:=0xcac5349c5c032812487841c61260d293b47285f33058b38267c411cab1346840784d480e309306949da38cac5179cd003533058b383b9a2b9679358
private def _h7:=0x4078de026a60d204949da3871800628aa85f33058b3740fd8719e264cc734513040402346899842b5ecab1f4b39884a584291bc3c67e01f86625e1468856988826a4072938c2440600b51534ba660b1639a38267a46f135a
private def _h8:=0x530c31a079908408c6904953b4e297cd80162cb1da3bdf17f1716789
private def _h9:=0x1da0818468064ae904953a953b0530cd83ef2cfb42cfff09e9ba4ef950aef748e1fd5
private def _ha:=0x294255215d03cc84204634824a9da714bced26c1f5967c0b20167d24574d89
private def _hb:=0x95465339752501941248f08718930d2a769ca2f9b05d27859f10475589
private def _hc:=0x9486463975252c708120732701969ca2f9b05c541218d7a59faa475589
private def _hd:=0xd8481e10231a41254f07f482f7cb3ea53360768058e0b3fb07fa924f37e6d20a0785a9038c4986953b4e297ad48164d81da342cfd213cb6260a0fdb08c88a702d481d29d03c61121b8584
private def _he:=0x11ba38b908ca4e02a40884d5a3942f9982c5860ccd023a0e133f062bd398be19918dd1cd020440720930b74a20a03c26a4071849834a4ed1c5178112660b1639a343b9a2b967926a
private def _hf:=0x2d481ca9c62440c02d4a9045a728be6c1658ed1b53e3859f5c15c7e35bd903ca702d481cc9c6365d4ed149a8be6c00b1659c167f3c2f89c4ea
private def _hg:=0x9a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d93f9cd144c08040884d4c0cc2ea
private def _hh:=0x24cd0ad311109c20e309101802d4547346b251a2660f6558fbcc667ea85726e26378d
private def _hi:=0x4078de021a409293b47040600b51550bce6933058b3740fd0719ff30cc6c99a15a9673108de0202409293b470e68a26a17ccc1ecab1f016406785f0
private def _hj:=0x587d9877c552e2c7e97f34e3f68184fb1e2bae973b2361877c55262c1697f3871fda0625de2bae9753d1286194b40c132535124732a0e385285cc27f0a9585061609b18735a7daf9cf49c314b1c2b52f9c582a0ef8aa763cefb51e4f0ca1d7c6ac3d6be711dc2bd6611ec2c43c076b196635d8562d6b18b6a7ccc17da0513f6fed0312ec79a48c7ac755de2d815b53e690e3f6818976312f59847b0b1050c3296818264a6a20d4d995871c294376372d6c6a70aa9856e149b012618ec29358decb5b18fc4c630b72652fb4927f914942941c70b00f2139857226b4b5b16c04abb0a4d63efb6a52734cc709d3892605b2e5ad8c73a63185b2c25e333ad110431c2c311613426b2d6cca70ae455b217b852a68
private def _hk:=0x89a07e31bda939a7638544c24a3caf34ac70b56c85ee16a
private def _hl:=0x41f7642cb5224197d09e94e38588fdb8136c5b024a901c70ae88fdb6daec062a47686297c1c7c93ce23f6ef6077b329c2dcf68d6cddd62a4e2129c7e7bd11fa4c0380336c344b508f691454c70af8e88fdb098138c4df522d82b383138e14a843d912452a7e7088c16e2f3a43185e2c2a30abb1182dc5e970c232855852641e6fd3e4c82f0a4cf21398526b4c0740d9066149b342cf0a4ce5250d888c9c6cdf292821a538f62c1479d895d22e9584644cda488690e38572660cc44d4c234cc1c70ae0cff51be54198e15a225fb78ea49599838e15f97507831161291c2b91074a8da2f2d2076385662484
private def _hm:=0x1a9e970a380924380cda01a3ecf3343d11508feb1ee5721b34bea438f507c25dae49f90e6636c0af93b04cd42bcece198af8a5ecf3343cd1597a0ba2da499da232c6f6a7ecf26c14
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
-- AG_BIN6_FASTPEEL73_V3_FILE
private abbrev _qb {α:Type} := @Lean.RArray.branch α
private abbrev _ql {α:Type} := @Lean.RArray.leaf α
private abbrev _qa := Int.Internal.Linear.Expr.add
private abbrev _qs := Int.Internal.Linear.Expr.sub
private abbrev _qn := Int.Internal.Linear.Expr.neg
private abbrev _qm := Int.Internal.Linear.Expr.mulL
private abbrev _qk := Int.Internal.Linear.Expr.num
private abbrev _qv := Int.Internal.Linear.Expr.var
private abbrev _qc (q:ℤ) (i:Nat) : Int.Internal.Linear.Expr := .mulL q (.var i)
private abbrev _qd (i:Nat) : Int.Internal.Linear.Expr := .neg (.var i)
private abbrev _qo := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.alt
private abbrev _qp := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.both
private abbrev _qg (e:Int.Internal.Linear.Expr) : ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .le (.num 0) e
private abbrev _qh (e:Int.Internal.Linear.Expr) : Lean.RArray ProximityPrize.SubmissionBinaryLower.ugQ.Formula := .leaf (.le (.num 0) e)
private abbrev _qle := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.le
private abbrev _qlt := ProximityPrize.SubmissionBinaryLower.ugQ.Formula.lt
private abbrev _q0:=_qv 0
private abbrev _q1:=_qv 1
private abbrev _q2:=_qv 2
private abbrev _q3:=_qv 3
private abbrev _q4:=_qv 4
private abbrev _q5:=_qv 5
private abbrev _q6:=_qv 6
private abbrev _q7:=_qv 7
private abbrev _q8:=_qv 8
private abbrev _q9:=_qv 9
private abbrev _q10:=_qv 10
private abbrev _q11:=_qv 11
private abbrev _q12:=_qv 12
private abbrev _q13:=_qv 13
private abbrev _q14:=_qv 14
private abbrev _q15:=_qv 15
private abbrev _q16:=_qv 16
private abbrev _q17:=_qv 17
private abbrev _q18:=_qv 18
private abbrev _q19:=_qv 19
private abbrev _q20:=_qv 20
private abbrev _q21:=_qv 21
private abbrev _q22:=_qv 22
private abbrev _q23:=_qv 23
private abbrev _q24:=_qv 24
private abbrev _q25:=_qv 25
private abbrev _r0:=_qd 0
private abbrev _r1:=_qd 1
private abbrev _r2:=_qd 2
private abbrev _r3:=_qd 3
private abbrev _r4:=_qd 4
private abbrev _r5:=_qd 5
private abbrev _r6:=_qd 6
private abbrev _r7:=_qd 7
private abbrev _r8:=_qd 8
private abbrev _r9:=_qd 9
private abbrev _r10:=_qd 10
private abbrev _r11:=_qd 11
private abbrev _r12:=_qd 12
private abbrev _r13:=_qd 13
private abbrev _r14:=_qd 14
private abbrev _r15:=_qd 15
private abbrev _r16:=_qd 16
private abbrev _r17:=_qd 17
private abbrev _r18:=_qd 18
private abbrev _r19:=_qd 19
private abbrev _r20:=_qd 20
private abbrev _r21:=_qd 21
private abbrev _r22:=_qd 22
private abbrev _r23:=_qd 23
private abbrev _r24:=_qd 24
private abbrev _r25:=_qd 25
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem polarContact78 {D:ubN} (S:ubh D) (bn:D.gj 1≠0)
    (p q:K[X]) (qn:q≠0)
    (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
    (On:rationalOdd (udN D)≠0) (qd:q.derivative=0)
    (R T:E) (Rn:R≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (x:L) :
    let a:=ord x (ext (planeMap (D.gj 2)))
    let r:=ord x (ext R)
    let o:=ord x (ext (rationalOdd (udN D)))
    let Q:=ord x (ext (planeMap q))
    a+2*r< -1 → Q-a-2*r≤4*o+4*r+7:=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let O:=ext (rationalOdd (udN D))
 let U:=ext (udN D)
 have aN:a≠0:=en70 (nz _ D.ucc)
 have bN:b≠0:=en70 (nz _ bn)
 have mN:M≠0:=en70 Mn
 have qN:Q≠0:=en70 (nz _ qn)
 have qd':rationalDerivative Q=0:=by unfold Q;rw[uh8,ufU,qd,map_zero,map_zero]
 have ud:rationalDerivative U=O^2:=by unfold U O;rw[uh8,←map_pow];rfl
 have Ue:U=a*b/M:=by unfold U udN a b M;rw[map_div₀,map_mul,map_mul]
 obtain ⟨γ,γ4,lin₁⟩:=u0r S p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro z;apply ue4.2.1;rw[←γ4,z,zero_pow (by decide)]
 let z₁:=ext (planeMap (C γ))*ext R
 have zn:z₁≠0:=mul_ne_zero (en70 (nz _ (C_ne_zero.mpr gn))) (en70 Rn)
 have zo:ord x z₁=ord x (ext R):=by
  unfold z₁;rw[ord_mul x (en70 (nz _ (C_ne_zero.mpr gn))) (en70 Rn),uiZ,zero_add]
 have line:Q*v+P=M*(a*z₁^2):=by
  simpa only[Q,v,P,M,a,z₁,map_add,map_mul,map_pow,mul_assoc] using congrArg ext lin₁
 have me:ord x M≤1:=by
  have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
   unfold M;rw[uh8,ufU,ue4.1]
  have h:=ugV x mN (md.symm ▸ en70 (nz _ (C_ne_zero.mpr ue4.2.1)))
  rw[md,uiZ] at h
  clear * - h;omega
 have p0:0≤ord x P:=by unfold P;rw[ucj];positivity
 have b0:0≤ord x b:=by unfold b;rw[ucj];positivity
 change ord x a+2*ord x (ext R)< -1 → ord x Q-ord x a-2*ord x (ext R)≤4*ord x O+4*ord x (ext R)+7
 intro h
 have jn:=mul_ne_zero aN (pow_ne_zero 2 zn)
 have jo:ord x (a*z₁^2)=ord x a+2*ord x (ext R):=by
  rw[ord_mul x aN (pow_ne_zero 2 zn),ord_pow x zn,zo];rfl
 obtain ⟨vn,vo⟩:=uC8H x qN mN jn line (.inr (by rw[jo];clear * - me p0 h;omega))
 rw[jo] at vo
 have tq:0≤ord x (Q^2*v):=umt S 2 1 q q2 x
 rw[ord_mul x (pow_ne_zero _ qN) vn,ord_pow x qN] at tq
 have regular:0≤ord x (rationalDerivative (b*v)):=u1m S 1 x
 let w:=(M*z₁)^2/Q
 have wf:rationalDerivative w=0:=by unfold w;rw[uv7 _ _ qN,uhJ,qd'];ring
 have edge:b*v=U*w+b*P/Q:=by
  have e:Q*v=M*(a*z₁^2)+P:=by rw[←line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[Ue,show v=(M*(a*z₁^2)+P)/Q from (eq_div_iff qN).mpr ((mul_comm _ _).trans e)]
  unfold w
  field_simp
  <;>ring
 rw[edge,ufR,ugO,ud,wf,mul_zero,add_zero] at regular
 have wn:=div_ne_zero (pow_ne_zero 2 (mul_ne_zero mN zn)) qN
 have on:O≠0:=en70 On
 have main:O^2*w≠0:=mul_ne_zero (pow_ne_zero 2 on) wn
 have mo:ord x (O^2*w)=2*ord x O+2*(ord x M+ord x (ext R))-ord x Q:=by
  unfold w
  rw[ord_mul x (pow_ne_zero 2 on) wn,ord_pow x on,ord_div x (pow_ne_zero 2 (mul_ne_zero mN zn)) qN,
   ord_pow x (mul_ne_zero mN zn),ord_mul x mN zn,zo]
  push_cast;ring
 by_contra bad
 have neg:ord x (O^2*w)<0:=by clear * - mo bad tq vo me;omega
 by_cases d:rationalDerivative (b*P/Q)=0
 ·rw[d,add_zero] at regular
  exact (not_lt.mpr regular) neg
 have pn:P≠0:=fun z=>d (by rw[z,mul_zero,zero_div,umm])
 have pv:0≤ord x (P^2*v):=umt S 2 0 p p2 x
 rw[ord_mul x (pow_ne_zero _ pn) vn,ord_pow x pn] at pv
 have u:=ugV x (div_ne_zero (mul_ne_zero bN pn) qN) d
 rw[ord_div x (mul_ne_zero bN pn) qN,ord_mul x bN pn] at u
 have strict:ord x (O^2*w)<ord x (rationalDerivative (b*P/Q)):=by
  clear * - mo bad vo me pv u b0;omega
 rw[(uiJ x main d strict).2] at regular
 exact (not_lt.mpr regular) neg

theorem uBAL {D:ubN} (bn:D.gj 1≠0)
   (On:rationalOdd (udN D)≠0)
   (od:rationalDerivative (rationalOdd (udN D))=0)
   (x:L):0≤ord x (ext (rationalOdd (udN D))) ∧
    ord x (ext (planeMap (D.gj 2)))≤2*ord x (ext (rationalOdd (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 -- The locator has only simple zeros. Differentiation can remove
 -- one further copy of a zero of the leading coefficient.
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1≤ord x (ext (udN D)):=by
  rw[udN,map_div₀,ord_div x (en70 cn) (en70 Mn),
   map_mul,map_mul,ord_mul x (en70 (nz _ D.ucc)) (en70 (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:rationalDerivative (ext (udN D))=(ext (rationalOdd (udN D)))^2:=by
  rw[uh8,←map_pow];rfl
 have up:=ugV x (en70 bn') (e.symm ▸ pow_ne_zero 2 (en70 On))
 rw[e,ord_pow x (en70 On)] at up
 have ev:=even70 x On od
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
private theorem flat75site (a p r l:ℤ) (ha:0≤a) (ho:l=0∨l=1) (hp:-3*l≤p)
   (hf:2*max 0 (-(a+2*r))≤a-a%2+2*l) : a%2≤ r+p-(r+p)%2+4*l+a:=by omega

theorem flat75 (d:Data) (D:ubN) (sites:∀x:L,Data.Site d x (uem D x) (ucY D x))
    (ad:d.a=planeMap (D.gj 2)) (kd:rationalDerivative d.k=0)
    {H:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0)
    (low:4*(spatialDegree d.P+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree d.a) +
        max (spatialDegree H-spatialDegree d.a-6291456) (7+4*spatialDegree d.T) < 4*((uby.denominator (D.gj 2)).natDegree:ℤ)) :
    rationalDerivative (d.R*d.T)=0:=by
 by_contra nt
 have n:rationalDerivative (d.R*d.P)≠0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,zero_mul,zero_add]
  exact mul_ne_zero d.kn nt
 let S:=support (ext (rationalDerivative (d.R*d.P))) ∪ (support (ext d.a) ∪ ((D.gj 2).map jK).roots.toFinset)
 have sd:=ujZ _ n S Finset.subset_union_left
 have sa:=ujZ _ d.an S (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover79:((D.gj 2).map jK).roots.toFinset ⊆ S:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have odd79:(∑x∈S,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc S cover79,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have ol:=umP D S
 have row (x:L) (_:x∈S) :
    ord x (ext d.a)%2≤ord x (ext (rationalDerivative (d.R*d.P))) +4*ucY D x + ord x (ext d.a) := by
  have up:=ugV x (en70 (mul_ne_zero d.rn d.pn)) (by rw[uh8];exact en70 n)
  rw[uh8,map_mul,ord_mul x (en70 d.rn) (en70 d.pn)] at up
  have h:=(sites x).fj
  have p:=(sites x).ht
  have ha:=(sites x).ha
  have u:=(sites x).lo
  exact (flat75site _ _ _ _ ha u p h).trans (add_le_add_left (add_le_add_left up _) _)
 have sl:=Finset.sum_le_sum row
 simp only[odd79,Finset.sum_add_distrib,←Finset.mul_sum,sd,sa] at sl
 obtain ⟨l,g,lp,ls,_,de⟩:=uA9n
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let Q:=planeMap g
 let zeta75:=d.R+Q^2*d.T
 have dz:rationalDerivative (zeta75*d.P)=rationalDerivative (d.R*d.P):=by
  unfold zeta75
  rw[add_mul,show Q^2*d.T*d.P=d.k*(Q*d.T)^2 by unfold Data.P;ring,ufR,ugO d.k,kd,uhJ]
  ring
 have zn:zeta75≠0:=by intro h;rw[h,zero_mul,umm] at dz;exact n dz.symm
 have dg:=ujh (zeta75*d.P) (by rw[dz];exact n)
 rw[dz,uc8 zn d.pn] at dg
 let M:=planeMap Ndom
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*(d.R^4+M*d.T^4):=by rw[norm];unfold M;ring
 have wn:d.R^4+M*d.T^4≠0:=by intro e;exact div_ne_zero hn d.an (by rw[form,e,mul_zero])
 have dw:=congrArg spatialDegree form
 have mn:M≠0:=Mn
 rw[ufz hn d.an,uc8 (pow_ne_zero 3 mn) wn,udA mn,ds] at dw
 have e:zeta75^4=(d.R^4+M*d.T^4)+planeMap l*d.T^4:=by
  have eq:M=planeMap l+Q^8:=by unfold M Q;rw[de,map_add,map_pow]
  unfold zeta75
  rw[show 4=(2:ℕ)^2 by decide,add_pow_char_pow _ _ 2,mul_pow,←pow_mul,eq]
  norm_num
  linear_combination -(planeMap l*d.T^4)*CharTwo.two_eq_zero (R:=E)
 have eq:=ukm (show (d.R^4+M*d.T^4)+planeMap l*d.T^4≠0 by rw[←e];exact pow_ne_zero _ zn)
 rw[←e,udA zn,uc8 ln (pow_ne_zero _ d.tn),udA d.tn,spatialDegree_algebraMap] at eq
 clear * - dw dg sl ol low eq ls
 omega


set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
open uACv

def FlatGate75 (t a k T l ε z:ℤ) :=
 4*(k+T+4*l+a)+max (t+4*ε-a-2097156) (7+4*T)<4*z


namespace Data
variable (d:Data)
private theorem eo75 {b D:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (eq:D^2=d.Q*d.o)
    (nd:rationalDerivative D≠0):
    4*spatialDegree (rationalDerivative D)≤
    max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=D+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative D:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>nd (by rw[←hd,e,umm])
 have he:h^4=d.lam*b*d.o^2+planeMap low*d.o^4:=by
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,eq,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,
    bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=ukm (he ▸ pow_ne_zero 4 hn : d.lam*b*d.o^2+planeMap low*d.o^4≠0)
 rw[←he,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,d.ld,spatialDegree_algebraMap] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega

theorem apLink75 {g D c:E} (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k) :
    rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R) ∧
    rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P:=by
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply sqeq
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[ck,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,ugO D,ugO d.Q,ugO (g*d.R^2),ugO g,uhJ,qd,gd,fl]
  ring
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 rw[ugO] at fr
 rw[ugO,ugO d.a d.R]
 linear_combination d.a*fr-(d.a*d.P*rationalDerivative d.R)*CharTwo.two_eq_zero (R:=E)

theorem apUpper75 {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (np:rationalDerivative (d.a*d.P)≠0):
    4*(spatialDegree (rationalDerivative (d.a*d.P))+spatialDegree d.R-spatialDegree d.P)≤
    max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
        (2*spatialDegree d.k-4*spatialDegree d.R):=by
 obtain ⟨D,hD⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨first,second⟩:=d.apLink75 gl qd gd kd fl hD.symm hc.symm
 have nr:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero np d.rn;rw[second,z,zero_mul]
 have dg:=congrArg spatialDegree second
 rw[uc8 np d.rn,uc8 nr d.pn] at dg
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 have sg:=congrArg spatialDegree gl
 rw[udA gn,d.ld] at sg
 have sc:=congrArg spatialDegree hc
 rw[udA cn] at sc
 have ex:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[first,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ff:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) nr
 have sd:=congrArg spatialDegree ex
 rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.rn)) nr,uc8 gn (pow_ne_zero _ d.rn),udA d.rn] at sd
 by_cases z:rationalDerivative D=0
 ·rw[z,zero_mul,add_zero] at sd ex
  have g1:=ujh _ (show rationalDerivative (c*d.R)≠0 by rw[←ex];exact ff)
  rw[uc8 cn d.rn] at g1
  clear * - g1 dg sg sc sd
  omega
 have g2:=d.eo75 bg bn hD.symm z
 by_cases y:rationalDerivative (c*d.R)=0
 ·rw[y,zero_add,uc8 z (pow_ne_zero _ d.rn),udA d.rn] at sd
  clear * - g2 dg sg sc sd
  omega
 have g1:=ujh _ y
 rw[uc8 cn d.rn] at g1
 have bnd:=ukm (show rationalDerivative (c*d.R)+rationalDerivative D*d.R^2≠0 by rw[←ex];exact ff)
 rw[uc8 z (pow_ne_zero _ d.rn),udA d.rn] at bnd
 clear * - g2 dg sg sc sd g1 bnd
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


set_option maxHeartbeats 3000000
namespace Data
theorem lowW75 {a k p v r i l j w g c:ℤ}
    (h:LowSite75 a k p v r i l j) (ck:2*c=k) (cs:(c+r)%2=0)
    (eq:2*w=r+k-p) (de:w-w%2≤g):
    0≤a-a%2-k+2*p+4*l-2*j+2*g:=by
 unfold LowSite75 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 have ur:a-a%2+r+l≥0:=by clear * - a0 ll fj;omega
 have uu:a-a%2+p+r+4*l-2*j≥0:=by omega
 have ueven:(a-a%2+p+r+4*l-2*j)%2=0:=by omega
 by_cases pos:a-a%2+p+r+4*l-2*j≥2
 ·clear * - pos ck eq de;omega
 have zero:a-a%2+p+r+4*l-2*j=0:=by omega
 have bb:(l=0∧p=0∧r=0) ∨ (l=1∧p= -3∧r= -1):=by
  clear * - a0 ll fj pj jj zero ap rp ur
  omega
 rcases bb with ⟨h,hp,hr⟩|⟨h,hp,hr⟩ <;> clear * - hp hr eq de ck cs zero <;> omega


end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

open uACv
set_option maxHeartbeats 750000
set_option maxRecDepth 560
theorem strong75 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (x:L) :
  let f:=max 0 (-ord x (ext (ukS S p q)))
  let k:=ord x (ext (udG p q r))
  let u:=ord x (ext (ud5 S q r))
  (2*f≤k+4 ∧ f≤1+ord x (ext (planeMap q))) ∧ (uem D x=1→k+u< -4→ -2≤k+u+f):=by
 dsimp only
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0≤ ord x P:=by dsimp only[P]; rw[ucj]; positivity
 have Q0:0≤ ord x Q:=by dsimp only[Q]; rw[ucj]; positivity
 have B0:0≤ ord x B:=by dsimp only[B]; rw[ucj]; positivity
 have Pv:0≤ ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0≤ ord x (B^2*v):=umt S 1 0 r r2 x
 have Lder:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=Lder.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (rationalDerivative M)=0:=by rw[Lder,uiZ]
 have me1:ord x M≤1:=by have h:=ugV x mN md;clear * - h unit;omega
 let m:=max 0 (-ord x v)
 have kBound:m-2≤ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  unfold m
  clear * - h me1
  omega
 have ma:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   clear * - Q0
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  clear * - Q0 Qv
  unfold m
  omega
 constructor
 ·change 2*max 0 (-ord x J)≤ord x k+4 ∧ max 0 (-ord x J)≤1+ord x Q
  by_cases jn:J=0
  ·rw[jn,uli];clear * - ma kBound Q0;omega
  have lo2: -m≤2*ord x (M*J):=by
   have qv:Q*v=0∨-(m/2)≤ord x (Q*v):=by
    by_cases z:v=0
    ·left;rw[z,mul_zero]
    right
    rw[ord_mul x qN z]
    clear * - mq
    unfold m at *
    omega
   have ll:=uhn x (show Q*v+P≠0 by rw[←line];exact mul_ne_zero mN jn) qv
     (.inr (show -(m/2)≤ord x P by clear * - P0 ma;omega))
   rw[←line] at ll
   clear * - ll
   omega
  rw[ord_mul x mN jn] at lo2
  clear * - ma mq kBound lo2 me1
  omega
 intro one small
 have low1:ucY D x=1:=by
  have h:=(u0v D x).2
  have l:ucY D x=0∨ucY D x=1:=by unfold ucY;split<;>simp
  clear * - h l one
  omega
 have hxLow:x∈uxJ D:=by
  by_contra h
  unfold ucY at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have uq:Q*v^2=0∨max (-2*m) (min 0 (1+ord x J)-m)≤ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0∨1+ord x J≤ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear * - b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[←quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[←quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change ord x k+ord x U< -4 at small
 change -2≤ord x k+ord x U+max 0 (-ord x J)
 have mp:0<m:=by clear * - ma kBound small u; omega
 have pos:0<m→ext (planeValue S+planeMap (C 0))≠0 ∧
   ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
  intro hm
  rw[map_zero,map_zero,add_zero,low1]
  change v≠0∧ord x v=_
  unfold m at hm ⊢
  constructor
  ·intro z;rw[z,uli] at hm;omega
  omega
 have d:=uAjD S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one (.inr mp)
 have vn:0≤udQ D x:=by unfold udQ;split<;>omega
 change m+1≤ord x k-4*udQ D x+2*ucY D x at d
 clear * - d vn u low1 mp small
 omega

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
theorem wUpper75 {H w:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0) (ws:w^2=d.R/d.T) (wd:rationalDerivative w≠0):
    8*spatialDegree (rationalDerivative w) ≤
    max (spatialDegree H-spatialDegree d.a-6291456-4*spatialDegree d.T) 15:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 4 (by decide)
 change l.natDegree<16 at ls
 change Ndom=l+g^16 at de
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^8+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(planeMap g)^2
 have hd:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[←hd,z,umm])
 have eq:h^8=w^8+M+planeMap l:=by
  have eq1:M=planeMap l+(planeMap g)^16:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  linear_combination -planeMap l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^8+M+planeMap l≠0 by rw[←eq];exact pow_ne_zero _ hz)
 rw[←eq,udA hz,spatialDegree_algebraMap] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega

theorem eLink75 {D c:E} (cs:c^2=d.k)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0) :
   2*spatialDegree (rationalDerivative D)≤spatialDegree d.k-2*spatialDegree d.R:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have h:=ujh (c*d.R) (by rw[link];exact mul_ne_zero dn (pow_ne_zero _ d.rn))
 rw[link,uc8 dn (pow_ne_zero _ d.rn),udA d.rn,uc8 cn d.rn] at h
 have eq:=congrArg spatialDegree cs
 rw[udA cn] at eq
 omega

theorem eAt75 {D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0)
   {x:L} {i l:ℤ} (s:d.Site x i l):
   let e:=atX x (rationalDerivative D)
   let b:=atX x c+atX x d.R
   0≤e ∧ b-b%2≤2*atX x d.R+e ∧
    (atX x d.Q+atX x d.o)/2-(atX x d.Q+atX x d.o)/2%2≤e:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have nn:D≠0:=by intro z;apply dn;rw[z,umm]
 have da:=congrArg (fun v=>ord x (ext v)) ds
 rw[map_pow,map_mul,ord_pow x (en70 nn),ord_mul x (en70 d.qn) (en70 d.onz)] at da
 have dr:=ugV x (en70 nn) (by rw[uh8];exact en70 dn)
 rw[uh8] at dr
 have mr:=mul_ne_zero dn (pow_ne_zero 2 d.rn)
 have tr:=ugV x (en70 (mul_ne_zero cn d.rn)) (by rw[uh8,link];exact en70 mr)
 rw[uh8,link,map_mul (ext) c,map_mul (ext) (rationalDerivative D),map_pow,
   ord_mul x (en70 cn) (en70 d.rn),ord_mul x (en70 dn) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn)] at tr
 have hq:=s.hq
 have ho:=s.ho
 norm_num only[Nat.cast_ofNat] at tr da
 dsimp only[atX] at hq ho ⊢
 exact ⟨by omega,by omega,by omega⟩
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
namespace SquareE
set_option maxHeartbeats 16000000
open ugQ
private def tbl : Lean.RArray Formula := (_qb 98 (_qb 49 (_qb 24 (_qb 12 (_qb 6 (_qb 3 (_qb 1 (_qh _q0) (_qb 2 (_qh _q1) (_qh (_qa (_qk 1) _r1)))) (_qb 4 (_qh _q2) (_qb 5 (_qh _q3) (_qh (_qa (_qk 1) _r3))))) (_qb 9 (_qb 7 (_qh (_qa (_qa (_qk 1) _r1) _r3)) (_qb 8 (_qh (_qa _q4 (_qc 3 1))) (_qh (_qa _q5 (_qc 2 1))))) (_qb 10 (_qh (_qa (_qa _q4 (_qc 3 1)) (_qc (-4) 3))) (_qb 11 (_ql (_qo (_qg _r3) (_qg (_qa (_qa (_qn (_qk 4)) _q5) (_qc 3 1))))) (_qh (_qa (_qa (_qa (_qa _q0 (_qc 2 6)) _r2) (_qc 8 1)) (_qc (-8) 3))))))) (_qb 18 (_qb 15 (_qb 13 (_qh (_qa (_qa (_qa _q0 (_qc 2 1)) _r7) (_qc (-2) 8))) (_qb 14 (_qh (_qa (_qa (_qa _q6 (_qc 4 1)) (_qc (-4) 3)) _q8)) (_qh (_qa (_qa (_qk 4) _q5) (_qc (-2) 8))))) (_qb 16 (_qh (_qa (_qa (_qk 1) _q9) _r8)) (_qb 17 (_qh _q8) (_qh (_qa (_qa _q0 (_qc 2 10)) _q8))))) (_qb 21 (_qb 19 (_ql (_qo (_qg _r8) (_qg (_qa (_qa _r0 (_qc (-2) 10)) _r8)))) (_qb 20 (_ql (_qo (_qg _r1) (_qo (_qg _r8) (_qg (_qa (_qa (_qk 3) _q6) _q8))))) (_qh _q9))) (_qb 22 (_qh _q11) (_qb 23 (_qh (_qa (_qa (_qk 2) _r0) (_qc 2 11))) (_qh _q7)))))) (_qb 36 (_qb 30 (_qb 27 (_qb 25 (_qh (_qa (_qk 1) _r7)) (_qb 26 (_qh (_qa (_qa _q0 _r7) (_qc (-2) 12))) (_qh (_qa (_qa _r0 _q7) (_qc 2 12))))) (_qb 28 (_qh (_qa _q5 (_qc (-2) 13))) (_qb 29 (_qh (_qa _r5 (_qc 2 13))) (_qh (_qa _q9 (_qc (-2) 14)))))) (_qb 33 (_qb 31 (_qh (_qa _r9 (_qc 2 14))) (_qb 32 (_qh (_qa _q11 (_qc (-2) 15))) (_qh (_qa _r11 (_qc 2 15))))) (_qb 34 (_qh (_qa _q6 (_qc (-2) 16))) (_qb 35 (_qh (_qa _r6 (_qc 2 16))) (_qh (_qa (_qa _q4 _r7) (_qc (-2) 17))))))) (_qb 42 (_qb 39 (_qb 37 (_qh (_qa (_qa _r4 _q7) (_qc 2 17))) (_qb 38 (_qh (_qa (_qa _q10 _r7) (_qc (-2) 18))) (_qh (_qa (_qa _r10 _q7) (_qc 2 18))))) (_qb 40 (_ql (_qo (_qg (_qa (_qa (_qa _r11 _r5) _q6) (_qc (-2) 10))) (_qg (_qa (_qa (_qa _r9 _q5) (_qc (-2) 4)) _q6)))) (_qb 41 (_ql (_qo (_qg (_qa (_qa (_qa _q11 _q5) _r6) (_qc 2 10))) (_qg (_qa (_qa (_qa (_qa _r9 _q11) (_qc 2 5)) (_qc (-2) 4)) (_qc 2 10))))) (_ql (_qo (_qg (_qa (_qa (_qa _q9 _r5) (_qc 2 4)) _r6)) (_qg (_qa (_qa (_qa (_qa _q9 _r11) (_qc (-2) 5)) (_qc 2 4)) (_qc (-2) 10)))))))) (_qb 45 (_qb 43 (_ql (_qo (_qg (_qa (_qa _q9 (_qc (-2) 5)) _q6)) (_qg (_qa (_qa (_qa (_qa (_qc (-2) 0) _q9) _r5) _q6) (_qc (-4) 10))))) (_qb 44 (_ql (_qo (_qg (_qa (_qa _r9 (_qc 2 5)) _r6)) (_qg (_qa (_qa (_qc (-2) 0) _q5) (_qc (-4) 10))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 0) _r9) _q5) _r6) (_qc 4 10))) (_qg (_qa (_qa (_qc 2 0) _r5) (_qc 4 10))))))) (_qb 47 (_qb 46 (_qh _q19) (_qh (_qa (_qa _q10 _q13) (_qc (-2) 20)))) (_qb 48 (_qh (_qa (_qa (_qa (_qk 1) _r10) _r13) (_qc 2 20))) (_qh (_qa (_qa (_qc 2 10) _q19) (_qc (-2) 20))))))))) (_qb 73 (_qb 61 (_qb 55 (_qb 52 (_qb 50 (_qh (_qa (_qa _q9 _q11) (_qc (-4) 21))) (_qb 51 (_qh (_qa (_qa (_qa (_qk 3) _r9) _r11) (_qc 4 21))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-294) 0)) (_qc (-2) 11)) (_qc (-2) 5)) (_qc (-2) 4)) (_qc (-2360) 6)) (_qc (-2) 10)) (_qc (-10032) 1)) (_qc 9014 3)) (_qc (-718) 19)) (_qc 851 7))))) (_qb 53 (_ql (_qo (_qg _r7) (_qg (_qa (_qn (_qk 1)) _q7)))) (_qb 54 (_ql (_qo (_qg _r1) (_qg (_qa (_qn (_qk 1)) _q1)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r17)) (_qg _q17)))))) (_qb 58 (_qb 56 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r18)) (_qg _q18))) (_qb 57 (_ql (_qo (_qg (_qa (_qk 2) _r0)) (_qg (_qa (_qn (_qk 3)) _q0)))) (_ql (_qo (_qg _r12) (_qg (_qa (_qn (_qk 1)) _q12)))))) (_qb 59 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r10)) (_qg _q10))) (_qb 60 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r12)) (_qg _q12))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r20)) (_qg _q20))))))) (_qb 67 (_qb 64 (_qb 62 (_ql (_qo (_qg (_qa (_qk 1) _r19)) (_qg (_qa (_qn (_qk 2)) _q19)))) (_qb 63 (_ql (_qo (_qg _r15) (_qg (_qa (_qn (_qk 1)) _q15)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r16)) (_qg _q16))))) (_qb 65 (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r10)) (_qg (_qa (_qk 3) _q10)))) (_qb 66 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r20)) (_qg (_qa (_qk 1) _q20)))) (_ql (_qo (_qg (_qa (_qk 1) _r13)) (_qg (_qa (_qn (_qk 2)) _q13))))))) (_qb 70 (_qb 68 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r18)) (_qg (_qa (_qk 1) _q18)))) (_qb 69 (_ql (_qo (_qg (_qa (_qk 8) _r0)) (_qg (_qa (_qn (_qk 9)) _q0)))) (_ql (_qo (_qg (_qa (_qk 3) _r11)) (_qg (_qa (_qn (_qk 4)) _q11)))))) (_qb 71 (_ql (_qo (_qg (_qa (_qk 4) _r12)) (_qg (_qa (_qn (_qk 5)) _q12)))) (_qb 72 (_ql (_qo (_qg (_qa (_qk 7) _r5)) (_qg (_qa (_qn (_qk 8)) _q5)))) (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r18)) (_qg (_qa (_qk 3) _q18))))))))) (_qb 85 (_qb 79 (_qb 76 (_qb 74 (_ql (_qo (_qg (_qa (_qk 4) _r11)) (_qg (_qa (_qn (_qk 5)) _q11)))) (_qb 75 (_ql (_qo (_qg (_qa (_qk 2) _r15)) (_qg (_qa (_qn (_qk 3)) _q15)))) (_ql (_qo (_qg (_qa (_qk 5) _r12)) (_qg (_qa (_qn (_qk 6)) _q12)))))) (_qb 77 (_ql (_qo (_qg (_qa (_qk 9) _r5)) (_qg (_qa (_qn (_qk 10)) _q5)))) (_qb 78 (_ql (_qo (_qg (_qa (_qn (_qk 6)) _r6)) (_qg (_qa (_qk 5) _q6)))) (_ql (_qo (_qg (_qa (_qk 5) _r13)) (_qg (_qa (_qn (_qk 6)) _q13))))))) (_qb 82 (_qb 80 (_ql (_qo (_qg (_qa (_qn (_qk 5)) _r18)) (_qg (_qa (_qk 4) _q18)))) (_qb 81 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r20)) (_qg (_qa (_qk 2) _q20)))) (_ql (_qo (_qg (_qa (_qk 16) _r0)) (_qg (_qa (_qn (_qk 17)) _q0)))))) (_qb 83 (_ql (_qo (_qg (_qa (_qk 7) _r11)) (_qg (_qa (_qn (_qk 8)) _q11)))) (_qb 84 (_ql (_qo (_qg (_qa (_qk 8) _r12)) (_qg (_qa (_qn (_qk 9)) _q12)))) (_ql (_qo (_qg (_qa (_qn (_qk 7)) _r18)) (_qg (_qa (_qk 6) _q18)))))))) (_qb 91 (_qb 88 (_qb 86 (_ql (_qo (_qg (_qa (_qk 8) _r11)) (_qg (_qa (_qn (_qk 9)) _q11)))) (_qb 87 (_ql (_qo (_qg (_qa (_qk 4) _r15)) (_qg (_qa (_qn (_qk 5)) _q15)))) (_ql (_qo (_qg (_qa (_qn (_qk 5)) _r16)) (_qg (_qa (_qk 4) _q16)))))) (_qb 89 (_ql (_qo (_qg (_qa (_qk 9) _r13)) (_qg (_qa (_qn (_qk 10)) _q13)))) (_qb 90 (_ql (_qo (_qg (_qa (_qn (_qk 8)) _r18)) (_qg (_qa (_qk 7) _q18)))) (_ql (_qo (_qg (_qa (_qn (_qk 11)) _r6)) (_qg (_qa (_qk 10) _q6))))))) (_qb 94 (_qb 92 (_ql (_qo (_qg (_qa (_qk 10) _r13)) (_qg (_qa (_qn (_qk 11)) _q13)))) (_qb 93 (_ql (_qo (_qg (_qa (_qn (_qk 17)) _r10)) (_qg (_qa (_qk 16) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 9)) _r18)) (_qg (_qa (_qk 8) _q18)))))) (_qb 96 (_qb 95 (_ql (_qo (_qg (_qa (_qk 5) _r15)) (_qg (_qa (_qn (_qk 6)) _q15)))) (_ql (_qo (_qg (_qa (_qk 10) _r9)) (_qg (_qa (_qn (_qk 11)) _q9))))) (_qb 97 (_ql (_qo (_qg (_qa (_qk 5) _r14)) (_qg (_qa (_qn (_qk 6)) _q14)))) (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r20)) (_qg (_qa (_qk 3) _q20))))))))))) (_qb 147 (_qb 122 (_qb 110 (_qb 104 (_qb 101 (_qb 99 (_ql (_qo (_qg (_qa (_qn (_qk 20)) _r10)) (_qg (_qa (_qk 19) _q10)))) (_qb 100 (_ql (_qo (_qg (_qa (_qn (_qk 7)) _r16)) (_qg (_qa (_qk 6) _q16)))) (_ql (_qo (_qg (_qa (_qk 13) _r13)) (_qg (_qa (_qn (_qk 14)) _q13)))))) (_qb 102 (_ql (_qo (_qg (_qa (_qk 6) _r15)) (_qg (_qa (_qn (_qk 7)) _q15)))) (_qb 103 (_ql (_qo (_qg (_qa (_qn (_qk 11)) _r18)) (_qg (_qa (_qk 10) _q18)))) (_ql (_qo (_qg (_qa (_qk 13) _r9)) (_qg (_qa (_qn (_qk 14)) _q9))))))) (_qb 107 (_qb 105 (_ql (_qo (_qg (_qa (_qn (_qk 5)) _r20)) (_qg (_qa (_qk 4) _q20)))) (_qb 106 (_ql (_qo (_qg (_qa (_qn (_qk 26)) _r10)) (_qg (_qa (_qk 25) _q10)))) (_ql (_qo (_qg (_qa (_qk 16) _r11)) (_qg (_qa (_qn (_qk 17)) _q11)))))) (_qb 108 (_ql (_qo (_qg (_qa (_qk 8) _r15)) (_qg (_qa (_qn (_qk 9)) _q15)))) (_qb 109 (_ql (_qo (_qg (_qa (_qk 17) _r12)) (_qg (_qa (_qn (_qk 18)) _q12)))) (_ql (_qo (_qg (_qa (_qk 16) _r9)) (_qg (_qa (_qn (_qk 17)) _q9)))))))) (_qb 116 (_qb 113 (_qb 111 (_ql (_qo (_qg (_qa (_qk 8) _r14)) (_qg (_qa (_qn (_qk 9)) _q14)))) (_qb 112 (_ql (_qo (_qg (_qa (_qn (_qk 14)) _r18)) (_qg (_qa (_qk 13) _q18)))) (_ql (_qo (_qg (_qa (_qk 36) _r5)) (_qg (_qa (_qn (_qk 37)) _q5)))))) (_qb 114 (_ql (_qo (_qg (_qa (_qk 18) _r13)) (_qg (_qa (_qn (_qk 19)) _q13)))) (_qb 115 (_ql (_qo (_qg (_qa (_qk 8) _r21)) (_qg (_qa (_qn (_qk 9)) _q21)))) (_ql (_qo (_qg (_qa (_qk 37) _r0)) (_qg (_qa (_qn (_qk 38)) _q0))))))) (_qb 119 (_qb 117 (_ql (_qo (_qg (_qa (_qn (_qk 29)) _r10)) (_qg (_qa (_qk 28) _q10)))) (_qb 118 (_ql (_qo (_qg (_qa (_qn (_qk 15)) _r18)) (_qg (_qa (_qk 14) _q18)))) (_ql (_qo (_qg (_qa (_qk 19) _r13)) (_qg (_qa (_qn (_qk 20)) _q13)))))) (_qb 120 (_ql (_qo (_qg (_qa (_qk 19) _r9)) (_qg (_qa (_qn (_qk 20)) _q9)))) (_qb 121 (_ql (_qo (_qg _r3) (_qg (_qa (_qn (_qk 1)) _q3)))) (_ql (_qo (_qg (_qa (_qk 9) _r15)) (_qg (_qa (_qn (_qk 10)) _q15))))))))) (_qb 134 (_qb 128 (_qb 125 (_qb 123 (_ql (_qo (_qg (_qa (_qn (_qk 6)) _r20)) (_qg (_qa (_qk 5) _q20)))) (_qb 124 (_ql (_qo (_qg (_qa (_qn (_qk 32)) _r10)) (_qg (_qa (_qk 31) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 11)) _r16)) (_qg (_qa (_qk 10) _q16)))))) (_qb 126 (_ql (_qo (_qg (_qa (_qk 21) _r13)) (_qg (_qa (_qn (_qk 22)) _q13)))) (_qb 127 (_ql (_qo (_qg (_qa (_qk 10) _r15)) (_qg (_qa (_qn (_qk 11)) _q15)))) (_ql (_qo (_qg (_qa (_qn (_qk 17)) _r18)) (_qg (_qa (_qk 16) _q18))))))) (_qb 131 (_qb 129 (_ql (_qo (_qg (_qa (_qk 45) _r0)) (_qg (_qa (_qn (_qk 46)) _q0)))) (_qb 130 (_ql (_qo (_qg (_qa (_qn (_qk 35)) _r10)) (_qg (_qa (_qk 34) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 18)) _r18)) (_qg (_qa (_qk 17) _q18)))))) (_qb 132 (_ql (_qo (_qg (_qa (_qk 23) _r13)) (_qg (_qa (_qn (_qk 24)) _q13)))) (_qb 133 (_ql (_qo (_qg (_qa (_qk 23) _r9)) (_qg (_qa (_qn (_qk 24)) _q9)))) (_ql (_qo (_qg (_qa (_qk 11) _r15)) (_qg (_qa (_qn (_qk 12)) _q15)))))))) (_qb 140 (_qb 137 (_qb 135 (_ql (_qo (_qg (_qa (_qn (_qk 7)) _r20)) (_qg (_qa (_qk 6) _q20)))) (_qb 136 (_ql (_qo (_qg (_qa (_qn (_qk 13)) _r16)) (_qg (_qa (_qk 12) _q16)))) (_ql (_qo (_qg (_qa (_qk 25) _r13)) (_qg (_qa (_qn (_qk 26)) _q13)))))) (_qb 138 (_ql (_qo (_qg (_qa (_qk 25) _r9)) (_qg (_qa (_qn (_qk 26)) _q9)))) (_qb 139 (_ql (_qo (_qg (_qa (_qk 12) _r15)) (_qg (_qa (_qn (_qk 13)) _q15)))) (_ql (_qo (_qg (_qa (_qn (_qk 20)) _r18)) (_qg (_qa (_qk 19) _q18))))))) (_qb 143 (_qb 141 (_ql (_qo (_qg (_qa (_qk 53) _r0)) (_qg (_qa (_qn (_qk 54)) _q0)))) (_qb 142 (_ql (_qo (_qg (_qa (_qn (_qk 8)) _r20)) (_qg (_qa (_qk 7) _q20)))) (_ql (_qo (_qg (_qa (_qn (_qk 22)) _r18)) (_qg (_qa (_qk 21) _q18)))))) (_qb 145 (_qb 144 (_ql (_qo (_qg (_qa (_qk 28) _r11)) (_qg (_qa (_qn (_qk 29)) _q11)))) (_ql (_qo (_qg (_qa (_qk 14) _r15)) (_qg (_qa (_qn (_qk 15)) _q15))))) (_qb 146 (_ql (_qo (_qg (_qa (_qn (_qk 15)) _r16)) (_qg (_qa (_qk 14) _q16)))) (_ql (_qo (_qg (_qa (_qk 29) _r13)) (_qg (_qa (_qn (_qk 30)) _q13)))))))))) (_qb 172 (_qb 159 (_qb 153 (_qb 150 (_qb 148 (_ql (_qo (_qg (_qa (_qk 29) _r9)) (_qg (_qa (_qn (_qk 30)) _q9)))) (_qb 149 (_ql (_qo (_qg (_qa (_qk 74) _r19)) (_qg (_qa (_qn (_qk 75)) _q19)))) (_ql (_qo (_qg (_qa (_qk 60) _r5)) (_qg (_qa (_qn (_qk 61)) _q5)))))) (_qb 151 (_ql (_qo (_qg (_qa (_qk 30) _r13)) (_qg (_qa (_qn (_qk 31)) _q13)))) (_qb 152 (_ql (_qo (_qg (_qa (_qk 30) _r9)) (_qg (_qa (_qn (_qk 31)) _q9)))) (_ql (_qo (_qg (_qa (_qk 15) _r14)) (_qg (_qa (_qn (_qk 16)) _q14))))))) (_qb 156 (_qb 154 (_ql (_qo (_qg (_qa (_qn (_qk 49)) _r10)) (_qg (_qa (_qk 48) _q10)))) (_qb 155 (_ql (_qo (_qg (_qa (_qn (_qk 25)) _r18)) (_qg (_qa (_qk 24) _q18)))) (_ql (_qo (_qg (_qa (_qn (_qk 17)) _r16)) (_qg (_qa (_qk 16) _q16)))))) (_qb 157 (_ql (_qo (_qg (_qa (_qk 33) _r13)) (_qg (_qa (_qn (_qk 34)) _q13)))) (_qb 158 (_ql (_qo (_qg (_qa (_qk 33) _r9)) (_qg (_qa (_qn (_qk 34)) _q9)))) (_ql (_qo (_qg (_qa (_qk 33) _r11)) (_qg (_qa (_qn (_qk 34)) _q11)))))))) (_qb 165 (_qb 162 (_qb 160 (_ql (_qo (_qg (_qa (_qk 68) _r5)) (_qg (_qa (_qn (_qk 69)) _q5)))) (_qb 161 (_ql (_qo (_qg (_qa (_qk 34) _r13)) (_qg (_qa (_qn (_qk 35)) _q13)))) (_ql (_qo (_qg (_qa (_qn (_qk 27)) _r18)) (_qg (_qa (_qk 26) _q18)))))) (_qb 163 (_ql (_qo (_qg (_qa (_qk 17) _r14)) (_qg (_qa (_qn (_qk 18)) _q14)))) (_qb 164 (_ql (_qo (_qg (_qa (_qn (_qk 28)) _r18)) (_qg (_qa (_qk 27) _q18)))) (_ql (_qo (_qg (_qa (_qn (_qk 19)) _r16)) (_qg (_qa (_qk 18) _q16))))))) (_qb 168 (_qb 166 (_ql (_qo (_qg (_qa (_qk 37) _r13)) (_qg (_qa (_qn (_qk 38)) _q13)))) (_qb 167 (_ql (_qo (_qg (_qa (_qk 37) _r9)) (_qg (_qa (_qn (_qk 38)) _q9)))) (_ql (_qo (_qg (_qa (_qk 38) _r13)) (_qg (_qa (_qn (_qk 39)) _q13)))))) (_qb 170 (_qb 169 (_ql (_qo (_qg (_qa (_qk 38) _r9)) (_qg (_qa (_qn (_qk 39)) _q9)))) (_ql (_qo (_qg (_qa (_qk 19) _r14)) (_qg (_qa (_qn (_qk 20)) _q14))))) (_qb 171 (_ql (_qo (_qg (_qa (_qk 40) _r13)) (_qg (_qa (_qn (_qk 41)) _q13)))) (_ql (_qo (_qg (_qa (_qk 40) _r9)) (_qg (_qa (_qn (_qk 41)) _q9))))))))) (_qb 184 (_qb 178 (_qb 175 (_qb 173 (_ql (_qo (_qg (_qa (_qk 16) _r12)) (_qg (_qa (_qn (_qk 17)) _q12)))) (_qb 174 (_ql (_qo (_qg (_qa (_qn (_qk 8)) _r16)) (_qg (_qa (_qk 7) _q16)))) (_ql (_qo (_qg (_qa (_qk 13) _r0)) (_qg (_qa (_qn (_qk 14)) _q0)))))) (_qb 176 (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r16)) (_qg (_qa (_qk 3) _q16)))) (_qb 177 (_ql (_qo (_qg (_qa (_qk 6) _r19)) (_qg (_qa (_qn (_qk 7)) _q19)))) (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r6)) (_qg (_qa (_qk 2) _q6))))))) (_qb 181 (_qb 179 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r16)) (_qg (_qa (_qk 1) _q16)))) (_qb 180 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r10)) (_qg (_qa (_qk 1) _q10)))) (_ql (_qo (_qg _r14) (_qg (_qa (_qn (_qk 1)) _q14)))))) (_qb 182 (_ql (_qo (_qg (_qa (_qk 1) _r12)) (_qg (_qa (_qn (_qk 2)) _q12)))) (_qb 183 (_ql (_qo (_qg (_qa (_qn (_qk 10)) _r16)) (_qg (_qa (_qk 9) _q16)))) (_ql (_qo (_qg (_qa (_qk 3) _r14)) (_qg (_qa (_qn (_qk 4)) _q14)))))))) (_qb 190 (_qb 187 (_qb 185 (_ql (_qo (_qg (_qa (_qk 6) _r11)) (_qg (_qa (_qn (_qk 7)) _q11)))) (_qb 186 (_ql (_qo (_qg (_qa (_qk 7) _r12)) (_qg (_qa (_qn (_qk 8)) _q12)))) (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r17)) (_qg (_qa (_qk 1) _q17)))))) (_qb 188 (_ql (_qo (_qg _r9) (_qg (_qa (_qn (_qk 1)) _q9)))) (_qb 189 (_ql (_qo (_qg (_qa (_qn (_qk 12)) _r18)) (_qg (_qa (_qk 11) _q18)))) (_ql (_qo (_qg (_qa (_qn (_qk 21)) _r18)) (_qg (_qa (_qk 20) _q18))))))) (_qb 193 (_qb 191 (_ql (_qo (_qg (_qa (_qn (_qk 6)) _r18)) (_qg (_qa (_qk 5) _q18)))) (_qb 192 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r18)) (_qg (_qa (_qk 2) _q18)))) (_ql (_qo (_qg (_qa (_qk 2) _r14)) (_qg (_qa (_qn (_qk 3)) _q14)))))) (_qb 195 (_qb 194 (_ql (_qo (_qg (_qa (_qn (_qk 10)) _r10)) (_qg (_qa (_qk 9) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 6)) _r16)) (_qg (_qa (_qk 5) _q16))))) (_qb 196 (_ql (_qo (_qg (_qa (_qk 1) _r9)) (_qg (_qa (_qn (_qk 2)) _q9)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r13)) (_qg _q13)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelFalse c tbl
  (pS 18 (pC 20838 11 0x134849670231d8e635ca5f3c16aa939fb8733ed913e3f6a27dae833a5ed217caf663b2123e8044b51230833b5740ca533e4d97e7e4e4f331a523b2542d449cf1ced5aaaa1080411920319fe4be473c4d49daced6aa123b006548a541881d4c69072ced6785676760000cd617b4763b01d48391261756c09a424b38118ec731ae52f9e0b5549cfdc399f6c89f1fb513ed7419d2f690be57b31d9091f424659c088419daba065299f274bf572727998d291d92a16a24e78e76ad5550840208c9018cff25f239e26a4ed676b55091d8032a452a0c40ea634839676b3c2b3b3b000066b0bda3b1d80ea41c8930bab65018a118a535c5aa848c6aa7a5f3c0ec109018d67859dab555d2103e8044b59a719413084ad9e163b2ba4247d09196834e045ae52f9e032820b439ff4cbf576715d4c6c7642459c08a6a3b04a276847192a9385fc1cffa82fc9e6ece93b56aaba4207d00896b34e328261095b3c2841290d719c9d8032aae97cf0424310c6ae820ee6785672ae9091d803452385e5d284ed5aaae9081f40225acd38ca0984256cf0b1d92a1f42465a0d3ced424328208115eea2fe2e7e4e8cf579b1d9090112d669d351d82513b4238c95c9c2fe0e7fd417e4f376749dab555d2103e8044b59a719413084ad9e14209486b8ce4ec0195574be7821218863574107733c2b39574848ec01a291c2f2e942a4ed5aa951090ca0ea634b5aa73b042408b039e165bad53e8a952a1679da840650412120318cf93a33d78996f1d8ec2a64a88486504131a48cb435ca5f3c008bd9f6527cf899db2de3b1d854c8486204131a5a091838633c2b393e80e06670b2dd9c9d854c8480d188e17970a1ba3b1d80ea41c8930bb35562939091f418820c2680c9dab554894820eb6784bc4e8) (pS 40 (pS 44 (pS 60 (pS 53 (pS 55 (pS 52 (pS 61 (pC 20833 1 0x9fb2dcfa2a6a60dbd2a0c40ea634ae0125d041dcd4c067b3c9) (pS 56 (pC 20833 1 0x4b73e8a981c2110ea61985) (pS 62 (pC 16737 1 0x7fd7007032d85) (pS 63 (pS 39 (pC 20855 3 0x107ef7cb3ea8064430816a81a91e54e024b2cc2bdf2cfa07953809520b574d81da0409038c6b3d717e078e9f39bd67a2cae6fd1a4152f40f1840b530d0122ac5a79b03b4207619fc8caf7488e5bcd8280) (pS 41 (pS 66 (pC 20849 1 0x20fdb08c88a702d481d29d03c61121b85) (pS 42 (pC 20849 1 0x26f60fdef9b0967cc88a6d2a8ed089c21c6240e14cdc5985) (pS 67 (pS 65 (pS 68 (pC 20849 1 _h0) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0x20785a9038c4986953b4e3231da00ca95517cd82e2ba8017e3e16789) (pS 72 (pS 73 (pC 20849 1 0x2521724ed14980590442d4e1985) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20849 1 0x252192ced14980690442d4e1985) (pS 76 (pC 20849 1 0x20785a9038c4986953b4e3259da00ca95517cd83e52cfbe8017e6616789) (pS 77 (pS 78 (pC 16753 1 0x36734d5382d503ca781e04505585) (pS 79 (pS 80 (pS 81 (pC 20849 1 (_x2 _h0 193 0x11 85 0x15)) (pS 82 (pC 16753 1 0xba414442d85) (pS 83 (pC 16753 1 0x65376814463585) (pS 84 (pS 85 (pC 20849 1 0x2551754ed14980590442d4e1985) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20849 1 0x215db60c88a702d481d29d03c04525585) (pS 89 (pS 90 (pS 91 (pC 16753 1 0x36db5a5382d503ca781e04505585) (pS 92 (pS 93 (pS 94 (pC 20849 1 0x2575f79680ed14980590442d501985) (pS 95 (pC 20849 1 0x2575b6ced149a8be6c1f7967d37d03ca6c044ca88a4204636016785) (pS 96 (pC 16753 1 0xec137c43d85) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20849 1 0x218db90c88a702d481d29d03c04525585) (pS 101 (pC 20849 1 0x2985f95b916814bc059044e5c2d521985) (pS 102 (pS 103 (pC 20849 1 _h1) (pS 104 (pS 105 (pS 106 (pC 16753 1 0xbd55a40b41172e2d4c1985) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 16753 1 0xcd95a5da01a8222d4c1985) (pS 109 (pC 20849 1 _h2) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20849 1 0x25bcbc1a70ed149a8be6c1faddb967d2742d481cc9c6240b2016785) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 0x25bced14981cd0442d4c1985) (pS 116 (pS 117 (pS 118 (pC 20849 1 0x37b20794e05a9039938c6cba9da293517cd80162cb382cfe785f1389) (pS 119 (pC 20855 2 _h3) (pS 121 (pC 20849 1 0x25d5fe5680ed14980590442d501985) (pS 122 (pS 123 (pC 20872 48 0x28f507c517a03cc420122964cc162c7340808c34812df7c5f7be267cf64de398da3d49fdafa717512945f85540840480e52704035f685f33058b2048e6830d624cfd52395791bc6ca0950271718970a7341018434017282509101ca4ed83a434cc1f0ab1f684ccfcfe5777b06726e731bf03b37867ab486843a8bcc4251c016204a660b1639a040461a4096fbe5784c267c0d2f87e3501e37809a983481252768e1c60018a2aa17ccc162cdd03f61c6789a434a2db10717512945f8539a080c21a00b509101ca4f48d9982c5957f15ecc4e933f448e55d5d2f8665691b28e40784d480e309306949da38a2f392ccc0058b1677009e04cf1328e84898846f0101406a43c81252768e1cd144d42f9983e4163e02c88cf0a107184983440600b5093a6123a52768e50be660b1639a3a9e17e67899f982795636534a9938b8c4b8594d426ce68a263108de020280d4878048a58d1ca17ccc162c40980cf0b2a11018434016a12392901ca4eda0a17ccc173cc899f1615cab098df21467bb24f09caca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e04d480e627184880c016a2aa17ccc162c734784cf0b54754a6a041ec2d49b4e9a84079cd020200c508d0be660b1628d98a885237870cf0b506d3a698a38135203989c612203005a8aa85f33058b1cd1c133c2d3a148da54d3203cc4451b0089c5585a64291b4a62228e04d480e927407804522ac2d2a9146950b680e68a26a17ccc1d4491e407804562c51c080901cc4e30d804cf0b44a13680b3e20e6168059f68e267426a4073138c2440600b51550be660b9e39a38267859f2e78406016085a034e68a12203949db3942f9983333ba4cfd123957574be19919e426db3899d4079888a3601138ab0b3a84db670c4451c09a901d24e80f008a455859c4da693274c265c41ec2cc1b2c9974079cd020200c508d0be660b1628d98a885237870cf0b2e6cb165441cc2cb2728f9058fa64ce6859509a901cc4e309101802d466d166165539451834bd32651c213841c612203005a049f20b1f39a39267cc2572ae272b86e36510916c9264d01e62228d8044e2ac2c9a122d92311147026a407493a03c02291561649227c82e3c420c2c8251cb8f39a289802c81109a9c19858f4723528b39a289811881109a9819858c45a10ed884c4a03cc4451b0089c5585893c210ed88311147026a407493a03c022915616210e864a09f0ab2039a289802c81109aa0198585261101e7341018434018d83509146e85f33058b1025a133f648e55c789e178d84360d01e51c09a901cc4e30d9411cd144d42f99800b162ce099fcf0be1389834120527f39a289810081109a981985803fa0f8d7d311147026a407493a03c022915615f4f8) (pC 20849 1 0x29e95ee6c1fe5abd67d3dced0a702d481cc9c6240b1c16785)) (pC 20849 1 _h4))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 _h5))))) (pC 20849 1 (_x2 _h2 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20872 2 _h6)) (pC 20872 3 _h7))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 _h8)) (pC 20849 1 0x298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e16785)) (pC 20849 1 _h9))))) (pC 20849 1 0x2575570e5c64b85)) (pC 16753 1 0x2ae35a16a81d5382a822e5d011985))) (pC 20855 2 (_xL _h3 43 4 0x3100001f5e45ef76d2491c6aca0110673f84ca9ad6a000000f31304be3c4f3989f))) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 _ha)))) (pC 20849 1 _hb))))) (pC 20872 4 (_xL _h7 71 2 0x100000018daf36c0713c84438cb39ed5ff15401206808a849421cd619991d46f89bd34aabb4aa18288f0c0852c491bcb667613c50d74e71881c545a5d311332f80ae40884d4c0cc2d7))) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 (_xL _h3 12 4 0x40000010e89ac9103e45e423447266e6a42122d2a6978d19d44263885f))))))) (pC 20849 1 _hc)))))) (pC 20872 4 0x4078de026a60d204949da3871800628aa85f33058b3740fcf319e267610b279f2c7cc42378080a03521e734204949c018a3370b30af0a20c2c8c44135203949c612203005a8a9a5d33058b1cd1c133d23789b2510676103f51818886f0135204949c40600b58ab0b24339a2898202011a20ccc1e7cb1f4879ac4a584291bc38a67c789e1989785106760a3035884d480e5270152044e2ea086616c560)) (pC 20849 1 0x28f250db08e5d494a5f85)))) (pC 20855 3 _hd))) (pC 20833 1 0xa790fd57a0f342048b64f07fcb7cfa04119a425ded95e273f7e26773cd))))) (pS 41 (pS 57 (pC 20833 1 0x25bb393b0a980d2110ea71985) (pS 54 (pC 20833 1 0x11d8ec07520e44985) (pC 20872 35 0x30e556681039a0064a12c29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf1343c0809429a38a2f38c004666103f79f2c7cc4292c2148de1e533e484f0cc4bc1566718080804667b13681f9884a504231852c67e21f866242903f52018886081354069cd002480661501e37809a983481252768e1c60018a2aa17ccc162cdd03f3cc678989b1cd0846527015204420303fa20ccc162c378604cfc08ae45a6fd05f0cc8bc0e30135006284921e37830694b1a3942f9982c58812dd03f3cc67895201c60202011a20ccc226cf3e6972c7ca366272118de1c33f10fc3312f027493e26cc4639a2894032812487908c202309306949da3942f9983d2963f2099e16883136407840461a409293b47188ca2f391806a660b45743a5701dcd15cb3cd46203c6f01353069024a4ed1c38c003145542f9982c59ba07e838cf1313639a108ca4e02a40884058974509983d2963e378684cfbf93c674d99cbe19917851424b31364079cd08461011849834a4ed1c517ccc1eacb1f01640267ce82f92e2501e37809a983481252768e1c60018a2aa17ccc162cdd03f50c678992c9c6144c101008b56285f33082bbd5963e62128da4b0852378814cf9213c3312f082bb56101e62128e040461a40992c9c6144d42f9983d5963e02c804cfaf65f27c4ac28c313682b9cd0c4442309a8c2501a90f29380314553307af2c7e0133c2d1864cc734512ccc226cf6573034bd63e91d28e108cc4e10118480b22133c2a03c6f01353069024a4ed1c38c003145542f9982c59ba07ec38cf1326638c28982020116b250be6610637b2ac7cc4251b49610a46f10299f242786625e1266831b590e30a26407988402452ca17ccc1ecab1f0808c348130099fa74be39896451a226d06339a1888846135184a03521e52700628aa660b16784cf0b468407840461a409293b47145f136391ccc0058b166ce62fb4f248be04cf1b26f5349cd0625c2a03c6f01353069024a4ed1c38c003145542f9982c59ba07ec38cf1313639a108ca4e02a4088405a3942f9982c586f0c41b8e33eb84fa8d2b86645e113673735c58d891d39a14708466270808c2501a01950950be660f6b58fc8267857144d9cdc91e4079cd08461011849834a4ed1c636006542542f9983dad63f2099e15b926f6361c6144c01a40884d4e0cc2b61bcf6b5b50841856b2da94d20164089c5c26a606615a8d2683199946189b3d95cc0b20517a474e6851c211989c02cc166159546189b398123c80f39a108c202309306949da38a2f9983d7963e02c884cf0ac06144da0aef5e5901cd026a0164062844c44423293b055855e2b964f565aa88418556514226c80f39a108c202309306949da38b55517805a660e0ee68ae59e4aa94124f6259c6144c01a40884d4e0cc2a593cf4a5a48841854a311969273400c902d85a20c4d901e1011869024a4ed1c62328bce4601a9982d15d0e95c07734572cf3518925a2a03c6081353068048a58d1ca17ccc226c718211b4e6858cfa30ae4f8d275106490734512b4bd68a51c3140c1026a80d4878049a2cc2c92168a718513005902213538330a904540fda8462218204d501a90f28e004922cc2a1104803f2acc26a50831500b102430d99ec4d9650718211b067f644f924a8f3e61cac80e68019285b0a7c99eaace860d2f48a0c1026a60d28e004a26cb2838c108dcd4c0672cf24f566))) (pC 20872 12 0x30e556681039a0064a12c29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf1343c0809429a38a2f38c004666103f58b18852584291bc3a267c96570cc4bc1566718080804667b13681f9884a504231852c67e21f866242913681f9cd0c44423293a8a402d4416974cc101e101186b93aff4ce59f8e2b8df9b441407840461a409293b47145eb2901644d8e473306fd1f8133f484f16c6a0a07ea403110c1026a80d39a004900cc29c6026a00c509243c6f060d296347285f33058b1025ba07e798cf12a4038c040402344199844d9e7cd2e58f946cc4e4231bc3867e21f86625e0805a2a03c6081353068048a58d1ca17ccc226c718211b4e6858cfa30ae4f8da20c920e68a25697ad14a3862818204d501a90f0093459859242d14e30a2600b204426a706615208a81fb508c4430409aa03521e51c00924598542209e7cc395901cd003250b614f84e3f4cf5567430697a45060813530694700251365941c60846e6a6033967927ab344d8e301352039049853648dd872718513006902213538330a72))) (pC 20833 1 0x29e4b73aea95b795c0ea71185)) (pS 19 (pC 4449 1 0xa616b85) (pS 19 (pC 20838 2 0x9db2dd6aa131881d4c6883016a48f294820ed0e7859db2dd6a9d854c84c6207531a52083811633c2ee) (pS 41 (pS 55 (pS 52 (pC 20872 20 0x32d548071700ca048a1cd1ca17ccc162c61309a8c18812e19e14c26135183080c016a12a20ccc1a5cb1639a146c812d8113d0319e268830af6a128bd01e62100894b2660b1639a10a426a306714cf8f93c73132488579c5d44a622409840802480661649061309a8c1840600b5091cd28a13306972c58a3640970cf8113c9b1290af5141a9ca2f407996802252c9982c58e6842909a8c19a533e3e4f1cc4d18597273409a8c18406019305a04d42533075baee123a52c204c026785a283add972a2f48e9cd0034812309947142cc2dca8a0eb75dc28bd23a016409184ca38916616e0eb748f1969026407e16dcb4a30c975ab0717512945f85a34356cc26135183080c016a129983d7963e73428d9025c577b15cbfc9a3442d8c42813287347145f33048780b162c73409a8c18812f099e168f50b6311204c26a306101802d42533058b1cd0a1c40970cf0aa74039a048a1cd1ca17ccc162c71830984d460c40968cf0b27553a1c5c625c2c9d4c26135183080c016a1239a1439a3942f9982c58812e299f5326c4ba9d147a517947101c90f30981ce660f6b58f9cd026a306204b9b9a4f2cf25cd47a7b5ac8145e51c407243cc260169981cd026a306204b9b9a4f2cf25acf4b63424baf5e5901c6144c016408840900cc2af24bad5b39a289a85f33028e203921e6130162c5826a306204bc267855b2ea8c2d58517ccc0a3880e487984c058b1639a04d460c409704cf0ab0615141a9ca2f998147101c90f30980b162c73409a8c18812e099e1538a06a1290285f33028e203921e6130162c58e681351831025c133c2a11048065a9cd007030d616d533d75a00e162c73409aa03142491d30994b080e203185b92678599ec8dce68a26a183ad1a5e91d01c2048c2651c60b30a7a91bbad0e68a2648f00e1022707e16d070) (pC 20872 32 0x2882c3939a04d403280c5094cc1e7cd2e58f984ca36306204bc26785a20bad1480d2f48e984c02452c9983cf963e71809a8c18812f19f4b8671cc4cafd48073418970b2bf38c289826a011a284cc215eb164879884a5842918338a67c7c9e1989a2842bcc4481339a04d4018a129982c58a1c306204b46785af5f900eb44dd883d85b4514257c734512b4bca9860e61657c71851304d40234619982c5921e65a29610a460cd299f1f27866264a873451299690261020091c198592a04d402470ca30ccc162c6132870c18812b299f8115c9ba80ae318d542d2f946192e9c6144b330697947101c90f30980b162c1351831025e133c2d1a1ab6a2f09a8048e193307af2c7cc2651b1831025b947e14cf134686b228bce30135008ccc216cb16310946d25842918338a67c949e1989a3d42d8c4481339a04d4018a129982c58a1c306204b46785b629d00e6812287347285f33058b1c60c261351831025a33c2a9d026a012386521a660b16309943860c4095e21f8533c4d21a504718512ccc1a5e51c407243cc2602c58b04d460c409784cf0b48d6bea8bc26a0123864cc1f0ab1f309946c60c4096e51f8533c4d236122a2f4c498850260122964cc162c71809a8c18812e19ffa15c731348d95ec244e68a25697988902651c483b0ad8828e2038e30135006284a85f33058b184c60c40968cf0b2bd6c41c6144d42f998147101c90f30980b162c1351831025e133c2c42f522a46a62501e50e68e28be6606130162c58e301351831025c133c2c4a352826be9c6144d42f9983e15640016408984ca3610c1831025e33c2c2a504d7d38c289a85f33028e2038022b1630984d460c409704cf0afa82431d147a73728bd23a61300914b24ea7259982c5826a306204ba5fcce0cfa5d338e6364ea71851301cd02290f30994b1a3942f9982c5885210c1833c67857551e9cdc91e4079439a38a2f998184c058b1638c04d460c409784cf0adc733d28d0d64517ccc237496739a14708466270162c5826a309704cf0a96729380b28f4d5b9982048e301352038c356176e2797fd923ce665f16f449d468517a59cc260122964af237472521204d6660b16184b8267d2e8de39d9c9e0f8da3d4af0e30a2699846e9ac851c407243cc2602c58b109026a309804cf0b78ba51a12ce80f287347145f33030980b162c71809a8c18812e099e159d47a6b228be66051c407243cc2602c58b1c6026a306204b8267857a321a0e606ada474c260122965186660f5e58f9c6026a306204b8ff317cbfd2e19c73cd5b39812be20f6158125d6ac1c6144d42f9983d7963e95f407946c02262a21484d460d019e157d25d7af2c80e30a2600b20442048066157925d6ac1c6144d42f998147101c90f30980b162c1351831025e133c2ac174c22a6347189680e38c006542542f9983d2963e61309a8c18812f19e1530f4a625ac80e68019285b0a94a28312d45e51c407243ce3061300d4cc162c1351831025cdcd27967929650209e7cc395901cd003250b614f89bb3098048a58c3938c4cf56501351831025633f132b95727278ce34a933d51834bd37661300914b187271958b04d460c4096cdd2f8133e4dcce398d3d4cb58729bb4079c60032a1230994a026a306204b06785bb4cb587271809a8069018a1230994a060c409584cf0a72)) (pC 20833 1 0x96e64c3a8c610602d491e59dab54a41096173fe52baf89)) (pC 20872 6 0xf3e4dda03cc261351831024a4ed1c58fa8a685f33038c0045e33c2bcf9872b2039a0064a16c29f265ac394dda03ce30019509184ca501351831025833c2dda65ac3938c04d403480c509184ca50306204ac2678539203cc261351831024a4ed1c58aa8a685f33039a0045adb332df24d0f3e4dda03ca1cd1c58f984d44f42f9981c6026a30620480b1e33c2bcf9872b2039a0064a16c29f265ac394dda03ce30019509184ca501351831025833c2dda65ac3938c04d403480c509184ca50306204ac26785392c54a3880e309a89e85f3304879cd026a30620480b1adb332df24d04e))))) (pC 20838 4 0x9a424b382aa793c041ad539898dbd8af6fc6833dca23a098a2cae3fb259c250c641a048e653c9e0425203cf9393d8965f3302bab91a793b55836e5aa840ad9a7194134091cc212d678529390816a09a4269e35b55c04a76ad5398b0e7e2e17e7fb247c9144b384a18c834091cca793c084a4079f2727b12cbe6605757234f276ab06dcb550815b34e32826812398425acf0a52754)) (pC 20838 8 0x4ed8ec840fa041018a492a16c24669d740c96873c2cb73e8a9508000292c2a543261d4631092ce04a5b9d89dab556dba15ec94579bcd9db2dd6a9d854c84c6207531a52083811633c2a60a616b854dba3b1d80ea41c8930bab62100245b0250c631ab9dae52f9e076084b0b9fea8beb6265b9f454a840001496140916c3b01d6769935d032884a539fbacbec9c2f998d9db2dd6a9d854c84c6207531a52083811633c2a60a616b854c1d4a435c6727600caaca5f3c23b212188635741237b3c2cb76727615301a4221d4e330bca3b1d80ea41c8930bb356e2938a70123261d4630839dab54fa1095276eb2fd9e4a17cbf3676ad54263103a98d10602d489f429041d8cf0a982985ae1530752900b1090c431a20e76ad53e841d61cf928ae5e27568)) (pS 42 (pC 20838 7 0x3a94835449e76b3b5aa7606481956684589b2471fc9676760000cd617b4764a85a8939e39dab55542100823240633fc97c8e7898ec7603a907224c2ecd45a893848192834fa0830193b5492e85873e137ba471fcdd0b54ec075018a44a41a74d53b4940c95a73eb44f5312ae9081f40ea048a330b3b63b2ba4a8840fa0122d848d741a7082325a1cf0b1d8ec07520e44985d8951080122d91d9739f424680aa3131d8ec07520e44985d963a6a2ce9a894048192834fa0830193b541cf8704dee91c7f4744e) (pS 60 (pS 39 (pC 20872 9 0x26a5080162044e3062749510a265a309504cfc9c579ba4707f36878a2f4080048a5933089b2450e68423594189c202309704cffd45f1cc4c4d8e30135203904985361aa878b155179470c4e02c49510a021132d39a0c258933e208e0f893450f265b23738ba895a5eb1548a1470c4e4280840c24058e499e16878a2f4079470c4e4281bc042402333038c2c67f488e2decf2bebc23ea313639a108ca506270152044202d1ca17ccc06f0c099f5b15ea385f4e615917844d8e68423294189c054811080b47285f33018530267e6729e2baa385f0cf4428f3e58fa03c26a407294189c022d1ca17ccc0e303096cceef099f5b95cab1af3e61cac80e68019285b0a7c4dda03c02252a59390a026ac3938cb47285f330184b4267e289e31f565707c6dd987271809a8069018a11293a4a885132d184ac267ee91c1f127289b1c6026a40720930a6a3648dce68a2600b204521e13520394a0c4ed1ca17ccc0612e0199f1ae672ac4d0f207ea2f4079884a38012998040461a4095941cd1bed95e275f899cb3cd75a2474a4e02c40910a020e30d68e50be660734604cfd1c2fea78af70d2b84fa303f75a247901e62200894a964e135203a85185b41fa46e73451300e102213530330a70351a0dc58) (pS 44 (pS 55 (pS 52 (pS 63 (pS 62 (pC 20872 3 0x48dde7cb2039a289802c811086101ca4f33d1018c2da933f448e55e43f1a1071834cf646e73451350c1d68d2f58aa474a3862701638267fcf2f84e2667b23739a289a860f3e75a34bd64091e407947002262a214041c6131099e16d07a) (pS 66 (pC 20855 5 0x52085a9038c488181c185953a953574d83df2cf9da382cf49bc4d20b61297cd83df2cf94e2072479da0089951138438c4bc2cf0b0416a40e54e070a5482276937af7cb3e206316c4b3f36791c66369066f64dced1498a6185a416c252f9b07be59f29c40e48f3b401132a2270871897859e1609e9c20fdb08c88a702d481d29d03c61121b856a) (pS 41 (pS 64 (pS 65 (pS 68 (pC 20872 3 _he) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0xb1da71919038ed00654468be6c171523cca889c21c625e16785) (pS 72 (pS 73 (pC 20872 4 0x4921692734513005902254c086101cc4ed1ca17ccc040630b7a4cfd52395625d80c4648e953084e107184880c016719a2828aa660b45753f2f8933c4d141d80b49517a474a38102203989c02ca1661540989243b01692734513247802c811403f0b80) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20872 3 0x924312ce68a2600d2044218407293bb028a13307a52c7c40630b824cfd12395791dc6d141d80c4b517a474e6851c081101cc4e01a58b30aa09243b018967345132478034811403f0b80) (pS 76 (pC 20849 1 0xb31a7192d038ed00654468be6c1f2967d23cca889c21c626016785) (pS 77 (pS 78 (pC 20872 3 (_xR _he 92 2 0x321ee4221494c8e1cf2a6943434474c6d3)) (pS 79 (pS 175 (pS 80 (pS 82 (pC 20872 3 (_xR _he 53 4 0x47140a677140c7dc38c2859f3ccc2e3737002ec77)) (pS 83 (pC 20872 3 (_xR _he 40 0 0x8e281acce2821e985da6c413606956240af11593c49d3)) (pS 84 (pS 85 (pC 20855 2 0x12a8baa768a4c02c82211840e54f4c3360206316d4b3f448eabc8fc6d30aeaa9794e207008cd82479da1951138438c4b42cf9d05f2d89c2) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20872 3 (_xR _he 79 2 0x1058aae71708d88f0414c00289a8f92a3f19f)) (pS 89 (pS 91 (pC 20872 4 0x101e3780869024a4ed1c101802d45542f39a4cc162cdd03f41c67fcc331b2596ac1cd144c80f32d0044a5942f9983d5963e4291bc0405e533e3c4f1cc4bc2374717211949c05481109ab47285f33058b0c199a04741c267e0c57a7317c33231ba39a040880e412616e8d5b32d147026a407493a03c022815614d4b4) (pS 93 (pS 94 (pC 20849 1 0x2575f79680e6149805904420901985) (pS 96 (pC 20849 1 0x2575b6ced149a8be6c1f79d8167d27903ca6c044ca88a4204636216785) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20872 3 (_xR _he 79 2 0x1088ad671708d88f0414c00289a8f92a3f19f)) (pS 101 (pC 20849 1 0x2985f95b916814bc059044ed023081ca9e6c040c62dc967ea91d579378d) (pS 102 (pS 103 (pC 20849 1 _h1) (pS 173 (pS 104 (pS 172 (pC 20872 3 (_xR _he 40 0 0x14e289b32e2821e985da6c413606956240af11593c49d3)) (pS 105 (pS 106 (pC 20855 2 0x1db97a95a527421c62440c058c2ca9da728be6c0ed1c167c411d5625db97a95a5278059044c1f85dc) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 20855 2 0x1db99b15a5274ed021c62440c068c2ca9da728be6c1fad67e0167c411d5625db99b15a5278ed0069044e1f85dc) (pS 109 (pC 20849 1 _h2) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20872 3 (_xL _he 16 1 0x18b9afec29199a4be44561713b91056b7a2d5118ccd653fd85dd7cb528535)) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 (_x0 _h5 61 0x12de768a4ca0e9205161405a80000000004fa31a56e00c3)) (pS 116 (pS 117 (pS 118 (pC 20854 2 _hf) (pS 121 (pC 20849 1 (_x0 _h5 61 0x12eaff2b40d80b4e422d6c1fe9ed111e8df73b4456e00c3)) (pS 119 (pC 20855 2 (_x0 _h3 200 0x2078f41a5605ff5aea1a4ce891261785018c73857f233de583f5f81)) (pS 122 (pS 123 (pS 124 (pS 125 (pC 20854 2 (_xR _hf 93 0 0x1d145e437c452564240a55af474a3678719)) (pS 127 (pS 128 (pC 20870 2 _hg) (pS 129 (pS 130 (pS 131 (pC 20870 2 (_xL _hg 138 1 0x1ffc79dbce836ac16389142fd5933451350be66002c58b38267f3c2f84e275)) (pC 20872 42 0x7341018434017282509101ca4ed83a434cc1f0ab1f684ccfcfe5777b06726e731bf03b37867ab486843a8bcc4251c016204a660b1639a040461a4096fbe5784c267c0d2f87e3501e3780869024a4ed1c101802d45542f39a4cc162cdd03f41c67fcc331b486945b620e2ea2528bf0a7341018434016a12203949e91b33058b2afe2bd989d267e891cababa5f0cca84d480e527184880c016a2a408b47285f33058b1cd1b5371c267d70570fc6d23651c80f09a901c61260d293b47145e72599800b162cee013c099e24d528e84898846f0101406a43c81252768e1cd144d42f9983e4163e02c88cf0a107184983440600b5093a6123a52768e50be660b1639a3a9e17e67899f982795636534a9938b8c4b8594d426ce68a263108de020280d4878048a58d1ca17ccc162c40980cf0b2a11018434016a12392901ca4eda0a17ccc173cc899f1615cab098df21467bb24f09caca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e109c20e309101802d454811a17ccc162c7347c4cfe00ae1f89aa3aa535020f616a4da74d4203ce68101006284685f33058b146cc544291bc386785a8369d34c51c213841c612203005a8a902342f9982c58e68e899fc015c3f134e852369534c80f311146c02271561698135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b0a46d29888a38135203a49d01e01148ab0a6aa55228d2a16d01cd144d42f9983a8923c80f008ac58a38101203989c61b0099e1689426d0167c41cc2d0133a59f213841c612203005a8a9022d1ca17ccc173c734744cfe20ae1f899f2e78406016085a034e68a12203949db3942f9983333ba4cfd123957574be19919e426db3899d4079888a3601138ab0b3a09a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d84db670c4451c09a901d24e80f008a45585354e26d34993a6132e20f61660d964cba03ce68101006284685f33058b146cc544291bc386785973658b2a20e61658135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b3947c82c7d3267342ca84d480e627184880c016a3368b30a6a954e51460d2f4c9947084e107184880c0168127c82c7ce68e499f3095cab89cae1b8d944245b249934079888a3601138ab0b2609a901ca4e309101802d45481168e50be660b1639a36a6e384cfae0ae1f8d848b648c4451c09a901d24e80f008a455853549244f905c7884185904a3971e734513005902290f0838c2440660b293b47285f330784cf8823956263d1c8d4a2ce68a260462044218407293b62285f3307c52c7c40630b7a4cfd52395791bc6c622d4867c53621640a2f00b2044e6810c203949e660203185b9267ea91cabc8de36290876c4262501e62228d8044e2ac2c49e0135203949c612203005a8a9022d1ca17ccc162c7346d4dc7099f5c15c3f1b0876c41888a38135203a49d01e01148ab0a6a8843a192827c2ac80e68a2600b2044218407293b60e85f3301018c2de933f548e55e46f1b0a4c2203ce682030868031b06a1228dd0be660b16204b4267ec91cab8f13c2f1b08)) (pC 20865 1 0x2504a8138b8c4b85)) (pC 20865 1 0xa81080901ca4e0806bed0be660b164091cd061ac499faa472af2378d))) (pC 20849 1 0x29ea5fdbf4e5d494a5f85))) (pC 20849 1 0x29ea1f14bd03cc84048ab26c1658ed0204634825bef8bfef8b3e7b26f398d)) (pC 20854 2 (_xR _hf 29 0 0x19182e9658e98950d70af5582250b2705152e34ab7400003b0b))) (pC 20849 1 _h4))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 _h5))))) (pC 20849 1 (_x2 _h2 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20865 1 (_sR _h6 241)))) (pC 20865 1 _hh)) (pC 20871 2 _hi))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 _h8)) (pC 20855 3 0x29a1b6c89c2d462440c02d4aa6c1f7967ced19177b0bebf84cdfa2cae1fd1a686db562197e174298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e167856a)) (pC 20849 1 _h9)))) (pC 20855 3 0x81e3f011a41254ed38206016a5545e769360b2cdd03f8399ff3198d9596d83b452640f35a0112aca2f9b07d659f2291f80817959f1e279cc4f84ae9da29291385a8c4881805b6dd17cd83eb2cfb62cfdd85f5584cdf4595c3e46574e5d494d682d481ca9c0a90452119856ab4))) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 _ha)))) (pC 20849 1 _hb)))) (pC 20865 1 (_x2 _hh 249 0x29001 92 0x1500e000002f))) (pC 20871 2 (_xL _hi 32 4 0xa400442908aa57921c22829b20c2637916db2e0bd69886709680c1f9889e3989f))) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 0x2078fc046904953b4e081805a955179da4d82cb3740fe0e67fcc6634b31a7192cd347e0205034ed006544a8be6c1f2967c825e6785f0)))))) (pC 20849 1 _hc)))))) (pC 20872 5 0x510607e6221bc041901a90f204949c40600b5154cc162c734784cf0b43c2a3b47145e73408080466610b258b18852584291bc38a67c949e1989a20c2c8c44547213841c612203005a8a9a5f33058b1cd1c6333f744f1cc4d91e103f311151c6f0106204a49d01e806e15480734080804688333079f2c7d3866b129610a46f0d19f807e19897842c8d62210e16164622213841c612203005a8a9a854419983cf963e73476a85740cc667c4c6f1b64b123a882a40998350938680f28d8044c544295941cd020230d704cf0b86)) (pC 20855 2 0xa3c9436c2397525297e1650d500ed064d8586)) (pC 20855 2 (_xR _hd 124 0 0x191c71420d521d9d98432dc4ce5022d8fb90de8bc832d4d2d7f))))) (pC 20833 1 0x14f25bc3f41e684208cd21259dae2af3e93c17402c7873e922bcd89)) (pS 53 (pC 20855 4 0x2078fc05a986904953b4e1cc006295517cd82cb3740fde667898b63b42232a702a41108169ca2f9b05a81f86059f5b15ea385f4e62b23e116c76844654e054822102d3945f360b50314c0b3f3394f15d51c2f8cf44522d8e602d481c849856c) (pS 57 (pC 20833 1 0x3393b01d40d20c5225a893ced5d032561cfdd238f89) (pS 62 (pC 16737 1 0x7fd9cdc0fa03252d85) (pS 196 (pC 20865 1 0x371187251c4071c60032a11a17ccc1e7cb1f48798a884e107184c026785) (pS 61 (pC 20865 1 0xdc4517ccc187273400c94a884e13579f2c7c612cfa41bcf7099e91bf648e0f91) (pS 65 (pS 180 (pC 20865 1 0x510667af3e75a371163ea2f48f203ce3051b00898a884e135184c126785) (pS 64 (pS 77 (pS 191 (pS 66 (pC 20865 1 0x257ed4238c289a85f33028e2038022b1648798a884e107184bc26785) (pC 20872 35 0x12486a11cd144a64d28d909d652016408a85983f134416a128bce30135008ccc215eb16310946d25842918338a67c949e198992442bce68a25311040880e5270152045410cc2d78a524f6231cd144a54700c98a884e13568e50be660b16184b8267ec91c1f12016408a43ca8e429313b47285f33038c04d4612c830ae9ba4cfed2395634cb41351831024a4e02a4089c31a9d42f9983d2963ed19e1b1c8e318d92a1cd144a65a081101ca4e02a408a4219855a495026a01138614a884f4619982d48612a899f7f0be4dd3a2f8c6130fe972b83e568c325d38c2896660f56697ac7ca3880e4878044c544270838c260133c2d1a1ab6a2f09a901ca4e02a4089c32660f5e58f8c25b9447226784c6f1b4686b228bce30135008ccc216cb16310946d25842918338a67c949e198985b188820440729380a902270ca3d4cc162c30965089e04cf487636d92756361cd144a019295109c26ae6eab9347285f3305988c25e133ece2b8efd595c1f1b27509a8044e1852a213d21a660b16184aa267e042f937500be3184c3fa5cae0f95a434a08e30a2599834bca3880e008ac5921e62a213841c612f099e1691ad7d51784d480e5270152044e1933058b0c259d30267a46f1a107183523657a734512ccc1f14d2f58fa624a3862701638267fcf2f84e2426a40729380a902270c68e50be660b16184aea71184cfc613c63ae0ae1f9195eb620e30a26a17ccc0a3880e008ac5921e62a213841c612f099e16217aa46be29640a2f4c49470204407313805942cc2c5291a9894079439a38a2f998004562c718315109c20e309704cf0b128d4a09afa71851350be66051c407004562c90f315109c20e309784cf0afa82431d4e6e48f203c02252a21384d58d8719ab9347285f3305988c25e133f1c4f18fab2b83e35b947a63628bca3880e38c0046ae5330487acc4c544270838c25e133e7617c6b12d8ab951e9ed6b1f499203ca1cd1c517ccc0e30011315109c20e309804cf0ae4a3d3dad640a2f28e20380233304879c60c544270838c25c133e7417c5b12d67a51a2578734512ccc1ecad2f58fa59ca38102203989c61202c784cf0b2bc6b21c6144d42f998147101c01158b243cc544270838c25e133c2de1914684b3a03ca1cd1c517ccc1ecab1f38c0044c544270838c25e133c2b3a8d0f656adac8145e016408947100ec2b29a125d7af2c80e30a2600b2044204806615781071835185ab6a2f9983d79cc0b1f48e9c60a3862701638267fcf2f84e264bae6038c289923c80f00894a884e13568e50be660f5e58f8c260133fab2b83e258125d7af2c80e30a2600b204420480661578b65d5185eacb20517947101c011998243ce3062a213841c612e099f3a0be2d895630a4a8b5238c289802c8110811c1985522a24901350089c30a54427a284cc168a309544cfbf85f26e9d17c630987f4b95c1f2ad4e057204521e51c315109c20f4619982c58e303096f862fa933c4d14257c734512b4bca9860e61657c71851302b902210230330b7cae5185a9ca2f998147101c01158b243ce3062a213841c612e099e1584a02a6347189680e38c006542342f9983d2963e90f315109c20e309804cf0a984e149e94c4b5901cd003250b6152924f6259c6144c01a4088408e0cc2a593c54768e311901c71800ca84685f33058b243cc544270838c25e133c2a3a4901350089c30a54427a284cc168a309544cfbf85f26e9d17c630987f4b95c1f2b45062328bca3880e38c0046660b4548798a884e107184b8267ce82f8d625408c9242d14e30a2600b20442047066151490)) (pC 20865 1 0x257ea4039a0c4b85)) (pC 20865 1 0x1d6891d32684d460c409293b47148142f9983cf963e7180163c6785)) (pC 20865 1 0x2882a409983cf9d68d2f58fa474e3051c081101cc4e3090163c26785))) (pC 20849 1 0x18e4ed02d4065031444aa889e905aba6c1ef967c625c167a4dfb2470f8d)))))))) (pC 20833 1 0x53c96e75d52b6f2b849c240c910602e76ad56c73f7617eae8b2b8f8d)) (pC 20838 4 0x53c55e8400916c9e11d92a1f4246ba0d3841192e0e7fea2fb9894a80b0d512708e844ec4ed5d03255b2467639fba8be66363b1d80ea41c8930bab653c55e950ae02c35449c238c91073b56a9f4690f3f7e17cbc4e8))) (pC 20838 2 0x9a424b382aa793c041ad539898dbd8af6fc6833dca23a098a2cae3fb34f276ab02ce4a024a0d054db8e62839fdd23ddd23bfa23815a1eace)))))
  h (by decide +kernel)
private theorem lowESquareOrder {a q o k p v r i l j e c:ℤ}
    (site:LowSite75 a k p v r i l j) (strong:Strong75 a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (credit:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (ee:0≤e) (de:c+r-(c+r)%2≤2*r+e)
    (do₂:(q+o)/2-(q+o)/2%2≤e) :
    0≤294*a-851*(a%2)+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j+718*e:=by
 unfold LowSite75 at site
 unfold Strong75 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0 : 0 ≤ a := by clear * - a0;omega
 have f1 : 0 ≤ l := by clear * - ll;omega
 have f2 : 0 ≤ (1)+(-l) := by clear * - ll;omega
 have f3 : 0 ≤ i := by clear * - ii;omega
 have f4 : 0 ≤ j := by clear * - jj;omega
 have f5 : 0 ≤ (1)+(-j) := by clear * - jj;omega
 have f6 : 0 ≤ (1)+(-l)+(-j) := by clear * - ll jj lj;omega
 have f7 : 0 ≤ p+(3)*l := by clear * - pl;omega
 have f8 : 0 ≤ k+(2)*l := by clear * - kl;omega
 have f9 : 0 ≤ p+(3)*l+(-4)*j := by clear * - pj;omega
 have f10 : (0 ≤ (-j) ∨ 0 ≤ (-4)+k+(3)*l) := by clear * - credit;omega
 have f11 : 0 ≤ a+(2)*v+(-i)+(8)*l+(-8)*j := by clear * - ch;omega
 have f12 : 0 ≤ a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f13 : 0 ≤ v+(4)*l+(-4)*j+(max 0 (-(a+2*r))) := by clear * - v0;omega
 have f14 : 0 ≤ (4)+k+(-2)*(max 0 (-(a+2*r))) := by clear * - kr;omega
 have f15 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - fq;omega
 have f16 : 0 ≤ (max 0 (-(a+2*r))) := by clear * -;omega
 have f17 : 0 ≤ a+(2)*r+(max 0 (-(a+2*r))) := by clear * -;omega
 have f18 : (0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r))))) := by clear * -;omega
 have f19 : (0 ≤ (-l) ∨ (0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (3)+v+(max 0 (-(a+2*r))))) := by clear * - fl ll;omega
 have f20 : 0 ≤ q := by clear * - hq;omega
 have f21 : 0 ≤ o := by clear * - ho;omega
 have f22 : 0 ≤ (2)+(-a)+(2)*o := by clear * - size;omega
 have f23 : 0 ≤ (a%2) := by clear * -;omega
 have f24 : 0 ≤ (1)+(-(a%2)) := by clear * -;omega
 have f25 : 0 ≤ a+(-(a%2))+(-2)*(a/2) := by clear * -;omega
 have f26 : 0 ≤ (-a)+(a%2)+(2)*(a/2) := by clear * -;omega
 have f27 : 0 ≤ k+(-2)*c := by clear * - ck;omega
 have f28 : 0 ≤ (-k)+(2)*c := by clear * - ck;omega
 have f29 : 0 ≤ q+(-2)*(q/2) := by clear * - qo;omega
 have f30 : 0 ≤ (-q)+(2)*(q/2) := by clear * - qo;omega
 have f31 : 0 ≤ o+(-2)*(o/2) := by clear * - oo;omega
 have f32 : 0 ≤ (-o)+(2)*(o/2) := by clear * - oo;omega
 have f33 : 0 ≤ v+(-2)*(v/2) := by clear * - ev;omega
 have f34 : 0 ≤ (-v)+(2)*(v/2) := by clear * - ev;omega
 have f35 : 0 ≤ p+(-(a%2))+(-2)*(p/2) := by clear * - ap;omega
 have f36 : 0 ≤ (-p)+(a%2)+(2)*(p/2) := by clear * - ap;omega
 have f37 : 0 ≤ r+(-(a%2))+(-2)*(r/2) := by clear * - ap rp;omega
 have f38 : 0 ≤ (-r)+(a%2)+(2)*(r/2) := by clear * - ap rp;omega
 have f39 : (0 ≤ (-o)+(-k)+v+(-2)*r ∨ 0 ≤ (-q)+k+(-2)*p+v) := by clear * - u1;omega
 have f40 : (0 ≤ o+k+(-v)+(2)*r ∨ 0 ≤ (-q)+o+(2)*k+(-2)*p+(2)*r) := by clear * - u2;omega
 have f41 : (0 ≤ q+(-k)+(2)*p+(-v) ∨ 0 ≤ q+(-o)+(-2)*k+(2)*p+(-2)*r) := by clear * - u3;omega
 have f42 : (0 ≤ q+(-2)*k+v ∨ 0 ≤ (-2)*a+q+(-k)+v+(-4)*r) := by clear * - v1;omega
 have f43 : (0 ≤ (-q)+(2)*k+(-v) ∨ 0 ≤ (-2)*a+k+(-4)*r) := by clear * - v2;omega
 have f44 : (0 ≤ (2)*a+(-q)+k+(-v)+(4)*r ∨ 0 ≤ (2)*a+(-k)+(4)*r) := by clear * - v3;omega
 have f45 : 0 ≤ e := by clear * - ee;omega
 have f46 : 0 ≤ r+c+(-2)*((c+r)/2) := by clear * -;omega
 have f47 : 0 ≤ (1)+(-r)+(-c)+(2)*((c+r)/2) := by clear * -;omega
 have f48 : 0 ≤ (2)*r+e+(-2)*((c+r)/2) := by clear * - de;omega
 have f49 : 0 ≤ q+o+(-4)*((q+o)/4) := by clear * -;omega
 have f50 : 0 ≤ (3)+(-q)+(-o)+(4)*((q+o)/4) := by clear * -;omega
 have f51 : 0 ≤ (-1)+(-294)*a+(-2)*o+(-2)*k+(-2)*p+(-2360)*v+(-2)*r+(-10032)*l+(9014)*j+(-718)*e+(851)*(a%2) := by clear * - bad;omega
 have f52 : (0 ≤ (-(a%2)) ∨ 0 ≤ (-1)+(a%2)) := by clear * -;omega
 have f53 : (0 ≤ (-l) ∨ 0 ≤ (-1)+l) := by clear * -;omega
 have f54 : (0 ≤ (-1)+(-(p/2)) ∨ 0 ≤ (p/2)) := by clear * -;omega
 have f55 : (0 ≤ (-1)+(-(r/2)) ∨ 0 ≤ (r/2)) := by clear * -;omega
 have f56 : (0 ≤ (2)+(-a) ∨ 0 ≤ (-3)+a) := by clear * -;omega
 have f57 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := by clear * -;omega
 have f58 : (0 ≤ (-1)+(-r) ∨ 0 ≤ r) := by clear * -;omega
 have f59 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := by clear * -;omega
 have f60 : (0 ≤ (-1)+(-((c+r)/2)) ∨ 0 ≤ ((c+r)/2)) := by clear * -;omega
 have f61 : (0 ≤ (1)+(-e) ∨ 0 ≤ (-2)+e) := by clear * -;omega
 have f62 : (0 ≤ (-(o/2)) ∨ 0 ≤ (-1)+(o/2)) := by clear * -;omega
 have f63 : (0 ≤ (-1)+(-(v/2)) ∨ 0 ≤ (v/2)) := by clear * -;omega
 have f64 : (0 ≤ (-4)+(-r) ∨ 0 ≤ (3)+r) := by clear * -;omega
 have f65 : (0 ≤ (-2)+(-((c+r)/2)) ∨ 0 ≤ (1)+((c+r)/2)) := by clear * -;omega
 have f66 : (0 ≤ (1)+(-c) ∨ 0 ≤ (-2)+c) := by clear * -;omega
 have f67 : (0 ≤ (-2)+(-(r/2)) ∨ 0 ≤ (1)+(r/2)) := by clear * -;omega
 have f68 : (0 ≤ (8)+(-a) ∨ 0 ≤ (-9)+a) := by clear * -;omega
 have f69 : (0 ≤ (3)+(-o) ∨ 0 ≤ (-4)+o) := by clear * -;omega
 have f70 : (0 ≤ (4)+(-(a/2)) ∨ 0 ≤ (-5)+(a/2)) := by clear * -;omega
 have f71 : (0 ≤ (7)+(-k) ∨ 0 ≤ (-8)+k) := by clear * -;omega
 have f72 : (0 ≤ (-4)+(-(r/2)) ∨ 0 ≤ (3)+(r/2)) := by clear * -;omega
 have f73 : (0 ≤ (4)+(-o) ∨ 0 ≤ (-5)+o) := by clear * -;omega
 have f74 : (0 ≤ (2)+(-(o/2)) ∨ 0 ≤ (-3)+(o/2)) := by clear * -;omega
 have f75 : (0 ≤ (5)+(-(a/2)) ∨ 0 ≤ (-6)+(a/2)) := by clear * -;omega
 have f76 : (0 ≤ (9)+(-k) ∨ 0 ≤ (-10)+k) := by clear * -;omega
 have f77 : (0 ≤ (-6)+(-v) ∨ 0 ≤ (5)+v) := by clear * -;omega
 have f78 : (0 ≤ (5)+(-c) ∨ 0 ≤ (-6)+c) := by clear * -;omega
 have f79 : (0 ≤ (-5)+(-(r/2)) ∨ 0 ≤ (4)+(r/2)) := by clear * -;omega
 have f80 : (0 ≤ (-3)+(-((c+r)/2)) ∨ 0 ≤ (2)+((c+r)/2)) := by clear * -;omega
 have f81 : (0 ≤ (16)+(-a) ∨ 0 ≤ (-17)+a) := by clear * -;omega
 have f82 : (0 ≤ (7)+(-o) ∨ 0 ≤ (-8)+o) := by clear * -;omega
 have f83 : (0 ≤ (8)+(-(a/2)) ∨ 0 ≤ (-9)+(a/2)) := by clear * -;omega
 have f84 : (0 ≤ (-7)+(-(r/2)) ∨ 0 ≤ (6)+(r/2)) := by clear * -;omega
 have f85 : (0 ≤ (8)+(-o) ∨ 0 ≤ (-9)+o) := by clear * -;omega
 have f86 : (0 ≤ (4)+(-(o/2)) ∨ 0 ≤ (-5)+(o/2)) := by clear * -;omega
 have f87 : (0 ≤ (-5)+(-(v/2)) ∨ 0 ≤ (4)+(v/2)) := by clear * -;omega
 have f88 : (0 ≤ (9)+(-c) ∨ 0 ≤ (-10)+c) := by clear * -;omega
 have f89 : (0 ≤ (-8)+(-(r/2)) ∨ 0 ≤ (7)+(r/2)) := by clear * -;omega
 have f90 : (0 ≤ (-11)+(-v) ∨ 0 ≤ (10)+v) := by clear * -;omega
 have f91 : (0 ≤ (10)+(-c) ∨ 0 ≤ (-11)+c) := by clear * -;omega
 have f92 : (0 ≤ (-17)+(-r) ∨ 0 ≤ (16)+r) := by clear * -;omega
 have f93 : (0 ≤ (-9)+(-(r/2)) ∨ 0 ≤ (8)+(r/2)) := by clear * -;omega
 have f94 : (0 ≤ (5)+(-(o/2)) ∨ 0 ≤ (-6)+(o/2)) := by clear * -;omega
 have f95 : (0 ≤ (10)+(-q) ∨ 0 ≤ (-11)+q) := by clear * -;omega
 have f96 : (0 ≤ (5)+(-(q/2)) ∨ 0 ≤ (-6)+(q/2)) := by clear * -;omega
 have f97 : (0 ≤ (-4)+(-((c+r)/2)) ∨ 0 ≤ (3)+((c+r)/2)) := by clear * -;omega
 have f98 : (0 ≤ (-20)+(-r) ∨ 0 ≤ (19)+r) := by clear * -;omega
 have f99 : (0 ≤ (-7)+(-(v/2)) ∨ 0 ≤ (6)+(v/2)) := by clear * -;omega
 have f100 : (0 ≤ (13)+(-c) ∨ 0 ≤ (-14)+c) := by clear * -;omega
 have f101 : (0 ≤ (6)+(-(o/2)) ∨ 0 ≤ (-7)+(o/2)) := by clear * -;omega
 have f102 : (0 ≤ (-11)+(-(r/2)) ∨ 0 ≤ (10)+(r/2)) := by clear * -;omega
 have f103 : (0 ≤ (13)+(-q) ∨ 0 ≤ (-14)+q) := by clear * -;omega
 have f104 : (0 ≤ (-5)+(-((c+r)/2)) ∨ 0 ≤ (4)+((c+r)/2)) := by clear * -;omega
 have f105 : (0 ≤ (-26)+(-r) ∨ 0 ≤ (25)+r) := by clear * -;omega
 have f106 : (0 ≤ (16)+(-o) ∨ 0 ≤ (-17)+o) := by clear * -;omega
 have f107 : (0 ≤ (8)+(-(o/2)) ∨ 0 ≤ (-9)+(o/2)) := by clear * -;omega
 have f108 : (0 ≤ (17)+(-(a/2)) ∨ 0 ≤ (-18)+(a/2)) := by clear * -;omega
 have f109 : (0 ≤ (16)+(-q) ∨ 0 ≤ (-17)+q) := by clear * -;omega
 have f110 : (0 ≤ (8)+(-(q/2)) ∨ 0 ≤ (-9)+(q/2)) := by clear * -;omega
 have f111 : (0 ≤ (-14)+(-(r/2)) ∨ 0 ≤ (13)+(r/2)) := by clear * -;omega
 have f112 : (0 ≤ (36)+(-k) ∨ 0 ≤ (-37)+k) := by clear * -;omega
 have f113 : (0 ≤ (18)+(-c) ∨ 0 ≤ (-19)+c) := by clear * -;omega
 have f114 : (0 ≤ (8)+(-((q+o)/4)) ∨ 0 ≤ (-9)+((q+o)/4)) := by clear * -;omega
 have f115 : (0 ≤ (37)+(-a) ∨ 0 ≤ (-38)+a) := by clear * -;omega
 have f116 : (0 ≤ (-29)+(-r) ∨ 0 ≤ (28)+r) := by clear * -;omega
 have f117 : (0 ≤ (-15)+(-(r/2)) ∨ 0 ≤ (14)+(r/2)) := by clear * -;omega
 have f118 : (0 ≤ (19)+(-c) ∨ 0 ≤ (-20)+c) := by clear * -;omega
 have f119 : (0 ≤ (19)+(-q) ∨ 0 ≤ (-20)+q) := by clear * -;omega
 have f120 : (0 ≤ (-j) ∨ 0 ≤ (-1)+j) := by clear * -;omega
 have f121 : (0 ≤ (9)+(-(o/2)) ∨ 0 ≤ (-10)+(o/2)) := by clear * -;omega
 have f122 : (0 ≤ (-6)+(-((c+r)/2)) ∨ 0 ≤ (5)+((c+r)/2)) := by clear * -;omega
 have f123 : (0 ≤ (-32)+(-r) ∨ 0 ≤ (31)+r) := by clear * -;omega
 have f124 : (0 ≤ (-11)+(-(v/2)) ∨ 0 ≤ (10)+(v/2)) := by clear * -;omega
 have f125 : (0 ≤ (21)+(-c) ∨ 0 ≤ (-22)+c) := by clear * -;omega
 have f126 : (0 ≤ (10)+(-(o/2)) ∨ 0 ≤ (-11)+(o/2)) := by clear * -;omega
 have f127 : (0 ≤ (-17)+(-(r/2)) ∨ 0 ≤ (16)+(r/2)) := by clear * -;omega
 have f128 : (0 ≤ (45)+(-a) ∨ 0 ≤ (-46)+a) := by clear * -;omega
 have f129 : (0 ≤ (-35)+(-r) ∨ 0 ≤ (34)+r) := by clear * -;omega
 have f130 : (0 ≤ (-18)+(-(r/2)) ∨ 0 ≤ (17)+(r/2)) := by clear * -;omega
 have f131 : (0 ≤ (23)+(-c) ∨ 0 ≤ (-24)+c) := by clear * -;omega
 have f132 : (0 ≤ (23)+(-q) ∨ 0 ≤ (-24)+q) := by clear * -;omega
 have f133 : (0 ≤ (11)+(-(o/2)) ∨ 0 ≤ (-12)+(o/2)) := by clear * -;omega
 have f134 : (0 ≤ (-7)+(-((c+r)/2)) ∨ 0 ≤ (6)+((c+r)/2)) := by clear * -;omega
 have f135 : (0 ≤ (-13)+(-(v/2)) ∨ 0 ≤ (12)+(v/2)) := by clear * -;omega
 have f136 : (0 ≤ (25)+(-c) ∨ 0 ≤ (-26)+c) := by clear * -;omega
 have f137 : (0 ≤ (25)+(-q) ∨ 0 ≤ (-26)+q) := by clear * -;omega
 have f138 : (0 ≤ (12)+(-(o/2)) ∨ 0 ≤ (-13)+(o/2)) := by clear * -;omega
 have f139 : (0 ≤ (-20)+(-(r/2)) ∨ 0 ≤ (19)+(r/2)) := by clear * -;omega
 have f140 : (0 ≤ (53)+(-a) ∨ 0 ≤ (-54)+a) := by clear * -;omega
 have f141 : (0 ≤ (-8)+(-((c+r)/2)) ∨ 0 ≤ (7)+((c+r)/2)) := by clear * -;omega
 have f142 : (0 ≤ (-22)+(-(r/2)) ∨ 0 ≤ (21)+(r/2)) := by clear * -;omega
 have f143 : (0 ≤ (28)+(-o) ∨ 0 ≤ (-29)+o) := by clear * -;omega
 have f144 : (0 ≤ (14)+(-(o/2)) ∨ 0 ≤ (-15)+(o/2)) := by clear * -;omega
 have f145 : (0 ≤ (-15)+(-(v/2)) ∨ 0 ≤ (14)+(v/2)) := by clear * -;omega
 have f146 : (0 ≤ (29)+(-c) ∨ 0 ≤ (-30)+c) := by clear * -;omega
 have f147 : (0 ≤ (29)+(-q) ∨ 0 ≤ (-30)+q) := by clear * -;omega
 have f148 : (0 ≤ (74)+(-e) ∨ 0 ≤ (-75)+e) := by clear * -;omega
 have f149 : (0 ≤ (60)+(-k) ∨ 0 ≤ (-61)+k) := by clear * -;omega
 have f150 : (0 ≤ (30)+(-c) ∨ 0 ≤ (-31)+c) := by clear * -;omega
 have f151 : (0 ≤ (30)+(-q) ∨ 0 ≤ (-31)+q) := by clear * -;omega
 have f152 : (0 ≤ (15)+(-(q/2)) ∨ 0 ≤ (-16)+(q/2)) := by clear * -;omega
 have f153 : (0 ≤ (-49)+(-r) ∨ 0 ≤ (48)+r) := by clear * -;omega
 have f154 : (0 ≤ (-25)+(-(r/2)) ∨ 0 ≤ (24)+(r/2)) := by clear * -;omega
 have f155 : (0 ≤ (-17)+(-(v/2)) ∨ 0 ≤ (16)+(v/2)) := by clear * -;omega
 have f156 : (0 ≤ (33)+(-c) ∨ 0 ≤ (-34)+c) := by clear * -;omega
 have f157 : (0 ≤ (33)+(-q) ∨ 0 ≤ (-34)+q) := by clear * -;omega
 have f158 : (0 ≤ (33)+(-o) ∨ 0 ≤ (-34)+o) := by clear * -;omega
 have f159 : (0 ≤ (68)+(-k) ∨ 0 ≤ (-69)+k) := by clear * -;omega
 have f160 : (0 ≤ (34)+(-c) ∨ 0 ≤ (-35)+c) := by clear * -;omega
 have f161 : (0 ≤ (-27)+(-(r/2)) ∨ 0 ≤ (26)+(r/2)) := by clear * -;omega
 have f162 : (0 ≤ (17)+(-(q/2)) ∨ 0 ≤ (-18)+(q/2)) := by clear * -;omega
 have f163 : (0 ≤ (-28)+(-(r/2)) ∨ 0 ≤ (27)+(r/2)) := by clear * -;omega
 have f164 : (0 ≤ (-19)+(-(v/2)) ∨ 0 ≤ (18)+(v/2)) := by clear * -;omega
 have f165 : (0 ≤ (37)+(-c) ∨ 0 ≤ (-38)+c) := by clear * -;omega
 have f166 : (0 ≤ (37)+(-q) ∨ 0 ≤ (-38)+q) := by clear * -;omega
 have f167 : (0 ≤ (38)+(-c) ∨ 0 ≤ (-39)+c) := by clear * -;omega
 have f168 : (0 ≤ (38)+(-q) ∨ 0 ≤ (-39)+q) := by clear * -;omega
 have f169 : (0 ≤ (19)+(-(q/2)) ∨ 0 ≤ (-20)+(q/2)) := by clear * -;omega
 have f170 : (0 ≤ (40)+(-c) ∨ 0 ≤ (-41)+c) := by clear * -;omega
 have f171 : (0 ≤ (40)+(-q) ∨ 0 ≤ (-41)+q) := by clear * -;omega
 have f172 : (0 ≤ (16)+(-(a/2)) ∨ 0 ≤ (-17)+(a/2)) := by clear * -;omega
 have f173 : (0 ≤ (-8)+(-(v/2)) ∨ 0 ≤ (7)+(v/2)) := by clear * -;omega
 have f174 : (0 ≤ (13)+(-a) ∨ 0 ≤ (-14)+a) := by clear * -;omega
 have f175 : (0 ≤ (-4)+(-(v/2)) ∨ 0 ≤ (3)+(v/2)) := by clear * -;omega
 have f176 : (0 ≤ (6)+(-e) ∨ 0 ≤ (-7)+e) := by clear * -;omega
 have f177 : (0 ≤ (-3)+(-v) ∨ 0 ≤ (2)+v) := by clear * -;omega
 have f178 : (0 ≤ (-2)+(-(v/2)) ∨ 0 ≤ (1)+(v/2)) := by clear * -;omega
 have f179 : (0 ≤ (-2)+(-r) ∨ 0 ≤ (1)+r) := by clear * -;omega
 have f180 : (0 ≤ (-(q/2)) ∨ 0 ≤ (-1)+(q/2)) := by clear * -;omega
 have f181 : (0 ≤ (1)+(-(a/2)) ∨ 0 ≤ (-2)+(a/2)) := by clear * -;omega
 have f182 : (0 ≤ (-10)+(-(v/2)) ∨ 0 ≤ (9)+(v/2)) := by clear * -;omega
 have f183 : (0 ≤ (3)+(-(q/2)) ∨ 0 ≤ (-4)+(q/2)) := by clear * -;omega
 have f184 : (0 ≤ (6)+(-o) ∨ 0 ≤ (-7)+o) := by clear * -;omega
 have f185 : (0 ≤ (7)+(-(a/2)) ∨ 0 ≤ (-8)+(a/2)) := by clear * -;omega
 have f186 : (0 ≤ (-2)+(-(p/2)) ∨ 0 ≤ (1)+(p/2)) := by clear * -;omega
 have f187 : (0 ≤ (-q) ∨ 0 ≤ (-1)+q) := by clear * -;omega
 have f188 : (0 ≤ (-12)+(-(r/2)) ∨ 0 ≤ (11)+(r/2)) := by clear * -;omega
 have f189 : (0 ≤ (-21)+(-(r/2)) ∨ 0 ≤ (20)+(r/2)) := by clear * -;omega
 have f190 : (0 ≤ (-6)+(-(r/2)) ∨ 0 ≤ (5)+(r/2)) := by clear * -;omega
 have f191 : (0 ≤ (-3)+(-(r/2)) ∨ 0 ≤ (2)+(r/2)) := by clear * -;omega
 have f192 : (0 ≤ (2)+(-(q/2)) ∨ 0 ≤ (-3)+(q/2)) := by clear * -;omega
 have f193 : (0 ≤ (-10)+(-r) ∨ 0 ≤ (9)+r) := by clear * -;omega
 have f194 : (0 ≤ (-6)+(-(v/2)) ∨ 0 ≤ (5)+(v/2)) := by clear * -;omega
 have f195 : (0 ≤ (1)+(-q) ∨ 0 ≤ (-2)+q) := by clear * -;omega
 have f196 : (0 ≤ (-1)+(-c) ∨ 0 ≤ c) := by clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 8 (.branch 6 (.leaf k) (.branch 7 (.leaf v) (.leaf (a%2)))) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.branch 10 (.leaf q) (.leaf r))))) (.branch 16 (.branch 13 (.branch 12 (.leaf o) (.leaf (a/2))) (.branch 14 (.leaf c) (.branch 15 (.leaf (q/2)) (.leaf (o/2))))) (.branch 19 (.branch 17 (.leaf (v/2)) (.branch 18 (.leaf (p/2)) (.leaf (r/2)))) (.branch 20 (.leaf e) (.branch 21 (.leaf ((c+r)/2)) (.leaf ((q+o)/4))))))) ⟨⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f49,⟨f50,f51⟩⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,⟨f56,f57⟩⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,⟨f62,f63⟩⟩,⟨f64,⟨f65,f66⟩⟩⟩,⟨⟨f67,⟨f68,f69⟩⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩⟩,⟨⟨⟨⟨f73,⟨f74,f75⟩⟩,⟨f76,⟨f77,f78⟩⟩⟩,⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩⟩,⟨⟨⟨f85,⟨f86,f87⟩⟩,⟨f88,⟨f89,f90⟩⟩⟩,⟨⟨f91,⟨f92,f93⟩⟩,⟨⟨f94,f95⟩,⟨f96,f97⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨f98,⟨f99,f100⟩⟩,⟨f101,⟨f102,f103⟩⟩⟩,⟨⟨f104,⟨f105,f106⟩⟩,⟨f107,⟨f108,f109⟩⟩⟩⟩,⟨⟨⟨f110,⟨f111,f112⟩⟩,⟨f113,⟨f114,f115⟩⟩⟩,⟨⟨f116,⟨f117,f118⟩⟩,⟨f119,⟨f120,f121⟩⟩⟩⟩⟩,⟨⟨⟨⟨f122,⟨f123,f124⟩⟩,⟨f125,⟨f126,f127⟩⟩⟩,⟨⟨f128,⟨f129,f130⟩⟩,⟨f131,⟨f132,f133⟩⟩⟩⟩,⟨⟨⟨f134,⟨f135,f136⟩⟩,⟨f137,⟨f138,f139⟩⟩⟩,⟨⟨f140,⟨f141,f142⟩⟩,⟨⟨f143,f144⟩,⟨f145,f146⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f147,⟨f148,f149⟩⟩,⟨f150,⟨f151,f152⟩⟩⟩,⟨⟨f153,⟨f154,f155⟩⟩,⟨f156,⟨f157,f158⟩⟩⟩⟩,⟨⟨⟨f159,⟨f160,f161⟩⟩,⟨f162,⟨f163,f164⟩⟩⟩,⟨⟨f165,⟨f166,f167⟩⟩,⟨⟨f168,f169⟩,⟨f170,f171⟩⟩⟩⟩⟩,⟨⟨⟨⟨f172,⟨f173,f174⟩⟩,⟨f175,⟨f176,f177⟩⟩⟩,⟨⟨f178,⟨f179,f180⟩⟩,⟨f181,⟨f182,f183⟩⟩⟩⟩,⟨⟨⟨f184,⟨f185,f186⟩⟩,⟨f187,⟨f188,f189⟩⟩⟩,⟨⟨f190,⟨f191,f192⟩⟩,⟨⟨f193,f194⟩,⟨f195,f196⟩⟩⟩⟩⟩⟩⟩⟩
end SquareE


namespace SquareF
set_option maxHeartbeats 16000000
open ugQ
private def tbl : Lean.RArray Formula := (_qb 39 (_qb 19 (_qb 9 (_qb 4 (_qb 2 (_qb 1 (_qh _q0) (_qh _q1)) (_qb 3 (_qh (_qa (_qk 1) _r1)) (_qh _q2))) (_qb 6 (_qb 5 (_qh (_qa _r2 _q1)) (_qh _q3)) (_qb 7 (_qh (_qa (_qa (_qk 1) _r1) _r3)) (_qb 8 (_qh (_qa _q4 (_qc 3 1))) (_qh (_qa _q5 (_qc 2 1))))))) (_qb 14 (_qb 11 (_qb 10 (_qh (_qa (_qa _q4 (_qc 3 1)) (_qc (-4) 3))) (_ql (_qo (_qg _r3) (_qg (_qa (_qa (_qn (_qk 4)) _q5) (_qc 3 1)))))) (_qb 12 (_qh (_qa (_qa (_qa (_qa _q0 (_qc 2 6)) _r2) (_qc 8 1)) (_qc (-8) 3))) (_qb 13 (_qh (_qa (_qa (_qa _q0 (_qc 2 1)) _r7) (_qc (-2) 8))) (_qh (_qa (_qa (_qa _q6 (_qc 4 1)) (_qc (-4) 3)) _q8))))) (_qb 16 (_qb 15 (_qh (_qa (_qa (_qk 4) _q5) (_qc (-2) 8))) (_qh (_qa (_qa (_qk 1) _q9) _r8))) (_qb 17 (_qh _q8) (_qb 18 (_qh (_qa (_qa _q0 (_qc 2 10)) _q8)) (_ql (_qo (_qg _r8) (_qg (_qa (_qa _r0 (_qc (-2) 10)) _r8))))))))) (_qb 29 (_qb 24 (_qb 21 (_qb 20 (_ql (_qo (_qg _r2) (_qo (_qg _r0) (_qo (_qg (_qa (_qn (_qk 2)) _q0)) (_qo (_qg (_qa (_qn (_qk 5)) _r6)) (_qo (_qg (_qa (_qk 3) _q6)) (_qg _q10))))))) (_ql (_qo (_qg _r2) (_qo (_qg (_qa (_qk 4) _q6)) (_qg (_qa (_qa (_qk 2) _q6) _q8)))))) (_qb 22 (_ql (_qo (_qg _r1) (_qo (_qg _r8) (_qg (_qa (_qa (_qk 3) _q6) _q8))))) (_qb 23 (_qh _q9) (_qh _q11)))) (_qb 26 (_qb 25 (_qh (_qa (_qa (_qk 2) _r0) (_qc 2 11))) (_qh _q7)) (_qb 27 (_qh (_qa (_qk 1) _r7)) (_qb 28 (_qh (_qa (_qa _q0 _r7) (_qc (-2) 12))) (_qh (_qa (_qa _r0 _q7) (_qc 2 12))))))) (_qb 34 (_qb 31 (_qb 30 (_qh (_qa _q5 (_qc (-2) 13))) (_qh (_qa _r5 (_qc 2 13)))) (_qb 32 (_qh (_qa _q9 (_qc (-2) 14))) (_qb 33 (_qh (_qa _r9 (_qc 2 14))) (_qh (_qa _q11 (_qc (-2) 15)))))) (_qb 36 (_qb 35 (_qh (_qa _r11 (_qc 2 15))) (_qh (_qa _q6 (_qc (-2) 16)))) (_qb 37 (_qh (_qa _r6 (_qc 2 16))) (_qb 38 (_qh (_qa (_qa _q4 _r7) (_qc (-2) 17))) (_qh (_qa (_qa _r4 _q7) (_qc 2 17))))))))) (_qb 59 (_qb 49 (_qb 44 (_qb 41 (_qb 40 (_qh (_qa (_qa _q10 _r7) (_qc (-2) 18))) (_qh (_qa (_qa _r10 _q7) (_qc 2 18)))) (_qb 42 (_ql (_qo (_qg (_qa (_qa (_qa _r11 _r5) _q6) (_qc (-2) 10))) (_qg (_qa (_qa (_qa _r9 _q5) (_qc (-2) 4)) _q6)))) (_qb 43 (_ql (_qo (_qg (_qa (_qa (_qa _q11 _q5) _r6) (_qc 2 10))) (_qg (_qa (_qa (_qa (_qa _r9 _q11) (_qc 2 5)) (_qc (-2) 4)) (_qc 2 10))))) (_ql (_qo (_qg (_qa (_qa (_qa _q9 _r5) (_qc 2 4)) _r6)) (_qg (_qa (_qa (_qa (_qa _q9 _r11) (_qc (-2) 5)) (_qc 2 4)) (_qc (-2) 10)))))))) (_qb 46 (_qb 45 (_ql (_qo (_qg (_qa (_qa _q9 (_qc (-2) 5)) _q6)) (_qg (_qa (_qa (_qa (_qa (_qc (-2) 0) _q9) _r5) _q6) (_qc (-4) 10))))) (_ql (_qo (_qg (_qa (_qa _r9 (_qc 2 5)) _r6)) (_qg (_qa (_qa (_qc (-2) 0) _q5) (_qc (-4) 10)))))) (_qb 47 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 0) _r9) _q5) _r6) (_qc 4 10))) (_qg (_qa (_qa (_qc 2 0) _r5) (_qc 4 10))))) (_qb 48 (_qh (_qa (_qa (_qa _q5 _r4) _q10) (_qc (-4) 19))) (_qh (_qa (_qa (_qa _r5 _q4) _r10) (_qc 4 19))))))) (_qb 54 (_qb 51 (_qb 50 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qn (_qk 1)) (_qc (-161795) 0)) (_qc (-2) 11)) (_qc (-13091) 4)) (_qc (-202225) 6)) (_qc (-80894) 10)) (_qc 326704 2)) (_qc (-1000032) 1)) (_qc 362424 3)) (_qc 229601 7))) (_ql (_qo (_qg _r7) (_qg (_qa (_qn (_qk 1)) _q7))))) (_qb 52 (_ql (_qo (_qg _r2) (_qg (_qa (_qn (_qk 1)) _q2)))) (_qb 53 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r5)) (_qg (_qa (_qk 1) _q5)))) (_ql (_qo (_qg _r9) (_qg (_qa (_qn (_qk 1)) _q9))))))) (_qb 56 (_qb 55 (_ql (_qo (_qg (_qa (_qk 1) _r9)) (_qg (_qa (_qn (_qk 2)) _q9)))) (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r17)) (_qg (_qa (_qk 1) _q17))))) (_qb 57 (_ql (_qo (_qg (_qa (_qn (_qk 4)) _r6)) (_qg (_qa (_qk 3) _q6)))) (_qb 58 (_ql (_qo (_qg _r12) (_qg (_qa (_qn (_qk 1)) _q12)))) (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r4)) (_qg (_qa (_qk 2) _q4))))))))) (_qb 69 (_qb 64 (_qb 61 (_qb 60 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r10)) (_qg _q10))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r5)) (_qg _q5)))) (_qb 62 (_ql (_qo (_qg _r1) (_qg (_qa (_qn (_qk 1)) _q1)))) (_qb 63 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r17)) (_qg _q17))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r19)) (_qg _q19)))))) (_qb 66 (_qb 65 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r18)) (_qg (_qa (_qk 1) _q18)))) (_ql (_qo (_qg _r14) (_qg (_qa (_qn (_qk 1)) _q14))))) (_qb 67 (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r18)) (_qg _q18))) (_qb 68 (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r10)) (_qg (_qa (_qk 1) _q10)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r13)) (_qg _q13))))))) (_qb 74 (_qb 71 (_qb 70 (_ql (_qo (_qg (_qa (_qk 3) _r0)) (_qg (_qa (_qn (_qk 4)) _q0)))) (_ql (_qo (_qg (_qa (_qn (_qk 1)) _r12)) (_qg _q12)))) (_qb 72 (_ql (_qo (_qg _r19) (_qg (_qa (_qn (_qk 1)) _q19)))) (_qb 73 (_ql (_qo (_qg (_qa (_qn (_qk 3)) _r6)) (_qg (_qa (_qk 2) _q6)))) (_ql (_qo (_qg _r15) (_qg (_qa (_qn (_qk 1)) _q15))))))) (_qb 76 (_qb 75 (_ql (_qo (_qg (_qa (_qk 2) _r10)) (_qg (_qa (_qn (_qk 3)) _q10)))) (_ql (_qo (_qg _r13) (_qg (_qa (_qn (_qk 1)) _q13))))) (_qb 77 (_ql (_qo (_qg _r11) (_qg (_qa (_qn (_qk 1)) _q11)))) (_qb 78 (_ql (_qo (_qg (_qa (_qk 2) _r11)) (_qg (_qa (_qn (_qk 3)) _q11)))) (_ql (_qo (_qg (_qa (_qn (_qk 2)) _r16)) (_qg (_qa (_qk 1) _q16)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x141c18901c4a802d2c4208064c8e8026801b2028802b806e806d806c806b2850806a806980688067806680658064800d8063806280618060805f805e145480290058805d0c1a800f805c805b2886805a805980581c32805714562c988056805580548053805280513882801d24548050804f804e804d3c928012804c8006804b804a80493488804880472c5680218046245a2856185a80450410802380448043804280418040803f803e803d201c285e0402803c803b803a80398038005a800a8037488080360c0a803580341054105280330024308c80178032008a803180302020802f802e2c522852801828600866802c802a801a800904040018802880278025801010560036182a040e181a80242826042a1060802208268011802024588007801f1458801e201e14108004801c800c08281452047a8019801680151870800080148013800b8005285c041800384884145a800e0c0c0c128008800180021858246a282280032876246c2c3000001828145c447c2024104c202a307200261c64104a202218262c2e100e242c00224c7e446e005c080814682c5418521c34 0x585e103c6098809000000000c138c0b00000000020280390000122154139c3500000000020294110000131fc23d941100000403d430a42d00000c234e328027000000000a34985b0000111f4201802303832412ca29ac2f00000000060a880900000000263fa42d0181611ecc0d900f010ce102400ca823000000001617a827000000000a2a9853050ee009d011945d0386a609c8269457000012214e1aa8510000091b4a29805d000000000a2f98530000000008308809030a6304c40480230000080842018019020ae219c2048c0d00000a1dc208900f0000000010119c35000006164829840f000000000a349859000000000011945b0000111f5617a87700000103c6098867000000002442c46f00000000001ba85d000000002237a46d0404a70d401ba8230000011ec609880900000302c202981b000000002237a42d00000c1cd235a01f000008084e3280370000111bce32847b00032a08c825945300000b15500f9c35000000001c41a46d0000000010129c350000060a48269457000000000826a4570000090b4c139469000000000c29805d000000001c41a46b0000000008258c0d0000000010128c0b000000001846ac2f0386a11ec00ca823088fa70d423d900f00000219c2049411010ce10246069013000000000609882700000c234e1a8001000000001839ac2f000000002442ac2f00000b1546098809000000000012945d000000000c2c90530000000022379c35000000000a29805d060e670d401bac31000000000e1a9827038caa13d010803700000000223e9c350000000006058405028d21014807a85f000000002237ac2f00000000023d9411000000001839a87700000219c2048c0d000005164829840f000012204e1aa851000000002440b0730000000022379c65000000000e1a8039000007195427a02100000412ca29ac2f00000000100ca823000000000208900f0000070d401ba82300000000263fb07300000000060d880900000c1cce1a802700000000162a9c3500000c1cce1a803700000103c6098809000000001617a87700000000082694570000011ec6068809000000000e1a8037000000000e3280370000000006098867000000000e1a847b000000000a2c90530000000006069013000000000e32a84f0000000008259453000000000202900f000000000e1aa85100000000060688090000000018399c3500000000043384090000000006098809
  (pS 50 (pC 12646 11 0x655791856a250cc57c52f673989b29b68936177637e36c4924266385b60db16fd0624682e3cf0069733129b1d9ff62dc3c699d8fda0647b1891d093c2a8990b3c2a84cc0125f22c68ea468638560092f9163475234071c2a8990b3c2a84dc3e45018da91246863854d9a167854d29b689361775276eab0ad14863544f198af893f679329b68936177637e36c4924266385b60db16fd0624682e3cf0069733129b1d9ff62dc3c699d8fda0647b1891d093c2a8990b3c2a84cc0125f22c68ea468638560092f9163475234071c2a8990b3c2a84dc3e45018da91246863854d9a167854d29b6893617752b16f2290c69c78bf44071c2e6) (pS 42 (pS 43 (pS 46 (pS 61 (pC 16743 10 0x20fbbcad009958e1574b403518584d4f4b851c04921c066d00d1f6799a1e8dab6c4a863de86399d38f8af993f4f3bf6874b1ab161b803e276230a72bb3e925effa0fda7d8f686e8f2b22e299152ba5fdabe31831f4e67855a71f3440a7dac4b638541674953b8de5779da938e14514ac40b112c2e675baa998064e9854471fdbe88f97b3fd12e8e365b97f9c723ca358c6e0566a0e3f01d29763cbbcee7e352b0a0c2c11e62b4a735b02578f88531c2b529403f1d614d857c0cc44d72b4158e14934687522419857276) (pS 41 (pS 45 (pC 16743 9 _hj) (pC 16743 9 (_x0 (_xL _hj 185 1413 0x2309) 3 0x37a94ab75e80ce4d2f3325b48a023e6652adb18d4315ca131ef5c87e85cd0f567c92377d8fd4ea40cfc5fdac0a523cac6360ca6bfa85eea34a04d7bab2c3c6d70d2d61336bb7c9ec50d119b5951655065dc6a6ced0e85574dff2aa06f90457eadaccb9d3ac7df6d4a4e6998e13a71212680d6e14ab642f70a544cd))) (pS 70 (pC 4433 1 0x9b0b985) (pS 19 (pC 4453 3 _hk) (pS 19 (pC 4433 1 0x3630b785) (pC 4455 14 0x2e9577be38b67d3eaf421fdc38e2714ab018f8f97650d01c79df54397c40e51f0d58f2d7513bd9327aa231f1531c2c7716151858462d8344cc48198af8a5ece736fcd2acb67716cfa6d5e843fb871c4b3e6db7cd450e385766e94e0b2ae1322a9a33b3f227ecfd9f613eb79a5596ceaccd767d3eaf421fdc38e259f36dbe6a2871c2bb372c2ea277b89149478a18e158b60c833120662be2976b3a3cd80c105907c1aaa8e19d9fc25ecf2561778697171be6a3871c2b7316c19066240cc57c52ed67479b01db625b856e5cc27f0a958506160ad33998c9eaaaa3871c2b52a615b8568586c845a2662d83253120662c1697b3d4d3f371bde0d08a70ab01dac6598d761447022985246e1d093c29460250304c94d526650c70a50138f0c6370a55b217b852a260ce46360467d4c4e1c70b62058896158b60c94c4953c198b05a5ecf343b58cb31aec2b7316c1929892a7833160b4bd9e69e6ca558d44af99d8e15b8a2642cf0a5100e16adb12a18f7a18e674e3e2be64fd3cefda1d2c6ac6e7b5897b4d440ec70afcf21398572b206031bda92219d8e15982404d714940fa7d5e843fb871c4d881622585c54db92296881c38f9dec439cbf87fd3601e42730ae4b055b217b852a057ef1495f4babd087f70e389c511517066a1a0ec79df5439beb8ba1e1b12fdbc7524accc1c70afcb0f213985722426)))))) (pS 41 (pC 16743 11 _hl) (pS 62 (pS 44 (pC 16743 14 0x76fc1590b4aa9a32c6f1a7ecf25855eeceacfc7d19e38fabd0879b124d84e61630ab2d9d599aecfa7d5e843fb871c4b1059384f040d7d4071c2e894d08cb688862863855cc27f0ac96e60f6da17a30ec2c136393b136139858c26c6f7834229c2931e6c05bdf159f8c972531c7d5e843cd89c5b952e039942f2fe6fb7eaee3f91e6c03c84e615c89b6309bc2936139858c263ed64f6962ecc1c7c57c52f4e730693373b7e0ac85a554d196378d3f679269ae1b691ccbabb887f70e3898ad13054fe0435f3f1431c2936139858c29816d9522cc2b8406098c348af0ad8ba5a01a8c2c26880cc245d8576726e2af75a3192c2aa615b8526960c0dd0aa70a4d13fad18c9615e42730ae44db184de149ba5451301a1390b3529c7d684a3c9c4936e7b5897b4d440ec70afd8a5580c7c7cbb28680e3cefaa1cbe20728f86b833fd46f95066385897ede3a9256660e3857ef2c144684d65adeaa14e15ca38909b09cc2c6342d1d614d857a) (pC 16743 13 0x82684e6b41134fabb887438e26c6f4de245b85b980ccd6399438fa46092f75771fc8f3601a054165a18cfc648cd11c7d99912f362599955e4615a8943315f14bd9ce626b0b47bf4177db2d9c521c7e83f1f12ccc2acb67423e8cd1c7d5e843cd8926c2730b18ddba17785655791856a250cc57c52f673989ba2534232da21ccec70ab984fe1592dcc1edb42f461d85826c6e9ed3375712066187c97b3cda8de9f9acc4d86d95bef455d8ec4933c84e6149af308ec2934f699ce642eca198af9a5ecf36a0fe679a4cece482684e6b41134fabb887438e26c6f75bf122cc2dcc0666b1cca1c7d230497babb8fe479b00d10d8c8a62152389e32507654f766644bcde6b332abc8c2b5128662be297b39cc4d291ec0a65a0b85c53196378d3fa00d427e5f359a2bbd2108fa32c71f57a10f362574b403518584d129a1196adb4ca70aecdc5a52436b6050670bd24509fb7c92d291ee16b6f186cae2a0bf39312f6f92cdba17785d19606c23255b8526c36cadf7a2aec762499e42730a4d798476149a7b4ce73217650cc57cd2f679b507f33cd26766c725a)) (pC 4454 3 _hm)))) (pS 46 (pS 45 (pS 41 (pS 66 (pS 57 (pC 12647 9 0xe2c2a30ae8ac8ba561d72bb6531531c2b975eb22e958755de2d56531631c2bd72c57b916e1621f899079bf4f9320bc2933c84e6149ad301d03641985268ac8ba561d32d48923cd531c29371615185e1c0d6435b3056139aaf2499079bf4f9320bc2933c84e6149ad301d0364198526611600de9618da91176a2e385266e) (pC 16743 11 0x161b803e276230a72bb3e925effa0fda7d8f686e8f2b22e15059dd716feca527a39ac478fc2f725cac4b64ae0a904444aea22bc429b8f052aa5ee6f929f63fe2d439b915870a82ce92a771bcaef3b5271c28a5881622585291d1ac6370355cb4071f80e94bb1e5de773f1b72523bd5bb55cb3971e11c14bb18928990b3c294149c68bca358c6e06aa438fc074a5d8f2ef3b9f8d665cc27f0a9585061609b0f315a539ad812bc7c4298e15aa01f8e4746b18d07d554e1c741dd9f925d8c6d881622585b9391deafd554d1c7913909f6313005019ebfb148dd6ce4ca58f97d443e925075853615e983b859673770069d5e16c40b112c29e6ca51dc2d5b564a0b8e56313005073da358c682c0de94d99531c37767e51ec634a02566031a0b03725119283a657d9fb4968f5283b2a763d12a0ef66834d852a6e638651cc64e2a9d8e1627f5a3192c2b85503a90d12ce54b81e90c581c70afcd075853615ea24e6b674d6d4897f42bc2b83b0de9a912ce54b81e921591c70afcdcd50d888e8c90d3316767e497b3f67d8975bcdb5523626f0576f92821a538fd36d89fb62c147a9fb3ec27c8f459bb6d4b30576fb92fe8a44d536ecfc49fbb91cb69f6bbef0a3c7c8b80336c344b1d260a8a941c70afd6aa46c4de0aedf250434a71fa6db13f2c5828f57f67d84f91e8b3066126a611a660e38589fd68c64b0ad0e00cdb0d12c74982a2a5071c2bf0a82849461a71f4f2da90435a0dd89662a00f66834d852a2841b584d1b1379293284e3ec5828fb289593e479a50b0f819889a984699838e16267497f44dd995e1625fb78ea49599838e15f9a033113538d17968763856624)) (pC 12641 1 0x107dd90b2d4890cbf09e94e385)) (pC 16743 11 0xd4f4b851c04921c066d00d1f6799a1e880611895d46cd9a14811e3d577c29e5e58fa14e4e356057c9d8266a15e7670cc57c52f6799a1e68afa0ba2da499d9e33b3f227ecfd9f613eb79ab0291d82e36ac81a72d89391d1acc374d0554e1c741dd9f925d8c6d881622585b9391d30dd352a9e38f227213ec62600a0e64694da66829b3280e3a0eecfc92ec634a0eb0a6c2bd38651cc64a0ca1c70b6205889616e4ca5c9fe07a430f2531c70b00d02ae19476a1a48cce1c7c57c52f4e2599aac40b112c2e2a6dc914b440e1c7cef621ce5fc3fe9b00b0c05f9950eb94d8994c561c70bba17785e1c0d6435b3056139aaf2499079bf4f9320bc2933c84e61498b4075e06ca330a4dc32ad006f48266b4d88bb5c71c29337393a9345a2dfe6be25ad360a2b9e1743dbe4c4bf6f1d492b33071c2bf02d273a3318598d111a1191c2b97cad671a2f2d20763856624767c)) (pS 59 (pC 16743 13 0x668b1a730233eaa284e38594e060b6ceb60e59c34effa1eefb40c4bb18d74a703c5bf8c60c7d49fdcb52ed0292f7626c40b112c2dcd68ef56ed572cedc7d27b44fda3cae9f4bcdb9391deaddaae59cb8f08e0a5d8c4944c859e14a201f949c183b859673770069d5e16c40b112c29e6ca51dc2d5b564a0b8e5631300513216785286e70ca398c9419438e1414e4131c26434ce1c70ab0d55a3a642c8bb0a49ea4fe3a67566d25098d3bfa47dd89b102c44b0b7249e8c41d85808a28990b3c29434067231bdbfdcddfd544434a71c2866126b95886563852ad90bdc2956a7a5c28e02490e03368068fb3ccd0f471546254374f4341d38fa548fec7a0bd47938d58b0dc01f13b1185395d9f492f7fd07ed3ec7b437479591714a5fdd3063e84aee6710c575ad38fcd1029f6bef6921e4d6c70a82ce92a771bcaef3b5271c28a295881622585cceb7553300c9d30a88e3fb7d11f2f67fa25d1c6cb72ff38d17946b18dc0d55071f80e94bb1e5de773f1aa49585061608f315a539ad812bc7c4298e15aa01f8eb0a6c2be3d336e85de15845f91586365ca6c4a2b4e38563d645811586355de248d4c70aa4f5cb0af742cabb0b11c36da814819561731adc0bf343ac32a488680e385662641e6fd3e4c82f0a4cf213985262d01d781b28cc29302fcd0ebb595273501c70ba21342323852ad1a1d6c906614a899cac220c7355934e6be01258e16c220c73502c88d3431c2a97cad671a2f2d20763856624) (pC 16742 3 0x3e4106552bfa88c5143a7f35a7eef53910af2f1bf23dc87ea2f195d95090d9919deec494f9041954ae2319bbfaa6878fa9c88579789f91ee4314ddfdea6576542838e14a52))) (pS 41 (pC 16743 11 _hl) (pS 62 (pS 44 (pC 16743 14 0x11d8f6090d5b132bea18e163b05c6d59034e5b12b4edd5615a290c6a89e3315f127ecf243b37c60b099324f1c7d5dc43cd89d1019848bb0ae4dcc2d978dc1119b3152c38e17742ef0a5a52606e82753152438e157309fc2b25b983e078586a17a406bc762609b09a58303742a9c2931e77a60122dc2e2dca9701cca1797f37dbf5771fc8f36009af308ec29366859e1499b9a1dbaac2b45218d513c662be24fd9e494ac986d9aba5004d4d04a897638f63848a7631b01cc7557006955e15b1bb742ef0aa9856e149a58303742a9c2935881622585c5b922969a881c38f9dec43dcbf87f53601e42730ae44d798476149b342cf0a4cd0b56a2996aa732389c38f8af9a5e9e6d41fccc6b362a8c4a86e9e8683a71f4a91fd8f417a8f271b12fdbc7524accc1c70afda2234232385722476) (pC 16743 11 0x23b1ec121ab62657d431c2c760b8dab235c34e256b742ef0b2d82cbff03f11921879298cfa5b92f67932de8cbfe8465b444314b1c2b925614185822639c36f564598526298134e5405a5d4e1c70a5302dbd5916615c17309fc2a5614185826c26bcc23b0a4d9a1678526f93957c608ccc1b3681debf2599da3b39010ac86995e17742ef0acaaf230ad44a198af8a5ece7313587381e161a85e8e1af1d896e9ed3375712066187c97b3cda8de9f9acc4c738fee04598526300b49c9ebad0670e3853cef4c0245b85b980ccd6399438fa46092f75771fc8f3601a004645310064713c64a0eca9eeccc8979bcd6626bcc23b0a4d3da673990bb28662be697b3cda83f99e6933b4760b8dab2069cb627742ef0a5a72651ebad0670e38554c2b70ad13da66eae240cc30f92f679b51bd3f359898e71fdc08b30a4c60169393d75a0ce1c70b637badf8916616e6033358e650e3e91824bdd5dc7f23cd807909cc2b934008c8a6200c8e278c941d953dd99912f379acc4d798476149a7b4ce73217650cc57cd2f679b507f33cd26765a6a)) (pC 4449 1 0xada5458cf050a8b3b3a3c36d940e97afcd))))) (pS 45 (pS 43 (pS 46 (pS 61 (pC 16743 6 (_xL _hm 217 1 0x9d404573eebe23e36ad1ccd09185c0da310dd520b9589df44af5752a8c4f47ba6b4e7aeab58ac84b4dabc0c7cfd4938aadd478ad00781a0ac70a4841f7795a0132b1c2ae96806a30b09a343a9120cc2bb39)) (pS 70 (pC 4433 1 0x9b0b985) (pS 19 (pC 4453 3 _hk) (pS 19 (pC 4433 1 0x3630b785) (pS 19 (pC 12647 15 0x67231b0233ea6270e385b102c44b0ac5b064a624a9e0cc582d2f679a1dac6598d7615b98b60c94c4953c198b05a5ecf34f3652ac6a257ccec70adc513216785288070b0ccbe9417d2eaf421fdc38e83bb3f24bb1915273017d23e31a53cb7f21e98b538e16c40b112c2876b196635d8571e6ca5291d0db7f42bc2944c859e14a201b9b3b6d4b305edf74bfc88e696dd9f613f772396d3ed77df5478f9158dcf6b5eea3231c2ee7b5af751918e1549f9e42730ae4024a81c6f6a48867638566090135c5b01f4fabd087f70e389095980c681a4a0e198af893f67c57cd2f278650e9fa2a40b65b4632585decf6965902410b04871f68028fa7130c0b65b4632585b2f7ba4967a1208582438fb40147d38986527909cc2b92c156c85ee14a815fbc5257d2eaf421fdc38e2415fb95c132f24dabd087f70e3858c6a95ab688a6b83350d0863ceff91f4f3bea87371ae6daef061b7d3075c29497abe9527763cd52897ede3a9c1d522101c70afcb0f2139857224) (pC 4455 10 0x174abbdf1c5b3e9f57a10fee1c7138dcab760f555213871f2f82a7d6c4a95ab695607df1f2eca1a438f3bfe25e9e77d50e5e371b956ec1eaaa4270e3e5f054fad895258f2d7513bd9327aa231f1531c2e372add83d55484e1c7cbe0a9f5b12a51dc5854616117513bdc48a4a3c50c70ac5b064198903315f14bb59d1e6d86c32feb552871f7cd1fdecf612e54d7c8a94574a538b5e1155494e385585de1a5c5c6f9a8e1c70adcc5b064198903315f14bb59d1e6b16099af3133130662b8297b3d4c4cd6f454a03b6c4b70adcb984fe152b0a0c2c15a67331fa9155470e3856a54c2b70ad0b0d9084cc5b064a6240cc582d2f67a9a7e6e3b3fef04b32aec2ac4a7895e4975b07cd01a77fd0f77da0625d8c6a9076b196635d856e1d093c29460250304c94d526650c70a50138f0c6370a55b217b852a11c78631b852426)))))) (pS 62 (pS 54 (pC 16759 12 0xedf8846782b2aa232c6f1a7d67930180c1acafa8c59856e76fc1590b4aa9a32c6f1a7d67930182630d215e15b960abdd68c6258554c25b8526960c0dd0a53852689fd68c625857908e615c89b6308de149ba5451301a1390b352963eb4251e27124db9ed6bdd46431c2bf22752b83c3478b0bf44058e17cba95cc0dd0a5f857067fa8df2a0c6385908b2661dd6e12dd510518f8df3789c4bf7960a23426b2d6f5505385728e942426c239858c68c6e55bb07aaa909c2c7cbe0a9f2d89e192c8b665fd6aaa44ca149722c71301db622dc2b71363c381bc6b18e54395614471e18c370a484ce2945fd95f092cc15cdf22aaacbaa8f1379b034faec682d26fdf6c8a4a0e6385247527234aedbb09026a20b2d9e1743abf24ab6427b852adcf6b5eea3218e15f816939d18c61661e4239857226d8c2378526c239858c26b1f72a6265d9ab62b82975d8926523ac24d857a) (pC 16743 9 0x1955e4615a8943315f14bd9ce626948f60532d05c2e298cb1bc69fd006a13f2f9acc0a53a18cb688733c658ded4fd9e4b0ab2d9d08fa33471f57a10f36249b09cc2c66894d08cb56da6538576726e80fc1590b4b9668cb1bc69fb3c980c011d87be904da5c531c7803509f9712cc538aa30db491078e3ebc2e97271315a260a9fc086e4f8a0b8e1574b40351858426c2730b185302db2a4598570d129a1196adb4ca70aece4dcb052b22da8065e49e38f133a0a7282544baf8d52)) (pC 4454 3 (_xR _hm 175 0 0x13ebc1787e6a51e5ccf5d811331fb9ee3134648d2f2391e9ef8227329539e4d323)))) (pS 46 (pC 16743 13 0x1077bea21ec4de804d017e72625edfe65ba5d6f8c70fe4fa241f7642cb5224197d09e94e38552d4f4b851c04921c066d00d1f6799a1e88acadf7a4edccfc854404921c076d00d1f574e99a1eaa91c8e8d661ba682aa70e3a0eecfc92ec636c40b112c2dc9c8e986e9a954f1c7913909f6313005073234a6d33414d994071d07767e497631a5075853615ea5b97ff5665f4a0be9f57a10fee1c741dd9f925d8c8a5614185823ac29b0af4a4e1946634c87a6638589fd68c64b0b99d6ea8a0eb927d5e843d1a45394bdd8d7e681570ca3b50d246670e3e2bda97a712cce1946634c87a6638589fd68c64b0ae30a625c97ba8ce1c70afcd02ae19461b859ec6670e3e2bda97a712cca4d4f98aa312a1ba7a1a0e9c7d2a47f63d05ea3c9c6b82312eb60eacdbea034242d1f7777b0875b1afc6160997d2886d351abb887434efea1eec6c4feb463258576ac962ad8019b7d4868485a3d948692f6777b0875b22fcd06dd24b3d86d34c153bfa8798af7a5e9f359949638b0a8c2c5645d2c9875ca6c4ca62b0e385611781ac86b66c270dd96c4b745645d2c9875cc4d94c541c70ac22f03590d6cd84e1bb2d896e522605c04f2641985267909cc2935a603a06c8330a4cba45d2b0ebb595273521c70a4cba83c184b0948e14a975078361d6c986614a9cad311862a6d9070e3eaf421cdc4e2a8c4a86e9e8683a71f4a91fd8f417a8f271ae08c4bad83ab36fa80d090b47ddddec21d6c6bf2ea0f0622c252385725875268b4aedbb5ad36092d9e1743d7e4e666dea904b5dd70405e37cdf6f92fc0b49ce8cc616617507831161291c2b91074a8da2f2d207638566522484) (pS 62 (pS 18 (pC 16743 7 0x4760b8dab2069cb627e655bb00c34aaf2d895275268b45bfcd7c4b5a6c14573c2e87b7c99089b661dd6e12dd60963e37cde4e25f816939d198c2cc6888d08c8e15c9d49a2d2bb6ed6b4d824b6785d0f5f93999b7aa412d775c10178df37dbe4bf02d273a3318598d111a1191c2b9297cad671a2f2d20763856676) (pS 59 (pS 21 (pC 4449 1 0xf66834d85) (pS 21 (pC 4455 5 0x54b4241008c99288c13bbd5dc43cd8d152d099586080cbc94c609ddeaee21e6c6a902d96d18c96177b3da596409042c121c7da00a3e9c4c36884d08c8e15c816cb68c64b0b65ef7492cf42410b04871f68028fa7130da2134232385725258) (pC 4455 11 0xdd0bbc2b2abc8c2b5128662be297b39cc4d660cdd8035b3564a638f63848a76312dca9856e15a0b547a29bab89838f861d25e9e6d46f4f1accedfa0b2d2396a3c6767ce97b3c9660cdd8035b3564a638f63848a76312dca9856e15a2d4532d757151838f861d25e9e6d46f4f1accb04d8091ac63b0a4c52b261b66ae9401353412a25d8e3d8e1229d8c6809299a4a407b41a138e15b1dfad580916615c29896ad49d44fa90e3dbbe21cec4bf34008c9e8a60191c4f1c7941cd53db33225e6c6b314ac986d9aba5004d4d04a897638f63848a7631a024a6692901ed0684e3856c77ec9ab0901312c2b85312d5a93a89f521c7b77c439d897e68b514c0301692389e38f2839aa7b66644bcd8d665826bcc23b0a4c5aa3d14e73217670e3e2bde97a79b507f331b6a2996aa73217670e3e2bde97a79b507f331ab04dba17785616cbdcc2d3372d119d9f3a5ecf2598337600d6cd59298e3d8e1229d8c4b72a615b85689ee4b51e81c4c1c7c30e92f4f36a37a78d6626c048d631d8526295916d4032f24f1c7899d0539412a25d7c6809299a4a407b41a138e15b1dfad580916615c614c4b92f7519c38e15f9a004645392cf403713c71e507354f6ccc8979b1acc4d798476149a7b92d47b3997660e3e2bde97a79b507f331a4c52b22da8065e49e38f133a0a7282544baf8d5cc27f0a9585061609b3e4e4131d06a3071c2b56e85de15530adc2936024c31d852677ec9ab0901312c2935e611d8526cd0b3c29338c2989725eea33871c2bf344f7259eaa73713071f15ef4bd3cda83f998d665852))) (pC 4454 2 0x23b05c6d59034e5b13f32add8061a55796c4d2))) (pC 4454 2 0x15b4a8b19e0a15167674786db281d2f5f9a2b2a2c6784142a2cece8f1b8f6508a5d7c6d2)))) (pS 46 (pS 43 (pS 51 (pC 12647 8 0x6a7a5c28e02490e03368068fb3ccd0f4585a3dfa0bbed96ce290e3f41f8f8962d8305255110cc198af8a5ece836fcd3ac29b0af4cd10416c36d32b8a43315f14bd9e4b93b020cb495e1713c64a0e9a9eeccd0979bfcc516e7cf91ee43160f8cb65714871c28acadf7a4ef99f90a880924380eda01a3eae9d3343d539eae46882e260ec57c52f5741aecfc92ec7a275853615e855c328c370b3d8cce1c7c57b52f4e25a9f34412ac383a65a38a43b15f14bd5d2bf9ae4eca42be82e8b691ccd19d9f913f67ecfb09f5bcd15f7313a2df4d1bb3ee8f7b3f227ecfb3ec27d6c8a9406008ec3df4826d2e298e3c01a84fcb8980c011d885a6333c71f66684bcd896e15b148037138cd488cecf612f6792a5f2523dfa43f8d95c501c70b6a2996aa732389c38f8af7a5e9e6d41fccc6bb2e613f854ac2830b051d9c8254350bd32b8a5601bf4bd7e4cf7259eaa73713071f15ef4bd3cda83f998d766a526c7c58) (pS 69 (pC 16743 13 0x94f230ad448198af8a5ece7313653c8f989a8943315c14bd9ea6266b7a2a515de90847d19638fabd0879b12bbc37a612b6859d76154b8b0a8c2aef0d2e2e3c951e38e149b1d9f81b24ca330a3a1278528990b3c294135881622585b924f40d90661601e42730ae5c222026a0ed0dc94171c292135a603a06c8330a4d9a1678526846e76c23faec42d2e59f0c8927c8e389e195a8b665fd6e5a91328525c8e389528aef48567e3e8cd1c7d5e843cd895de1bd3095b42cebb0aa5c5854615778697171e4a8f1c70a4d83608496655d8511c08ae14909ac40b112c2dc927a06c8330b00f21398572e111013507686e4a0b8e14909ad398c046bb0a4d9a1678526846e58050928f1504a9a7d5e843a1c712c09213508febb39680e3ef9a3fb5898aef48423e8cb1c7d5e843cd895d41e0c2584a470b08dce56090639aac8b04065a2a6ac38e1548d35a21b692269f57710e871c4bb611fd76216972cf864493e471c4c577a42b3f1f4668e3eaf421e6c4aea0f0612c252385846e72b04831cd564582032d153561c70aa4b05421ec8922956e98846b70aa9a1625d852677ef3621817cab70a4cefd011adc2931806adfaf0366198526cd0b3c293667aa224c8a10b7cdccc931918f54ac41abcd527e68) (pC 12662 8 0x2534560c9544a838bc3315f14bacf36c30ef88a9a541c5e1d8af8a5d57ecfc92e63d1a449888e8c877c222dd69ecfb12f0b3b3f24bacf36c076b196632ec2ee24c94a6b4d403a3341a42c70bb09325113500ea2dd704f498e152309325022c68ea4680b1c2b0932502c6d39278b1c2ee5132133c2a8))) (pC 16743 12 0x6a7a5c28e02490e03368068fb3ccd0f440308c4aea366cd0a408f1eabbe14f2f2c7d0a7271ab02be4ec13350af3b38662be297b3ccd0f3457d05d16d24cecf19d9f913f67ecfb09f5bcd58141595bef49db99f90a880924380eda01a3eae9d3343d515f7313a2df4d1bb3ee8f7b3f227ecfb3ec27d6c8ac291c8e8d661ba682aa70e3a0eecfc92ec636c40b112c2dc9c8e986e9a954f1c7913909f6313005073234a6d33414d994071d07767e497631a5075853615e9c328cc6990f4cc70b13fb3a35b85cceb7545075c93eaf421e8d229ca5eec6bf340ab8651da8692333871f15ed4bd389666ac5518950dd3d0d074e3e9523fb1e82f51e4e35c118975b07566df501a12168fbbbbd843ad8d7e588ec042b2ad88cbb0ac05f9950eb94d8994c561c70bba17785611781b08c8698aa6bcb63499079bf4f9320bc2933c84e61498b4075e06ca330a4dc32ad006f48266b4d88bb5c71c293373b39584643f510115350192ecb47d9f4886f63cd15b2d721ab628cce193bed47d9e4b3584643f510115350192ecb47d9f4886f63cd15b2d721ab628cce193bed47d9e4b32c124b72ffeaccbe9417d3eaf421fdc38e83bb3f24bb1914ac2830b0475853615e9c328cc6990f4cc70b13fb3a35b857185312e4bdd4670e3857e681570ca30dc2cf6333871f15ed4bd389666a30b04cbe944369a8d5dc43a1a77f50f763627f6746b70aed592c55b00336fa90d090b47b290d25eceef610eb645f9a0dba4967b0da6982a77f50f315ef4bd3e6b32c47642b229bb8034eaf0ac05f9950eb989b298a838e17742ef0ac22f0361190d3154d796c69320f37e9f2641785267909cc2937cca54048bb0a4dc32ad006f48266b89976a8e385266e7672527c)) (pS 61 (pC 4455 4 0x20fbbcad009958e1574b4035185842d64d48df2e0d1d50963852d46e4796a558347542838e1491d883eef2b4026563855d2d00d461610b5935237cb834754258e14b51b91e5a9c1a3aa14a0e385247658) (pS 41 (pC 20855 11 0x163eff35949419ac7c58252ea7138dfe642b2429c2c277fcc4478584ee649c427859c26c78681bc6b18e54395614471e18c370a484cc980b4c925d605080b1c2ba04246b6d05f1c2bf1bc4ee7b5af75190c70afcf211cc2b908c088570a481303218c6091a42a0c7ed0323cc624ab6427b852a7026b781b018dfcd64e1538526b1f72a6265d9ab62b82975d892690) (pS 43 (pC 16743 14 0xcdd2108febb2a9c38fbe68fed625855eece847d19a38fabd0879b124d84e61631b9dbf108cf0565544658de34fd9e49565b3b8b67d36af421fdc38e25882c9c27856c733871c2e894d08cb6904fa863855cc27f0ac96e60f6da17a30ec2c136393b136139858c6e26c36cadf7a2aec76249993016981499afbaa101c70b02db2b7dc4f8c9137616f1bb9ed6bdd46463857e7909cc2b938136c61378526c2730b184c7dd256c5d943315f14bd9ce626933b7e0ac85a554d196378d3f67925596ceaccd767d3eaf421fdc38e27742ef0ac4164e13c2b6399c38e1744a68465b48231431c2ae613f8564b7307b6d0bd18761609b1c89b1bde0d08a70a4cc980b4c925d605080e38581b56d8950e74c6da7c9dcf6b5eea3231c2bf3c84e615c9c09b6309bc29366859e1499d89b09cc2c6371f6b27b4b389838f8af8a5e9ce60d6658) (pC 20855 13 0x2c6f51766a9151021463cefb51e4bcc8cee271b61190fd4522a20424c79df6a3ca79919dc4e3490fb349249f9a0e178b07a5d6f9309dff3111e1613b9927eccc40ec2ce483463642b32292957c02424c70a82684e522924c2121638522c06616991494abe2428c70ae47d9a4924fcd070bc583d2eb7c984eff9888f0b09dcc93884f0b3920d04c3a113c29332602d324975814202c70b21d91499524da5d5090b1c2ba04246b6d05f1c2bf1bc488c088570a4812499ac0ac986e99c630a55b213dc295667026189649e8c5b947625fa29e423985727026d8c2378526c239858c26b1f72a53622ecf5b15c14baec4931458fb9529b126cca2b62b82975d8928))))))))
  h (by decide +kernel)
private theorem lowFSquareOrder {a q o k p v r i l j w c:ℤ}
    (site:LowSite75 a k p v r i l j) (strong:Strong75 a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (credit:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0) :
    0≤161795*a-229601*(a%2)+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j:=by
 unfold LowSite75 at site
 unfold Strong75 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0 : 0 ≤ a := by clear * - a0;omega
 have f1 : 0 ≤ l := by clear * - ll;omega
 have f2 : 0 ≤ (1)+(-l) := by clear * - ll;omega
 have f3 : 0 ≤ i := by clear * - ii;omega
 have f4 : 0 ≤ (-i)+l := by clear * - il;omega
 have f5 : 0 ≤ j := by clear * - jj;omega
 have f6 : 0 ≤ (1)+(-l)+(-j) := by clear * - ll jj lj;omega
 have f7 : 0 ≤ p+(3)*l := by clear * - pl;omega
 have f8 : 0 ≤ k+(2)*l := by clear * - kl;omega
 have f9 : 0 ≤ p+(3)*l+(-4)*j := by clear * - pj;omega
 have f10 : (0 ≤ (-j) ∨ 0 ≤ (-4)+k+(3)*l) := by clear * - credit;omega
 have f11 : 0 ≤ a+(2)*v+(-i)+(8)*l+(-8)*j := by clear * - ch;omega
 have f12 : 0 ≤ a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f13 : 0 ≤ v+(4)*l+(-4)*j+(max 0 (-(a+2*r))) := by clear * - v0;omega
 have f14 : 0 ≤ (4)+k+(-2)*(max 0 (-(a+2*r))) := by clear * - kr;omega
 have f15 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - fq;omega
 have f16 : 0 ≤ (max 0 (-(a+2*r))) := by clear * -;omega
 have f17 : 0 ≤ a+(2)*r+(max 0 (-(a+2*r))) := by clear * -;omega
 have f18 : (0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r))))) := by clear * -;omega
 have f19 : (0 ≤ (-i) ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ (0 ≤ (-5)+(-v) ∨ (0 ≤ (3)+v ∨ 0 ≤ r))))) := by clear * - reg ii;omega
 have f20 : (0 ≤ (-i) ∨ (0 ≤ (4)+v ∨ 0 ≤ (2)+v+(max 0 (-(a+2*r))))) := by clear * - fr ii;omega
 have f21 : (0 ≤ (-l) ∨ (0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (3)+v+(max 0 (-(a+2*r))))) := by clear * - fl ll;omega
 have f22 : 0 ≤ q := by clear * - hq;omega
 have f23 : 0 ≤ o := by clear * - ho;omega
 have f24 : 0 ≤ (2)+(-a)+(2)*o := by clear * - size;omega
 have f25 : 0 ≤ (a%2) := by clear * -;omega
 have f26 : 0 ≤ (1)+(-(a%2)) := by clear * -;omega
 have f27 : 0 ≤ a+(-(a%2))+(-2)*(a/2) := by clear * -;omega
 have f28 : 0 ≤ (-a)+(a%2)+(2)*(a/2) := by clear * -;omega
 have f29 : 0 ≤ k+(-2)*c := by clear * - ck;omega
 have f30 : 0 ≤ (-k)+(2)*c := by clear * - ck;omega
 have f31 : 0 ≤ q+(-2)*(q/2) := by clear * - qo;omega
 have f32 : 0 ≤ (-q)+(2)*(q/2) := by clear * - qo;omega
 have f33 : 0 ≤ o+(-2)*(o/2) := by clear * - oo;omega
 have f34 : 0 ≤ (-o)+(2)*(o/2) := by clear * - oo;omega
 have f35 : 0 ≤ v+(-2)*(v/2) := by clear * - ev;omega
 have f36 : 0 ≤ (-v)+(2)*(v/2) := by clear * - ev;omega
 have f37 : 0 ≤ p+(-(a%2))+(-2)*(p/2) := by clear * - ap;omega
 have f38 : 0 ≤ (-p)+(a%2)+(2)*(p/2) := by clear * - ap;omega
 have f39 : 0 ≤ r+(-(a%2))+(-2)*(r/2) := by clear * - ap rp;omega
 have f40 : 0 ≤ (-r)+(a%2)+(2)*(r/2) := by clear * - ap rp;omega
 have f41 : (0 ≤ (-o)+(-k)+v+(-2)*r ∨ 0 ≤ (-q)+k+(-2)*p+v) := by clear * - u1;omega
 have f42 : (0 ≤ o+k+(-v)+(2)*r ∨ 0 ≤ (-q)+o+(2)*k+(-2)*p+(2)*r) := by clear * - u2;omega
 have f43 : (0 ≤ q+(-k)+(2)*p+(-v) ∨ 0 ≤ q+(-o)+(-2)*k+(2)*p+(-2)*r) := by clear * - u3;omega
 have f44 : (0 ≤ q+(-2)*k+v ∨ 0 ≤ (-2)*a+q+(-k)+v+(-4)*r) := by clear * - v1;omega
 have f45 : (0 ≤ (-q)+(2)*k+(-v) ∨ 0 ≤ (-2)*a+k+(-4)*r) := by clear * - v2;omega
 have f46 : (0 ≤ (2)*a+(-q)+k+(-v)+(4)*r ∨ 0 ≤ (2)*a+(-k)+(4)*r) := by clear * - v3;omega
 have f47 : 0 ≤ k+(-p)+r+(-4)*((r+k-p)/4) := by clear * - eq de;omega
 have f48 : 0 ≤ (-k)+p+(-r)+(4)*((r+k-p)/4) := by clear * - eq de;omega
 have f49 : 0 ≤ (-1)+(-161795)*a+(-2)*o+(-13091)*p+(-202225)*v+(-80894)*r+(326704)*i+(-1000032)*l+(362424)*j+(229601)*(a%2) := by clear * - bad;omega
 have f50 : (0 ≤ (-(a%2)) ∨ 0 ≤ (-1)+(a%2)) := by clear * -;omega
 have f51 : (0 ≤ (-i) ∨ 0 ≤ (-1)+i) := by clear * -;omega
 have f52 : (0 ≤ (-2)+(-k) ∨ 0 ≤ (1)+k) := by clear * -;omega
 have f53 : (0 ≤ (-q) ∨ 0 ≤ (-1)+q) := by clear * -;omega
 have f54 : (0 ≤ (1)+(-q) ∨ 0 ≤ (-2)+q) := by clear * -;omega
 have f55 : (0 ≤ (-2)+(-(p/2)) ∨ 0 ≤ (1)+(p/2)) := by clear * -;omega
 have f56 : (0 ≤ (-4)+(-v) ∨ 0 ≤ (3)+v) := by clear * -;omega
 have f57 : (0 ≤ (-(a/2)) ∨ 0 ≤ (-1)+(a/2)) := by clear * -;omega
 have f58 : (0 ≤ (-3)+(-p) ∨ 0 ≤ (2)+p) := by clear * -;omega
 have f59 : (0 ≤ (-1)+(-r) ∨ 0 ≤ r) := by clear * -;omega
 have f60 : (0 ≤ (-1)+(-k) ∨ 0 ≤ k) := by clear * -;omega
 have f61 : (0 ≤ (-l) ∨ 0 ≤ (-1)+l) := by clear * -;omega
 have f62 : (0 ≤ (-1)+(-(p/2)) ∨ 0 ≤ (p/2)) := by clear * -;omega
 have f63 : (0 ≤ (-1)+(-((r+k-p)/4)) ∨ 0 ≤ ((r+k-p)/4)) := by clear * -;omega
 have f64 : (0 ≤ (-2)+(-(r/2)) ∨ 0 ≤ (1)+(r/2)) := by clear * -;omega
 have f65 : (0 ≤ (-(q/2)) ∨ 0 ≤ (-1)+(q/2)) := by clear * -;omega
 have f66 : (0 ≤ (-1)+(-(r/2)) ∨ 0 ≤ (r/2)) := by clear * -;omega
 have f67 : (0 ≤ (-2)+(-r) ∨ 0 ≤ (1)+r) := by clear * -;omega
 have f68 : (0 ≤ (-1)+(-c) ∨ 0 ≤ c) := by clear * -;omega
 have f69 : (0 ≤ (3)+(-a) ∨ 0 ≤ (-4)+a) := by clear * -;omega
 have f70 : (0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2)) := by clear * -;omega
 have f71 : (0 ≤ (-((r+k-p)/4)) ∨ 0 ≤ (-1)+((r+k-p)/4)) := by clear * -;omega
 have f72 : (0 ≤ (-3)+(-v) ∨ 0 ≤ (2)+v) := by clear * -;omega
 have f73 : (0 ≤ (-(o/2)) ∨ 0 ≤ (-1)+(o/2)) := by clear * -;omega
 have f74 : (0 ≤ (2)+(-r) ∨ 0 ≤ (-3)+r) := by clear * -;omega
 have f75 : (0 ≤ (-c) ∨ 0 ≤ (-1)+c) := by clear * -;omega
 have f76 : (0 ≤ (-o) ∨ 0 ≤ (-1)+o) := by clear * -;omega
 have f77 : (0 ≤ (2)+(-o) ∨ 0 ≤ (-3)+o) := by clear * -;omega
 have f78 : (0 ≤ (-2)+(-(v/2)) ∨ 0 ≤ (1)+(v/2)) := by clear * -;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 7 (.branch 6 (.leaf k) (.leaf v)) (.branch 8 (.leaf (a%2)) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.leaf q))))) (.branch 15 (.branch 12 (.branch 11 (.leaf r) (.leaf o)) (.branch 13 (.leaf (a/2)) (.branch 14 (.leaf c) (.leaf (q/2))))) (.branch 17 (.branch 16 (.leaf (o/2)) (.leaf (v/2))) (.branch 18 (.leaf (p/2)) (.branch 19 (.leaf (r/2)) (.leaf ((r+k-p)/4))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,f45⟩,⟨f46,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩,⟨⟨⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,f75⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩⟩⟩⟩
end SquareF


theorem apLsite75 {g D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
    (qd:rationalDerivative d.Q=0) (gl:g^2=d.lam)
    (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R))
    (bridge:rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P)
    (dn:rationalDerivative (d.a*d.P)≠0)
    {x:L} {i l j:ℤ} (s:d.Site x i l)
    (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (lj:l=0∨j=0)
    (hi:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l) :
    -5*atX x d.V-28*l+4*i+20*j≤2*atX x (rationalDerivative (d.a*d.P)):=by
 have lo:=s.lo;have il:=s.sub;have one:=s.one;have p:=s.ht;have ha:=s.ha
 have hv:=s.hv;have vv:=s.ev;have v0:=s.v0;have fj:=s.fj
 have base:=ugV x (en70 (mul_ne_zero d.an d.pn)) (by rw[uh8];exact en70 dn)
 rw[uh8,map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at base
 let m:=4*j-4*l-atX x d.V
 by_cases mp:0<m
 swap
 ·unfold m at mp
  clear * - mp lj lo il one p ha hv vv base credit
  unfold atX at *
  rcases credit with z|⟨z,_,pt,_⟩ <;> omega
 let r:=atX x d.R
 let f:=max 0 (-(atX x d.a+2*r))
 obtain ⟨⟨hk,hq⟩,ii,li⟩:=hi
 have strong:m+l+i≤f:=by
  unfold m at *
  unfold f r
  clear * - mp credit lj lo il v0 one ii li
  rcases credit with z|⟨z,_,_,hh⟩ <;> omega
 have even:m%2=0:=by unfold m;omega
 have aa:2*m+2*i≤atX x d.a:=by unfold f at strong;unfold r at strong;clear * - fj strong;omega
 have rr:2*r≤ -3*m-3*i-l:=by
  unfold f at strong
  clear * - aa lo one strong mp
  omega
 have cN:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dN:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←ds,z,zero_pow (by decide)]
 have gN:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have qr:=even70 x d.qn qd
 have oe:=even70 x d.onz d.od
 have qo:m≤atX x d.Q ∧ m≤atX x d.o:=by
  have keep:=s.keep71
  unfold f r at strong
  change atX x d.Q%2=0 at qr
  change atX x d.o%2=0 at oe
  clear * - aa keep hq strong qr oe lo one even
  omega
 have dh:m≤ord x (ext D):=by
  have h:=congrArg (fun y=>ord x (ext y)) ds
  rw[map_pow,map_mul,ord_pow x (en70 dN),ord_mul x (en70 d.qn) (en70 d.onz)] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold atX at qo
  omega
 have ch: -1≤ord x (ext c):=by
  have h:=congrArg (fun y=>ord x (ext y)) cs
  rw[map_pow,ord_pow x (en70 cN)] at h
  norm_num only [Nat.cast_ofNat] at h
  have lb:=s.hk
  unfold atX at lb
  omega
 have gn:ord x (ext g)=0:=by
  have h:=congrArg (fun y=>ord x (ext y)) gl
  rw[map_pow,ord_pow x (en70 gN),d.lo] at h
  omega
 have rN:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero dn d.rn;rw[bridge,z,zero_mul]
 have id:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[link,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have lhs:=en70 (mul_ne_zero (mul_ne_zero gN (pow_ne_zero 2 d.rn)) rN)
 have res:m+2*r≤ord x (ext (g*d.R^2*rationalDerivative (d.a*d.R))):=by
  rw[id,map_add]
  rw[←min_self (m+2*r)]
  apply uhn x (by rw[←map_add,←id];exact lhs)
  ·by_cases z:rationalDerivative (c*d.R)=0
   ·left;rw[z,map_zero]
   right
   have h:=ugV x (en70 (mul_ne_zero cN d.rn)) (by rw[uh8];exact en70 z)
   rw[uh8,map_mul,ord_mul x (en70 cN) (en70 d.rn)] at h
   clear * - ch h rr mp even one lo
   unfold r at *
   unfold atX at *
   omega
  ·by_cases z:rationalDerivative D=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=ugV x (en70 dN) (by rw[uh8];exact en70 z)
   rw[uh8] at h
   rw[map_mul,map_pow,ord_mul x (en70 z) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn)]
   norm_num only [Nat.cast_ofNat]
   unfold r at *
   unfold atX at *
   clear * - h dh even
   omega
 rw[map_mul,map_mul,map_pow,ord_mul x (mul_ne_zero (en70 gN) (pow_ne_zero _ (en70 d.rn))) (en70 rN),
   ord_mul x (en70 gN) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn),gn] at res
 norm_num only [Nat.cast_ofNat] at res
 have h:=congrArg (fun y=>ord x (ext y)) bridge
 rw[map_mul,map_mul,ord_mul x (en70 dn) (en70 d.rn),ord_mul x (en70 rN) (en70 d.pn)] at h
 clear * - h res rr p il lo one
 unfold m r at *
 unfold atX at *
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data

set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77W
open ugQ
private def tbl : Lean.RArray Formula := (_qb 38 (_qb 19 (_qb 9 (_qb 4 (_qb 2 (_qb 1 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa _q0 _r1) _q2) _q3) _r4) _q5)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa _r0 _q1) _r2) _r3) _q4) _r5) (_qk (-1)))))) (_ql (_qo (_qg (_qa _q6 _r7)) (_qg (_qa (_qa _r6 _q7) (_qk (-1))))))) (_qb 3 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _r8) _r9) _q10) _q11) _q3) _r4) _q12) _r13) _q14) _r15) (_qc 5 6)) (_qc (-5) 7)) (_qc (-2) 1)) (_qc 2 2)) (_qc 2 5)) (_qc (-4) 16)) (_qc 4 17))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q8 _q9) _r10) _r11) _r3) _q4) _r12) _q13) _r14) _q15) (_qc (-5) 6)) (_qc 5 7)) (_qc 2 1)) (_qc (-2) 2)) (_qc (-2) 5)) (_qc 4 16)) (_qc (-4) 17))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa _q3 _r4) _q5) (_qc (-2) 1)) (_qc 2 2))) (_qg (_qa (_qa (_qa (_qa (_qa _r3 _q4) _r5) (_qc 2 1)) (_qc (-2) 2)) (_qk (-1)))))))) (_qb 6 (_qb 5 (_qh _q10) (_qh _q18)) (_qb 7 (_qh (_qa (_qa (_qk 1) _r19) _r18)) (_qb 8 (_qh (_qa _q13 (_qc 3 19))) (_ql (_qp (_qg (_qa (_qc 2 3) _r4)) (_qg (_qa (_qc (-2) 3) _q4)))))))) (_qb 14 (_qb 11 (_qb 10 (_ql (_qp (_qg (_qa (_qa _q20 (_qc 2 12)) _r13)) (_qg (_qa (_qa _r20 (_qc (-2) 12)) _q13)))) (_ql (_qp (_qg (_qa (_qc 2 14) _r15)) (_qg (_qa (_qc (-2) 14) _q15))))) (_qb 12 (_ql (_qp (_qg (_qa (_qa (_qa (_qc 4 8) _r4) _r11) _q13)) (_qg (_qa (_qa (_qa (_qc (-4) 8) _q4) _q11) _r13)))) (_qb 13 (_ql (_qp (_qg (_qa (_qa _q20 (_qc 2 9)) _r10)) (_qg (_qa (_qa _r20 (_qc (-2) 9)) _q10)))) (_ql (_qp (_qg (_qa (_qa (_qc 2 5) _r3) _r11)) (_qg (_qa (_qa (_qc (-2) 5) _q3) _q11))))))) (_qb 16 (_qb 15 (_ql (_qp (_qg (_qa (_qa (_qa _q10 _q11) _r21) (_qc (-2) 7))) (_qg (_qa (_qa (_qa _r10 _r11) _q21) (_qc 2 7))))) (_ql (_qp (_qg (_qa (_qa (_qa _q4 (_qc (-2) 11)) (_qc (-2) 21)) (_qc (-4) 2))) (_qg (_qa (_qa (_qa _r4 (_qc 2 11)) (_qc 2 21)) (_qc 4 2)))))) (_qb 17 (_ql (_qp (_qg (_qa (_qa _q15 _r21) (_qc (-4) 17))) (_qg (_qa (_qa _r15 _q21) (_qc 4 17))))) (_qb 18 (_qh (_qa _q7 (_qc (-2) 6))) (_ql (_qp (_qg (_qa (_qc 2 1) _r2)) (_qg (_qa (_qc (-2) 1) _q2))))))))) (_qb 28 (_qb 23 (_qb 21 (_qb 20 (_ql (_qp (_qg (_qa (_qc 2 16) _r17)) (_qg (_qa (_qc (-2) 16) _q17)))) (_qh _q22)) (_qb 22 (_qh (_qa (_qa (_qa (_qa (_qc 2 23) (_qc 8 19)) _q10) _r22) (_qc (-8) 18))) (_qh (_qa _q2 (_qc (-2) 1))))) (_qb 25 (_qb 24 (_qh (_qa (_qa (_qa (_qa (_qc 8 0) (_qk 4)) _r4) _r11) _q13)) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) (_qc (-3) 10)) (_qc 4 4)) (_qc (-8) 13)) _r23) (_qc (-17) 19)) (_qc (-4) 21)) (_qc (-32) 0)))) (_qb 26 (_qh _q21) (_qb 27 (_qh (_qa _q17 (_qc (-2) 16))) (_ql (_qp (_qg (_qa (_qc 2 6) _r7)) (_qg (_qa (_qc (-2) 6) _q7)))))))) (_qb 33 (_qb 30 (_qb 29 (_ql (_qo (_qg _r24) (_qg (_qa (_qa _r10 (_qc (-2) 11)) _r24)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _q0) _r1) _q2) _q3) _r4) _q5)) (_qg (_qa (_qa (_qa (_qa (_qa _r0 _q1) _r2) _r3) _q4) _r5))))) (_qb 31 (_qh (_qa (_qa (_qa _q23 _q24) (_qc (-4) 18)) (_qc 4 19))) (_qb 32 (_qh _q19) (_qh (_qa (_qa (_qc 2 21) (_qk 2)) _r10))))) (_qb 35 (_qb 34 (_qh _q24) (_ql (_qo (_qg (_qa (_qa (_qa _q23 _r4) _r21) (_qc (-2) 11))) (_qg (_qa (_qa (_qa _q23 _q4) _r15) (_qc (-2) 13)))))) (_qb 36 (_ql (_qo (_qg _r10) (_qg (_qa _q10 (_qk (-1)))))) (_qb 37 (_ql (_qo (_qg _r21) (_qg (_qa _q21 (_qk (-1)))))) (_qh (_qa _q4 (_qc 2 19))))))))) (_qb 57 (_qb 47 (_qb 42 (_qb 40 (_qb 39 (_qh (_qa (_qa _q24 _q10) (_qc 2 11))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 10) (_qc 4 11)) _r15) _r23) _q4)) (_qg (_qa (_qa (_qc 2 10) (_qc 4 11)) _r4))))) (_qb 41 (_qh _q15) (_ql (_qo (_qg (_qa (_qk (-1)) _r0)) (_qg _q0))))) (_qb 44 (_qb 43 (_ql (_qo (_qg (_qa (_qa (_qa _q15 (_qc 2 13)) _r4) _r23)) (_qg (_qa (_qa (_qa (_qa _q15 (_qc 2 13)) (_qc (-2) 4)) _r21) (_qc (-2) 11))))) (_ql (_qo (_qg (_qa (_qa _q15 _q23) (_qc (-2) 4))) (_qg (_qa (_qa (_qa (_qa _q15 _q23) _r4) (_qc (-2) 10)) (_qc (-4) 11)))))) (_qb 45 (_ql (_qo (_qg (_qa (_qa (_qa _q21 (_qc 2 11)) _r23) _q4)) (_qg (_qa (_qa (_qa (_qa _q21 (_qc 2 11)) _r15) (_qc (-2) 13)) (_qc 2 4))))) (_qb 46 (_ql (_qo (_qg (_qa (_qk 1) _r10)) (_qg (_qa _q10 (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qk 1) _r21)) (_qg (_qa _q21 (_qk (-2)))))))))) (_qb 52 (_qb 49 (_qb 48 (_ql (_qo (_qg (_qa (_qa (_qc 2 4) _r15) _r23)) (_qg (_qa (_qa _q4 (_qc (-2) 10)) (_qc (-4) 11))))) (_ql (_qo (_qg (_qa (_qk 2) _r10)) (_qg (_qa _q10 (_qk (-3))))))) (_qb 50 (_qh (_qa (_qa (_qc 2 15) _r10) _q20)) (_qb 51 (_qh (_qa (_qk 1) _r20)) (_ql (_qo (_qg _r19) (_qg (_qa _q19 (_qk (-1))))))))) (_qb 54 (_qb 53 (_ql (_qo (_qg (_qa (_qk 1) _r15)) (_qg (_qa _q15 (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qk 4) _r10)) (_qg (_qa _q10 (_qk (-5))))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk 3) _r10)) (_qg (_qa _q10 (_qk (-4)))))) (_qb 56 (_ql (_qo (_qg (_qa (_qa (_qa (_qk (-1)) _r0) _r16) _q17)) (_qg (_qa (_qa _q0 _q16) _r17)))) (_ql (_qo (_qg (_qa (_qa (_qk (-1)) _q6) _r7)) (_qg (_qa _r6 _q7))))))))) (_qb 67 (_qb 62 (_qb 59 (_qb 58 (_ql (_qo (_qg (_qa (_qa (_qk (-1)) _r25) _q23)) (_qg (_qa _q25 _r23)))) (_qh (_qa (_qa _q13 (_qc (-4) 18)) (_qc 3 19)))) (_qb 60 (_ql (_qp (_qg (_qa (_qc 2 25) _r23)) (_qg (_qa (_qc (-2) 25) _q23)))) (_qb 61 (_ql (_qo (_qg (_qa (_qa (_qk 1) _r25) _q23)) (_qg (_qa (_qa _q25 _r23) (_qk (-2)))))) (_ql (_qo (_qg _r15) (_qg (_qa _q15 (_qk (-1))))))))) (_qb 64 (_qb 63 (_ql (_qo (_qg (_qa (_qk 2) _r21)) (_qg (_qa _q21 (_qk (-3)))))) (_ql (_qo (_qg (_qa (_qk 6) _r15)) (_qg (_qa _q15 (_qk (-7))))))) (_qb 65 (_ql (_qo (_qg (_qa (_qk 3) _r21)) (_qg (_qa _q21 (_qk (-4)))))) (_qb 66 (_ql (_qo (_qg (_qa (_qk 2) _r15)) (_qg (_qa _q15 (_qk (-3)))))) (_ql (_qo (_qg (_qa (_qk 4) _r15)) (_qg (_qa _q15 (_qk (-5)))))))))) (_qb 72 (_qb 69 (_qb 68 (_ql (_qo (_qg _r24) (_qg (_qa _q24 (_qk (-1)))))) (_ql (_qo (_qg _r19) (_qo (_qg _r24) (_qg (_qa (_qa _q23 _q24) (_qk 3))))))) (_qb 70 (_qh (_qa (_qa (_qa _q10 _r20) (_qc 2 19)) (_qc (-2) 24))) (_qb 71 (_qh _q20) (_qh (_qa (_qa (_qa _q4 _q11) _r13) (_qc (-8) 0)))))) (_qb 74 (_qb 73 (_qh (_qa (_qa _q4 (_qk 4)) (_qc (-2) 24))) (_ql (_qo (_qg (_qa (_qa (_qk (-2)) _q6) _r7)) (_qg (_qa (_qa _r6 _q7) (_qk 1)))))) (_qb 75 (_ql (_qo (_qg (_qa (_qk 1) _r24)) (_qg (_qa _q24 (_qk (-2)))))) (_qb 76 (_ql (_qo (_qg (_qa (_qa (_qk 2) _r25) _q23)) (_qg (_qa (_qa _q25 _r23) (_qk (-3)))))) (_ql (_qo (_qg (_qa (_qk 4) _r21)) (_qg (_qa _q21 (_qk (-5)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x801944204026102e54985c961892608a54803c845c723474801080010052342e003a00000c111406283860945c88800d2860281d5c4e3c4e0c10141a3c21281c4c0e2c2e0424604c4c8a60884c885c788006286a104a5444800c5432403480248008802328622c382c4c80223c44582880212c1d8020801f3c56801e284c1054801d5448801c801b801a282a3454801880172c4e3c508016604280158014800580132808286c3c5480128002508c60864c66801128462840800f5064006e800e104e800b800a1044800980042c1c1802480a8007284e5c306038002e18704c3e54405458541f545c8003340e80005c44 0x1810c608842d000000002845bc630589a412c029b42f00001319da07a86d00000000301ca809000000001626d41e00000d0be607a84f0c073202e606dc3d00000000261fa847000000002013bc21000a6500560da839000000002633b40f00000000301ccc3f020b2014da17a8470104010b4000b42f00000000261fa84100000000060d9011000000002e18d82902096014d617a84d000000001e28b40f0000010b4000b42f00001202e606b40f00000000261fb40f000004164029b42f000000001626904b000000002405dc3d000000002e18bc45000000000029902f00001202e606dc3d000000002c14c80b000000000029ac2f000000001a17cc0f000000000029b42f00000014ca00ac1b000000002405cc0d000000000a00ac1b000000000608842d
  (pS 0 (pC 22101 4 0x16d3105204ef1202d20aca1b397661d8653307f5b878bfc4677a60361b7c88f0acbb6119e910d443a5c39ef3fae007a7944b729d89710d2cf22fcab0aca270efc59aec1c7b6ab496f19972d114659866a595d416af2d62cab0aca35b7eaf7499172bc8c4faca58e7779a2e813bc2b61c6102) (pS 28 (pS 34 (pC 22374 8 0x11940a9294d29becc6c31f02721ac052991e163134846502a4a534a6fb31b0c7cebe88c6169582111944c46be1ce71384e82d57019ff4e04e43580a5323c2c62675f44630b629590421a0a5335c2c6260465044d298c2d247c890616e5846a5700854505b9d80d86133f8f8175f9edbd7c258731859d7d118c2d8a5aac821a15c5f4659c343070b1e6c08ca089a53185a42378b48c64318d4dd4c86c3419fc9a1d4346b30b4ae08de2d23190c635375321b0d067f273afa23185a562b549c236985403263697d85863e6657d5e401260b185a4ea6a3be3016c5371418c8cc31f3ad332bda016c537141861e446) (pC 22375 10 0x2a8e84877e7288101638749b5743270538a7638552440f3208aeafaa21306163130232aae3cc99b4265a4c61607223fba7182c6154a1005a41594dbb0c9e60feb58789fe231de980d90ab7254cd28b1604b89c2354a944064ecd2fb0b0c7daba193829c53b1c2a95846555428208498b2c8e61e9c0e447f74e3058c2a94c88d0a03181e280e7661b4fe4e07223fba7182c615492139b0b7e435c2a56b09cfe488da6150a9b2f39bb6b79ed57a1ae1523584e7f259846a950a973b36d6f2fb1ed96ae864e0a714ec70aa45bf21aec569ab1b179223698558ad3e5e7376c4f3daaf435d8ad2d6362f259846a9562b4d9d9db72fbcf6cb5743270538a76385525600ec5b4a2250f7d5b1601a49c62252aa68f7d8b0d6c7ab0068bda179a18bde63120201a0f4c41595c50edd674c3cf01b2156e4a99a5162c097304f7dca25c4d092a1b30b0c5aaba444494330eced9fa7058f35b999e248bd05a0a995e736f1323ad17a0a2260f7d5bcb6c7b34a747bb91d85a1cc3ca2c5b81d68878e31ee85e6892f798c4b9490423d82d054eaf39b78995ad890d054cad8cd162dc18102330d6e8c589c58793f8f81c88fee9c60b18552560169056536ec327983fad61e27f88c77a76e51129a6b261a8d50ff4de7596e7199a58653f93019111250cc7332769458b6e025c6c4e54)) (pS 34 (pC 22391 9 0xe18ddd510b19da36618f29957b1feaf212cc7122b854122cd74475934bc2501318541dd7d18c61619614b863775442c6768d9863c1380c94baeae4b10318504f75f463185585288e18ddd510b19da36618f02c6489bb2c30c617040bf10712523c26312b0a510236985403263697d85863e6657d5e40126098c2a94ccafabc805b14dc501618748462111944c46be1ce71384e82d57019ff4dd7541b26686f98ba94a5e12bc3a6917d253aba23a7a1280a2e131d26826143c2c4016133c2c4609ef88389284c7492cc83c89ed60499921263cd86585211bc5a46385e1c27416ab80cff498ef4dd7541b26686f98ba94a5e12bc3a6917d253aba23a7a1280a2e131d26826143c2c4016133c2c4609ef88389284c7492cc83c89ed60499921263cd865852544e) (pC 22647 9 0x3863524e40a3553b18608c79088ca26235f0e7344e13a0b2ae031ff4d3889bb206152cba744c79a44dd9030a909d131e6ac294b9444a69887c995712e154956f540ef3a930e11fe90ef6db4b49b1d7ace99a564a823c25f12db2263a24a9180e4f854e6d26c7585b8a99a564a923c25f12db2263a24a9180e4f854e586e9236398468a5b45d4162b157922c7c91346c7308d15270508ac2ef8abc9164e609326c9238c9f0b244c93453d5457b91d85a29aed8c3c9163d3a5a4499ad8a774c7102ac66458b949229e9aa07624a638a1563322c5b338490506a0a509378942cfb350508d141b2531c5e68af9285a2a4aca07624a2ea4558cc8b172523ed66e42345493a2bc9162e01c10508a6a0de6b2b88aa4ad875c9209ae6d473c195c455256ce66d8b920acd890d054e56c66458b708646e18d4939028d54ec618231eda456e28d51698169d9130986108c9a71137640c2a5974e898f3489bb20615213a263cd58525654))))
  h (by decide +kernel)
theorem row {a q o k p v r i l j w c aa bb yy:ℤ}
    (site:LowSite75 a k p v r i l j) (strong:Strong75 a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (credit:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (pa:aa%2=0) (pb:bb%2=0) (py:yy%2=0) :
    0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8):=by
 unfold LowSite75 at site
 unfold Strong75 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0 : 0 ≤ ((k+r-p)/8)+(-(bb/2))+bb+c+(-k)+((c+r)/2) ∨ 0 ≤ (-((k+r-p)/8))+(bb/2)+(-bb)+(-c)+k+(-((c+r)/2))+(-1) := by clear * - ii;omega
 have f1 : 0 ≤ (aa/2)+(-aa) ∨ 0 ≤ (-(aa/2))+aa+(-1) := by clear * - ii;omega
 have f2 : 0 ≤ (-1)+(-((k+r-p)/4))+(-(a/2))+a+r+c+(-k)+(p/2)+(-p)+(q/2)+(-q)+(5)*(aa/2)+(-5)*aa+(-2)*(bb/2)+(2)*bb+(2)*((c+r)/2)+(-4)*(yy/2)+(4)*yy ∨ 0 ≤ ((k+r-p)/4)+(a/2)+(-a)+(-r)+(-c)+k+(-(p/2))+p+(-(q/2))+q+(-5)*(aa/2)+(5)*aa+(2)*(bb/2)+(-2)*bb+(-2)*((c+r)/2)+(4)*(yy/2)+(-4)*yy := by clear * - ii;omega
 have f3 : 0 ≤ c+(-k)+((c+r)/2)+(-2)*(bb/2)+(2)*bb ∨ 0 ≤ (-c)+k+(-((c+r)/2))+(2)*(bb/2)+(-2)*bb+(-1) := by clear * - ii;omega
 have f4 : 0 ≤ a := by clear * - a0;omega
 have f5 : 0 ≤ j := by clear * - jj;omega
 have f6 : 0 ≤ (1)+(-l)+(-j) := by clear * - ll jj lj;omega
 have f7 : 0 ≤ p+(3)*l := by clear * - pl;omega
 have f8 : (0 ≤ (2)*c+(-k) ∧ 0 ≤ (-2)*c+k) := by clear * - ck;omega
 have f9 : (0 ≤ (a%2)+(2)*(p/2)+(-p) ∧ 0 ≤ (-(a%2))+(-2)*(p/2)+p) := by clear * - ap;omega
 have f10 : (0 ≤ (2)*(q/2)+(-q) ∧ 0 ≤ (-2)*(q/2)+q) := by clear * - qo;omega
 have f11 : (0 ≤ (4)*((k+r-p)/4)+(-k)+(-r)+p ∧ 0 ≤ (-4)*((k+r-p)/4)+k+r+(-p)) := by clear * - eq de;omega
 have f12 : (0 ≤ (a%2)+(2)*(a/2)+(-a) ∧ 0 ≤ (-(a%2))+(-2)*(a/2)+a) := by clear * - a0;omega
 have f13 : (0 ≤ (2)*((c+r)/2)+(-c)+(-r) ∧ 0 ≤ (-2)*((c+r)/2)+c+r) := by clear * - cs;omega
 have f14 : (0 ≤ a+r+(-o)+(-2)*aa ∧ 0 ≤ (-a)+(-r)+o+(2)*aa) := by clear * - aEq;omega
 have f15 : (0 ≤ k+(-2)*r+(-2)*o+(-4)*bb ∧ 0 ≤ (-k)+(2)*r+(2)*o+(4)*bb) := by clear * - bEq;omega
 have f16 : (0 ≤ q+(-o)+(-4)*yy ∧ 0 ≤ (-q)+o+(4)*yy) := by clear * - yEq;omega
 have f17 : 0 ≤ aa+(-2)*(aa/2) := by clear * - a0;omega
 have f18 : (0 ≤ (2)*(bb/2)+(-bb) ∧ 0 ≤ (-2)*(bb/2)+bb) := by clear * - pb;omega
 have f19 : (0 ≤ (2)*(yy/2)+(-yy) ∧ 0 ≤ (-2)*(yy/2)+yy) := by clear * - py;omega
 have f20 : 0 ≤ i := by clear * - ii;omega
 have f21 : 0 ≤ (2)*v+(8)*l+a+(-i)+(-8)*j := by clear * - ch;omega
 have f22 : 0 ≤ bb+(-2)*(bb/2) := by clear * - a0;omega
 have f23 : 0 ≤ (8)*((k+r-p)/8)+(4)+(-k)+(-r)+p := by clear * - eq de;omega
 have f24 : 0 ≤ (-1)+(-3)*a+(4)*k+(-8)*p+(-v)+(-17)*l+(-4)*o+(-32)*((k+r-p)/8) := by clear * - bad;omega
 have f25 : 0 ≤ o := by clear * - ho;omega
 have f26 : 0 ≤ yy+(-2)*(yy/2) := by clear * - a0;omega
 have f27 : (0 ≤ (2)*(aa/2)+(-aa) ∧ 0 ≤ (-2)*(aa/2)+aa) := by clear * - pa;omega
 have f28 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - a0;omega
 have f29 : 0 ≤ (-1)+((k+r-p)/8)+(-(bb/2))+bb+c+(-k)+((c+r)/2) ∨ 0 ≤ (-((k+r-p)/8))+(bb/2)+(-bb)+(-c)+k+(-((c+r)/2)) := by clear * - ii;omega
 have f30 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - v0;omega
 have f31 : 0 ≤ l := by clear * - ll;omega
 have f32 : 0 ≤ (2)*o+(2)+(-a) := by clear * - size;omega
 have f33 : 0 ≤ (max 0 (-(a+2*r))) := by clear * - a0;omega
 have f34 : 0 ≤ v+(-k)+(-o)+(-2)*r ∨ 0 ≤ v+k+(-q)+(-2)*p := by clear * - u1;omega
 have f35 : 0 ≤ (-a) ∨ 0 ≤ a+(-1) := by clear * - ii;omega
 have f36 : 0 ≤ (-o) ∨ 0 ≤ o+(-1) := by clear * - ii;omega
 have f37 : 0 ≤ k+(2)*l := by clear * - kl;omega
 have f38 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - a0;omega
 have f39 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - v3;omega
 have f40 : 0 ≤ q := by clear * - hq;omega
 have f41 : 0 ≤ (-1)+(-((k+r-p)/8)) ∨ 0 ≤ ((k+r-p)/8) := by clear * - ii;omega
 have f42 : 0 ≤ q+(2)*p+(-k)+(-v) ∨ 0 ≤ q+(2)*p+(-2)*k+(-o)+(-2)*r := by clear * - u3;omega
 have f43 : 0 ≤ q+v+(-2)*k ∨ 0 ≤ q+v+(-k)+(-2)*a+(-4)*r := by clear * - v1;omega
 have f44 : 0 ≤ o+(2)*r+(-v)+k ∨ 0 ≤ o+(2)*r+(-q)+(-2)*p+(2)*k := by clear * - u2;omega
 have f45 : 0 ≤ (1)+(-a) ∨ 0 ≤ a+(-2) := by clear * - ii;omega
 have f46 : 0 ≤ (1)+(-o) ∨ 0 ≤ o+(-2) := by clear * - ii;omega
 have f47 : 0 ≤ (2)*k+(-q)+(-v) ∨ 0 ≤ k+(-2)*a+(-4)*r := by clear * - v2;omega
 have f48 : 0 ≤ (2)+(-a) ∨ 0 ≤ a+(-3) := by clear * - ii;omega
 have f49 : 0 ≤ (2)*q+(-a)+(a%2) := by clear * - qq;omega
 have f50 : 0 ≤ (1)+(-(a%2)) := by clear * - a0;omega
 have f51 : 0 ≤ (-l) ∨ 0 ≤ l+(-1) := by clear * - ii;omega
 have f52 : 0 ≤ (1)+(-q) ∨ 0 ≤ q+(-2) := by clear * - ii;omega
 have f53 : 0 ≤ (4)+(-a) ∨ 0 ≤ a+(-5) := by clear * - ii;omega
 have f54 : 0 ≤ (3)+(-a) ∨ 0 ≤ a+(-4) := by clear * - ii;omega
 have f55 : 0 ≤ (-1)+(-((k+r-p)/8))+(-(yy/2))+yy ∨ 0 ≤ ((k+r-p)/8)+(yy/2)+(-yy) := by clear * - ii;omega
 have f56 : 0 ≤ (-1)+(aa/2)+(-aa) ∨ 0 ≤ (-(aa/2))+aa := by clear * - ii;omega
 have f57 : 0 ≤ (-1)+(-(v/2))+v ∨ 0 ≤ (v/2)+(-v) := by clear * - ii;omega
 have f58 : 0 ≤ p+(-4)*j+(3)*l := by clear * - pj;omega
 have f59 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f60 : 0 ≤ (1)+(-(v/2))+v ∨ 0 ≤ (v/2)+(-v)+(-2) := by clear * - ii;omega
 have f61 : 0 ≤ (-q) ∨ 0 ≤ q+(-1) := by clear * - ii;omega
 have f62 : 0 ≤ (2)+(-o) ∨ 0 ≤ o+(-3) := by clear * - ii;omega
 have f63 : 0 ≤ (6)+(-q) ∨ 0 ≤ q+(-7) := by clear * - ii;omega
 have f64 : 0 ≤ (3)+(-o) ∨ 0 ≤ o+(-4) := by clear * - ii;omega
 have f65 : 0 ≤ (2)+(-q) ∨ 0 ≤ q+(-3) := by clear * - ii;omega
 have f66 : 0 ≤ (4)+(-q) ∨ 0 ≤ q+(-5) := by clear * - ii;omega
 have f67 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (max 0 (-(a+2*r)))+(-1) := by clear * - ii;omega
 have f68 : 0 ≤ (-l) ∨ 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ v+(max 0 (-(a+2*r)))+(3) := by clear * - fl ll;omega
 have f69 : 0 ≤ a+(-(a%2))+(2)*l+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f70 : 0 ≤ (a%2) := by clear * - a0;omega
 have f71 : 0 ≤ k+r+(-p)+(-8)*((k+r-p)/8) := by clear * - a0;omega
 have f72 : 0 ≤ k+(4)+(-2)*(max 0 (-(a+2*r))) := by clear * - kr;omega
 have f73 : 0 ≤ (-2)+(aa/2)+(-aa) ∨ 0 ≤ (-(aa/2))+aa+(1) := by clear * - ii;omega
 have f74 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ 0 ≤ (max 0 (-(a+2*r)))+(-2) := by clear * - ii;omega
 have f75 : 0 ≤ (2)+(-(v/2))+v ∨ 0 ≤ (v/2)+(-v)+(-3) := by clear * - ii;omega
 have f76 : 0 ≤ (4)+(-o) ∨ 0 ≤ o+(-5) := by clear * - ii;omega
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf ((k+r-p)/8)) (.branch 2 (.leaf (bb/2)) (.leaf bb))) (.branch 4 (.leaf c) (.branch 5 (.leaf k) (.leaf ((c+r)/2))))) (.branch 9 (.branch 7 (.leaf (aa/2)) (.branch 8 (.leaf aa) (.leaf ((k+r-p)/4)))) (.branch 11 (.branch 10 (.leaf (a/2)) (.leaf a)) (.branch 12 (.leaf r) (.leaf (p/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf p) (.branch 15 (.leaf (q/2)) (.leaf q))) (.branch 17 (.leaf (yy/2)) (.branch 18 (.leaf yy) (.leaf j)))) (.branch 22 (.branch 20 (.leaf l) (.branch 21 (.leaf (a%2)) (.leaf o))) (.branch 24 (.branch 23 (.leaf i) (.leaf v)) (.branch 25 (.leaf (max 0 (-(a+2*r)))) (.leaf (v/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,f22⟩⟩,⟨⟨f23,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩⟩,⟨⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩,⟨⟨f33,f34⟩,⟨f35,⟨f36,f37⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38,f39⟩,⟨f40,f41⟩⟩,⟨⟨f42,f43⟩,⟨f44,⟨f45,f46⟩⟩⟩⟩,⟨⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩,⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩⟩⟩,⟨⟨⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩,⟨⟨⟨f67,f68⟩,⟨f69,⟨f70,f71⟩⟩⟩,⟨⟨f72,f73⟩,⟨f74,⟨f75,f76⟩⟩⟩⟩⟩⟩⟩
end Local77W


set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77D
open ugQ
private def tbl : Lean.RArray Formula := (_qb 40 (_qb 20 (_qb 10 (_qb 5 (_qb 2 (_qb 1 (_ql (_qo (_qg (_qa (_qa (_qa _q0 (_qc 2 1)) _r2) _q3)) (_qg (_qa (_qa (_qa (_qa _q0 (_qc 2 1)) _r4) (_qc (-2) 5)) (_qc 2 3))))) (_ql (_qo (_qg _r6) (_qg (_qa _q6 (_qk (-1))))))) (_qb 3 (_ql (_qo (_qg (_qa (_qa (_qa _q2 _r3) _r0) (_qc (-2) 1))) (_qg (_qa (_qa (_qa _q2 _q3) _r4) (_qc (-2) 5))))) (_qb 4 (_ql (_qo (_qg _r7) (_qg (_qa _q7 (_qk (-1)))))) (_qh _q8)))) (_qb 7 (_qb 6 (_qh (_qa _q7 _r9)) (_qh (_qa (_qa (_qa (_qa (_qc 2 2) (_qc 8 7)) _q10) _r9) (_qc (-8) 8)))) (_qb 8 (_qh (_qa (_qa (_qa _q10 _r6) (_qc 2 7)) (_qc (-2) 11))) (_qb 9 (_qh (_qa (_qa _q11 _q10) (_qc 2 1))) (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) (_qc (-11) 10)) (_qc (-16) 2)) (_qc (-4) 1)) (_qc 32 9)) (_qc (-82) 7)) (_qc 25 6))))))) (_qb 15 (_qb 12 (_qb 11 (_ql (_qo (_qg _r9) (_qo (_qg _r10) (_qo (_qg (_qa _q10 (_qk (-2)))) (_qo (_qg (_qa (_qk (-5)) _r2)) (_qo (_qg (_qa _q2 (_qk 3))) (_qg _q1))))))) (_qh (_qa _q3 (_qc 2 7)))) (_qb 13 (_qh _q0) (_qb 14 (_qh (_qa (_qa (_qc 2 0) (_qk 2)) _r10)) (_qh (_qa (_qa _q3 (_qk 4)) (_qc (-2) 11)))))) (_qb 17 (_qb 16 (_ql (_qo (_qg _r9) (_qo (_qg (_qa _q2 (_qk 4))) (_qg (_qa (_qa _q2 _q11) (_qk 2)))))) (_qh _q10)) (_qb 18 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 10) (_qc 4 1)) _r4) _r2) _q3)) (_qg (_qa (_qa (_qc 2 10) (_qc 4 1)) _r3)))) (_qb 19 (_ql (_qo (_qg _r11) (_qg (_qa (_qa _r10 (_qc (-2) 1)) _r11)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qc (-2) 12) _r11) (_qc (-4) 7)) (_qc 4 8))) (_qg (_qa (_qa (_qa (_qa (_qc 2 12) _q11) (_qc 4 7)) (_qc (-4) 8)) (_qk (-1))))))))))) (_qb 30 (_qb 25 (_qb 22 (_qb 21 (_ql (_qo (_qg (_qa (_qa _q4 _q2) (_qc (-2) 3))) (_qg (_qa (_qa (_qa (_qa _q4 _q2) _r3) (_qc (-2) 10)) (_qc (-4) 1))))) (_qh (_qa (_qa (_qk 1) _r7) _r8))) (_qb 23 (_qh (_qa _q5 (_qc 3 7))) (_qb 24 (_qh (_qa (_qa (_qc 2 4) _r10) _q6)) (_qh _q11)))) (_qb 27 (_qb 26 (_ql (_qp (_qg (_qa (_qc 2 12) _r2)) (_qg (_qa (_qc (-2) 12) _q2)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 1) (_qc (-3) 12)) _q1) (_qc 6 8)) (_qc (-6) 7))) (_qg (_qa (_qa (_qa (_qa (_qc 3 12) _r1) (_qc (-6) 8)) (_qc 6 7)) (_qk (-2))))))) (_qb 28 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 1) _r10) (_qc (-4) 12)) (_qc 8 8)) (_qc (-8) 7))) (_qg (_qa (_qa (_qa (_qa _q10 (_qc 4 12)) (_qc (-8) 8)) (_qc 8 7)) (_qk (-2)))))) (_qb 29 (_ql (_qo (_qg (_qa (_qa (_qa (_qc (-3) 12) _q1) (_qc 6 8)) (_qc (-6) 7))) (_qg (_qa (_qa (_qa (_qa (_qc 3 12) _r1) (_qc (-6) 8)) (_qc 6 7)) (_qk (-1)))))) (_ql (_qo (_qg _r9) (_qg (_qa _q9 (_qk (-1)))))))))) (_qb 35 (_qb 32 (_qb 31 (_qh _q4) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _r2) (_qc (-4) 7)) _r10) _q9) (_qc 4 8))) (_qg (_qa (_qa (_qa (_qa _q2 (_qc 4 7)) _q10) _r9) (_qc (-4) 8)))))) (_qb 33 (_qh (_qa (_qa (_qa _q2 _q11) (_qc (-4) 8)) (_qc 4 7))) (_qb 34 (_ql (_qo (_qg (_qa (_qa (_qc 2 3) _r4) _r2)) (_qg (_qa (_qa _q3 (_qc (-2) 10)) (_qc (-4) 1))))) (_ql (_qo (_qg (_qa (_qa (_qa _q4 (_qc 2 5)) _r3) _r2)) (_qg (_qa (_qa (_qa (_qa _q4 (_qc 2 5)) (_qc (-2) 3)) _r0) (_qc (-2) 1)))))))) (_qb 37 (_qb 36 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 3) (_qc (-3) 12)) _q1) (_qc 6 8)) (_qc (-6) 7))) (_qg (_qa (_qa (_qa (_qa (_qc 3 12) _r1) (_qc (-6) 8)) (_qc 6 7)) (_qk (-4)))))) (_ql (_qo (_qg (_qa (_qk (-1)) _r13)) (_qg _q13)))) (_qb 38 (_qh (_qa (_qk 1) _r6)) (_qb 39 (_ql (_qp (_qg (_qa (_qa _q6 (_qc 2 13)) _r10)) (_qg (_qa (_qa _r6 (_qc (-2) 13)) _q10)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 2) (_qc (-3) 12)) _q1) (_qc 6 8)) (_qc (-6) 7))) (_qg (_qa (_qa (_qa (_qa (_qc 3 12) _r1) (_qc (-6) 8)) (_qc 6 7)) (_qk (-3)))))))))))) (_qb 60 (_qb 50 (_qb 45 (_qb 42 (_qb 41 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 3) _r10) (_qc (-4) 12)) (_qc 8 8)) (_qc (-8) 7))) (_qg (_qa (_qa (_qa (_qa _q10 (_qc 4 12)) (_qc (-8) 8)) (_qc 8 7)) (_qk (-4)))))) (_ql (_qo (_qg (_qa (_qa _r12 (_qc (-2) 7)) (_qc 2 8))) (_qg (_qa (_qa (_qa _q12 (_qc 2 7)) (_qc (-2) 8)) (_qk (-1))))))) (_qb 43 (_ql (_qo (_qg _r7) (_qo (_qg _r11) (_qg (_qa (_qa _q2 _q11) (_qk 3)))))) (_qb 44 (_ql (_qo (_qg _r8) (_qg (_qa (_qa _q3 (_qk (-4))) (_qc 3 7))))) (_ql (_qo (_qg (_qa (_qa (_qk (-1)) _r14) (_qc (-2) 7))) (_qg (_qa _q14 (_qc 2 7)))))))) (_qb 47 (_qb 46 (_qh _q7) (_qh (_qa (_qa _q5 (_qc (-4) 8)) (_qc 3 7)))) (_qb 48 (_ql (_qp (_qg (_qa (_qa _q6 (_qc 2 14)) _r5)) (_qg (_qa (_qa _r6 (_qc (-2) 14)) _q5)))) (_qb 49 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk (-1)) (_qc 2 12)) (_qc (-4) 8)) (_qc 4 7)) _r15)) (_qg (_qa (_qa (_qa (_qc (-2) 12) (_qc 4 8)) (_qc (-4) 7)) _q15)))) (_ql (_qp (_qg (_qa (_qa _q6 (_qc 2 15)) _r1)) (_qg (_qa (_qa _r6 (_qc (-2) 15)) _q1)))))))) (_qb 55 (_qb 52 (_qb 51 (_qh _q9) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 2) _r10) (_qc (-4) 12)) (_qc 8 8)) (_qc (-8) 7))) (_qg (_qa (_qa (_qa (_qa _q10 (_qc 4 12)) (_qc (-8) 8)) (_qc 8 7)) (_qk (-3))))))) (_qb 53 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _r13) (_qc (-2) 11)) _r1) _r2) (_qc 4 8)) (_qc (-4) 7))) (_qg (_qa (_qa (_qa (_qa (_qa _q13 (_qc 2 11)) _q1) _q2) (_qc (-4) 8)) (_qc 4 7))))) (_qb 54 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _r12) _r11) _r1) _r4) (_qc 2 8)) (_qc (-2) 7))) (_qg (_qa (_qa (_qa (_qa (_qa _q12 _q11) _q1) _q4) (_qc (-2) 8)) (_qc 2 7))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qk (-2)) _r13) _q10) _r0)) (_qg (_qa (_qa (_qa _q13 _r10) _q0) (_qk 1)))))))) (_qb 57 (_qb 56 (_ql (_qo (_qg _r8) (_qg (_qa _q8 (_qk (-1)))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) (_qc (-2) 11)) _r1) _r4) _r2) (_qc 4 8)) (_qc (-4) 7))) (_qg (_qa (_qa (_qa (_qa (_qa (_qc 2 11) _q1) _q4) _q2) (_qc (-4) 8)) (_qc 4 7)))))) (_qb 58 (_ql (_qo (_qg (_qa (_qk (-1)) _r15)) (_qg _q15))) (_qb 59 (_ql (_qo (_qg _r16) (_qg (_qa _q16 (_qk (-1)))))) (_ql (_qp (_qg (_qa (_qa (_qa (_qc 8 16) _r3) _r1) _q5)) (_qg (_qa (_qa (_qa (_qc (-8) 16) _q3) _q1) _r5))))))))) (_qb 70 (_qb 65 (_qb 62 (_qb 61 (_ql (_qo (_qg (_qa (_qa (_qa (_qk (-1)) _r13) _r11) _r1)) (_qg (_qa (_qa _q13 _q11) _q1)))) (_ql (_qo (_qg _r9) (_qo (_qg (_qa (_qa _q10 (_qc 2 1)) (_qk 1))) (_qg (_qa (_qa (_qa _q2 _r10) (_qc (-2) 1)) (_qk 2))))))) (_qb 63 (_ql (_qo (_qg (_qa (_qk (-2)) _r15)) (_qg (_qa _q15 (_qk 1))))) (_qb 64 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 1) (_qc (-2) 12)) (_qc 4 8)) (_qc (-4) 7)) _r13)) (_qg (_qa (_qa (_qa (_qa (_qc 2 12) (_qc (-4) 8)) (_qc 4 7)) _q13) (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 4) _r10) (_qc (-4) 12)) (_qc 8 8)) (_qc (-8) 7))) (_qg (_qa (_qa (_qa (_qa _q10 (_qc 4 12)) (_qc (-8) 8)) (_qc 8 7)) (_qk (-5))))))))) (_qb 67 (_qb 66 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-3)) (_qc 2 12)) (_qc (-4) 8)) (_qc 4 7)) _r11) (_qc (-2) 1)) _r13)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qc (-2) 12) (_qc 4 8)) (_qc (-4) 7)) _q11) (_qc 2 1)) _q13) (_qk 2))))) (_ql (_qo (_qg (_qa (_qk (-1)) _r17)) (_qg _q17)))) (_qb 68 (_ql (_qp (_qg (_qa (_qc 2 17) _r3)) (_qg (_qa (_qc (-2) 17) _q3)))) (_qb 69 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qk 1) _r10) (_qc (-2) 12)) (_qc 4 8)) (_qc (-4) 7)) _r11) (_qc (-2) 1)) _r13)) (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa _q10 (_qc 2 12)) (_qc (-4) 8)) (_qc 4 7)) _q11) (_qc 2 1)) _q13) (_qk (-2)))))) (_ql (_qo (_qg (_qa (_qa (_qk 1) _r10) _q6)) (_qg (_qa (_qa _q10 _r6) (_qk (-2)))))))))) (_qb 75 (_qb 72 (_qb 71 (_ql (_qo (_qg _r4) (_qg (_qa _q4 (_qk (-1)))))) (_qh (_qa (_qa (_qk 1) _q4) _r11))) (_qb 73 (_ql (_qo (_qg (_qa (_qa (_qa _r10 _r11) (_qc (-2) 1)) _r13)) (_qg (_qa (_qa (_qa (_qa _q10 _q11) (_qc 2 1)) _q13) (_qk (-1)))))) (_qb 74 (_ql (_qo (_qg _r18) (_qg (_qa _q18 (_qk (-1)))))) (_ql (_qp (_qg (_qa (_qc 2 18) _r4)) (_qg (_qa (_qc (-2) 18) _q4))))))) (_qb 77 (_qb 76 (_ql (_qo (_qg (_qa (_qk (-2)) _r19)) (_qg (_qa _q19 (_qk 1))))) (_ql (_qp (_qg (_qa (_qa (_qc 2 19) _r17) _r1)) (_qg (_qa (_qa (_qc (-2) 19) _q17) _q1))))) (_qb 78 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qk 1) (_qc (-2) 12)) _r11) (_qc (-4) 7)) (_qc 4 8))) (_qg (_qa (_qa (_qa (_qa (_qc 2 12) _q11) (_qc 4 7)) (_qc (-4) 8)) (_qk (-2)))))) (_qb 79 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _r6) _r15) _r4) _r2) (_qc (-4) 7)) _q9) (_qc 4 8))) (_qg (_qa (_qa (_qa (_qa (_qa (_qa _q6 _q15) _q4) _q2) (_qc 4 7)) _r9) (_qc (-4) 8))))) (_qh _q6))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x802380331c66309a4c9630881c88285028420c874484346c180e1c801c82307e1c7e347840743c72084230323858205c1028246480211c56801a801428361c38202a2c26240c801d2c1c288a006c3046288004461c341c0a145f280e184d04682c4030528015282830663c7c102e04631c26042220361c521c3e083e8047804628662822282480458044106a8011185f284d804380428041800c8040803f3026803e2810803d8002803c803b0854803a8039803880372056803680358034800b803280318030802f802e802d1404802c802b802a8029282e8028802780261c3680258024145c800a8022802020080018801f801e801c0478103c801b0c4208280c040424801980188009800580170c5680161c54243a8003346810428013801280100004800f800e800d142c04140c1c0c161c5880081c5a80078006081e241e3448080480042c302c540438800008332820241408141c06240a044e04340832180228142c2404108001184a 0x701d205984b00000b20d4129803000000001608984b0000001b46029023038b62105819bc6103006305c2320019038a6f184c258463000008024e15942d00000000060b88290000050b44198c05000008024406841100000000182988330000000002128c2300000000102b9c0700000701c419a04100000000000ca81b00000000000c8c0500000612c00d840502046b044e2ba40b00000000062b84230000000000368c050000010e56089803000008024e2da8670482a612c41a04350000000010049c55000000001829a86700000000021c8c2300000b03d20a8411000000001412a43b00000000040fb033000000001819ac3100000000000c840500000701cc01a80f000008024208b03500000612d426806d000000000420846900000000041a04350000010e5412980300000716c420b033000000001410984b000000001205980300000000000c8805000000000406841100000701cc25a80f000000000e03b859000000000419a0410000000002088c4300000c0cce03a02b000000000c25a84e00000000000d88050000000010049c5b000000000208b035000000001612a057000000000419ac1f0000000004198c050000000004199c41000000000c01a84e00000b0c4c25a84d00000701d0158435000000000c01a80f00000000120a984b0000000016089803000000001205984b0301e5180402841100000000120588340000000010049c07000000000c25a80f038b6e164c25942d0000000014129803000000000c25a84d0000000010049c2b000000000e03a02b
  (pS 1 (pC 17749 14 0x8cb90c9485961c24f7d58a5943ac2dbb748a44b0aa2ca2fa8da28e84ac2bc321770af28b28bea368be28f20cab8ca615e190bb8579409436b14b7192c2a980bb8553429286468bf70b69363270bd68232e432521658709f476e2ad4641732c6e8f633197785b76e91489615430ed2ba515069895288223da88adca420a196354429cfe57aa190e4e154e1c1363270aa685250c8d17ea20977db231cf0da906d595378db4a0c22cf56bc21d2c3fa232ac84530a13e2ccab574c364448e99389a26938644d8c9c28d43582cf4a3b5b1385385d1cd89734b53b054950e47794a3a5a989c28e84ac2bc32427309dca8cc1525e50e47794a3a5a989c2a0e4749734b53b0549786484e613b951982a4bca50d60b45a92c4e4e154e1c1363270aa70c89b19385184) (pS 33 (pS 35 (pS 36 (pC 4449 1 0x2b8224d85) (pS 39 (pS 40 (pS 26 (pS 41 (pS 10 (pS 42 (pC 5990 12 0x625b81e546258b0d0afc2d8290ed13c3a9487c4896218b2be43e3510466f35e66707e4cd9524a43b44f0ea521f1332b1a8ca61996b6f2cb13e8a208a02306c4258704c0b0007c6131761cc4b703ca8c4b161a15f85b1b2e331954859c3ab2cdc5b8ab6158c3e15b04d508dc2ec2466040c8cf2f89d4654d802ca9a666c3a449d1108c2e845982306c4258704c0b0007c6131761f30460d884b0e09817c00c0550a8f2f32250539a7d80b2792608f8515312eff4f33afe4e258750e325e28c3e1574e336c691d20434c2730b80342bf0b61c56) (pS 42 (pC 5734 7 0x312dc0f3464b161a15f85b02a625dfe9e675fc9c961c342bf0b614028c782903c90450270b7ab5c0e384312c382b3659b00595f70825870514e5b0008b6c3d283785709927444230ba0176404643091890514ce336c891cd309cc2e070dab04) (pC 14182 13 0x312dc0f2a312c586857e16c1487689e1d4a43e244b10c595f21f1a8823379af33383f266ca92521da27875290f899958d46530ccb5b796589f4510450625b81e546258b391ef94a3c5007138508c1b10961c840b0007c6131761f30d78a20f855d5532c045b61314c2a47018e47be528f1401c4e16f56b81c708612c3ad6c6cda50b2875659b8b5d292cd8e654d9d5148546358b48aa07207d253785d493a221185d1aa11b85d89a8ad85630f851af1441f0abaaa65808b6c26298548e1b06441085a3350148c33e1c24b0e11836212c390816000f8c262ec3e60c2a625dfe9e675fc9c4b0e29fc1d8d5a97346ce6e52545f23ba64f5d38cdb1a47486984e6170047011836212c390b466bc9ac05230cd0125872102f80180aa151e58615312eff4f33afe4e25876028e6028dcc6668a35e2883e1432e9c66d8d239a613985c090238cc89406857e16c56))) (pS 10 (pC 5905 1 0x1542869b87) (pS 10 (pC 10086 11 0xb28ad230f85a12d90f2a312c58632155da8ffb3d9e72488ee7d958963d278a3c832ae314c2d096c879518962c31e312d191e546258b3c8339b467da006415312a102850edd4a270a258862caf90f8d4428edc6632b77a2ec292eeb0bd97198caa42ce1d5966e2d540e40fa4a6f0ba911af553600b2bee46c32555769258b48aa028d8cde15765b400045b61397c2a47093a221185d1aa11b85d829ec856c20fc23e2453d90ad840c248fe69ebdd90144c67863e8ef2cf3014730146e6333450542a80909616a3884e2d41af1441f0a18c85519bc2a470dab040d0afc2d8) (pS 10 (pC 18022 10 0x2ca2b48c3e1684b643cd192c5987695c1220a989501a15f85b01ad67f20c63b0b60502f641a8986e151043584ab0a907422b0a78c4b46479a3258b0d0afc2d830ed2b824415312a2c0a72b1a8debc1e150436127c9b02817b20d44c370a6b095615222087814561a0c2d404ecd5c0c8e563389c2b8cf65b22668c962cc3b4ae091054c4a80d0afc2d804ecd5817b20d44e370a10c09d86830a91154) (pC 18278 15 0x2a5282227ac9b7724096185986234d8abec87bf3e5e6535194963e9ba53d3edc4455f5b5d348ce16258be8aa599fdebfcc454eb6d3d500d665258b741a15f85b0a293552ae7621252e1c9233858962e9301e8d8e17904f11621585a12d90f2a312c5860d0afc2d80913cc8908e144b10c595f21f1a8820b35e667b74e3852cb090913cc8908e144b10c595f21f1a8822814cc54e59f6e64ec87154866f4dc8ef3c7322c42b0a124241d16a2878c3e2765c6632a90b3875659b8b44aa07207d253785d493a221185d1456c2b187c2b6d508dc2ec0c107322c42b0a124241d16a2878c3e242644917c67c84a1e1cac2e3b547a6883280d0afc2d80902f65071e394461780e6458856146bc5107c286715bc4588561684b643ca8c4b1618342bf0b60da29857923a9c4e1420b35e66456837d939225c17259b4530af2475389c284503991621585214ae172b20961cca9b0059534ccd8749d1108c2e8cdc325e6ca8094a616854e5d28884b87222466a3292c5a85d38cdb1a47086984e617006857e16c380d59214))))) (pC 4449 1 0xd2a625185)) (pC 18278 10 0x1a3d3546a2a6e1ea5a6d1240859b8763eb774946525870c5167d069207c2d6ee928ca4b0e187422b0a78a607746785292c39e29e642bdf9250f8560d0a5cddb296861c7deedb0602071cb4627e7aaddd9f5f84292c3faaddd25194961c3141542869b87285303bb8e14a4b0e50c9b52ed90b430c8c5a449a9108c2f8)) (pC 5478 2 0x1566fa4b02a58724eab128c2fe)) (pC 6263 4 0x4f5c2f1e3284b0f04cc454de12aea108f4c54c9b61c0a82c3921264aec681858280))) (pC 5393 1 0x14091f325296587)) (pS 2 (pS 35 (pS 3 (pC 18262 10 0x15bba4a3292c3e850a1dba949c2896218b37c8f8d444311c092b8a2587a426ec6cda4d4c19b9162d6b6366d285943ab2cdc5a25d292cd8e654d9d5148d61d22a81c81f495bc2ea49d111185d1aa1370bb13515b0ac63e146bc510f855d5532c0676e4c82a470dab34) (pC 22647 16 0x4f5c2f1e3284b0f04cc454de12aea108f4d67d069203e153b47b3b63419bcd82ea49370f04cc454de12aea108f4ed13016eebc93043e153850742158514c2cd15da9be92b8c333dfb114848b2896187e174358c37f18ac331d33405371162e5a09988a9bc255d4211e98203f31709d628da6926e1d3a2b5421b856c4098b35714470acde28459db92a0a6828874ecb8db1284e145286a3bca918666089c28a0f568c8f64204e14146319a00d4822809c2aa3884e2aa0f18634ee3444a13852424c95d8d030b0500fa291c0c94a946c258b24c97d8ca30b10618d3b8d11284e1490579c32480f8559f41a480f8530c69dc68894270a494a7b6291a76559a1c2271368980b775d298470a283a10ac28a5b63b1371c145435ce66c3db6a80c70f8f722423e250518be2610153635fb118931430ea8e2138aa8080fcc5c2758a369a49b878a1256ec9203e17c41508a412c29a02a6c6bf6231263361d51c42715519b5421b856c3213b8d75284e1490510e9d971b62509c28a5294d47795230cce11385141ead191ec8409c2828c633401a904501385547109c5541e4e5022)) (pC 5393 1 0x14091f325296587)) (pC 18551 17 0xa048f99294a25877d148e064a54a3612c589eb85e3c650961c54c9b61c0a88c3c00ab37d25814258724eab114615f938909325f6328c2c40ae0889b0a902bce192407c2acfa08d90cf0a1322e9f8cacf08ac4da2616f1da4a66c9b8b49a9104615e05074215851460d1ec50ea2ad7338a30ec18ec48058f2853e15f050271b80c24b0ac48a6023b8514214adb41c81825873a1e214ac641c81825871ebdc6e06a8dbbcd3ed0a128f553d26a44118578281256ec9203e1424f7d58a59426b0b6edd22904b0a28b28bea368a3a10ac28f0c84770a3c28b28bea368be28f20cab8c2985420ce6c59f6032094c4940f0c84770a3c281286d6296e30961453011dc28a56b68f64204e141754411123681192984e241754418d996d021b2a4942a3884e2aa1d685250c8d14f8d198da79bc6518537b134d2aea4c28c39bd89a6a0d4ceb26b4a472849a9104615e26891394284b643c94612c5d0a9cba5110970e4448cca328962ca03425f85580646))))
  h (by decide +kernel)
theorem row {a q o k p v r i l j w c aa bb yy:ℤ}
    (site:LowSite75 a k p v r i l j) (strong:Strong75 a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (credit:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (pa:aa%2=0) (pb:bb%2=0) (py:yy%2=0) (pw:(k+r-p)%8=0) :
    0≤11*a+16*v+4*r-32*i+82*l-25*(a%2):=by
 unfold LowSite75 at site
 unfold Strong75 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0 : 0 ≤ o+(2)*r+(-v)+k ∨ 0 ≤ o+(2)*r+(-q)+(-2)*p+(2)*k := by clear * - u2;omega
 have f1 : 0 ≤ (-(a%2)) ∨ 0 ≤ (a%2)+(-1) := by clear * - ii;omega
 have f2 : 0 ≤ v+(-k)+(-o)+(-2)*r ∨ 0 ≤ v+k+(-q)+(-2)*p := by clear * - u1;omega
 have f3 : 0 ≤ (-l) ∨ 0 ≤ l+(-1) := by clear * - ii;omega
 have f4 : 0 ≤ j := by clear * - jj;omega
 have f5 : 0 ≤ l+(-i) := by clear * - il;omega
 have f6 : 0 ≤ (2)*v+(8)*l+a+(-i)+(-8)*j := by clear * - ch;omega
 have f7 : 0 ≤ a+(-(a%2))+(2)*l+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f8 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - a0;omega
 have f9 : 0 ≤ (-1)+(-11)*a+(-16)*v+(-4)*r+(32)*i+(-82)*l+(25)*(a%2) := by clear * - bad;omega
 have f10 : 0 ≤ (-i) ∨ 0 ≤ (-a) ∨ 0 ≤ a+(-2) ∨ 0 ≤ (-5)+(-v) ∨ 0 ≤ v+(3) ∨ 0 ≤ r := by clear * - reg ii;omega
 have f11 : 0 ≤ k+(2)*l := by clear * - kl;omega
 have f12 : 0 ≤ o := by clear * - ho;omega
 have f13 : 0 ≤ (2)*o+(2)+(-a) := by clear * - size;omega
 have f14 : 0 ≤ k+(4)+(-2)*(max 0 (-(a+2*r))) := by clear * - kr;omega
 have f15 : 0 ≤ (-i) ∨ 0 ≤ v+(4) ∨ 0 ≤ v+(max 0 (-(a+2*r)))+(2) := by clear * - fr ii;omega
 have f16 : 0 ≤ a := by clear * - a0;omega
 have f17 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - v3;omega
 have f18 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - a0;omega
 have f19 : 0 ≤ (-2)*(v/2)+(-(max 0 (-(a+2*r))))+(-4)*l+(4)*j ∨ 0 ≤ (2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+(-4)*j+(-1) := by clear * - ii;omega
 have f20 : 0 ≤ q+v+(-2)*k ∨ 0 ≤ q+v+(-k)+(-2)*a+(-4)*r := by clear * - v1;omega
 have f21 : 0 ≤ (1)+(-l)+(-j) := by clear * - ll jj lj;omega
 have f22 : 0 ≤ p+(3)*l := by clear * - pl;omega
 have f23 : 0 ≤ (2)*q+(-a)+(a%2) := by clear * - qq;omega
 have f24 : 0 ≤ (max 0 (-(a+2*r))) := by clear * - a0;omega
 have f25 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f26 : 0 ≤ (1)+(-3)*(v/2)+r+(6)*j+(-6)*l ∨ 0 ≤ (3)*(v/2)+(-r)+(-6)*j+(6)*l+(-2) := by clear * - ii;omega
 have f27 : 0 ≤ (1)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l ∨ 0 ≤ a+(4)*(v/2)+(-8)*j+(8)*l+(-2) := by clear * - ii;omega
 have f28 : 0 ≤ (-3)*(v/2)+r+(6)*j+(-6)*l ∨ 0 ≤ (3)*(v/2)+(-r)+(-6)*j+(6)*l+(-1) := by clear * - ii;omega
 have f29 : 0 ≤ (-i) ∨ 0 ≤ i+(-1) := by clear * - ii;omega
 have f30 : 0 ≤ q := by clear * - hq;omega
 have f31 : 0 ≤ (-1)+(-v)+(-4)*l+(-a)+i+(4)*j ∨ 0 ≤ v+(4)*l+a+(-i)+(-4)*j := by clear * - ii;omega
 have f32 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - v0;omega
 have f33 : 0 ≤ (2)*k+(-q)+(-v) ∨ 0 ≤ k+(-2)*a+(-4)*r := by clear * - v2;omega
 have f34 : 0 ≤ q+(2)*p+(-k)+(-v) ∨ 0 ≤ q+(2)*p+(-2)*k+(-o)+(-2)*r := by clear * - u3;omega
 have f35 : 0 ≤ (3)+(-3)*(v/2)+r+(6)*j+(-6)*l ∨ 0 ≤ (3)*(v/2)+(-r)+(-6)*j+(6)*l+(-4) := by clear * - ii;omega
 have f36 : 0 ≤ (-1)+(-(a/2)) ∨ 0 ≤ (a/2) := by clear * - ii;omega
 have f37 : 0 ≤ (1)+(-(a%2)) := by clear * - a0;omega
 have f38 : (0 ≤ (a%2)+(2)*(a/2)+(-a) ∧ 0 ≤ (-(a%2))+(-2)*(a/2)+a) := by clear * - a0;omega
 have f39 : 0 ≤ (2)+(-3)*(v/2)+r+(6)*j+(-6)*l ∨ 0 ≤ (3)*(v/2)+(-r)+(-6)*j+(6)*l+(-3) := by clear * - ii;omega
 have f40 : 0 ≤ (3)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l ∨ 0 ≤ a+(4)*(v/2)+(-8)*j+(8)*l+(-4) := by clear * - ii;omega
 have f41 : 0 ≤ (-(v/2))+(-2)*l+(2)*j ∨ 0 ≤ (v/2)+(2)*l+(-2)*j+(-1) := by clear * - ii;omega
 have f42 : 0 ≤ (-l) ∨ 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ v+(max 0 (-(a+2*r)))+(3) := by clear * - fl ll;omega
 have f43 : 0 ≤ (-j) ∨ 0 ≤ k+(-4)+(3)*l := by clear * - credit;omega
 have f44 : 0 ≤ (-1)+(-(p/2))+(-2)*l ∨ 0 ≤ (p/2)+(2)*l := by clear * - ii;omega
 have f45 : 0 ≤ l := by clear * - ll;omega
 have f46 : 0 ≤ p+(-4)*j+(3)*l := by clear * - pj;omega
 have f47 : (0 ≤ (a%2)+(2)*(p/2)+(-p) ∧ 0 ≤ (-(a%2))+(-2)*(p/2)+p) := by clear * - ap;omega
 have f48 : 0 ≤ (-1)+(2)*(v/2)+(-4)*j+(4)*l+(-(r/2)) ∨ 0 ≤ (-2)*(v/2)+(4)*j+(-4)*l+(r/2) := by clear * - ii;omega
 have f49 : (0 ≤ (a%2)+(2)*(r/2)+(-r) ∧ 0 ≤ (-(a%2))+(-2)*(r/2)+r) := by clear * - ap rp;omega
 have f50 : 0 ≤ i := by clear * - ii;omega
 have f51 : 0 ≤ (2)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l ∨ 0 ≤ a+(4)*(v/2)+(-8)*j+(8)*l+(-3) := by clear * - ii;omega
 have f52 : 0 ≤ (-1)+(-(a/2))+(-2)*(max 0 (-(a+2*r)))+(-r)+(-v)+(4)*j+(-4)*l ∨ 0 ≤ (a/2)+(2)*(max 0 (-(a+2*r)))+r+v+(-4)*j+(4)*l := by clear * - ii;omega
 have f53 : 0 ≤ (-1)+(-(v/2))+(-(max 0 (-(a+2*r))))+(-r)+(-q)+(2)*j+(-2)*l ∨ 0 ≤ (v/2)+(max 0 (-(a+2*r)))+r+q+(-2)*j+(2)*l := by clear * - ii;omega
 have f54 : 0 ≤ (-2)+(-(a/2))+a+(-o) ∨ 0 ≤ (a/2)+(-a)+o+(1) := by clear * - ii;omega
 have f55 : 0 ≤ (-j) ∨ 0 ≤ j+(-1) := by clear * - ii;omega
 have f56 : 0 ≤ (-1)+(-2)*(max 0 (-(a+2*r)))+(-r)+(-q)+(-v)+(4)*j+(-4)*l ∨ 0 ≤ (2)*(max 0 (-(a+2*r)))+r+q+v+(-4)*j+(4)*l := by clear * - ii;omega
 have f57 : 0 ≤ (-1)+(-(r/2)) ∨ 0 ≤ (r/2) := by clear * - ii;omega
 have f58 : 0 ≤ (-((k+r-p)/8)) ∨ 0 ≤ ((k+r-p)/8)+(-1) := by clear * - ii;omega
 have f59 : (0 ≤ (8)*((k+r-p)/8)+(-k)+(-r)+p ∧ 0 ≤ (-8)*((k+r-p)/8)+k+r+(-p)) := by clear * - pw;omega
 have f60 : 0 ≤ (-1)+(-(a/2))+(-(max 0 (-(a+2*r))))+(-r) ∨ 0 ≤ (a/2)+(max 0 (-(a+2*r)))+r := by clear * - ii;omega
 have f61 : 0 ≤ (-i) ∨ 0 ≤ a+(2)*r+(1) ∨ 0 ≤ v+(-a)+(-2)*r+(2) := by clear * - ng ii;omega
 have f62 : 0 ≤ (-2)+(-(r/2)) ∨ 0 ≤ (r/2)+(1) := by clear * - ii;omega
 have f63 : 0 ≤ (1)+(-2)*(v/2)+(4)*j+(-4)*l+(-(a/2)) ∨ 0 ≤ (2)*(v/2)+(-4)*j+(4)*l+(a/2)+(-2) := by clear * - ii;omega
 have f64 : 0 ≤ (4)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l ∨ 0 ≤ a+(4)*(v/2)+(-8)*j+(8)*l+(-5) := by clear * - ii;omega
 have f65 : 0 ≤ (-3)+(2)*(v/2)+(-4)*j+(4)*l+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2)) ∨ 0 ≤ (-2)*(v/2)+(4)*j+(-4)*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(2) := by clear * - ii;omega
 have f66 : 0 ≤ (-1)+(-c) ∨ 0 ≤ c := by clear * - ii;omega
 have f67 : (0 ≤ (2)*c+(-k) ∧ 0 ≤ (-2)*c+k) := by clear * - ck;omega
 have f68 : 0 ≤ (1)+(-a)+(-2)*(v/2)+(4)*j+(-4)*l+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2)) ∨ 0 ≤ a+(2)*(v/2)+(-4)*j+(4)*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-2) := by clear * - ii;omega
 have f69 : 0 ≤ (1)+(-a)+(a%2) ∨ 0 ≤ a+(-(a%2))+(-2) := by clear * - ii;omega
 have f70 : 0 ≤ (-q) ∨ 0 ≤ q+(-1) := by clear * - ii;omega
 have f71 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - fq;omega
 have f72 : 0 ≤ (-a)+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2)) ∨ 0 ≤ a+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-1) := by clear * - ii;omega
 have f73 : 0 ≤ (-(q/2)) ∨ 0 ≤ (q/2)+(-1) := by clear * - ii;omega
 have f74 : (0 ≤ (2)*(q/2)+(-q) ∧ 0 ≤ (-2)*(q/2)+q) := by clear * - qo;omega
 have f75 : 0 ≤ (-2)+(-((c+r)/2)) ∨ 0 ≤ ((c+r)/2)+(1) := by clear * - ii;omega
 have f76 : (0 ≤ (2)*((c+r)/2)+(-c)+(-r) ∧ 0 ≤ (-2)*((c+r)/2)+c+r) := by clear * - cs;omega
 have f77 : 0 ≤ (1)+(-2)*(v/2)+(-(max 0 (-(a+2*r))))+(-4)*l+(4)*j ∨ 0 ≤ (2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+(-4)*j+(-2) := by clear * - ii;omega
 have f78 : 0 ≤ (-1)+(-(a%2))+(-(r/2))+(-q)+(-v)+(-4)*l+i+(4)*j ∨ 0 ≤ (a%2)+(r/2)+q+v+(4)*l+(-i)+(-4)*j := by clear * - ii;omega
 have f79 : 0 ≤ (a%2) := by clear * - a0;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf o) (.leaf r)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf q)))) (.branch 7 (.branch 6 (.leaf p) (.leaf (a%2))) (.branch 8 (.leaf l) (.branch 9 (.leaf j) (.leaf i))))) (.branch 15 (.branch 12 (.branch 11 (.leaf a) (.leaf (max 0 (-(a+2*r))))) (.branch 13 (.leaf (v/2)) (.branch 14 (.leaf (a/2)) (.leaf (p/2))))) (.branch 17 (.branch 16 (.leaf (r/2)) (.leaf ((k+r-p)/8))) (.branch 18 (.leaf c) (.branch 19 (.leaf (q/2)) (.leaf ((c+r)/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,⟨f13,f14⟩⟩⟩,⟨⟨f15,f16⟩,⟨f17,⟨f18,f19⟩⟩⟩⟩⟩,⟨⟨⟨⟨f20,f21⟩,⟨f22,⟨f23,f24⟩⟩⟩,⟨⟨f25,f26⟩,⟨f27,⟨f28,f29⟩⟩⟩⟩,⟨⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨f42,⟨f43,f44⟩⟩⟩,⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,f76⟩,⟨f77,⟨f78,f79⟩⟩⟩⟩⟩⟩⟩
end Local77D

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
private theorem abRoot77 (d:Data) {g D c w:E}
    (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k) (ws:w^2=d.R/d.T)
    (ar:rationalDerivative (d.a*d.R)=0)
    (cr:rationalDerivative (c*d.R)=0) (dd:rationalDerivative D=0)
    (dw:rationalDerivative w=0):
    ∃ A B Y₀:E, A≠0 ∧ B≠0 ∧ Y₀≠0 ∧
      A^2=(g*(d.a*d.R))/d.o ∧ B^2=(c*d.R)/(d.R^2*d.o) ∧ Y₀^2=D/d.o ∧
      rationalDerivative B=rationalDerivative Y₀+rationalDerivative A:=by
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dn:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←eq,z,zero_pow (by decide)]
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[←ws,z,zero_pow (by decide)]
 have rr:=mul_ne_zero (pow_ne_zero 2 d.rn) d.onz
 obtain ⟨A,aa⟩:=(uh9 (g*(d.a*d.R)/d.o)).mp (by
  rw[uv7 _ _ d.onz,ugO,gd,ar,d.od];ring)
 obtain ⟨B,bb⟩:=(uh9 (c*d.R/(d.R^2*d.o))).mp (by
  rw[uv7 _ _ rr,ugO (d.R^2),cr,uhJ,d.od];ring)
 obtain ⟨Y₀,yy⟩:=(uh9 (D/d.o)).mp (by rw[uv7 _ _ d.onz,dd,d.od];ring)
 have an:A≠0:=by intro z;apply div_ne_zero (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz;rw[aa,z,zero_pow (by decide)]
 have bn:B≠0:=by intro z;apply div_ne_zero (mul_ne_zero cn d.rn) rr;rw[bb,z,zero_pow (by decide)]
 have yn:Y₀≠0:=by intro z;apply div_ne_zero dn d.onz;rw[yy,z,zero_pow (by decide)]
 refine ⟨A,B,Y₀,an,bn,yn,aa.symm,bb.symm,yy.symm,?_⟩
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply sqeq
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have yq:Y₀^4=d.Q/d.o:=by
  rw[show 4=2*2 by rfl,pow_mul,←yy,div_pow,eq]
  field_simp [d.onz]
 have beq:B=Y₀+Y₀^2/w+A:=by
  apply sqeq
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,←pow_mul,show 2*2=4 by rfl,yq,←yy,←aa,←bb,ck,ws]
  field_simp [d.onz,d.tn,d.rn]
  ring_nf
  simp only [CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero]
 rw[beq,ufR,ufR,uv7 _ _ wn,uhJ,dw]
 ring

private theorem abOrders77 (d:Data) {g D c A B Y₀:E}
    (gl:g^2=d.lam) (eq:D^2=d.Q*d.o) (cs:c^2=d.k)
    (an:A≠0) (bn:B≠0) (yn:Y₀≠0)
    (aa:A^2=(g*(d.a*d.R))/d.o) (bb:B^2=(c*d.R)/(d.R^2*d.o)) (yy:Y₀^2=D/d.o) (x:L) :
    2*atX x A=atX x d.a+atX x d.R-atX x d.o ∧
    4*atX x B=atX x d.k-2*atX x d.R-2*atX x d.o ∧
    4*atX x Y₀=atX x d.Q-atX x d.o:=by
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dn:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←eq,z,zero_pow (by decide)]
 have l:=congrArg (atX x) gl
 have ck:=congrArg (atX x) cs
 have de:=congrArg (atX x) eq
 have a0:=congrArg (atX x) aa
 have b0:=congrArg (atX x) bb
 have y0:=congrArg (atX x) yy
 rw[zlp x gn,show atX x d.lam=0 from d.lo x] at l
 rw[zlp x cn] at ck
 rw[zlp x dn,zln x d.qn d.onz] at de
 rw[zlp x an,zlq x (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz,
    zln x gn (mul_ne_zero d.an d.rn),zln x d.an d.rn] at a0
 rw[zlp x bn,zlq x (mul_ne_zero cn d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    zln x cn d.rn,zln x (pow_ne_zero 2 d.rn) d.onz,zlp x d.rn] at b0
 rw[zlp x yn,zlq x dn d.onz] at y0
 norm_num only [Nat.cast_ofNat] at l ck de a0 b0 y0
 exact ⟨by omega,by omega,by omega⟩

private theorem abMin77 {A B Y₀:E} (bn:B≠0) (yn:Y₀≠0)
    (link:rationalDerivative B=rationalDerivative Y₀+rationalDerivative A)
    (ad:rationalDerivative A≠0) (x:L) :
    min (atX x B-atX x B%2) (atX x Y₀-atX x Y₀%2)≤atX x (rationalDerivative A):=by
 have eq:rationalDerivative A=rationalDerivative B+rationalDerivative Y₀:=by
  rw[link,add_comm (rationalDerivative Y₀),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases b0:rationalDerivative B=0
 ·rw[b0,zero_add] at eq
  rw[eq]
  exact (min_le_right _ _).trans (zls x yn (eq ▸ ad))
 by_cases y0:rationalDerivative Y₀=0
 ·rw[y0,add_zero] at eq
  rw[eq]
  exact (min_le_left _ _).trans (zls x bn b0)
 exact (min_le_min (zls x bn b0) (zls x yn y0)).trans (zlK x ad eq)

theorem wUpper77 (d:Data) {H w:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0) (ws:w^4=d.R/d.T) (wd:rationalDerivative w≠0):
    16*spatialDegree (rationalDerivative w) ≤
    max (spatialDegree H-spatialDegree d.a-6291456-4*spatialDegree d.T) 31:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 5 (by decide)
 change l.natDegree<32 at ls
 change Ndom=l+g^32 at de
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*((w^16+M)*d.T^4):=by
  rw[norm,show 16=4*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^16+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(planeMap g)^2
 have hd:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[←hd,z,umm])
 have eq:h^16=w^16+M+planeMap l:=by
  have eq1:M=planeMap l+(planeMap g)^32:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 16=(2:ℕ)^4 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  linear_combination -planeMap l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^16+M+planeMap l≠0 by rw[←eq];exact pow_ne_zero _ hz)
 rw[←eq,udA hz,spatialDegree_algebraMap] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega


private theorem abSum77 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
    (cap:∀i,D.k i≤3) (out:E) (yn:out≠0) (ca co ck cp cv cr cl ci cj cz ce:ℤ)
    (row:∀x:L,0≤ca*atX x d.a+co*atX x d.o+ck*atX x d.k+cp*atX x d.P+cv*atX x d.V+
      cr*atX x d.R+cl*ucY D x+ci*uem D x+cj*uk3 D x+cz*(atX x d.a%2)+ce*atX x out) (cl0:0≤cl) :
    0≤ca*spatialDegree d.a+co*spatialDegree d.o+ck*spatialDegree d.k+cp*spatialDegree d.P+cv*spatialDegree d.V+
      cr*spatialDegree d.R+cl*((D.n0+D.n1:ℕ):ℤ)+ci*D.n1+cj*D.n3+cz*(uby.denominator (D.gj 2)).natDegree+ce*spatialDegree out:=by
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext out)∪
      (support (ext d.a)∪support (ext d.o))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd: (∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have se:=ujZ _ yn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>row x)
 simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se,so] at ch
 have ml:=mul_le_mul_of_nonneg_left ol cl0
 linarith only[ch,ml]
def ExtraF77 (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤7*a+2*p+13*v+3*r-12*i+66*l-60*j-12*z ∨
 0≤-14*a+16*k+49*v-30*r-8*i+227*l-150*j-15*z ∨
 0≤3*a-4*k+8*p+v+17*l+4*o-5*j+max (t+4*ε-a-2097156-4*T) 31 ∨
 0≤11*a+16*v+4*r-32*i+82*l-25*z
private theorem trA77 (a o k p v r l i j e:ℤ) (h:0≤2*p+13*v-4*r-12*i+66*l-60*j-12*(a%2)+7*o+14*e) :
 0≤0*a+7*o+0*k+2*p+13*v+(-4)*r+66*l+(-12)*i+(-60)*j+(-12)*(a%2)+14*e:=by omega
private theorem trB77 (a o k p v r l i j e:ℤ) (h:0≤-14*a+49*v+2*r-8*i+227*l-150*j-15*(a%2)+32*o+64*e) :
 0≤(-14)*a+32*o+0*k+0*p+49*v+2*r+227*l+(-8)*i+(-150)*j+(-15)*(a%2)+64*e:=by omega
private theorem trW79 {a o k p v r l i j e w q bb yy:ℤ}
 (dr:w-w%2≤e) (eq:4*w=k+r-p) (h:0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8))
 (site:LowSite75 a k p v r i l j) (ho:0≤o) (size:a≤2*o+2)
 (credit:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
 (be:4*bb=k-2*r-2*o) (ye:4*yy=q-o) (pb:bb%2=0) (py:yy%2=0)
 (v1:min k (2*a+4*r)≤q+(v-k)) (v3:min (q+(v-k)) k≤2*a+4*r) :
 0≤3*a+4*o+(-4)*k+8*p+1*v+0*r+17*l+0*i+(-5)*j+0*(a%2)+16*e:=by
 rcases credit with j0|⟨j1,hk,hp,_⟩
 ·clear * - dr eq h j0
  omega
 unfold LowSite75 at site
 dsimp only at site
 obtain ⟨a0,_,_,_,_,_,ii,_,_,lj,_,ch,fj,_⟩:=site
 have ll:l=0:=by clear * - j1 lj;omega
 have base:4≤p:=by clear * - hp ll;omega
 have low:4*r-4*p+4*k-16≤16*e:=by clear * - dr eq;omega
 by_contra! neg
 have tight:3*a+4*p+v+4*o+4*r-16<5:=by clear * - low ll j1 neg;omega
 have ar:0≤3*a+4*r:=by clear * - fj ll;omega
 have av:8≤2*v+a:=by clear * - ii ch ll j1;omega
 have small:a≤2:=by clear * - size base tight ar av;omega
 have zero:a=0 ∧ o=0 ∧ r=0 ∧ v=4:=by
  clear * - a0 ho base tight av small ar
  have casesA:a=0 ∨ a=1 ∨ a=2:=by omega
  rcases casesA with rfl|rfl|rfl <;> omega
 have step:q+4=k:=by clear * - hk ll zero v1 v3;omega
 clear * - step be ye pb py zero
 omega
private theorem trD77 (a o k p v r l i j e:ℤ) (h:0≤11*a+16*v+4*r-32*i+82*l-25*(a%2)) :
 0≤11*a+0*o+0*k+0*p+16*v+4*r+82*l+(-32)*i+0*j+(-25)*(a%2)+0*e:=by omega
private theorem next77 (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i≤3)
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (qd:rationalDerivative d.Q=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
 {H:E} (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H≤t+4194300+4*ε)
    (ad:d.a=planeMap (D.gj 2))
 {c e w:E} (hc:d.k=c^2) (he:d.Q*d.o=e^2) (hw:d.R/d.T=w^2)
 (wn:w≠0) (arn:rationalDerivative (d.a*d.R)=0) (link:rationalDerivative (c*d.R)=0)
 (dn0:rationalDerivative e=0) (wd:rationalDerivative w=0)
 (site:∀x:L,LowSite75 (atX x d.a) (atX x d.k) (atX x d.P) (atX x d.V)
    (atX x d.R) (uem D x) (ucY D x) (uk3 D x))
 (ck:∀x:L,2*atX x c=atX x d.k)
 (cs:∀x:L,(atX x c+atX x d.R)%2=0)
 (we:∀x:L,2*atX x w=atX x d.R+atX x d.k-atX x d.P):
    ExtraF77 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V)
       (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
       (spatialDegree d.T) t ε:=by
 obtain ⟨A,B,Y₀,an,bn,yn,aa,bb,yy,db⟩:=d.abRoot77 gl gd he.symm hc.symm hw.symm arn link dn0 wd
 have orders:=d.abOrders77 gl he.symm hc.symm an bn yn aa bb yy
 have dw (x:L):atX x w%2=0:=even70 x wn wd
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 unfold ExtraF77
 by_cases da:rationalDerivative A≠0
 ·left
  have dl:=ujh A da
  have de:=congrArg spatialDegree aa
  have ge:=congrArg spatialDegree gl
  rw[udA gn,d.ld] at ge
  rw[udA an,ufz (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz,uc8 gn (mul_ne_zero d.an d.rn),uc8 d.an d.rn] at de
  have ch:=d.abSum77 D ad cap (rationalDerivative A) da 0 7 0 2 13 (-4) 66 (-12) (-60) (-12) 14 (fun x=>by
   have ss:=sites x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77A.row (atX x d.a) (atX x d.Q) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (uem D x) (ucY D x) (uk3 D x) (atX x w) (atX x c) (atX x A) (atX x B) (atX x Y₀) (atX x (rationalDerivative A)) (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
      (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
      (ck x) (cs x) (we x) (dw x) ss.qord ss.neg aEq bEq yEq (zls x an da) (abMin77 bn yn db da x)
   exact trA77 (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (ucY D x) (uem D x) (uk3 D x) (atX x (rationalDerivative A)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at de ge
  clear * - de ge dl ch
  omega
 right
 have da0:=not_ne_iff.mp da
 have pa (x:L):atX x A%2=0:=even70 x an da0
 rw[da0,add_zero] at db
 by_cases dn:rationalDerivative B≠0
 ·left
  have dl:=ujh B dn
  have de:=congrArg spatialDegree bb
  have ge:=congrArg spatialDegree hc
  rw[udA cn] at ge
  rw[udA bn,ufz (mul_ne_zero cn d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    uc8 cn d.rn,uc8 (pow_ne_zero 2 d.rn) d.onz,udA d.rn] at de
  have dy:rationalDerivative Y₀≠0:=by rw[←db];exact dn
  have ch:=d.abSum77 D ad cap (rationalDerivative B) dn (-14) 32 0 0 49 2 227 (-8) (-150) (-15) 64 (fun x=>by
   have ss:=sites x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77B.row (atX x d.a) (atX x d.Q) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (uem D x) (ucY D x) (uk3 D x) (atX x w) (atX x c) (atX x A) (atX x B) (atX x Y₀) (atX x (rationalDerivative B)) (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
      (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
      (ck x) (cs x) (we x) (dw x) ss.qord ss.neg aEq bEq yEq (pa x) (zls x bn dn) (by rw[db];exact zls x yn dy)
   exact trB77 (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (ucY D x) (uem D x) (uk3 D x) (atX x (rationalDerivative B)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at de ge
  clear * - de ge dl ch
  omega
 right
 have db0:=not_ne_iff.mp dn
 have pb (x:L):atX x B%2=0:=even70 x bn db0
 have py (x:L):atX x Y₀%2=0:=even70 x yn (db.symm.trans db0)
 obtain ⟨W,ws⟩:=(uh9 w).mp wd
 have wn':W≠0:=by intro z;apply wn;rw[ws,z,zero_pow (by decide)]
 have wo (x:L):4*atX x W=atX x d.k+atX x d.R-atX x d.P:=by
  have w1:=congrArg (atX x) ws
  rw[zlp x wn'] at w1
  norm_num only [Nat.cast_ofNat] at w1
  have w2:=we x
  clear * - w1 w2
  omega
 by_cases df:rationalDerivative W≠0
 ·left
  have w4:W^4=d.R/d.T:=by rw[hw,ws];exact pow_mul W 2 2
  have hi:=d.wUpper77 norm hn w4 df
  have ch:=d.abSum77 D ad cap (rationalDerivative W) df 3 4 (-4) 8 1 0 17 0 (-5) 0 16 (fun x=>by
   have ss:=sites x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77W.row (atX x d.a) (atX x d.Q) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (uem D x) (ucY D x) (uk3 D x) (atX x w) (atX x c) (atX x A) (atX x B) (atX x Y₀) (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
      (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
      (ck x) (cs x) (we x) (dw x) ss.qord ss.neg aEq bEq yEq (pa x) (pb x) (py x)
   exact trW79 (zls x wn' df) (wo x) h (site x) ss.ho ss.keep71 (credits x) bEq yEq (pb x) (py x) v1 v3) (by decide)
  clear * - hd hi ch
  omega
 right
 have wd0:=not_ne_iff.mp df
 have pw (x:L):(atX x d.k+atX x d.R-atX x d.P)%8=0:=by
  rw[←wo]
  have ww:atX x W%2=0:=even70 x wn' wd0
  clear * - ww
  omega
 have ch:=d.abSum77 D ad cap W wn' 11 0 0 0 16 4 82 (-32) 0 (-25) 0 (fun x=>by
  have ss:=sites x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
  obtain ⟨aEq,bEq,yEq⟩:=orders x
  have h:=@Local77D.row (atX x d.a) (atX x d.Q) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (uem D x) (ucY D x) (uk3 D x) (atX x w) (atX x c) (atX x A) (atX x B) (atX x Y₀) (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
     (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
     (ck x) (cs x) (we x) (dw x) ss.qord ss.neg aEq bEq yEq (pa x) (pb x) (py x) (pw x)
  exact trD77 (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (ucY D x) (uem D x) (uk3 D x) (atX x W) h) (by decide)
 clear * - ch
 omega

private lemma s1_local {a o k p v r i l j q:ℤ} (s:LowSite75 a k p v r i l j)
  (ho:0≤o) (hq:0≤q)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k)
  (v1:min k (2*a+4*r)≤q+(v-k)):
  0≤2*a-5*(a%2)+v+r+8*l-2*i:=by
 obtain ⟨ha,ht,hk,ek,ev,ll,hi,il,jj,_,_,hv,fj,vl,reg,neg,_,ap,rp⟩:=s
 have j0:0≤j:=by clear * - jj;omega
 have ar:(a+r)%2=0:=by clear * - ap rp;omega
 have h1:0≤2*a+v+r+8*l-2*i:=by clear * - ha hv fj vl ll il j0;omega
 by_cases ha1:a%2=0
 ·clear * - h1 ha1;omega
 ·have ha_odd:a%2=1:=by clear * - ha ha1;omega
  by_contra bad
  rcases lt_or_ge (a+2*r) 0 with hn|hp
  ·have hm:max 0 (-(a+2*r))=-(a+2*r):=max_eq_right (by omega)
   rw[hm] at fj vl neg
   rcases ll with rfl|rfl
   ·have hi0:i=0:=by clear * - il hi;omega
    subst i;clear * - bad ha ha_odd hn ar fj vl j0 ev;omega
   ·rcases hi with rfl|rfl
    ·clear * - bad ha ha_odd hn ar fj vl j0 ev;omega
    ·by_cases hv4:v< -4
     ·have hng:=neg rfl hv4;clear * - bad ha ha_odd hn ar fj vl j0 ev hng;omega
     ·have hv_eq:v= -4:=by clear * - bad ha ha_odd hn ar fj vl j0 ev hv4;omega
      have ha_eq:a=1:=by clear * - bad ha ha_odd hn ar fj vl j0 ev hv_eq;omega
      have hr:=reg rfl ha_eq hv_eq
      clear * - hn ha_eq hr;omega
  ·have hm:max 0 (-(a+2*r))=0:=max_eq_left (by omega)
   rw[hm] at vl
   rcases ll with rfl|rfl
   ·have hi0:i=0:=by clear * - il hi;omega
    subst i
    have hv0:v=0:=by clear * - bad ha ha_odd hp ar vl j0 ev;omega
    have ha1':a=1:=by clear * - bad ha ha_odd hp ar vl hv0;omega
    have hr1:r=1:=by clear * - bad ha1' hp ar vl hv0;omega
    have hp1:1≤p:=by clear * - ht ap ha1';omega
    clear * - ho hq hk ek u1 v1 hv0 ha1' hr1 hp1;omega
   ·rcases hi with rfl|rfl
    ·clear * - bad ha ha_odd hp ar vl j0 ev;omega
    ·have hv4:v= -4:=by clear * - bad ha ha_odd hp ar vl j0 ev;omega
     have ha1':a=1:=by clear * - bad ha ha_odd hp ar hv4;omega
     have hr0:r=0:=by clear * - bad ha1' hp hv4;omega
     clear * - ha1' hr0 ar;omega

end Data
def LowEnd75 (a o k p v r l i j z T t ε:ℤ):Prop:=
 (0≤2*(294*a-851*z+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j)+718*(k-2*r) ∧
  0≤2*a-5*z+v+r+8*l-2*i) ∨
 0≤4*(a-z-k+2*p+4*l-2*j)+max (t+4*ε-a-2097156-4*T) 15 ∨
 (0≤161795*a-229601*z+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j ∧ Data.ExtraF77 a o k p v r l i j z T t ε)

theorem disjoint75 (D:ubN) (x:L):ucY D x=0 ∨ uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain ⟨i,hi,ei⟩:=Finset.mem_map.mp l
  obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp z
  have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ei.trans ej.symm))
  have il:D.k i<2:=(Finset.mem_filter.mp hi).2
  have jj:D.k j=3:=(Finset.mem_filter.mp hj).2
  rw[eq] at il
  omega
 exact .inl (if_neg l)
namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i≤3)
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd
set_option maxHeartbeats 2700000
theorem apLow75 (np:rationalDerivative (d.a*d.P)≠0):
 -5*spatialDegree d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)≤2*spatialDegree (rationalDerivative (d.a*d.P)):=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨link,bridge⟩:=d.apLink75 gl qd gd kd fl he.symm hc.symm
 let s:=ui8 D∪(uqV D∪(support (ext d.V)∪support (ext (rationalDerivative (d.a*d.P)))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sp:=ujZ _ np s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr h)))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.apLsite75 hc.symm he.symm qd gl link bridge np
      (sites x) (credits x) (disjoint75 D x) (extra x))
 simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sv,oi,sj] at ch
 linarith only[ch,ol]

set_option maxHeartbeats 9000000 in
theorem low75 {H:E} (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H≤t+4194300+4*ε)
    (ad:d.a=planeMap (D.gj 2))
    (np:rationalDerivative (d.a*d.P)=0):
    LowEnd75 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V)
       (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
       (spatialDegree d.T) t ε:=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 obtain ⟨link,bridge⟩:=d.apLink75 gl qd gd kd fl he.symm hc.symm
 rw[np,zero_mul] at bridge
 have arn: rationalDerivative (d.a*d.R)=0:=(mul_eq_zero.mp bridge.symm).resolve_right d.pn
 rw[arn,mul_zero,add_zero] at link
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨w,hw⟩:=(uh9 _).mp wr
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[hw,z,zero_pow (by decide)]
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext (rationalDerivative e))∪
      (support (ext (rationalDerivative w))∪support (ext d.o))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd: (∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have ck (x:L):2*atX x c=atX x d.k:=by
  unfold atX;rw[hc,map_pow,ord_pow x (en70 cn)];norm_num
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 have site (x:L):LowSite75 (atX x d.a) (atX x d.k) (atX x d.P) (atX x d.V)
    (atX x d.R) (uem D x) (ucY D x) (uk3 D x):=by
  have u:=sites x
  have p1:=even70 x (mul_ne_zero d.an d.pn) np
  have p2:=even70 x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at p1
  rw[map_mul,ord_mul x (en70 d.rn) (en70 d.pn),add_comm] at p2
  obtain ⟨⟨kr,_⟩,uu,_⟩:=extra x
  have jj:=credits x
  have lj:=disjoint75 D x
  refine ⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p1,p2⟩
  ·exact jj.imp_right And.left
  ·have ht:=u.ht;clear * - ht jj;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear * - hv fj ll il jj lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear * - v0 ll jj;omega
 unfold LowEnd75
 by_cases dn:rationalDerivative e≠0
 ·left
  refine ⟨?_,?_⟩
  ·have se:=ujZ _ dn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
    have ss:=sites x
    have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
    have ⟨e0,e1,e2⟩:=d.eAt75 hc.symm he.symm link dn ss
    exact SquareE.lowESquareOrder (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
     (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x) (ck x) e0 e1 e2)
   simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se,so] at ch
   linarith only[ch,ol,d.eLink75 hc.symm link dn]
  ·have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
    have ss:=sites x
    have ⟨⟨u1,_,_⟩,⟨v1,_,_⟩⟩:=d.squareOrderBounds x
    exact s1_local (site x) ss.ho ss.hq u1 v1)
   simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sV,sR,oi] at ch
   linarith only[ch,ol]
 right
 have dn0:=not_ne_iff.mp dn
 rw[dn0,zero_mul] at link
 have cs (x:L):(atX x c+atX x d.R)%2=0:=by
  have hh:=even70 x (mul_ne_zero cn d.rn) link
  rw[map_mul,ord_mul x (en70 cn) (en70 d.rn)] at hh
  exact hh
 have we (x:L):2*atX x w=atX x d.R+atX x d.k-atX x d.P:=by
  have h:=congrArg (fun y=>ord x (ext y)) hw
  rw[map_div₀,map_pow,ord_pow x (en70 wn),ord_div x (en70 d.rn) (en70 d.tn)] at h
  unfold atX
  rw[Data.P,map_mul,ord_mul x (en70 d.kn) (en70 d.tn)]
  norm_num only[Nat.cast_ofNat] at h
  clear * - h
  omega
 by_cases wd:rationalDerivative w≠0
 ·left
  have sw:=ujZ _ wd s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>lowW75 (site x) (ck x) (cs x) (we x)
      (show atX x w-atX x w%2≤atX x (rationalDerivative w) from by
       unfold atX
       rw[←uh8]
       apply ugV x (en70 wn)
       rw[uh8]
       exact en70 wd))
  simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,sw] at ch
  have wg:=d.wUpper75 norm hn hw.symm wd
  clear * - ch ol wg hd
  omega
 right
 refine ⟨?_,d.next77 D sites cap credits extra qd gl gd hn norm t ε hd ad hc he hw wn arn link dn0 (not_ne_iff.mp wd) site ck cs we⟩
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
  have ss:=sites x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
  exact SquareF.lowFSquareOrder (site x) (extra x) ss.hq ss.ho ss.keep71 (even70 x d.qn qd)
   (even70 x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
   (ck x) (cs x) (we x) (even70 x wn (not_ne_iff.mp wd)))
 simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,so] at ch
 linarith only[ch,ol]
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

namespace Data
private theorem zOrder77 (d:Data) (x:L) {W:E} (wn:W≠0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)) :
    min (atX x d.k+atX x d.o+atX x d.V) (2*atX x d.a+2*atX x d.R+2*atX x d.P)+3*(atX x d.R-atX x d.P)≤2*atX x W ∧
    min (2*atX x W-3*(atX x d.R-atX x d.P)) (2*atX x d.a+2*atX x d.R+2*atX x d.P)≤atX x d.k+atX x d.o+atX x d.V ∧
    min (2*atX x W-3*(atX x d.R-atX x d.P)) (atX x d.k+atX x d.o+atX x d.V)≤2*atX x d.a+2*atX x d.R+2*atX x d.P:=by
 have mn:d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2≠0:=fun h=>pow_ne_zero 2 wn (by rw[hw,h,mul_zero])
 have hm:=zlw x mn (mul_ne_zero (mul_ne_zero d.kn d.onz) d.vn)
   (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.rn)) (pow_ne_zero 2 d.pn)) rfl
 rw[zln x (mul_ne_zero d.kn d.onz) d.vn,zln x d.kn d.onz,zln x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) (pow_ne_zero _ d.pn),zlp x d.pn,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),
    zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.rn,show atX x d.lam=0 from d.lo x] at hm
 have h:=congrArg (atX x) hw
 rw[zlp x wn,zln x (pow_ne_zero 3 (div_ne_zero d.rn d.pn)) mn,zlp x (div_ne_zero d.rn d.pn),zlq x d.rn d.pn] at h
 norm_num only [Nat.cast_ofNat,zero_add] at hm h
 clear * - hm h
 omega

set_option maxHeartbeats 5000000 in
theorem zIdentity78 (d:Data) {C O H W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)) :
    W^2*d.o*d.V*d.P=d.R^3*(H*(d.R/d.P)+d.o*d.V^2/d.P^2)^2:=by
 have pn:=d.pn
 have h:=congrArg (·^2) eq
 rw[mul_pow,mul_pow,cc,oo] at h
 have pp:=d.pivot
 unfold den at pp
 have q:(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)*d.o*d.V*d.P^2=
     H^2*d.P^2*d.R^2+d.o^2*d.V^4:=by
  rw[h]
  unfold aux den
  linear_combination -(d.o^2*d.V^2)*pp - (d.k*d.R^2*d.o^3*d.V^3)*CharTwo.two_eq_zero (R:=E)
 rw[hw,add_pow_char _ _ 2]
 field_simp
 linear_combination d.R^3*q

set_option maxHeartbeats 5000000 in
private theorem zParity80 (d:Data) {C O H W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0) (wn:W≠0)
    (fr:rationalDerivative (d.R*d.P)=0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (x:L) :
    (2*atX x W+atX x d.o+atX x d.V+atX x d.P-3*atX x d.R)%4=0:=by
 let Z₀:=H*(d.R/d.P)+d.o*d.V^2/d.P^2
 have pn:=d.pn
 have z0:rationalDerivative Z₀=0:=by
  have dr:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ pn,←ugO,fr,zero_div]
  unfold Z₀
  rw[ufR,ugO,hd,dr,uv7 _ _ (pow_ne_zero 2 pn),ugO,d.od,uhJ,uhJ]
  ring
 have ze:W^2*d.o*d.V*d.P=d.R^3*Z₀^2:=d.zIdentity78 cc oo eq hw
 have zn:Z₀≠0:=by
  intro z
  rw[z,zero_pow (by decide : 2≠0),mul_zero] at ze
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 wn) d.onz) d.vn) pn ze
 have o:=congrArg (atX x) ze
 rw[zln x (mul_ne_zero (mul_ne_zero (pow_ne_zero _ wn) d.onz) d.vn) pn,
    zln x (mul_ne_zero (pow_ne_zero _ wn) d.onz) d.vn,zln x (pow_ne_zero _ wn) d.onz,
    zln x (pow_ne_zero _ d.rn) (pow_ne_zero _ zn),zlp x wn,zlp x d.rn,zlp x zn] at o
 norm_num only [Nat.cast_ofNat] at o
 have z2:atX x Z₀%2=0:=even70 x zn z0
 clear * - z2 o
 omega

private theorem zParity78 (d:Data) {C O H W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0) (wn:W≠0) (wd:rationalDerivative W=0)
    (fr:rationalDerivative (d.R*d.P)=0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (x:L) :
    (atX x d.o+atX x d.V+atX x d.P-3*atX x d.R)%4=0:=by
 have w2:atX x W%2=0:=even70 x wn wd
 have z2:=zParity80 d cc oo eq hd wn fr hw x
 clear * - w2 z2
 omega

set_option maxHeartbeats 1500000 in
private theorem zArith78 {a k p v r l i j q o w:ℤ}
    (ha:0≤a) (pl:-3*l≤p) (kl:-2*l≤k) (ev:v%2=0)
    (ll:l=0∨l=1) (ii:i=0∨i=1) (il:i≤l) (jj:0≤j)
    (ch:i+8*j≤2*v+8*l+a)
    (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
    (reg:i=1 → a=1 → v= -4 → 0≤r)
    (neg:i=1 → v< -4 → -2≤v+max 0 (-(a+2*r)))
    (ho:0≤o) (od:o%2=0) (qq:a-a%2≤2*q)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (ek:k%2=0) (rp:(r+p)%2=0) (hq:0≤q) (keep:a≤2*o+2)
    (kr:2*max 0 (-(a+2*r))≤k+4) (pol:l=1 → 0<max 0 (-(a+2*r)) → -3≤v+max 0 (-(a+2*r)))
    (lj:l=0∨j=0) (vl:4*j-4*l≤v+max 0 (-(a+2*r)))
    (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (wl:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w)
    (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
    (wd:w%2=0) (par:(o+v+p-3*r)%4=0)
    (corner:a=1 → p= -3 → v= -4 → r=1 → o<4 → False) :
    0≤7*(a-a%2)+6*p+8*v+4*r+54*l-16*i-16*j:=by
 rw[←le_sub_iff_add_le] at wl
 simp only [min_le_iff] at u1 u2 u3 v1 v2 v3 wl wu
 rcases ii with rfl|rfl
 ·clear * - ha pl ev ll jj fj vl pol lj
  by_cases f:a+2*r<0
  ·rw[max_eq_right (show 0≤-(a+2*r) by omega)] at fj vl pol
   rcases ll with rfl|rfl
   ·have vv:a%2≤v+(-(a+2*r))-4*j:=by clear * - vl ev;omega
    clear * - pl jj fj vv;omega
   have j0:j=0:=by clear * - lj;omega
   specialize pol rfl (by omega)
   clear * - fj pol pl j0;omega
  rw[max_eq_left (show -(a+2*r)≤0 by omega)] at vl
  have t:a%2≤a+2*r:=by clear * - f;omega
  clear * - ha t jj ll pl vl;omega
 have l1:l=1:=by clear * - il ll;omega
 subst l
 have j0:j=0:=by clear * - lj;omega
 subst j
 by_cases vz:v< -4
 ·specialize neg rfl vz
  have hi:2≤-(a+2*r):=by clear * - ev neg vz;omega
  rw[max_eq_right (show 0≤-(a+2*r) by clear * - hi;omega)] at neg fj kr
  have eq:q+(v-k)=2*a+4*r:=by clear * - kr hi v1 v3;omega
  have gt:v-k<o+2*r:=by clear * - eq hi keep qq;omega
  have pr:v=p+(a+2*r):=by clear * - gt u1 u3 eq;omega
  clear * - pr ev fj neg
  have ap:a%2≤p+2:=by clear * - pr ev neg;omega
  omega
 by_contra bad
 have vv:v= -4:=by clear * - ev ha pl fj bad vz;omega
 subst v
 have aa:a=1∨a=2∨a=3:=by clear * - ha ch pl fj bad;omega
 have chs:(a=2 ∧ p= -3 ∧ r= -1) ∨
   (a=1 ∧ p= -2 ∧ r=0) ∨
   (a=1 ∧ p= -3 ∧ r=1) ∨
   (a=3 ∧ p= -3 ∧ r= -1):=by
  clear * - aa pl fj reg rp bad
  rcases aa with h|h|h
  ·have hh:=reg rfl h rfl
   rcases (show p= -2 ∨ p= -3 by clear * - hh h pl bad;omega) with x|x
   ·exact .inr (.inl ⟨h,x,by clear * - rp hh h x bad;omega⟩)
   ·exact .inr (.inr (.inl ⟨h,x,by clear * - rp hh h x bad;omega⟩))
  ·exact .inl ⟨h,by omega,by omega⟩
  ·exact .inr (.inr (.inr ⟨h,by omega,by omega⟩))
 clear * - chs kl u1 u2 u3 v1 v2 v3 qq hq ho od corner wd wl wu par ek
 rcases chs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
 ·clear * - ho u1 v1 v2 qq;omega
 ·clear * - kl ho u1 v1;omega
 ·have lo:4≤o:=le_of_not_gt (corner rfl rfl rfl rfl)
  clear * - lo kl wl wu wd par
  omega
 ·clear * - ho u1 v1 v2 qq;omega


private theorem zCorner77 (d:Data) (x:L)
    (op:0≤atX x d.o) (kl:-2≤atX x d.k) (dn:d.den≠0) (an:d.aux≠0) {C O H W:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0) (wd:rationalDerivative W=0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)) :
    atX x d.a=1 → atX x d.P= -3 → atX x d.V= -4 → atX x d.R=1 → atX x d.o<4 → False:=by
 intro ha hp hv hr ho
 have hk:atX x d.k= -2:=by
  obtain ⟨⟨rel,_⟩,⟨key,_⟩⟩:=squareOrderBounds d x
  rw[ha,hv,hr] at key
  rw[hp,hv,hr] at rel
  clear * - rel key op kl
  omega
 have h:=congrArg (atX x) eq
 have c:=congrArg (atX x) cc
 have o:=congrArg (atX x) oo
 rw[zln x hn d.pn,zln x cn on] at h
 rw[zlp x cn,zln x d.vn an] at c
 rw[zlp x on] at o
 have hh:atX x H%2=0:=even70 x hn hd
 have ww:atX x W%2=0:=even70 x wn wd
 have m:=zOrder77 d x wn hw
 obtain ⟨bb,uu⟩:=zlD d x dn an
 norm_num only[Nat.cast_ofNat] at c o
 rw[hp] at h
 rw[hv] at c
 rw[hp,hr,hv] at bb
 rw[ha,hp,hv,hk] at uu
 rw[ha,hp,hv,hk,hr] at m
 have eo:atX x d.o=0 ∨ atX x d.o=2:=by clear * - ho op o;omega
 clear * - h c o hh ww m bb uu eo
 rcases eo with eo|eo <;> rw[eo] at m bb uu o
 ·clear * - m ww;omega
 clear * - h c o hh bb uu;omega

private theorem zFourth77 (d:Data) {C O H U W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hu:H/d.o=U^2)
    (hy:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)) :
    d.o*(W+d.R/d.P*U)^4=d.Q+d.V^3/d.P^4:=by
 have pp:=d.pivot
 have pn:=d.pn
 have on:=d.onz
 have c:d.o*d.P^2*U^4=d.V*d.aux:=by
  rw[show U^4=(U^2)^2 by ring,←hu]
  have f:=congrArg (·^2) eq
  simp only [mul_pow,oo,cc] at f
  field_simp
  linear_combination f
 have e:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
  rw[hy]
  unfold den at pp
  field_simp
  linear_combination -(d.R)*pp + (d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)
 have n:d.aux*d.R^4=d.k*d.P^4+d.V^2*d.den:=by
  unfold aux
  rw[show (d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den)*d.R^4=
   d.k*d.o^2*d.V^2*d.R^4+(d.lam*d.a^2*d.R^4*d.P^2)*d.den by ring]
  have q:d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den+d.V^2:=by
   rw[←pp,add_comm (d.V^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[q,add_mul,show d.k*d.den*d.den=d.k*d.den^2 by ring,den,add_pow_char _ _ 2]
  linear_combination (d.k*d.o^2*d.V^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have v:d.k^2*d.o*d.R^2+d.k*d.V=d.Q*d.P^2:=by
  unfold V P
  rw[d.rel]
  linear_combination (d.k^2*d.o*d.R^2)*CharTwo.two_eq_zero (R:=E)
 rw[show (W+d.R/d.P*U)^4=((W+d.R/d.P*U)^2)^2 by ring,add_pow_char _ _ 2,e,
    add_pow_char _ _ 2,add_pow_char _ _ 2]
 field_simp
 have nn:d.V^2*d.den=d.V^2*d.P^2+d.o*d.R^2*d.V^3:=by unfold den;ring
 linear_combination d.P^4*v + d.R^4*c + d.V*n + d.V*nn +
    (d.o*d.R^2*d.V^4)*CharTwo.two_eq_zero (R:=E)

private theorem zBound77 (d:Data) {b B:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (bb:d.o*B^4=d.Q+d.V^3/d.P^4) (bd:rationalDerivative B≠0) :
    8*spatialDegree (rationalDerivative B)≤spatialDegree b-2*spatialDegree d.o ∨
    8*spatialDegree (rationalDerivative B)≤6*spatialDegree d.V-8*spatialDegree d.P-2*spatialDegree d.o ∨
    8*spatialDegree (rationalDerivative B)≤16:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change Ndom=low+high^16 at de
 let f:=B+(planeMap high)^2
 have eq:rationalDerivative f=rationalDerivative B:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>bd (by rw[←eq,e,umm])
 have e:d.o^2*f^8=d.lam*b+(d.V^3/d.P^4)^2+planeMap low*d.o^2:=by
  have w:(B+(planeMap high)^2)^(2^3)=B^(2^3)+((planeMap high)^2)^(2^3):=add_pow_char_pow _ _ 2 3
  rw[←pow_mul] at w
  change f^8=B^8+(planeMap high)^16 at w
  have q:=congrArg (·^2) bb
  rw[mul_pow,←pow_mul,add_pow_char _ _ 2,bg,de,map_add,map_pow] at q
  rw[w,mul_add]
  change d.o^2*B^8=_ at q
  rw[q]
  linear_combination ((planeMap high)^16*d.o^2)*CharTwo.two_eq_zero (R:=E)
 have on:=pow_ne_zero 2 d.onz
 have ne:=mul_ne_zero on (pow_ne_zero 8 fn)
 have h:=zlL (show d.lam*b+(d.V^3/d.P^4)^2+planeMap low*d.o^2≠0 by rw[←e];exact ne)
   (spatialDegree b) (6*spatialDegree d.V-8*spatialDegree d.P) (16+2*spatialDegree d.o)
   (by intros;rw[uc8 d.ln bn,d.ld];omega)
   (by
     intros
     rw[udA (div_ne_zero (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn)),
       ufz (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn),udA d.vn,udA d.pn]
     omega)
   (by
     intros
     have ln:planeMap low≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
     rw[uc8 ln on,udA d.onz,spatialDegree_algebraMap];omega)
 rw[←e,uc8 on (pow_ne_zero 8 fn),udA d.onz,udA fn] at h
 have u:=ujh f (by rwa[eq])
 rw[eq] at u
 clear * - u h
 omega


private theorem zTop77 (d:Data) {b C O H W:E}
    (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
    (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (wd:rationalDerivative W≠0) :
    2*spatialDegree (rationalDerivative W)≤spatialDegree d.a+spatialDegree d.R-spatialDegree d.o ∨
    8*spatialDegree (rationalDerivative W)≤spatialDegree b-2*spatialDegree d.o ∨
    8*spatialDegree (rationalDerivative W)≤6*spatialDegree d.V-8*spatialDegree d.P-2*spatialDegree d.o ∨
    8*spatialDegree (rationalDerivative W)≤16:=by
 obtain ⟨U,hu⟩:=(uh9 (H/d.o)).mp (by rw[uv7 _ _ d.onz,hd,d.od];ring)
 have un:U≠0:=fun h=>div_ne_zero hn d.onz (by rw[hu,h];ring)
 let Z₀:=d.R/d.P*U
 let B:=W+Z₀
 have hb:d.o*B^4=d.Q+d.V^3/d.P^4:=zFourth77 d cc oo eq hu hw
 have zd:2*spatialDegree Z₀≤spatialDegree d.a+spatialDegree d.R-spatialDegree d.o:=by
  have q:=congrArg spatialDegree hu
  have h:=congrArg spatialDegree eq
  have o:=congrArg spatialDegree oo
  rw[ufz hn d.onz,udA un] at q
  rw[uc8 hn d.pn,uc8 cn on] at h
  rw[udA on] at o
  unfold Z₀
  rw[uc8 (div_ne_zero d.rn d.pn) un,ufz d.rn d.pn]
  clear * - q h o nc
  omega
 have dw:rationalDerivative W=rationalDerivative B+rationalDerivative Z₀:=by
  unfold B;rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases up:2*spatialDegree (rationalDerivative W)≤spatialDegree d.a+spatialDegree d.R-spatialDegree d.o
 ·exact .inl up
 have bn':rationalDerivative B≠0:=by
  intro u
  rw[u,zero_add] at dw
  have h:=ujh Z₀ (by rwa[←dw])
  rw[←dw] at h
  clear * - h zd up
  omega
 have lim:spatialDegree (rationalDerivative W)≤spatialDegree (rationalDerivative B):=by
  by_cases zd':rationalDerivative Z₀=0
  ·rw[dw,zd',add_zero]
  have h:=ujh Z₀ zd'
  have a:=ukm (show rationalDerivative B+rationalDerivative Z₀≠0 by rwa[←dw])
  rw[←dw] at a
  clear * - h zd up a
  omega
 have hh:=zBound77 d bg bn hb bn'
 clear * - hh lim
 omega

private theorem zRoot77 (d:Data) (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fr:rationalDerivative (d.R*d.P)=0) {g:E} (gl:g^2=d.lam) :
    ∃ W:E,W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2) ∧
      W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
 have vd:rationalDerivative d.V=0:=by
  rw[V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ]
  ring
 have dr:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ d.pn,←ugO,fr,zero_div]
 have ld:rationalDerivative d.lam=0:=by rw[←gl,uhJ]
 have dw:rationalDerivative ((d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))=0:=by
  rw[show (d.R/d.P)^3=(d.R/d.P)^2*(d.R/d.P) by ring,ugO,ugO,uhJ,dr,ufR,
    ugO (d.k*d.o),ugO d.k,kd,d.od,vd,ugO _ (d.P^2),ugO _ (d.R^2),ugO d.lam,ld,uhJ,uhJ,uhJ]
  ring
 obtain ⟨W,hw⟩:=(uh9 _).mp dw
 refine ⟨W,hw.symm,?_⟩
 rw[←hw]
 have pp:=d.pivot
 have pn:=d.pn
 unfold den at pp
 field_simp
 linear_combination -(d.R)*pp + (d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)

set_option maxHeartbeats 28000000 in
private theorem zRow78 {a k o p v r l j q w e:ℤ}
    (ll:l=0∨l=1) (ha:0≤a) (ho:0≤o) (hq:0≤q) (keep:a≤2*o+2)
    (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0)
    (hp:4*j-3*l≤p) (hv:8*j≤2*v+8*l+a) (hj:0≤j)
    (vl:4*j-4*l≤v+max 0 (-(a+2*r))) (kr:2*max 0 (-(a+2*r))≤k+4)
    (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (m:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w)
    (n:w-w%2≤e) :
    0≤a+8*p-4*r+20*l-16*j-a%2+4*e:=by
 rw[←le_sub_iff_add_le,min_le_iff] at m
 rcases m with m|m
 ·clear u3 v3
  rw[min_le_iff] at u2
  grind
 clear u2 vl
 have kr':2*(-(a+2*r))≤k+4:=le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by decide)) kr
 clear kr
 rw[min_le_iff] at u3 v3
 grind


set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

private theorem unified80 {a o k p v r l j q g w u:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ev:v%2=0) (fk:2*max 0 (-(a+2*r))≤k+4) (casesL:l=0∨l=1) (ek:k%2=0) (eo:o%2=0) (hp:4*j-3*l≤p) (hv:8*j≤2*v+8*l+a) (hj:0≤j)
 (ho:0≤o) (hq:0≤q) (eq:q%2=0) (rp:(r+p)%2=0)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (keep:a≤2*o+2) (qo:a-a%2≤2*q)
 (ta:min (o+2*r) (q+2*(p-k))≤v-k∧min (v-k) (q+2*(p-k))≤o+2*r∧min (v-k) (o+2*r)≤q+2*(p-k))
 (tb:min k (2*a+4*r)≤q+(v-k)∧min (q+(v-k)) (2*a+4*r)≤k∧min (q+(v-k)) k≤2*a+4*r)
 (tc:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w∧min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v∧min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (du:w-1≤u) (ue:u%2=0) (ge:g%2=0) (dg:q+o-2≤2*g)
 (par:(2*w+o+v+p-3*r)%4=0)
 :
 0≤o+p+r+4*l+2*u+g-2*w:=by
 have td:=le_sub_iff_add_le.mpr tc.1
 have te:=tc.2
 clear tc
 simp only [min_le_iff] at ta tb td te
 by_contra! bad
 have hl:0≤l:=by clear * - casesL;omega
 have odd : o+p+r+4*l+g≤0:=by clear * - du bad eo ge rp;omega
 have low: -(2*(a+2*r))≤a-a%2+2*l:=by clear * - fj;omega
 have lowp: -3*l≤p:=by clear * - hp hj;omega
 have cases:a=0∨a=1∨a=2∨a=6:=by
  clear * - odd ha ho hq hl eo eq rp ge dg keep qo low lowp
  omega
 have hv0:0≤2*v+8*l+a:=by clear * - hv hj;omega
 have fk0: -2*(a+2*r)≤k+4:=by clear * - fk;omega
 obtain ⟨s2,s1,s0⟩:=ta
 obtain ⟨s5,s4,s3⟩:=tb
 have s8:=td
 obtain ⟨s7,s6⟩:=te
 rcases cases with rfl|rfl|rfl|rfl
 ·rcases casesL with rfl|rfl
  ·have c: (o= 0 ∧ p= 0 ∧ r= 0 ∧ q= 0 ∧ g= 0) ∨ (o= 0 ∧ p= 0 ∧ r= 0 ∧ q= 2 ∧ g= 0):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s6 s8 hk hv0 par du bad ue;omega
   ·clear * - s2 s6 s8 hk par du bad ue;omega
  ·clear * - odd ho hq eo eq rp ge dg keep qo low lowp;omega
 ·rcases casesL with rfl|rfl
  ·have c: (o= 0 ∧ p= 0 ∧ r= 0 ∧ q= 0 ∧ g= 0) ∨ (o= 0 ∧ p= 0 ∧ r= 0 ∧ q= 2 ∧ g= 0):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s0 s4 s7 s8 hv0 du bad ue;omega
   ·clear * - s0 s2 s4 s5;omega
  ·have c: (o= 0 ∧ p= -3 ∧ r= -1 ∧ q= 0 ∧ g= 0) ∨ (o= 0 ∧ p= -3 ∧ r= -1 ∧ q= 2 ∧ g= 0):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s6 s8 hk hv0 par du bad ue;omega
   ·clear * - s2 s6 s8 hk par du bad ue;omega
 ·rcases casesL with rfl|rfl
  ·have c: (o= 0 ∧ p= 0 ∧ r= 0 ∧ q= 2 ∧ g= 0) ∨ (o= 0 ∧ p= 1 ∧ r= -1 ∧ q= 2 ∧ g= 0):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s0 s2 s4 s5;omega
   ·clear * - s0 s1 s5 s7 s8 ek hv0 du bad ue;omega
  ·have c: (o= 0 ∧ p= -3 ∧ r= -1 ∧ q= 2 ∧ g= 0) ∨ (o= 0 ∧ p= -2 ∧ r= -2 ∧ q= 2 ∧ g= 0):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s0 s2 s4 s5;omega
   ·clear * - s2 s3 s6 s8 hk du bad ue;omega
 ·rcases casesL with rfl|rfl
  ·have c: (o= 2 ∧ p= 0 ∧ r= -4 ∧ q= 4 ∧ g= 2):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s2 s3 s6 s8 hk du bad ue;omega
  ·have c: (o= 2 ∧ p= -3 ∧ r= -5 ∧ q= 4 ∧ g= 2):=by
    clear * - odd ho hq eo eq rp ge dg keep qo low lowp
    omega
   rcases c with ⟨rfl,rfl,rfl,rfl,rfl⟩
   ·clear * - s0 s3 ev hv0 fk0;omega

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
private theorem contactDeg78 (d:Data) {W:E}
    (hw:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3) (wn:W≠0)
    (ne:2*spatialDegree d.V≠spatialDegree d.k+2*spatialDegree d.P) :
    spatialDegree d.k+spatialDegree d.R-spatialDegree d.P≤2*spatialDegree W:=by
 have a:=mul_ne_zero d.kn d.rn
 have b:=mul_ne_zero d.rn (pow_ne_zero 2 d.vn)
 have c:=pow_ne_zero 3 d.pn
 have h₁:=ukm (show W^2+d.R*d.V^2/d.P^3≠0 by
   rw[hw,add_assoc,CharTwo.add_self_eq_zero,add_zero];exact div_ne_zero a d.pn)
 have h₂:=ukm (show W^2+d.k*d.R/d.P≠0 by
   rw[hw,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero];exact div_ne_zero b c)
 rw[hw,add_assoc,CharTwo.add_self_eq_zero,add_zero,←hw] at h₁
 rw[hw,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm (d.R*d.V^2/d.P^3),←hw] at h₂
 rw[udA wn,ufz a d.pn,uc8 d.kn d.rn,ufz b c,uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at h₁ h₂
 clear * - h₁ h₂ ne;omega

private theorem zCoeffs79 (d:Data) {B Y₀:E} (yy:Y₀^2=d.o*d.V) (yd:rationalDerivative Y₀≠0)
 (hb:d.o*B^4=d.Q+d.V^3/d.P^4) :
 ∃ J:E,J≠0 ∧ J^2=d.Q*d.o ∧ rationalDerivative J≠0 ∧
   rationalDerivative J=rationalDerivative Y₀*d.V/d.P^2 ∧
   2*spatialDegree (rationalDerivative J)≤spatialDegree d.o+3*spatialDegree d.V-4*spatialDegree d.P:=by
 let J:=d.o*B^2+Y₀*d.V/d.P^2
 have jq:J^2=d.Q*d.o:=by
  have z:(Y₀*d.V/d.P^2)^2=d.o*(d.V^3/d.P^4):=by
   rw[div_pow,mul_pow,yy];ring
  unfold J
  rw[add_pow_char _ _ 2,z,show (d.o*B^2)^2=d.o*(d.o*B^4) by ring,hb,
     mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
 have jn:J≠0:=fun e=>mul_ne_zero d.qn d.onz (by rw[←jq,e,zero_pow (by decide)])
 have vd:rationalDerivative d.V=0:=by
  have t:=congrArg rationalDerivative yy
  rw[uhJ,ugO,d.od,zero_mul,zero_add] at t
  exact (mul_eq_zero.mp t.symm).resolve_left d.onz
 have je:rationalDerivative J=rationalDerivative Y₀*d.V/d.P^2:=by
  unfold J
  rw[ufR,ugO,d.od,uhJ,uv7 _ _ (pow_ne_zero 2 d.pn),ugO,vd,uhJ]
  field_simp [d.pn]
  <;>ring
 have jd:rationalDerivative J≠0:=by
  rw[je]
  exact div_ne_zero (mul_ne_zero yd d.vn) (pow_ne_zero 2 d.pn)
 refine ⟨J,jn,jq,jd,je,?_⟩
 have yn:Y₀≠0:=fun z=>mul_ne_zero d.onz d.vn (by rw[←yy,z,zero_pow (by decide)])
 have yd0:=ujh Y₀ yd
 have de:=congrArg spatialDegree yy
 rw[udA yn,uc8 d.onz d.vn] at de
 rw[je,ufz (mul_ne_zero yd d.vn) (pow_ne_zero _ d.pn),uc8 yd d.vn,udA d.pn]
 norm_num only [Nat.cast_ofNat] at de ⊢
 clear * - de yd0;omega


def ZPrice79 (a o k p v r l j t:ℤ):Prop:=
 0≤2*a+2*r+8*l+o+3*v-2*k
private theorem zPrice79 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
     atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
 (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
 {b:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
 {t:ℤ} (bt:spatialDegree b≤2*t)
 {C O H W:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0)
 (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
 (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
 (hd:rationalDerivative H=0) (wd:rationalDerivative W≠0)
 (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
 (lim:2*spatialDegree (rationalDerivative W)≤spatialDegree d.a+spatialDegree d.R-spatialDegree d.o)
 (ext79:∃Y₀:E,Y₀^2=d.o*d.V ∧ rationalDerivative Y₀≠0 ∧
      ∀x:L,atX x d.a+atX x d.P+atX x d.o+atX x d.V-1≤atX x H+atX x (rationalDerivative Y₀))
 (hw2:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
 (ne:2*spatialDegree d.V≠spatialDegree d.k+2*spatialDegree d.P) :
 ZPrice79 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P)
   (spatialDegree d.V) (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n3 t:=by
 unfold ZPrice79
 obtain ⟨U,hu⟩:=(uh9 (H/d.o)).mp (by rw[uv7 _ _ d.onz,hd,d.od];ring)
 have un:U≠0:=fun h=>div_ne_zero hn d.onz (by rw[hu,h];ring)
 let Z₀:=d.R/d.P*U
 let B:=W+Z₀
 have hb:d.o*B^4=d.Q+d.V^3/d.P^4:=zFourth77 d cc oo eq hu hw
 obtain ⟨Y₀,yy,yd,ay⟩:=ext79
 obtain ⟨J,jn,jq,jd,je,jcap⟩:=zCoeffs79 d yy yd hb
 have wc:=d.contactDeg78 hw2 wn ne
 have out:=div_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) jd) (pow_ne_zero 2 wn)
 have sl:=d.abSum77 D ad cap _ out 0 1 0 1 0 1 4 0 0 0 1 (fun x=>by
  rw[zlq x (mul_ne_zero (pow_ne_zero 2 wd) jd) (pow_ne_zero 2 wn),
    zln x (pow_ne_zero 2 wd) jd,zlp x wd,zlp x wn]
  norm_num only [Nat.cast_ofNat]
  have s:=sites x
  have hj:0≤uk3 D x:=by have:=credits x;clear * - this;omega
  have hp:4*uk3 D x-3*ucY D x≤atX x d.P:=by have ht:=s.ht;have:=credits x;clear * - ht this;omega
  have hv:8*uk3 D x≤2*atX x d.V+8*ucY D x+atX x d.a:=by
   have hv:=s.hv;have fj:=s.fj;have ll:=s.lo;have one:=s.one
   have jj:=credits x;have lj:=disjoint75 D x
   clear * - hv fj ll one jj lj;omega
  have rp:(atX x d.R+atX x d.P)%2=0:=by
   rw[←zln x d.rn d.pn]
   exact even70 x (mul_ne_zero d.rn d.pn) fr
  have du:atX x W-1≤atX x (rationalDerivative W):=by
   have w:=zls x wn wd;clear * - w;omega
  have dg:atX x d.Q+atX x d.o-2≤2*atX x (rationalDerivative J):=by
   have w:=zls x jn jd
   have rr:=congrArg (atX x) jq
   rw[zlp x jn,zln x d.qn d.onz] at rr
   norm_num only [Nat.cast_ofNat] at rr
   clear * - w rr;omega
  obtain ⟨ta,tb⟩:=d.squareOrderBounds x
  have row:=unified80 s.ha s.hk s.ev (extra x).1.1 s.lo s.ek (even70 x d.onz d.od) hp hv hj
   s.ho s.hq (even70 x d.qn qd) rp s.fj s.keep71 s.qord ta tb (zOrder77 d x wn hw) du
   (even70 x wd (uhJ (rationalOdd W))) (even70 x jd (uhJ (rationalOdd J))) dg
   (zParity80 d cc oo eq hd wn fr hw x)
  change 0≤atX x d.o+atX x d.P+atX x d.R+4*ucY D x+2*atX x (rationalDerivative W)+atX x (rationalDerivative J)-2*atX x W at row
  linarith only[row]) (by decide)
 rw[ufz (mul_ne_zero (pow_ne_zero 2 wd) jd) (pow_ne_zero 2 wn),
   uc8 (pow_ne_zero 2 wd) jd,udA wd,udA wn] at sl
 norm_num only [Nat.cast_ofNat] at sl
 linarith only [sl,jcap,lim,wc]

private lemma z80_00_pos {a o k p v r q uX:ℤ}
  (ha:0≤a) (kl:0≤k) (ev:v%2=0) (ek:k%2=0) (hp:0≤p) (hq:0≤q) (rp:(r+p)%2=0)
  (qo:a-a%2≤2*q) (vl:0≤v) (h:0≤a+2*r)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (par:(o+v+p-3*r)%4=0) (ue:uX%2=0) (ux1:k+r-p-2≤2*uX):0≤(a-a%2)+2*p+3*v+4*uX:=by
 by_contra! bad
 have hk0:k=0:=by clear * - bad ha kl ek ev vl ux1 h;omega
 have hv0:v=0:=by clear * - bad ha kl ev vl ux1 h hk0;omega
 have hu0:2*uX=r-p-2:=by clear * - bad ha kl vl ux1 h hk0 hv0 ue rp;omega
 subst k;subst v
 rcases (show o+2*r=0 ∨ q+2*p=0 by clear * - u1 u2 u3 hq hp;omega) with hu|hu
 ·clear * - hu par hu0 ue rp;omega
 ·clear * - hu bad ha h hq hp qo hu0 ue rp;omega

private lemma z80_01_pos {a o k p v r q uX:ℤ}
  (ha:0≤a) (kl:-2≤k) (ev:v%2=0) (ek:k%2=0) (hp:-3≤p) (ho:0≤o) (hq:0≤q) (rp:(r+p)%2=0)
  (qo:a-a%2≤2*q) (vl:-4≤v) (h:0≤a+2*r)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (ue:uX%2=0) (ux1:k+r-p-2≤2*uX):0≤(a-a%2)+2*p+3*v+18+4*uX:=by
 by_contra! bad
 have hk0:k=-2:=by clear * - bad ha kl ek ev vl ux1 h;omega
 have hv0:v=-4:=by clear * - bad ha kl ev vl ux1 h hk0;omega
 have hu0:2*uX=r-p-4:=by clear * - bad ha kl vl ux1 h hk0 hv0 ue rp;omega
 subst k;subst v
 have hq0:q=0:=by clear * - hq h v1 v2 v3;omega
 have hp3:p=-3:=by clear * - hq0 ha h ho qo hp u1 u2 u3;omega
 clear * - bad ha h hq0 qo hp3 rp hu0;omega

private lemma z80_10_pos {a o k p v r q uX:ℤ}
  (ha:0≤a) (k4:4≤k) (p4:4≤p) (ev:v%2=0) (ek:k%2=0) (hq:0≤q) (rp:(r+p)%2=0)
  (qo:a-a%2≤2*q) (vl:4≤v) (h:0≤a+2*r)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (par:(o+v+p-3*r)%4=0) (ue:uX%2=0) (ux1:k+r-p-2≤2*uX):0≤(a-a%2)+2*p+3*v-20+4*uX:=by
 by_contra! bad
 have hk0:k=4:=by clear * - bad ha k4 ek ev vl ux1 h;omega
 have hv0:v=4:=by clear * - bad ha k4 ev vl ux1 h hk0;omega
 have hu0:2*uX=r-p+2:=by clear * - bad ha k4 vl ux1 h hk0 hv0 ue rp;omega
 subst k;subst v
 rcases (show o+2*r=0 ∨ q+2*(p-4)=0 by clear * - u1 u2 u3 hq p4;omega) with hu|hu
 ·clear * - hu par hu0 ue rp;omega
 ·clear * - hu bad ha h hq p4 qo hu0 ue rp;omega

private lemma z80_00_neg {a o k p v r q w uX:ℤ}
  (ha:0≤a) (kl:0≤k) (ev:v%2=0) (kr:2*(-(a+2*r))≤k+4) (ek:k%2=0) (eo:o%2=0) (hp:0≤p) (hv:0≤2*v+a)
  (ho:0≤o) (hq:0≤q) (eq:q%2=0) (rp:(r+p)%2=0) (fj:2*(-(a+2*r))≤a-a%2) (keep:a≤2*o+2) (qo:a-a%2≤2*q)
  (vl:0≤v+(-(a+2*r))) (h:a+2*r<0)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (wl:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (wm:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (wd:w%2=0) (par:(o+v+p-3*r)%4=0) (ue:uX%2=0)
  (ux1:k+r-p-2≤2*uX) (ux2:r+2*v-3*p-2≤2*uX):0≤(a-a%2)+2*p+3*v+4*uX:=by
 by_contra! bad
 have eq_v:q+(v-k)=2*a+4*r:=by clear * - kl h v1 v2 v3;omega
 have hge:v-k≤o+2*r:=by clear * - eq_v keep qo ha ho hq h eo eq;omega
 rcases (show (v-k=q+2*(p-k) ∧ v-k≤o+2*r) ∨ (v-k=o+2*r ∧ o+2*r≤q+2*(p-k)) by clear * - hge u1 u2 u3;omega) with ⟨eq_u,ule⟩|⟨eq_u,ule⟩
 ·have hv_eq:v=a+2*r+p:=by clear * - eq_v eq_u;omega
  have hq_eq:q=k+a+2*r-p:=by clear * - eq_v eq_u;omega
  rcases (show (2*w-3*(r-p)=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤k+o+v) ∨ (k+o+v=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤2*w-3*(r-p)) ∨ (2*w-3*(r-p)=k+o+v ∧ k+o+v≤2*a+2*r+2*p) by clear * - wl wm wu;omega) with ⟨hww,hle⟩|⟨hww,hle⟩|⟨hww,hle⟩
  ·clear * - bad ha kl ev kr ek eo hp hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;lia
  ·clear * - bad ha kl ev kr ek eo hp hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;omega
  ·clear * - bad ha kl ev kr ek eo hp hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;omega
 ·clear * - bad eq_v eq_u ule keep qo ha ho hq h eo eq vl hp kl hv fj ev rp ek ue ux1 ux2 wl wm wu wd par;omega

private lemma z80_01_neg {a o k p v r q w uX:ℤ}
  (ha:0≤a) (kl:-2≤k) (ev:v%2=0) (kr:2*(-(a+2*r))≤k+4) (ek:k%2=0) (eo:o%2=0) (hp:-3≤p) (hv:0≤2*v+8+a)
  (ho:0≤o) (hq:0≤q) (eq:q%2=0) (rp:(r+p)%2=0) (fj:2*(-(a+2*r))≤a-a%2+2) (keep:a≤2*o+2) (qo:a-a%2≤2*q)
  (p1:-3≤v+(-(a+2*r))) (h:a+2*r<0)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (wl:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (wm:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (wd:w%2=0) (par:(o+v+p-3*r)%4=0) (ue:uX%2=0)
  (ux1:k+r-p-2≤2*uX) (ux2:r+2*v-3*p-2≤2*uX):0≤(a-a%2)+2*p+3*v+18+4*uX:=by
 by_contra! bad
 have hvv:v-(a+2*r)=-3:=by clear * - bad ha kl ev kr ek fj p1 ux1 h;omega
 have hu0:2*uX=k+r-p-2:=by clear * - bad ha kl ev kr ek fj p1 ux1 h hvv ue rp;omega
 have ha_odd:a%2=1:=by clear * - hvv ev;omega
 rcases (show 2*a+4*r<k ∨ (k=-2 ∧ a+2*r=-1) by clear * - kl kr h ek;omega) with hlt|⟨hk2,har1⟩
 ·have eq_v:q+(v-k)=2*a+4*r:=by clear * - hlt v1 v2 v3;omega
  have hge:v-k≤o+2*r:=by clear * - eq_v keep qo ha ho hq h ha_odd eo eq;omega
  rcases (show (v-k=q+2*(p-k) ∧ v-k≤o+2*r) ∨ (v-k=o+2*r ∧ o+2*r≤q+2*(p-k)) by clear * - hge u1 u2 u3;omega) with ⟨eq_u,ule⟩|⟨eq_u,ule⟩
  ·have hp3:p=-3:=by clear * - eq_v eq_u hvv;omega
   rcases (show (2*w-3*(r-p)=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤k+o+v) ∨ (k+o+v=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤2*w-3*(r-p)) ∨ (2*w-3*(r-p)=k+o+v ∧ k+o+v≤2*a+2*r+2*p) by clear * - wl wm wu;omega) with ⟨hww,hle⟩|⟨hww,hle⟩|⟨hww,hle⟩
   ·clear * - bad ha kl ev kr ek eo hp3 hv ho hq eq rp fj keep qo h hvv hu0 ha_odd eq_v eq_u ule hww hle wd par ue ux2;omega
   ·clear * - bad ha kl ev kr ek eo hp3 hv ho hq eq rp fj keep qo h hvv hu0 ha_odd eq_v eq_u ule hww hle wd par ue ux2;omega
   ·clear * - bad ha kl ev kr ek eo hp3 hv ho hq eq rp fj keep qo h hvv hu0 ha_odd eq_v eq_u ule hww hle wd par ue ux2;omega
  ·clear * - bad ha kl ev kr ek eo hp hv ho hq eq rp fj keep qo h hvv hu0 ha_odd eq_v eq_u ule wl wm wu wd par ue ux2;omega
 ·subst k
  have hv4:v=-4:=by clear * - hvv har1;omega
  subst v
  rcases (show o+2*r=-2 ∨ q+2*p+4=-2 ∨ (o+2*r=q+2*p+4 ∧ q+2*p+4≤-2) by clear * - u1 u2 u3;omega) with hu|hu|⟨hu,hle⟩
  ·clear * - bad ha hp hv ho hq eo eq rp fj keep qo har1 ha_odd hu0 ux2 hu par ue;omega
  ·clear * - bad ha hp hv ho hq eo eq rp fj keep qo har1 ha_odd hu0 ux2 hu wl wm wu wd par ue;omega
  ·clear * - bad ha hp hv ho hq eo eq rp fj keep qo har1 ha_odd hu0 ux2 hu hle wl wm wu wd par ue;omega

private lemma z80_10_neg {a o k p v r q w uX:ℤ}
  (ha:0≤a) (k4:4≤k) (p4:4≤p) (ev:v%2=0) (kr:2*(-(a+2*r))≤k+4) (ek:k%2=0) (eo:o%2=0) (hv:8≤2*v+a)
  (ho:0≤o) (hq:0≤q) (eq:q%2=0) (rp:(r+p)%2=0) (fj:2*(-(a+2*r))≤a-a%2) (keep:a≤2*o+2) (qo:a-a%2≤2*q)
  (vl:4≤v+(-(a+2*r))) (h:a+2*r<0)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (wl:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (wm:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (wd:w%2=0) (par:(o+v+p-3*r)%4=0) (ue:uX%2=0)
  (ux1:k+r-p-2≤2*uX) (ux2:r+2*v-3*p-2≤2*uX):0≤(a-a%2)+2*p+3*v-20+4*uX:=by
 by_contra! bad
 have eq_v:q+(v-k)=2*a+4*r:=by clear * - k4 h v1 v2 v3;omega
 have hge:v-k≤o+2*r:=by clear * - eq_v keep qo ha ho hq h eo eq;omega
 rcases (show (v-k=q+2*(p-k) ∧ v-k≤o+2*r) ∨ (v-k=o+2*r ∧ o+2*r≤q+2*(p-k)) by clear * - hge u1 u2 u3;omega) with ⟨eq_u,ule⟩|⟨eq_u,ule⟩
 ·have hv_eq:v=a+2*r+p:=by clear * - eq_v eq_u;omega
  have hq_eq:q=k+a+2*r-p:=by clear * - eq_v eq_u;omega
  rcases (show (2*w-3*(r-p)=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤k+o+v) ∨ (k+o+v=2*a+2*r+2*p ∧ 2*a+2*r+2*p≤2*w-3*(r-p)) ∨ (2*w-3*(r-p)=k+o+v ∧ k+o+v≤2*a+2*r+2*p) by clear * - wl wm wu;omega) with ⟨hww,hle⟩|⟨hww,hle⟩|⟨hww,hle⟩
  ·clear * - bad ha k4 p4 ev kr ek eo hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;lia
  ·clear * - bad ha k4 p4 ev kr ek eo hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;omega
  ·clear * - bad ha k4 p4 ev kr ek eo hv ho hq eq rp fj keep qo vl h hv_eq hq_eq ule hww hle wd par ue ux1 ux2;omega
 ·clear * - bad eq_v eq_u ule keep qo ha ho hq h eo eq vl p4 k4 hv fj ev rp ek ue ux1 ux2 wl wm wu wd par;omega

private theorem zArith80 {a o k p v r l j q w uX:ℤ}
  (ha:0≤a) (kl:-2*l≤k) (ev:v%2=0) (kr:2*max 0 (-(a+2*r))≤k+4) (lo:l=0∨l=1) (ek:k%2=0) (eo:o%2=0)
  (hp:4*j-3*l≤p) (hv:8*j≤2*v+8*l+a) (jj:j=0∨j=1) (lj:l=0∨j=0) (ho:0≤o) (hq:0≤q) (eq:q%2=0) (rp:(r+p)%2=0)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (keep:a≤2*o+2) (qo:a-a%2≤2*q)
  (vl:4*j-4*l≤v+max 0 (-(a+2*r))) (pol:l=1→0<max 0 (-(a+2*r))→-3≤v+max 0 (-(a+2*r)))
  (kj:j=1→4≤k∧4≤p)
  (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r) (u3:min (v-k) (o+2*r)≤q+2*(p-k))
  (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k) (v3:min (q+(v-k)) k≤2*a+4*r)
  (wl:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*w) (wm:min (2*w-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
  (wu:min (2*w-3*(r-p)) (k+o+v)≤2*a+2*r+2*p) (wd:w%2=0) (par:(o+v+p-3*r)%4=0) (ue:uX%2=0)
  (ux1:k+r-p-2≤2*uX) (ux2:r+2*v-3*p-2≤2*uX):0≤(a-a%2)+2*p+3*v+18*l-20*j+4*uX:=by
 rcases jj with rfl|rfl
 ·rcases lo with rfl|rfl
  ·by_cases h:a+2*r<0
   ·rw[max_eq_right (by omega)] at kr fj vl
    simpa using z80_00_neg ha (by omega) ev kr ek eo (by omega) (by omega) ho hq eq rp (by simpa using fj) keep qo (by simpa using vl) h u1 u2 u3 v1 v2 v3 wl wm wu wd par ue ux1 ux2
   ·rw[max_eq_left (by omega)] at vl
    simpa using z80_00_pos ha (by omega) ev ek (by omega) hq rp qo (by omega) (by omega) u1 u2 u3 par ue ux1
  ·by_cases h:a+2*r<0
   ·rw[max_eq_right (by omega)] at kr fj vl pol
    simpa using z80_01_neg ha (by omega) ev kr ek eo (by omega) (by omega) ho hq eq rp (by simpa using fj) keep qo (pol rfl (by omega)) h u1 u2 u3 v1 v2 v3 wl wm wu wd par ue ux1 ux2
   ·rw[max_eq_left (by omega)] at vl
    simpa using z80_01_pos ha (by omega) ev ek (by omega) ho hq rp qo (by omega) (by omega) u1 u2 u3 v1 v2 v3 ue ux1
 ·have l0:l=0:=by clear * - lj;omega
  subst l
  obtain ⟨k4,p4⟩:=kj rfl
  by_cases h:a+2*r<0
  ·rw[max_eq_right (by omega)] at kr fj vl
   simpa using z80_10_neg ha k4 p4 ev kr ek eo (by omega) ho hq eq rp (by simpa using fj) keep qo (by simpa using vl) h u1 u2 u3 v1 v2 v3 wl wm wu wd par ue ux1 ux2
  ·rw[max_eq_left (by omega)] at vl
   simpa using z80_10_pos ha k4 p4 ev ek hq rp qo (by omega) (by omega) u1 u2 u3 par ue ux1

def ExtraZ77 (a o k p v r l i j z t:ℤ):Prop:=
 let x:=a-z+8*p-4*r+20*l-16*j
 2*v=k+2*p ∨
 (0≤7*(a-z)+6*p+8*v+4*r+54*l-16*i-16*j ∧ 0≤a-z-4*p+7*v+2*r+18*l-20*j) ∨
 (0≤x+2*(a+r-o) ∧ ZPrice79 a o k p v r l j t) ∨ 0≤x+t-o ∨ 0≤x+3*v-4*p-o ∨ 0≤x+8

set_option maxHeartbeats 4000000 in
private theorem zJoin77 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {b:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
    {t:ℤ} (bt:spatialDegree b≤2*t)
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
     atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:rationalDerivative H=0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (ext79:(∃Y₀:E,Y₀^2=d.o*d.V ∧ rationalDerivative Y₀≠0 ∧
      ∀x:L,atX x d.a+atX x d.P+atX x d.o+atX x d.V-1≤atX x H+atX x (rationalDerivative Y₀))) :
    ExtraZ77 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree t:=by
 unfold ExtraZ77
 dsimp only
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 obtain ⟨W,hw,hw'⟩:=zRoot77 d kd qd fr gl
 by_cases wn:W=0
 ·left
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=by
   rw[wn,zero_pow (by decide : 2≠0)] at hw'
   exact add_right_cancel (hw'.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have j:=congrArg spatialDegree h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,uc8 d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at j
  clear * - j;omega
 by_cases ne:2*spatialDegree d.V=spatialDegree d.k+2*spatialDegree d.P
 ·exact .inl ne
 right
 by_cases wd:rationalDerivative W=0
 ·left
  refine ⟨?_,?_⟩
  ·have sl:=d.abSum77 D ad cap d.a d.an 7 0 0 6 8 4 54 (-16) (-16) (-7) 0 (fun x=>by
    have ss:=sites x
    have jj:=credits x
    have lj:=disjoint75 D x
    have j0:0≤uk3 D x:=by clear * - jj;omega
    have hv:uem D x+8*uk3 D x≤2*atX x d.V+8*ucY D x+atX x d.a:=by
     have hv:=ss.hv;have fj:=ss.fj;have ll:=ss.lo;have il:=ss.sub;clear * - hv fj ll il jj lj;omega
    have kl:-2≤atX x d.k:=by
     have ll:=ss.lo;have u:=ss.hk;clear * - ll u;omega
    have rp:(atX x d.R+atX x d.P)%2=0:=by
     rw[←zln x d.rn d.pn];exact even70 x (mul_ne_zero d.rn d.pn) fr
    have vl:4*uk3 D x-4*ucY D x≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
     have v0:=ss.v0;have ll:=ss.lo;clear * - v0 ll jj;omega
    obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
    obtain ⟨wl,_,wu⟩:=zOrder77 d x wn hw
    have row:=zArith78 ss.ha ss.ht ss.hk ss.ev ss.lo ss.one ss.sub j0 hv ss.fj ss.reg
     (extra x).2.1 ss.ho (even70 x d.onz d.od) ss.qord u1 u3 v1 v2 v3
     ss.ek rp ss.hq ss.keep71 (extra x).1.1 (extra x).2.2 lj vl u2 wl wu
     (even70 x wn wd) (zParity78 d cc oo eq hd wn wd fr hw x)
     (zCorner77 d x ss.ho kl dn an cn on hn wn cc oo eq hd wd hw)
    clear * - row;omega) (by decide)
   linarith only [sl]
  ·obtain ⟨R₀,hr0⟩:=(uh9 (d.R*d.P)).mp fr
   have r0n:R₀≠0:=fun z=>mul_ne_zero d.rn d.pn (by rw[hr0,z,zero_pow (by decide)])
   let L₀:=R₀*d.V/d.P^2
   have l0n:L₀≠0:=div_ne_zero (mul_ne_zero r0n d.vn) (pow_ne_zero 2 d.pn)
   have hl0:L₀^2=d.R*d.V^2/d.P^3:=by
    unfold L₀;rw[div_pow,mul_pow,←hr0];field_simp [d.pn]
   let X₀:=W+L₀
   have hx0:X₀^2=d.k*d.R/d.P:=by
    unfold X₀;rw[add_pow_char _ _ 2,hw',hl0,add_assoc,CharTwo.add_self_eq_zero,add_zero]
   have x0n:X₀≠0:=fun z=>div_ne_zero (mul_ne_zero d.kn d.rn) d.pn (by rw[←hx0,z,zero_pow (by decide)])
   have vd:rationalDerivative d.V=0:=by
    rw[V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ];ring
   have dlx:rationalDerivative X₀=rationalDerivative L₀:=by
    unfold X₀;rw[ufR,wd,zero_add]
   have dl:rationalDerivative L₀≠0:=by
    intro dl0
    have hL:rationalDerivative L₀=rationalDerivative R₀*(d.V/d.P^2):=by
     unfold L₀;rw[show R₀*d.V/d.P^2=R₀*(d.V/d.P^2) by ring,ugO,uv7 _ _ (pow_ne_zero 2 d.pn),vd,uhJ];ring
    rw[dl0] at hL
    have dr0:rationalDerivative R₀=0:=(mul_eq_zero.mp hL.symm).resolve_right (div_ne_zero d.vn (pow_ne_zero 2 d.pn))
    obtain ⟨Y₀,yy,yd,_⟩:=ext79
    have zid:=d.zIdentity78 cc oo eq hw
    let Z₀:=H*(d.R/d.P)+d.o*d.V^2/d.P^2
    have sqeq:(W*Y₀*R₀)^2=(d.R^2*Z₀)^2:=by
     rw[mul_pow,mul_pow,yy,←hr0,mul_pow]
     change W^2*(d.o*d.V)*(d.R*d.P)=(d.R^2)^2*Z₀^2
     have hmul:=congrArg (·*d.R) zid
     change (W^2*d.o*d.V*d.P)*d.R=(d.R^3*Z₀^2)*d.R at hmul
     linear_combination hmul
    have prod_eq:W*Y₀*R₀=d.R^2*Z₀:=by
     have h0:(W*Y₀*R₀+d.R^2*Z₀)^2=0:=by rw[add_pow_char _ _ 2,sqeq,CharTwo.add_self_eq_zero]
     have h1:W*Y₀*R₀+d.R^2*Z₀=0:=by by_contra hne;exact pow_ne_zero 2 hne h0
     exact add_right_cancel (h1.trans (CharTwo.add_self_eq_zero _).symm)
    have dz0:rationalDerivative Z₀=0:=by
     unfold Z₀;have hq:rationalDerivative (d.R/d.P)=0:=by rw[uv7 _ _ d.pn,←ugO,fr,zero_div]
     rw[ufR,ugO,hd,hq,uv7 _ _ (pow_ne_zero 2 d.pn),ugO,d.od,uhJ,uhJ];ring
    have dp0:rationalDerivative (W*Y₀*R₀)=0:=by rw[prod_eq,ugO,uhJ,dz0];ring
    have dpl:rationalDerivative (W*Y₀*R₀)=W*R₀*rationalDerivative Y₀:=by rw[ugO,ugO W,wd,dr0];ring
    rw[dpl] at dp0
    exact yd ((mul_eq_zero.mp dp0).resolve_left (mul_ne_zero wn r0n))
   have dx0:rationalDerivative X₀≠0:=by rw[dlx];exact dl
   have sl2:=d.abSum77 D ad cap _ dl 1 0 0 2 3 0 18 0 (-20) (-1) 4 (fun x=>by
    have ss:=sites x
    have jj:=credits x
    have lj:=disjoint75 D x
    have hp:4*uk3 D x-3*ucY D x≤atX x d.P:=by have ht:=ss.ht;clear * - ht jj;omega
    have hv:8*uk3 D x≤2*atX x d.V+8*ucY D x+atX x d.a:=by
     have hv:=ss.hv;have fj:=ss.fj;have ll:=ss.lo;have one:=ss.one;clear * - hv fj ll one jj lj;omega
    have j01:uk3 D x=0 ∨ uk3 D x=1:=jj.imp_right And.left
    have kj:uk3 D x=1 → 4≤atX x d.k ∧ 4≤atX x d.P:=by
     intro hj;rcases jj with h0|⟨_,hk1,hp1,_⟩
     ·omega
     ·have l0:ucY D x=0:=by clear * - lj hj;omega
      rw[l0] at hk1 hp1;exact ⟨by omega,by omega⟩
    have rp:(atX x d.R+atX x d.P)%2=0:=by rw[←zln x d.rn d.pn];exact even70 x (mul_ne_zero d.rn d.pn) fr
    have vl:4*uk3 D x-4*ucY D x≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
     have v0:=ss.v0;have ll:=ss.lo;clear * - v0 ll jj;omega
    obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
    obtain ⟨wl,wm,wu⟩:=zOrder77 d x wn hw
    have ue:atX x (rationalDerivative L₀)%2=0:=even70 x dl (uhJ (rationalOdd L₀))
    have ux1:atX x d.k+atX x d.R-atX x d.P-2≤2*atX x (rationalDerivative L₀):=by
     have h1:=zls x x0n dx0;rw[dlx] at h1
     have h2:=congrArg (atX x) hx0
     rw[zlp x x0n,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at h2
     norm_num only [Nat.cast_ofNat] at h2;omega
    have ux2:atX x d.R+2*atX x d.V-3*atX x d.P-2≤2*atX x (rationalDerivative L₀):=by
     have h1:=zls x l0n dl
     have h2:=congrArg (atX x) hl0
     rw[zlp x l0n,zlq x (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
        zln x d.rn (pow_ne_zero 2 d.vn),zlp x d.vn,zlp x d.pn] at h2
     norm_num only [Nat.cast_ofNat] at h2;omega
    have row:=zArith80 ss.ha ss.hk ss.ev (extra x).1.1 ss.lo ss.ek (even70 x d.onz d.od)
     hp hv j01 lj ss.ho ss.hq (even70 x d.qn qd) rp ss.fj ss.keep71 ss.qord vl (extra x).2.2 kj
     u1 u2 u3 v1 v2 v3 wl wm wu (even70 x wn wd) (zParity78 d cc oo eq hd wn wd fr hw x) ue ux1 ux2
    clear * - row;linarith only [row]) (by decide)
   have degL:2*spatialDegree (rationalDerivative L₀)≤spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P:=by
    have u:=ujh L₀ dl
    have hdeg:=congrArg spatialDegree hl0
    rw[udA l0n,ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
       uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at hdeg
    norm_num only [Nat.cast_ofNat] at hdeg;omega
   linarith only [sl2,degL]
 right
 have sl:=d.abSum77 D ad cap _ wd 1 0 0 8 0 (-4) 20 0 (-16) (-1) 4 (fun x=>by
  have ss:=sites x
  have jj:=credits x
  have lj:=disjoint75 D x
  have hp:4*uk3 D x-3*ucY D x≤atX x d.P:=by
   have ht:=ss.ht;clear * - ht jj;omega
  have hv:8*uk3 D x≤2*atX x d.V+8*ucY D x+atX x d.a:=by
   have hv:=ss.hv;have fj:=ss.fj;have ll:=ss.lo;have one:=ss.one
   clear * - hv fj ll one jj lj;omega
  have vl:4*uk3 D x-4*ucY D x≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
   have v0:=ss.v0;have ll:=ss.lo;clear * - v0 ll jj;omega
  obtain ⟨⟨_,u2,u3⟩,⟨_,_,v3⟩⟩:=d.squareOrderBounds x
  have row:=zRow78 ss.lo ss.ha ss.ho ss.hq ss.keep71 ss.hk ss.ek ss.ev hp hv
    (by clear * - jj;omega) vl (extra x).1.1 u2 u3 v3 (zOrder77 d x wn hw).1 (zls x wn wd)
  clear * - row;linarith only [row]) (by decide)
 have lim:=zTop77 d bg bn cn on hn cc oo eq hd nc hw wd
 rcases lim with lim|lim|lim|lim
 ·left
  exact ⟨by linarith only [lim,sl],zPrice79 d D ad cap sites credits extra po qd fr bg bn bt dn an cn on hn wn cc oo eq hw hd wd nc lim ext79 hw' ne⟩
 ·right;left;linarith only [lim,sl,bt]
 ·right;right;left;linarith only [lim,sl]
 ·right;right;right;linarith only [lim,sl]

theorem contactBeta78 (d:Data) {C O H W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (wn:W≠0) (wd:rationalDerivative W=0)
    (fr:rationalDerivative (d.R*d.P)=0) (vd:rationalDerivative d.V=0)
    (hn:rationalDerivative H≠0) :
    ∃ B:E,B≠0 ∧ rationalDerivative B≠0 ∧
      B^2=d.o*d.V*d.P^3/d.R^5 ∧ rationalDerivative H=W*rationalDerivative B:=by
 have p:=d.pn
 have r:=d.rn
 let t:=d.o*d.V^2/(d.R*d.P)
 let B:=(H+t)/W
 have h:=d.zIdentity78 cc oo eq hw
 have rel:H*(d.R/d.P)+d.o*d.V^2/d.P^2=(H+t)*(d.R/d.P):=by
  unfold t
  field_simp
  <;>ring
 rw[rel,mul_pow,div_pow] at h
 have bb:B^2=d.o*d.V*d.P^3/d.R^5:=by
  unfold B
  rw[div_pow]
  field_simp at h ⊢
  <;>linear_combination -h
 have bn:B≠0:=fun e=>div_ne_zero (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 p))
    (pow_ne_zero 5 r) (by rw[←bb,e,zero_pow (by decide)])
 have td:rationalDerivative t=0:=by
  unfold t
  rw[uv7 _ _ (mul_ne_zero r p),ugO,d.od,uhJ,fr]
  ring
 have e:W*B=H+t:=by rw[mul_comm];exact div_mul_cancel₀ _ wn
 have dh:=congrArg rationalDerivative e
 rw[ugO,wd,zero_mul,zero_add,ufR,td,add_zero] at dh
 exact ⟨B,bn,fun h=>hn (by rw[←dh,h,mul_zero]),bb,dh.symm⟩

set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

namespace Polar78EU
open ugQ
private theorem step78 (a:ℤ):0≤a ∨ 0≤ -a-1:=by omega
private def tbl : Lean.RArray Formula := (_qb 28 (_qb 14 (_qb 7 (_qb 3 (_qb 1 (_ql (_qo (_qg _r0) (_qg (_qa _q0 (_qk (-1)))))) (_qb 2 (_ql (_qo (_qg _r1) (_qg (_qs (_qn _r1) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-1)) _r2)) (_qg (_qs (_qn (_qa (_qk (-1)) _r2)) (_qk 1))))))) (_qb 5 (_qb 4 (_ql (_qo (_qg (_qa (_qa (_qa _q3 _r4) _r5) (_qc (-2) 6))) (_qg (_qa (_qa (_qa _q3 _q4) _r7) (_qc (-2) 8))))) (_qh _q9)) (_qb 6 (_qh _q10) (_qh (_qa (_qa _q8 (_qc (-4) 10)) (_qc 3 0)))))) (_qb 10 (_qb 8 (_qh (_qa _q4 (_qc 2 0))) (_qb 9 (_qh _q5) (_ql (_qp (_qg (_qa (_qa (_qa (_qc 2 11) _q5) (_qc (-2) 8)) (_qc (-2) 12))) (_qg (_qa (_qa (_qa (_qc (-2) 11) _r5) (_qc 2 8)) (_qc 2 12))))))) (_qb 12 (_qb 11 (_qh (_qa (_qa (_qa _q11 _r9) (_qc 8 0)) (_qc (-8) 10))) (_qh (_qa (_qa _q13 _r12) (_qk 1)))) (_qb 13 (_qh (_qa (_qa (_qa (_qa (_qa (_qk (-1)) _q8) _r3) (_qc (-2) 6)) (_qc (-7) 0)) _r14)) (_ql (_qp (_qg (_qa (_qa (_qa (_qa _q5 _q3) (_qc 3 8)) (_qc (-5) 6)) (_qc (-2) 15))) (_qg (_qa (_qa (_qa (_qa _r5 _r3) (_qc (-3) 8)) (_qc 5 6)) (_qc 2 15))))))))) (_qb 21 (_qb 17 (_qb 15 (_qh (_qa (_qa (_qc 2 2) (_qk 1)) _r15)) (_qb 16 (_ql (_qp (_qg (_qa (_qc 2 1) _r16)) (_qg (_qa (_qc (-2) 1) _q16)))) (_ql (_qp (_qg (_qa (_qa _q14 _q16) _r13)) (_qg (_qa (_qa _r14 _r16) _q13)))))) (_qb 19 (_qb 18 (_ql (_qo (_qg _r17) (_qg (_qa (_qa _r18 (_qc (-2) 6)) _r17)))) (_ql (_qo (_qg (_qa (_qa (_qa (_qc 2 11) _r4) (_qc (-2) 5)) (_qc (-3) 3))) (_qo (_qg (_qa (_qa (_qa (_qc 2 11) (_qc (-2) 18)) (_qc (-4) 8)) _r3)) (_qg (_qa (_qa (_qa (_qa (_qa (_qc 2 11) (_qc (-2) 18)) (_qc (-2) 8)) _r5) (_qc (-2) 6)) (_qc (-2) 3))))))) (_qb 20 (_qh _q7) (_qh (_qa (_qa (_qa _q3 _q17) (_qc (-4) 10)) (_qc 4 0)))))) (_qb 24 (_qb 22 (_qh (_qa (_qa (_qa (_qa (_qc 2 3) (_qc 8 0)) _q18) _r9) (_qc (-8) 10))) (_qb 23 (_qh _q17) (_ql (_qo (_qg (_qa (_qa _q3 (_qc (-4) 10)) (_qc 4 0))) (_qg (_qa _q17 (_qk (-2)))))))) (_qb 26 (_qb 25 (_qh _q0) (_qh (_qa (_qa _q14 _r15) (_qk 1)))) (_qb 27 (_qh (_qa _q14 (_qc (-2) 2))) (_ql (_qo (_qg (_qa (_qk 1) _r17)) (_qg (_qa (_qa (_qa (_qa (_qc 4 5) (_qc 4 6)) (_qk 7)) _r7) _r17))))))))) (_qb 42 (_qb 35 (_qb 31 (_qb 29 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 18) (_qc 4 6)) _r7) _r3) _q4)) (_qg (_qa (_qa (_qc 2 18) (_qc 4 6)) _r4)))) (_qb 30 (_ql (_qo (_qg (_qa (_qk 1) _r19)) (_qg (_qs (_qn (_qa (_qk 1) _r19)) (_qk 1))))) (_ql (_qp (_qg (_qa (_qc 2 19) _r4)) (_qg (_qa (_qc (-2) 19) _q4)))))) (_qb 33 (_qb 32 (_qh (_qa (_qa (_qk 1) _q7) _r17)) (_ql (_qo (_qg (_qa (_qa _q7 _q3) (_qc (-2) 4))) (_qg (_qa (_qa (_qa (_qa _q7 _q3) _r4) (_qc (-2) 18)) (_qc (-4) 6)))))) (_qb 34 (_ql (_qo (_qg (_qa (_qk 1) _r20)) (_qg (_qs (_qn (_qa (_qk 1) _r20)) (_qk 1))))) (_ql (_qp (_qg (_qa (_qc 2 20) _r5)) (_qg (_qa (_qc (-2) 20) _q5))))))) (_qb 38 (_qb 36 (_qh (_qa (_qa _q18 (_qc 2 0)) (_qc (-2) 17))) (_qb 37 (_ql (_qo (_qg (_qa (_qk 2) _r17)) (_qg (_qs (_qn (_qa (_qk 2) _r17)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-2)) _r21)) (_qg (_qs (_qn (_qa (_qk (-2)) _r21)) (_qk 1))))))) (_qb 40 (_qb 39 (_ql (_qo (_qg (_qa (_qk 3) _r19)) (_qg (_qs (_qn (_qa (_qk 3) _r19)) (_qk 1))))) (_ql (_qp (_qg (_qa (_qc 2 21) _r3)) (_qg (_qa (_qc (-2) 21) _q3))))) (_qb 41 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q3) (_qc (-2) 16)) (_qc 3 6)) (_qc (-3) 8))) (_qg (_qa (_qa (_qa (_qa (_qa _q4 _q5) _q3) (_qc (-2) 18)) (_qc (-2) 6)) (_qc (-2) 8))))) (_qh _q18))))) (_qb 49 (_qb 45 (_qb 43 (_ql (_qo (_qg (_qa (_qk (-3)) _r2)) (_qg (_qs (_qn (_qa (_qk (-3)) _r2)) (_qk 1))))) (_qb 44 (_qh (_qa (_qk 1) _r0)) (_qh (_qa (_qa _q4 (_qk 4)) (_qc (-2) 17))))) (_qb 47 (_qb 46 (_ql (_qo (_qg (_qa (_qk (-2)) _r22)) (_qg (_qs (_qn (_qa (_qk (-2)) _r22)) (_qk 1))))) (_ql (_qp (_qg (_qa (_qa (_qc 2 22) _r6) _r8)) (_qg (_qa (_qa (_qc (-2) 22) _q6) _q8))))) (_qb 48 (_ql (_qo (_qg (_qa (_qk (-5)) _r2)) (_qg (_qs (_qn (_qa (_qk (-5)) _r2)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 1) _r1)) (_qg (_qs (_qn (_qa (_qk 1) _r1)) (_qk 1)))))))) (_qb 52 (_qb 50 (_ql (_qo (_qg (_qa (_qk (-1)) _r6)) (_qg (_qs (_qn (_qa (_qk (-1)) _r6)) (_qk 1))))) (_qb 51 (_qh (_qa (_qa (_qc 2 5) (_qk 2)) _r18)) (_qh (_qa (_qa _q17 _q18) (_qc 2 6))))) (_qb 54 (_qb 53 (_ql (_qo (_qg (_qa (_qk (-3)) _r21)) (_qg (_qs (_qn (_qa (_qk (-3)) _r21)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 4) _r18)) (_qg (_qs (_qn (_qa (_qk 4) _r18)) (_qk 1)))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk (-4)) _r6)) (_qg (_qs (_qn (_qa (_qk (-4)) _r6)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-4)) _r21)) (_qg (_qs (_qn (_qa (_qk (-4)) _r21)) (_qk 1)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x8007546e18405468486a186c0c061862442c3c1c0c18185d185c000c401f002a4822144418360028201320064466800014503c320402442e800608043818085e00560460100e4c4c4428444814454846103c443600300c2e1c268004585a800f800e0c4f0c4e1c3e800d800c0c28800b800a2408544a5042103d1c4080090c1b80088002482a2c141006141b4422181880050c404852200c18228003280a8001000014103832 0x6064a08885500000000042abc1d06842c05d405a40900000000061498190000000008078c07000000000201c01f00000000261dc42f00000a02c02ba00d00000000002ba00d000000000c0c9411000000000402bc1d000000001a10b017000000001c0cbc33000000001405a40900000a02c000a00d0000000014058001
  (pS 0 (pC 18262 13 0x275848123985211d02185c8b671756d5b04df96fa0b9af2e62864574a36c390bea1048f27ac694b985992875d4063571c92541561378b903a2246d43b1704664a5b04df97084416f405cc50c8ae946d87802283d63490c4ee615d38650af856d80af85440430aeccca98d309bc331eba1430837803d6071318b34a00b6a54f5a1ca73887aea7021430837803d6871318b0d0a1841bc01eb03898c5a05aa5aaa1d13a86378b0c692a92fad534b4290b29bf14121ebaba05aa5aaa1d13a86378b0d028049d612048e61484740861722d9c5d5b56c137e5be82e6bcb98a1915d28db0e42fa84123c9eb1a52e61664a1d75018d5c7249505584de2e40e8891b50ec5c1199296c137e5c21105bd017314322ba51b61e008a0f58d24313b98574e1942be15b602be151010c2bb332a634c26f0cc7ae29a083492273e01c282c2a3949f9f829a1c93c2b9350151261378bc14d0e49e15c9a80a829349bc5a4c14d10b22218a24f6b84fe96fc83d895e9c129e5a4454308b4a6455497c9c9bca4f1618202) (pC 22374 10 0xfd02291350634c26f0cc7817f2645e00762ad24fb36c58160a831202ee00762ad2cfb36c5eefd0541890177af10830bf3eb631244785d9ab43298d9bf8a842a9cf58185a69378f6d0376f8a8462c0c26f16920a09f697270d31561f1542101916661d27609bf2d44861d2c45deb283c4a061cd032026942d3a4dfae9ea29213b22810d154347a96a528c6b9a759dd270f2944a05c0da6f16132802da8d3d68729ce21eba984ca0ab6a9593f0b1bcaaeccb29bf921c37ab84ca0aab49ed531bcb0aa0b29be434121c97aba43989f38a4ff0928715854c600cffa90e23d4d228c2c0f75995aee9244e7c2a56e4dfd278bc142f6015a629a534c26f0cc7a8e124276446271bc3d4b48a04e80c6a4b1ca1b9e9cadb49bc582b5753486984de198f5c921222d015314c62ea3284be1415aba9a434c26f0cc7a48488b4054c5318ba8b9b06))
  h (by decide +kernel)
theorem row {a k p v r i l j o q c h z y b n:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (qev:q%2=0) (oev:o%2=0) (high:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (keep:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c∨2*a+4*p+v≤2*c∨2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (tv2:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (wz:z%2=0)
 (bs:2*b=o+v+3*p-5*r) (db:b-b%2≤n) (bd:y=n+z) :
 0≤ -p+v+2*r+7*l+n:=by
 by_contra! bad
 have f0 : 0 ≤ (-l) ∨ 0 ≤ l+(-1) := by clear * - hi il;omega
 have f1 := step78 ((-(z/2)))
 have f2 := step78 ((-1)+(-(b/2)))
 have f3 : 0 ≤ v+(-k)+(-o)+(-2)*r ∨ 0 ≤ v+k+(-q)+(-2)*p := by clear * - tv;omega
 have f4 : 0 ≤ i := by clear * - hi;omega
 have f5 : 0 ≤ j := by clear * - hj;omega
 have f6 : 0 ≤ p+(-4)*j+(3)*l := by clear * - hp;omega
 have f7 : 0 ≤ k+(2)*l := by clear * - hk;omega
 have f8 : 0 ≤ o := by clear * - ho;omega
 have f9 : (0 ≤ (2)*c+o+(-2)*p+(-2)*h ∧ 0 ≤ (-2)*c+(-o)+(2)*p+(2)*h) := by clear * - hh;omega
 have f10 : 0 ≤ c+(-i)+(8)*l+(-8)*j := by clear * - co;omega
 have f11 : 0 ≤ y+(-h)+(1) := by clear * - dy;omega
 have f12 : 0 ≤ (-1)+p+(-v)+(-2)*r+(-7)*l+(-n) := by clear * - bad;omega
 have f13 : (0 ≤ o+v+(3)*p+(-5)*r+(-2)*b ∧ 0 ≤ (-o)+(-v)+(-3)*p+(5)*r+(2)*b) := by clear * - bs;omega
 have f14 : 0 ≤ (2)*(b/2)+(1)+(-b) := by clear * - ha;omega
 have f15 : (0 ≤ (2)*(z/2)+(-z) ∧ 0 ≤ (-2)*(z/2)+z) := by clear * - wz;omega
 have f16 : (0 ≤ n+z+(-y) ∧ 0 ≤ (-n)+(-z)+y) := by clear * - bd;omega
 have f17 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - ha;omega
 have f18 : 0 ≤ (2)*c+(-k)+(-2)*o+(-3)*v ∨ 0 ≤ (2)*c+(-2)*a+(-4)*p+(-v) ∨ 0 ≤ (2)*c+(-2)*a+(-2)*p+(-o)+(-2)*r+(-2)*v := by clear * - cc;omega
 have f19 : 0 ≤ q := by clear * - hq qev;omega
 have f20 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - fv;omega
 have f21 : 0 ≤ (2)*v+(8)*l+a+(-i)+(-8)*j := by clear * - hv;omega
 have f22 : 0 ≤ (max 0 (-(a+2*r))) := by clear * - ha;omega
 have f23 : 0 ≤ v+(-4)*j+(4)*l ∨ 0 ≤ (max 0 (-(a+2*r)))+(-2) := by clear * - fv ev;omega
 have f24 : 0 ≤ l := by clear * - hi il;omega
 have f25 : 0 ≤ n+(-b)+(1) := by clear * - db;omega
 have f26 : 0 ≤ n+(-2)*(b/2) := by clear * - db;omega
 have f27 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ 0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))) := by clear * - po;omega
 have f28 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - t3;omega
 have f29 := step78 ((1)+(-(k/2)))
 have f30 : (0 ≤ (2)*(k/2)+(-k) ∧ 0 ≤ (-2)*(k/2)+k) := by clear * - ek;omega
 have f31 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - hq;omega
 have f32 : 0 ≤ q+v+(-2)*k ∨ 0 ≤ q+v+(-k)+(-2)*a+(-4)*r := by clear * - tk;omega
 have f33 := step78 ((1)+(-(o/2)))
 have f34 : (0 ≤ (2)*(o/2)+(-o) ∧ 0 ≤ (-2)*(o/2)+o) := by clear * - oev;omega
 have f35 : 0 ≤ a+(2)*l+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f36 := step78 ((2)+(-(max 0 (-(a+2*r)))))
 have f37 := step78 ((-2)+(-(v/2)))
 have f38 := step78 ((3)+(-(k/2)))
 have f39 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f40 : 0 ≤ k+o+v+(-2)*z+(3)*r+(-3)*p ∨ 0 ≤ k+o+v+(-2)*a+(-2)*r+(-2)*p := by clear * - zu;omega
 have f41 : 0 ≤ a := by clear * - ha;omega
 have f42 := step78 ((-3)+(-(b/2)))
 have f43 : 0 ≤ (1)+(-l) := by clear * - hl;omega
 have f44 : 0 ≤ k+(4)+(-2)*(max 0 (-(a+2*r))) := by clear * - high;omega
 have f45 := step78 ((-2)+(-((r+p)/2)))
 have f46 : (0 ≤ (2)*((r+p)/2)+(-r)+(-p) ∧ 0 ≤ (-2)*((r+p)/2)+r+p) := by clear * - rp;omega
 have f47 := step78 ((-5)+(-(b/2)))
 have f48 := step78 ((1)+(-(z/2)))
 have f49 := step78 ((-1)+(-r))
 have f50 : 0 ≤ (2)*o+(2)+(-a) := by clear * - keep;omega
 have f51 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - ha;omega
 have f52 := step78 ((-3)+(-(v/2)))
 have f53 := step78 ((4)+(-a))
 have f54 := step78 ((-4)+(-r))
 have f55 := step78 ((-4)+(-(v/2)))
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf l) (.leaf (z/2))) (.branch 3 (.leaf (b/2)) (.branch 4 (.leaf v) (.leaf k)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf r) (.leaf q))) (.branch 9 (.leaf p) (.branch 10 (.leaf i) (.leaf j))))) (.branch 17 (.branch 14 (.branch 12 (.leaf c) (.branch 13 (.leaf h) (.leaf y))) (.branch 15 (.leaf n) (.branch 16 (.leaf b) (.leaf z)))) (.branch 20 (.branch 18 (.leaf (max 0 (-(a+2*r)))) (.branch 19 (.leaf a) (.leaf (k/2)))) (.branch 21 (.leaf (o/2)) (.branch 22 (.leaf (v/2)) (.leaf ((r+p)/2))))))) ⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨⟨f3,f4⟩,⟨f5,f6⟩⟩⟩,⟨⟨f7,⟨f8,f9⟩⟩,⟨⟨f10,f11⟩,⟨f12,f13⟩⟩⟩⟩,⟨⟨⟨f14,⟨f15,f16⟩⟩,⟨⟨f17,f18⟩,⟨f19,f20⟩⟩⟩,⟨⟨f21,⟨f22,f23⟩⟩,⟨⟨f24,f25⟩,⟨f26,f27⟩⟩⟩⟩⟩,⟨⟨⟨⟨f28,⟨f29,f30⟩⟩,⟨⟨f31,f32⟩,⟨f33,f34⟩⟩⟩,⟨⟨f35,⟨f36,f37⟩⟩,⟨⟨f38,f39⟩,⟨f40,f41⟩⟩⟩⟩,⟨⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨f49,⟨f50,f51⟩⟩,⟨⟨f52,f53⟩,⟨f54,f55⟩⟩⟩⟩⟩⟩
end Polar78EU

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

namespace Polar78EW
open ugQ
private theorem step78 (a:ℤ):0≤a ∨ 0≤ -a-1:=by omega
private def tbl : Lean.RArray Formula := (_qb 45 (_qb 22 (_qb 11 (_qb 5 (_qb 2 (_qb 1 (_ql (_qo (_qg _r0) (_qg (_qa _q0 (_qk (-1)))))) (_ql (_qo (_qg (_qa (_qk 1) _r1)) (_qp (_qg (_qa _q1 (_qk (-2)))) (_qg (_qa (_qa _r2 (_qc (-2) 3)) _r1)))))) (_qb 3 (_ql (_qo (_qg (_qa (_qa _q4 (_qc (-4) 5)) (_qc 4 0))) (_qg (_qa _q1 (_qk (-2)))))) (_qb 4 (_ql (_qo (_qg _r6) (_qg (_qa _q6 (_qk (-1)))))) (_ql (_qo (_qg (_qa (_qk (-1)) _r7)) (_qg (_qs (_qn (_qa (_qk (-1)) _r7)) (_qk 1)))))))) (_qb 8 (_qb 6 (_ql (_qo (_qg (_qa (_qk (-1)) _r8)) (_qg (_qs (_qn (_qa (_qk (-1)) _r8)) (_qk 1))))) (_qb 7 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qc 2 9) _r10) _r11) _r4) (_qc (-3) 3)) (_qc 3 6))) (_qg (_qa (_qa (_qa (_qc 2 9) (_qc (-2) 2)) (_qc (-5) 3)) _q6)))) (_ql (_qo (_qg _r1) (_qg (_qa (_qa _r2 (_qc (-2) 3)) _r1)))))) (_qb 9 (_ql (_qo (_qg (_qa (_qa (_qa _q11 (_qc 2 3)) _r4) _q10)) (_qg (_qa (_qa (_qa (_qa _q11 (_qc 2 3)) _r12) (_qc (-2) 6)) (_qc 2 10))))) (_qb 10 (_qh (_qa _q0 _r13)) (_qh _q5))))) (_qb 16 (_qb 13 (_qb 12 (_qh (_qa (_qa _q1 _q2) (_qc 2 3))) (_qh (_qa (_qa (_qa _q4 _q1) (_qc (-4) 5)) (_qc 4 0)))) (_qb 14 (_qh (_qa (_qa (_qc 2 11) (_qk 2)) _r2)) (_qb 15 (_ql (_qp (_qg (_qa (_qa (_qa (_qc 2 14) _q11) (_qc (-2) 6)) (_qc (-2) 15))) (_qg (_qa (_qa (_qa (_qc (-2) 14) _r11) (_qc 2 6)) (_qc 2 15))))) (_qh (_qa (_qa (_qa _q14 _r13) (_qc 8 0)) (_qc (-8) 5)))))) (_qb 19 (_qb 17 (_qh (_qa (_qa _q16 _r15) (_qk 1))) (_qb 18 (_qh (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qa (_qk (-1)) (_qc (-6) 6)) _r4) (_qc 3 3)) (_qc 2 13)) (_qc (-25) 0)) (_qc 17 5)) _r16) (_qc (-3) 7))) (_qh (_qa (_qa _q7 _r9) (_qk 1))))) (_qb 20 (_qh (_qa (_qa (_qc 2 8) (_qk 1)) _r9)) (_qb 21 (_ql (_qo (_qg (_qa (_qa (_qa (_qc 2 14) _r10) (_qc (-2) 11)) (_qc (-3) 4))) (_qo (_qg (_qa (_qa (_qa (_qc 2 14) (_qc (-2) 2)) (_qc (-4) 6)) _r4)) (_qg (_qa (_qa (_qa (_qa (_qa (_qc 2 14) (_qc (-2) 2)) (_qc (-2) 6)) _r11) (_qc (-2) 3)) (_qc (-2) 4)))))) (_ql (_qo (_qg (_qa (_qa _q12 _q4) (_qc (-2) 10))) (_qg (_qa (_qa (_qa (_qa _q12 _q4) _r10) (_qc (-2) 2)) (_qc (-4) 3)))))))))) (_qb 33 (_qb 27 (_qb 24 (_qb 23 (_qh (_qa (_qa _q6 (_qc (-4) 5)) (_qc 3 0))) (_qh _q12)) (_qb 25 (_qh _q2) (_qb 26 (_qh _q0) (_qh _q11)))) (_qb 30 (_qb 28 (_ql (_qo (_qg (_qa (_qa (_qa _q12 (_qc 2 6)) _r10) _r4)) (_qg (_qa (_qa (_qa (_qa _q12 (_qc 2 6)) (_qc (-2) 10)) _r11) (_qc (-2) 3))))) (_qb 29 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qc 2 2) (_qc 4 3)) _r12) _r4) _q10)) (_qg (_qa (_qa (_qc 2 2) (_qc 4 3)) _r10)))) (_ql (_qo (_qg (_qa _q2 (_qc 2 3))) (_qg (_qa (_qa (_qk (-1)) _r2) (_qc (-2) 3))))))) (_qb 31 (_qh _q1) (_qb 32 (_qh (_qa _q10 (_qc 2 0))) (_qh (_qa _q7 (_qc (-2) 8))))))) (_qb 39 (_qb 36 (_qb 34 (_ql (_qo (_qg (_qa (_qk (-1)) _r17)) (_qg (_qs (_qn (_qa (_qk (-1)) _r17)) (_qk 1))))) (_qb 35 (_qh _q13) (_qh (_qa (_qa (_qc 2 17) (_qk 1)) _r15)))) (_qb 37 (_ql (_qo (_qg _r3) (_qg (_qs (_qn _r3) (_qk 1))))) (_qb 38 (_qh (_qa _q16 (_qc (-2) 17))) (_ql (_qo (_qg _r18) (_qg (_qs (_qn _r18) (_qk 1)))))))) (_qb 42 (_qb 40 (_ql (_qp (_qg (_qa (_qa (_qc 2 18) _r3) _r6)) (_qg (_qa (_qa (_qc (-2) 18) _q3) _q6)))) (_qb 41 (_qh (_qa (_qa (_qa (_qa (_qc 2 4) (_qc 8 0)) _q2) _r13) (_qc (-8) 5))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa _q10 _q11) _q4) (_qc (-2) 9)) (_qc 3 3)) (_qc (-3) 6))) (_qg (_qa (_qa (_qa (_qa (_qa _q10 _q11) _q4) (_qc (-2) 2)) (_qc (-2) 3)) (_qc (-2) 6))))))) (_qb 43 (_ql (_qo (_qg (_qa (_qa (_qa _q4 _r10) _r11) (_qc (-2) 3))) (_qg (_qa (_qa (_qa _q4 _q10) _r12) (_qc (-2) 6))))) (_qb 44 (_ql (_qo (_qg _r5) (_qg (_qs (_qn _r5) (_qk 1))))) (_ql (_qo (_qg (_qa (_qa (_qa (_qa _q16 _q3) _q6) _r19) (_qk 1))) (_qg (_qa (_qa (_qa (_qa _q16 _q3) (_qc (-2) 6)) _r2) (_qk 1))))))))))) (_qb 68 (_qb 56 (_qb 50 (_qb 47 (_qb 46 (_ql (_qp (_qg (_qa (_qa (_qa (_qc 2 14) (_qc 2 6)) _r4) (_qc (-2) 19))) (_qg (_qa (_qa (_qa (_qc (-2) 14) (_qc (-2) 6)) _q4) (_qc 2 19))))) (_qh (_qa (_qa _q2 (_qc 2 0)) (_qc (-2) 1)))) (_qb 48 (_ql (_qo (_qg _r20) (_qg (_qs (_qn _r20) (_qk 1))))) (_qb 49 (_qh (_qa (_qa (_qc 2 20) (_qk 1)) _r19)) (_ql (_qo (_qg (_qa (_qa (_qa _q16 _q3) _q6) (_qc (-2) 20))) (_qg (_qa (_qa (_qa _q16 _q3) _r6) (_qc (-2) 21)))))))) (_qb 53 (_qb 51 (_qh (_qa (_qa (_qa (_qc 2 21) (_qk 1)) _r2) _r6)) (_qb 52 (_ql (_qo (_qg (_qa (_qk 1) _r1)) (_qg (_qa (_qa (_qa (_qa (_qc 4 11) (_qc 4 3)) (_qk 7)) _r12) _r1)))) (_qh (_qa (_qa (_qk 1) _q12) _r1)))) (_qb 54 (_ql (_qo (_qg (_qa (_qa (_qa (_qa (_qa (_qc 2 2) (_qc 2 3)) (_qc 2 6)) _r10) _r11) _r4)) (_qp (_qg (_qa (_qa (_qa (_qc 2 2) (_qc 5 3)) _r6) (_qc (-2) 9))) (_qg (_qa (_qa (_qa (_qc (-2) 2) (_qc (-5) 3)) _q6) (_qc 2 9)))))) (_qb 55 (_ql (_qo (_qg (_qa (_qk 5) _r2)) (_qg (_qs (_qn (_qa (_qk 5) _r2)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-4)) _r3)) (_qg (_qs (_qn (_qa (_qk (-4)) _r3)) (_qk 1))))))))) (_qb 62 (_qb 59 (_qb 57 (_ql (_qo (_qg (_qa (_qk 1) _r22)) (_qg (_qs (_qn (_qa (_qk 1) _r22)) (_qk 1))))) (_qb 58 (_ql (_qp (_qg (_qa (_qc 2 22) _r10)) (_qg (_qa (_qc (-2) 22) _q10)))) (_ql (_qo (_qg (_qa (_qk 2) _r11)) (_qg (_qs (_qn (_qa (_qk 2) _r11)) (_qk 1))))))) (_qb 60 (_ql (_qo (_qg (_qa (_qk 1) _r23)) (_qg (_qs (_qn (_qa (_qk 1) _r23)) (_qk 1))))) (_qb 61 (_ql (_qp (_qg (_qa (_qc 2 23) _r11)) (_qg (_qa (_qc (-2) 23) _q11)))) (_ql (_qo (_qg (_qa (_qk (-2)) _r24)) (_qg (_qs (_qn (_qa (_qk (-2)) _r24)) (_qk 1)))))))) (_qb 65 (_qb 63 (_ql (_qp (_qg (_qa (_qc 2 24) _r4)) (_qg (_qa (_qc (-2) 24) _q4)))) (_qb 64 (_ql (_qo (_qg (_qa (_qk 2) _r1)) (_qg (_qs (_qn (_qa (_qk 2) _r1)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-2)) _r18)) (_qg (_qs (_qn (_qa (_qk (-2)) _r18)) (_qk 1))))))) (_qb 66 (_ql (_qo (_qg (_qa (_qk 3) _r22)) (_qg (_qs (_qn (_qa (_qk 3) _r22)) (_qk 1))))) (_qb 67 (_ql (_qo (_qg (_qa (_qk 4) _r1)) (_qg (_qs (_qn (_qa (_qk 4) _r1)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 6) _r11)) (_qg (_qs (_qn (_qa (_qk 6) _r11)) (_qk 1)))))))))) (_qb 79 (_qb 73 (_qb 70 (_qb 69 (_ql (_qo (_qg (_qa (_qk 3) _r23)) (_qg (_qs (_qn (_qa (_qk 3) _r23)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 1) _r20)) (_qg (_qs (_qn (_qa (_qk 1) _r20)) (_qk 1)))))) (_qb 71 (_ql (_qo (_qg (_qa (_qk (-3)) _r24)) (_qg (_qs (_qn (_qa (_qk (-3)) _r24)) (_qk 1))))) (_qb 72 (_ql (_qo (_qp (_qg (_qa (_qa (_qc 2 10) _r12) _r4)) (_qg (_qa (_qa (_qc (-2) 10) _q12) _q4))) (_qo (_qp (_qg (_qa (_qa (_qc 2 2) (_qc 4 3)) _r10)) (_qg (_qa (_qa (_qc (-2) 2) (_qc (-4) 3)) _q10))) (_qp (_qg (_qa (_qa (_qa (_qa (_qc 2 2) (_qc 4 3)) _r12) _r4) _q10)) (_qg (_qa (_qa (_qa (_qa (_qc (-2) 2) (_qc (-4) 3)) _q12) _q4) _r10)))))) (_ql (_qo (_qg (_qa (_qa (_qa _q6 (_qc 3 0)) (_qc (-4) 5)) (_qk (-1)))) (_qp (_qg (_qa (_qa (_qc 4 5) _r6) (_qc (-3) 0))) (_qg (_qa (_qa (_qc (-4) 5) _q6) (_qc 3 0))))))))) (_qb 76 (_qb 74 (_qh (_qa (_qk 1) _r0)) (_qb 75 (_ql (_qo (_qg (_qa (_qk (-4)) _r20)) (_qg (_qs (_qn (_qa (_qk (-4)) _r20)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-5)) _r20)) (_qg (_qs (_qn (_qa (_qk (-5)) _r20)) (_qk 1))))))) (_qb 77 (_ql (_qo (_qg (_qa (_qk (-3)) _r17)) (_qg (_qs (_qn (_qa (_qk (-3)) _r17)) (_qk 1))))) (_qb 78 (_qh (_qa _q19 (_qc (-2) 20))) (_ql (_qo (_qg (_qa (_qk (-1)) _r3)) (_qg (_qs (_qn (_qa (_qk (-1)) _r3)) (_qk 1))))))))) (_qb 85 (_qb 82 (_qb 80 (_ql (_qo (_qg _r9) (_qg (_qs (_qn _r9) (_qk 1))))) (_qb 81 (_ql (_qo (_qg _r13) (_qg (_qa _q13 (_qk (-1)))))) (_ql (_qo (_qg _r2) (_qg (_qs (_qn _r2) (_qk 1))))))) (_qb 83 (_qh (_qa (_qa _q10 (_qk 4)) (_qc (-2) 1))) (_qb 84 (_ql (_qo (_qg (_qa (_qk 3) _r11)) (_qg (_qs (_qn (_qa (_qk 3) _r11)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 3) _r1)) (_qg (_qs (_qn (_qa (_qk 3) _r1)) (_qk 1)))))))) (_qb 88 (_qb 86 (_ql (_qo (_qg (_qa (_qk (-4)) _r24)) (_qg (_qs (_qn (_qa (_qk (-4)) _r24)) (_qk 1))))) (_qb 87 (_ql (_qo (_qg (_qa (_qk (-7)) _r3)) (_qg (_qs (_qn (_qa (_qk (-7)) _r3)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk 5) _r1)) (_qg (_qs (_qn (_qa (_qk 5) _r1)) (_qk 1))))))) (_qb 89 (_ql (_qo (_qg (_qa (_qk (-4)) _r18)) (_qg (_qs (_qn (_qa (_qk (-4)) _r18)) (_qk 1))))) (_qb 90 (_ql (_qo (_qg (_qa (_qk 7) _r11)) (_qg (_qs (_qn (_qa (_qk 7) _r11)) (_qk 1))))) (_ql (_qo (_qg (_qa (_qk (-3)) _r20)) (_qg (_qs (_qn (_qa (_qk (-3)) _r20)) (_qk 1))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 peelBPEFalse c tbl 0x2c0c08580828404a0c482c1a0c382ca60c22449800921854108f140454640418086c444260aa2c3614181450105b8011509404842c664022802a8024184e1c08080e04a80c0e249e4c9a8060805f805e805d805c0c03805b0c66805a80598058003280578056484c2c10283880558054805328a434a0805280518050804f804e804d804c4058804b804a80498048184f086480470838804680458005804430368043040e8042288f8025804124243c203828085c001280200c108040803f40620c6e803e8021803d803c803b8018803a803980383068081680198037800a8036302e8035803480098014803328548032105080318030802f0c3a802e081a800f802d802c802b0c0c4c600c4e283e043c802980288027385b381d141480265096181d80132c28800c0c160c540416381e180c102a0c9c3450802380220c4f2c1d800e801f1018801e107c801d28363412801c0404801b344480040402607a8012142c1022800b800108030466182c801a145680030000801780108016608c0830801510041c241054107d800680024880800d085018062c3480078008083a8000 0x282a024cc16b81e00000d07d0059c41010770165a099c2500000b0d4049a83f000000000a0a989100000217460bc0590282ae07c201b069000004014402283900000318d2069c250507e601c627883900000601ca0a90050605e5054000900500000000141c980700000201141c983700001008de10ac35000005054c168831000009034e12942d000000005a09ac35000005054802b82900000802d21380910200a3045a099c25000000000202a8a5000000000402405900001008e831cc61058d6d04d2069c250481a7094a2b9005000000001a0994570189ea0452069c25000000000a1690050000000002078817000001015834a8a500000d04d0059c4100002d04d61aa83f0282a4014608980d0507260dd2069c250703e9034e12902300000802d2139c2500000802d21388390300e505400090050006650b5a099c250000250b5a099c2500000c0bd61a9807000000000c06942d0586ed04d2069c25000000015a099c250282a0004c1684050000030452069c2500000b0d4000a83f00066117460bc0590200b008de10b81f0000000008069415000000001834a83900000201141c98070000000002018c17000000000627a81108932f11e010ac35000005054000901900000000042e8c040282a024cc16907d000000000049a83f000009034e129023000000000049b41300000708d212ac0d000000000201b069000000000a2b900500001008de10b81e040167104a0a982d0000000012361c250000181ec000b41300001008e62cb81f000012134019b413000000001817ac35000000000000a83f000000000201881700000802d2138c1108933012c000b41300000000224cbc47000005054000982d000000000202b06900000000224cc04b00000000161aa83f000005054049982d00000d04d2069c2500001008de10b829000000000a0a9005000000000019b4130000000010059c41000000000a0a809300001008e62cb85c00001008de10b81f000000000a0a982d000000000a0a8001000000001a099c25000000001005a427000000000000b413000000002011bc210000000012069c25
  (pS 0 (pS 1 (pS 2 (pS 3 (pC 18278 12 0x1b9fc66b4f6c07133a8c2cc7b9fc66a1aa62e14094a2c3cc7ede16c990b61660cdcfe335c0e9cf6ce470b2373f8dd4593a1428e3b8784458522996211cc2c96290c737928547d358b703229d2ec238132a4a796e8cb34e75358b3160e5bcd485476e9661b29a69a63e9e69c2a3298cc5b86c659a73a9ac598cb79a80a8edd2cc346d8334d35e4c15184d653198f70659a73a9ac598cb79a80a8edd2cc36534d34c7d3cd3854653198b70d88196211cc2c96290c73714374d62dc0c8a74bb08e04ca929e5ba9729b603e5907c730702ac90c3986ca69a6b9061dc063316e1b4b94db01f2c83e3a0539218730d1b60cd34d719304d713198f30d94d34d720c3b80c662db3820a0cb108e6164b148639b8a1ba6b1661b2886730ad9c0c8a74bb08e04ca929e5ba503df0df7298cb10f922bc4d32d2b31df2331f258160dc86faf26cb6c2a316122992ecc50a5494e2319d32b8482635988952b5563b9354ea4b148639b8a1ba6b16122992ecc50a5494e2319d32b8482635988952b5563b9354e944960583721beb8d16d84ee2c245325db8a969c2778ce8e6570904c6b3112a56aac7726a9d287061b284a6980b493870b7118cf3db0c9868db0e8c05a4a0385b88c679e40257b992ede4b9661d2a38ccc7518cf5c24131acc44a95aab1dc9aa095ee64bb7152cac3a604cc7618cf5c24131acc44a95aab1dc9aa5012bdcc976e2e59874c1998ea319eb8482635988952b5563b9354a065592b98abaa36c3a3016b0e16e2319e7901c30508) (pC 22374 11 0x28042b7d3d393268c28ea564a9299d680234242770ea0ada338c89b78686618fad60d49b1d25e09605fa80ca09dc39a92691886f3f5d29d3734d4c59a9269189621bcfd74a84dcc3903524c7525d44bd78989469dad4309dc5a8429267b4ceb5443ccbe8eb969a984ee2d5812af4b3dcb6fa3ae4b6e696984efd89901ed58354017ea01d72b2ab89dc5aa515860ea564a9299d680234242770e4d8ea564bc10cc709dc38c1d4ac952533ad00468484ee1d095f28e92f0433202770e30828042b7d3d393268c29a86e9491f8e47f9d2a55b479231415b46719136f0d0cc31e421a3a92eb52e1808c51461c610aa1405b3218a30e421b0b800e90450518718a1415b46719136f0d0cc31e6a1aa1d6ec3ba0e63427f0a2e93e97b9a86a4741cc664fc28b178a97bf6cc619c2e34725252518c62ef0c504339b66aa45bc3908f6ae9e1bee5396f001d330770e3086736cd548b787219ad9b5522de1c610219cdb35522de1c931d5ce7b7546df5e5ab4c6a61518b184339b66aa45bc3cc63dab1b6acd7001d22baa3119ac58c504339b66aa45bc3909278da460218a30e31410ce6d9aa916f0e4335b36aa45bc38c2039415b46719136f0d0cc31e4249e3691808d59ca30e4335b36aa45bc39018a0ada338c89b78686618f2124f1b48c04fae9509b98718a0ada338c89b78686618f219ad9b5522de1c61050a0ada338c89b78686618f2124f1b48c0431461c866b66d548b78720314389962b54)) (pC 4369 1 0x2c8485)) (pS 2 (pC 18198 7 0x196925a338c3c8ebb1a6cb65366de467d1941b9e4ee2d438da4e8b258930736b984ee3c64ac52754f331813966c2a31ea1ca93a2f4c8bff670e6d7336c2772632475d8ea9e6e813b361d43952745e9917fece1cdae66d84ee4c62891d763aa7998da9cb9b49dc5c8ebd5caec653d4eb926d84ee2c6286c521217338) (pS 3 (pC 22647 17 0xf19688718714ea37d3920546150767e473217acda4a316b029bb6eb23fb12628d6112c5a0ecfc8e642f59b49462d60310767e473717acda4771683b3f239b8bd66d23b8b0c2814ea37d3920546145376dd647f624c51ac2258b0c41d9f91cc85eb36928c5a0ecfc8e642f59b49462c3160a0e0a4282b33c65a21c61c53a8df4e481518514ddb7591fd893146b08962c311556650bf72d30e30f7399a67c5d6a06c2d27290a861c14d6999a675ad3674f44abb5619b0e0b2a36b02b9eb5a5d3d12aed5866c3c63122dcb7799d6a06db22d29186922c5a2d22be4cf64ada362f9994722d2b4916512c5b122de23d22bf6dcb6e8a8ade7b333ad60a30f15789d70f88f30b108b682ea2a73ea6d60d70dd93670755b0cd87868445b417c96d15e0cab53972d48e30f04f452141598d69bd85fbd6b4ba916e9d2128c3c150ab22a9998e3c0fbc2d9320b61600fbdec2ff8c2f0adcd9670ea2b74eb22baac66ea73eac921b759430e52141599d1face1d054e5f64b4a38c3b80a751b0b49ce8982a184a316508a6b4b6f7c1d6b493f6d5666c3aed1b59c1d6b493f6d5466c3bd4150ab22a9998e3c0fbc2d9320b61600fbdee945485d856e6c290a0acc5083b3f2e590bd66d2518b41d9f972c85eb36928c58620ecfcb9642f59b49462d0767e5cb217acda4a316185083b3f2e590bd66d2518b41d9f972c85eb36928c58614148505666a583836) (pC 22374 5 0x1e32d11c61d4b33dd46fa7a7270d18514ddb7591fd89314d61258b18a0ad84f4e3286df50e93cd726854b2eb3b7d955bd7fb12c2e6c3948505cc32c38)))) (pS 1 (pS 2 (pS 3 (pS 8 (pS 6 (pS 29 (pC 22647 12 0xb9c098500793d63f89f6128c359344dc6a5e4451461c331942ec32148e15fb7cd5465bc229e4331e898160de39334870110128c3c82c052a1974c09850072231f8c308ee3d74375646e74f4c589da875a477168b1a1ae2db526224ed21dc38663285d864291c2a266da164114a5187580a7a542832c5cdf467a87d72028b5229e7f835c6a54b2b48f693baadc06a9ded49824587980cc650bb0c8523857edf355196f08a790cc7a877ab1a4615095f2d66dd877419d247a954d84b940b06dc3c0075d3a15a6530ade2d8b3bed85770b8d1c94948a30c62e515a11a8acf8cd90e28c3c0482c052a14416258e9c03c9c25186b17058963a700e38c308ee2ca20b02c1b58e9c039011dc3944743c4db170a722ea5a833a02ba4d71d8cd03162da8a2f46367a9c518786eda602428f23cb0a04848b0e502dd7701b23ff4650ee1f755b80d53bda93048b0ea851310d0e35c79d2611c2c376d3b2f9d261161e6200331942ec32148e15fb7cd5465bc229e4331e89eab3e789047286128c5c82c0663285d864291c2a266da164114a5187582819e6d1b9d01f7e4d34c8aaa61dc2298f0cc650bb0c8523850cc650b171681a69ca470afdbe6aa32de114f2198fcee44d9643f06c5ce45d4b50679ac7a159ee3b2ade0310c7e77db0aee171a39292914618c5ca4235159f19b21c51878090625854280a8e) (pC 22391 9 0x46480ff25125afe686c381a824796844daec46d5ec45bcd69ef041f034862614594663e608b0a45191136be598470265494f2c2823ce3dd8834a96bb5462706db91167ac06cc5d6ba3b3e5606f56438d9ecee3e61fb7cf23fcd24ad51cb1c74a28a12be5d567cf1c8ff349515461781b20fdbe6aa35bc253c8cc7a12be5acdbb0ee833a48f52a9b20fdbe6aa35bc253c8cc7e77a46e7442ba9e4709d8f42b01e5bf99fca4bf657842bd619e8833f26d45e8459dac32b6fd687292f4e53060319a47e940d878a11c0a091c2c048312c0560f6a88c7421a4ba58b5749461f07b54463a10d25d2c490eaca3165183da01f34434c518728966a)) (pC 14183 6 0x17180621875cc627d71ea9dd8834e9d76d1896af5c6e203e27266d185f1b622419c9547184854f22fa82058c561a5162fd416268a50fd968c4bd1d0b6a28bd18d9ea728c3c252ae180c261db90909dc3c2570b18c85b0b002da2d35195118a39d430f3851baadc06c37a220396869458b2898)) (pS 42 (pC 5991 7 0x783703a54a960276a3da4916148be36c4483392a8e3090a0816d4517a31b3d4e518798f06e074a952c04ed47b4922c2917c6d8890672551c61214102dd770dfae13b30ee1e60a3b344dc6a5c54cac7717baadc06a9ded49828b0f3032233a598470265494f2c28a3c1ae352a595a8f6922da8a2f46367a9ca30f301223325998a14a929c4633a6570904c6b3112a56aac77265415e0d71a952cad47b4916ebb86fd709d98770f301223325998a14a929c4633a6570904c6b3112a56aac7726541451e0d71a952cad47b49dd56e0354ef6a4c14587980911992ccc50a5494e2319d32b8482635988952b5563b932a0a280c) (pS 7 (pC 14455 7 0x1718062185ae3189f5c7aa77620d3a5aed51896af5c6e203e27266a8c2f8db1120ce4a51c612153c8bea0816314c349162fd416268a50becaa312f4742da8a2f46367a9c518784a55c30184c3b721211dc3c2570b18c82d858016d169a8ca88c28e72861e70a3755b80d86f444072a86922c5944c5caf7cda1f4c6aaa713ed23bc4432705af6b1d1d40f2709461ac5c16bdac7475038e30c23b8b2882c0b5ceb563a3a81c908ee1ca23a1e26f10b09ae6747e922c318f828619f37d1c282917a1ecd735c51bd646844bd3988007d2bdf1681aa6ea811c2b76b9d6a072f4f94db81beb63daeb1fc9ac26471a1583000fa50354f8711c2e0f6c003e940ecbd2d022c3cb0f61209ae6063a6ba74284c7e5bd2598f0a62808e0c) (pC 22631 10 0x2ed254041688f35028c3aef2d255ab05a23cd48a30f38bba01f520ed11e68f729a86da4a31670bbaa5807c4c65360e5bcd58d389462d77403ea41da23cd6548e349462ce0d9749bb0867a630477b4b0c950111dc2aeb8da54c4453b4203b8719119d2cc238132a453cb0a9c5d86c1b058c8384770e74ba4dd8433d31823bda586142ee807d483b4479a3da8a3a923db44316ba4dd8433d31823bda5861422c150a0206d15d4cc8591348ee2e1226f10b099b86fb485438477b4f0c86871ae3ce9311c2c376d3b2f9d261161e60644674b308e04ca914f2c64448a5cb3314295229c4619d32b8605403d4a8088ee17ce32a7222a8c2eeda765ca9c88c150c3cc4e2ec360db4d8c8384770e8b8a258888fc3bd2ec360db4d8c8384770e8b8a25888570af4bb0d836d36320e11dc3a289636d615700cc54c3bd15472ec360db4d8c8384770e8b056db591fc0786eb70d254c3a2b6ac601c187a44d2681592962e01ea38ebce3dd8834a9d76d189f5058986943af5a31275836dee9177a2a51ee45aece1bad6130e922e93e6033a604d5f4354f84ed8fd245843b1f836dee9177a2a51ee45aece1bad6130e922e93e61173c147fd0d53315ab09162d031f051fccd5fb37a378107cdb2d412cc2458b988e8ac9bc995e1bec543b547725019891dc3f9c654e786fb328c2e0db7ba45de8a947b916bb386eb584c3a48ba4f989c1eee71836dc56458a8bf0dd662e5ae86a3f0ee2c7bb9c60db715a0545c6d5c062e5aec0c7e11dc5d150470660f6c14593a122c0786eb70f4b88da1dc3e0f6c003e68d97d311a43b8780966a19119d2cc238132a453cb0911992ccc50a548a7118674cae12098d662254ad2ac3b932a0c0a52)))) (pC 22294 5 0x24a3da143cef820e2389a434330c5c893b110cc509dc3c1735886f2c29f61518b2089e94c5f89888a76850c27716a2449d88866284ee1d135087c9e4602a1d0a336389dc5a27a5317e2430546218bb04140c)) (pC 4369 1 0x2c8485)) (pS 2 (pC 5910 7 0x2b6925a338c3c69d7ab95d89e6f27ca8c3c6d8a4ea9e6630272cd85463db2871b49d164b1260e6d7309dc78c8d3af572bb13cdc7c9dc3c69d763aa79ba04ecd876ca1c6d274592c49839b5cc2771e314469d7ab95d89e6e3e4ee1e34ebb1d53ccc6d4e5cda4ee2db2871b49d164b1260e6d7309dc78c50e0a4242e6) (pS 3 (pS 28 (pS 20 (pC 14439 8 0x5ae9bc6df051ca13722a71a47716b5d3786ae5ad9281c94e48b796a85214159816cb31df1681b27220491349162c1715bb91a0d94c1b573e51f36301506d1d8a9ec881d3d1b55859b08962c17ab4da36b3c5d3d1a58ced5836e69b2b362c1758acf174f4694ab12ed569a6dacd844b1f4cb5d3786ae5ad9281c94e48b796a9185214159988d85376d84ab8cc3b893959b09862e4b5d30caaf2b0112928c3c96ba6f1ad9692808901a87928c5aa2c148505660c) (pC 22647 19 0x5aca321c7e8f639426f28eb36928c5ad65190e3ad53cb441bca3acd8db49463d5016cb31dbd6015d4d05cc89e48b1e0b8ac1ace065306d4e7c91f36301506d1d8a9ec88096aa3361c1547144b3ed8615c2a877ab18b6176b1d153487b32de65a81c61f6bc56ee46836530687539e48e36969f572362e20ce1db2d2f6e8daac99b499c6b322c86259762a5a7ed8ad765c03d2d958328e91c61ed36b8af144b60cafa55d9e806789b2aabccab2d21c731b7c9048791012d5666c3c802cac39f6e1b68977994681561e561c03c74de651be93c349509462ec2a15b6bb5e71d8a9ec8809e1a8341a4a317b5a8e28963add8615c2dc90dbb561aef22025aa0349c2cde2e7dc8eb386bb94733158096a90d26166c16a98faeacaab9c1f77994715809e1a4a84a3175140dc0aa38a259f6c30ae1415b4fb0d2e51b0aff0c034059e55896ea605ead368dacf1252c66b54ec66ec05a2328c5aa462c1b1485056678e64b4638c3950a6edb0957198771272b36130c5a0dc96a5abe3fb4d223acdc549463d06e705ae590dd66e2a4a31ed4f1cc968c71872a92d74de35b2501189c947116c5aa2c148505660c0592cea9963c276fdd8d3d66d66458b05b2cc76f58057534173227922c79b02e2b06b38297f7634364577d991f3417158359c0ca60da9cf923e69b461485056614ddb612ae330ee24e566c2618b290a0acc180b2d2cea99af9ed89fbb1afacd8cca3160b6598eda45753220b991349463cd81758ac1b5f252feec696b3715cd66518f05c5656796d24a54057349462cda30a4282b34a8b25a00ec855c66b6aeaab37928c59485056695189dcd6facd56f595719c4ad2eacde5948505660c6a5828)) (pC 5649 1 0x3c65a27187)) (pC 22374 5 0x78cb44718752ccf751be9e9c9c34615415b09e9c650dbea1d27d83541e551eb2ab7ae2525cda5c62cd726854b2eb3b7d955bd7fb12c2e6c3d8290a0b98638)))))
  h (by decide +kernel)
theorem row {a k p v r i l j o q c h w y z u:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (qev:q%2=0) (oev:o%2=0) (high:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (keep:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c∨2*a+4*p+v≤2*c∨2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (tv2:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (jw:2*w=2*c+2*p-v)
 (cv:w-w%2≤y+r+p ∨ 2*p+(a+p-(a+p)%2)≤y+r+p)
 (dd:z-z%2≤u) :
 0≤6*p+v-3*r-2*i+25*l-17*j+y+3*u:=by
 by_contra! bad
 have f0 : 0 ≤ (-l) ∨ 0 ≤ l+(-1) := by clear * - hi il;omega
 have f1 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ (0 ≤ (max 0 (-(a+2*r)))+(-2) ∧ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r))))) := by clear * - ha;omega
 have f2 : 0 ≤ v+(-4)*j+(4)*l ∨ 0 ≤ (max 0 (-(a+2*r)))+(-2) := by clear * - fv ev;omega
 have f3 : 0 ≤ (-p) ∨ 0 ≤ p+(-1) := by clear * - ha;omega
 have f4 := step78 ((-1)+(-u))
 have f5 := step78 ((-1)+(-(z/2)))
 have f6 : 0 ≤ (2)*z+(-k)+(-o)+(-v)+(-3)*r+(3)*p ∨ 0 ≤ (2)*z+(-2)*a+(-5)*r+p := by clear * - zz;omega
 have f7 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - ha;omega
 have f8 : 0 ≤ o+(2)*r+(-v)+k ∨ 0 ≤ o+(2)*r+(-q)+(-2)*p+(2)*k := by clear * - t1;omega
 have f9 : 0 ≤ l+(-i) := by clear * - il;omega
 have f10 : 0 ≤ j := by clear * - hj;omega
 have f11 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - ha;omega
 have f12 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - fv;omega
 have f13 : 0 ≤ (2)*o+(2)+(-a) := by clear * - keep;omega
 have f14 : (0 ≤ (2)*c+o+(-2)*p+(-2)*h ∧ 0 ≤ (-2)*c+(-o)+(2)*p+(2)*h) := by clear * - hh;omega
 have f15 : 0 ≤ c+(-i)+(8)*l+(-8)*j := by clear * - co;omega
 have f16 : 0 ≤ y+(-h)+(1) := by clear * - dy;omega
 have f17 : 0 ≤ (-1)+(-6)*p+(-v)+(3)*r+(2)*i+(-25)*l+(17)*j+(-y)+(-3)*u := by clear * - bad;omega
 have f18 : 0 ≤ u+(-z)+(1) := by clear * - dd;omega
 have f19 : 0 ≤ (2)*(z/2)+(1)+(-z) := by clear * - ha;omega
 have f20 : 0 ≤ (2)*c+(-k)+(-2)*o+(-3)*v ∨ 0 ≤ (2)*c+(-2)*a+(-4)*p+(-v) ∨ 0 ≤ (2)*c+(-2)*a+(-2)*p+(-o)+(-2)*r+(-2)*v := by clear * - cc;omega
 have f21 : 0 ≤ q+v+(-2)*k ∨ 0 ≤ q+v+(-k)+(-2)*a+(-4)*r := by clear * - tk;omega
 have f22 : 0 ≤ p+(-4)*j+(3)*l := by clear * - hp;omega
 have f23 : 0 ≤ q := by clear * - hq qev;omega
 have f24 : 0 ≤ a := by clear * - ha;omega
 have f25 : 0 ≤ l := by clear * - hi il;omega
 have f26 : 0 ≤ o := by clear * - ho;omega
 have f27 : 0 ≤ q+(2)*p+(-k)+(-v) ∨ 0 ≤ q+(2)*p+(-2)*k+(-o)+(-2)*r := by clear * - t2;omega
 have f28 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - t3;omega
 have f29 : 0 ≤ a+(2)*r ∨ 0 ≤ (-1)+(-a)+(-2)*r := by clear * - ha;omega
 have f30 : 0 ≤ (max 0 (-(a+2*r))) := by clear * - ha;omega
 have f31 : 0 ≤ k+(2)*l := by clear * - hk;omega
 have f32 : 0 ≤ u+(-2)*(z/2) := by clear * - dd;omega
 have f33 := step78 ((-1)+(-(h/2)))
 have f34 : 0 ≤ i := by clear * - hi;omega
 have f35 : 0 ≤ (2)*(h/2)+(1)+(-h) := by clear * - ha;omega
 have f36 := step78 ((-r))
 have f37 : 0 ≤ y+(-2)*(h/2) := by clear * - dy;omega
 have f38 := step78 ((-((r+p)/2)))
 have f39 : (0 ≤ (2)*((r+p)/2)+(-r)+(-p) ∧ 0 ≤ (-2)*((r+p)/2)+r+p) := by clear * - rp;omega
 have f40 : 0 ≤ (2)*v+(8)*l+a+(-i)+(-8)*j := by clear * - hv;omega
 have f41 : 0 ≤ k+o+v+(-2)*z+(3)*r+(-3)*p ∨ 0 ≤ k+o+v+(-2)*a+(-2)*r+(-2)*p := by clear * - zu;omega
 have f42 : 0 ≤ v+(-k)+(-o)+(-2)*r ∨ 0 ≤ v+k+(-q)+(-2)*p := by clear * - tv;omega
 have f43 := step78 ((-j))
 have f44 : 0 ≤ y+r+p+(-w)+(1) ∨ 0 ≤ y+r+(-2)*p+(-a)+(1) := by clear * - cv;omega
 have f45 : (0 ≤ (2)*c+(2)*p+(-v)+(-2)*w ∧ 0 ≤ (-2)*c+(-2)*p+v+(2)*w) := by clear * - jw;omega
 have f46 : 0 ≤ a+(2)*l+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f47 := step78 ((-(w/2)))
 have f48 : 0 ≤ (2)*(w/2)+(1)+(-w) := by clear * - ha;omega
 have f49 : 0 ≤ y+r+p+(-2)*(w/2) ∨ 0 ≤ y+r+(-p)+(-2)*((a+p)/2) := by clear * - cv;omega
 have f50 : 0 ≤ (2)*((a+p)/2)+(1)+(-a)+(-p) := by clear * - ha;omega
 have f51 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ 0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))) := by clear * - po;omega
 have f52 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - hq;omega
 have f53 : 0 ≤ (2)*a+(2)*r+(2)*p+(-k)+(-o)+(-v) ∨ (0 ≤ (2)*a+(5)*r+(-p)+(-2)*z ∧ 0 ≤ (-2)*a+(-5)*r+p+(2)*z) := by clear * - zz zu zv;omega
 have f54 := step78 ((5)+(-a))
 have f55 := step78 ((-4)+(-r))
 have f56 := step78 ((1)+(-(k/2)))
 have f57 : (0 ≤ (2)*(k/2)+(-k) ∧ 0 ≤ (-2)*(k/2)+k) := by clear * - ek;omega
 have f58 := step78 ((2)+(-o))
 have f59 := step78 ((1)+(-(o/2)))
 have f60 : (0 ≤ (2)*(o/2)+(-o) ∧ 0 ≤ (-2)*(o/2)+o) := by clear * - oev;omega
 have f61 := step78 ((-2)+(-(v/2)))
 have f62 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f63 := step78 ((2)+(-(max 0 (-(a+2*r)))))
 have f64 := step78 ((-2)+(-((r+p)/2)))
 have f65 := step78 ((3)+(-(k/2)))
 have f66 := step78 ((4)+(-(max 0 (-(a+2*r)))))
 have f67 := step78 ((6)+(-o))
 have f68 := step78 ((3)+(-(o/2)))
 have f69 := step78 ((1)+(-(w/2)))
 have f70 := step78 ((-3)+(-(v/2)))
 have f71 : (0 ≤ (2)*k+(-q)+(-v) ∧ 0 ≤ (-2)*k+q+v) ∨ (0 ≤ (2)*a+(4)*r+(-k) ∧ 0 ≤ (-2)*a+(-4)*r+k) ∨ (0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∧ 0 ≤ (-2)*a+(-4)*r+q+v+(-k)) := by clear * - tk t3 tv2;omega
 have f72 : 0 ≤ p+(3)*l+(-4)*j+(-1) ∨ (0 ≤ (4)*j+(-p)+(-3)*l ∧ 0 ≤ (-4)*j+p+(3)*l) := by clear * - hp;omega
 have f73 : 0 ≤ (1)+(-l) := by clear * - hl;omega
 have f74 := step78 ((-4)+(-(w/2)))
 have f75 := step78 ((-5)+(-(w/2)))
 have f76 := step78 ((-3)+(-(h/2)))
 have f77 : 0 ≤ w+(-2)*(w/2) := by clear * - ha;omega
 have f78 := step78 ((-1)+(-r))
 have f79 := step78 ((-z))
 have f80 : 0 ≤ (-i) ∨ 0 ≤ i+(-1) := by clear * - hi;omega
 have f81 := step78 ((-a))
 have f82 : 0 ≤ k+(4)+(-2)*(max 0 (-(a+2*r))) := by clear * - high;omega
 have f83 := step78 ((3)+(-o))
 have f84 := step78 ((3)+(-(max 0 (-(a+2*r)))))
 have f85 := step78 ((-4)+(-(v/2)))
 have f86 := step78 ((-7)+(-r))
 have f87 := step78 ((5)+(-(max 0 (-(a+2*r)))))
 have f88 := step78 ((-4)+(-((r+p)/2)))
 have f89 := step78 ((7)+(-o))
 have f90 := step78 ((-3)+(-(w/2)))
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf l) (.branch 2 (.leaf (max 0 (-(a+2*r)))) (.leaf a))) (.branch 4 (.leaf r) (.branch 5 (.leaf v) (.leaf j)))) (.branch 9 (.branch 7 (.leaf p) (.branch 8 (.leaf u) (.leaf (z/2)))) (.branch 10 (.leaf z) (.branch 11 (.leaf k) (.leaf o))))) (.branch 18 (.branch 15 (.branch 13 (.leaf q) (.branch 14 (.leaf i) (.leaf c))) (.branch 16 (.leaf h) (.branch 17 (.leaf y) (.leaf (h/2))))) (.branch 21 (.branch 19 (.leaf ((r+p)/2)) (.branch 20 (.leaf w) (.leaf (w/2)))) (.branch 23 (.branch 22 (.leaf ((a+p)/2)) (.leaf (k/2))) (.branch 24 (.leaf (o/2)) (.leaf (v/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,⟨f6,f7⟩⟩,⟨f8,⟨f9,f10⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f18⟩⟩,⟨f19,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f24,⟨f25,f26⟩⟩⟩,⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩,⟨⟨⟨f33,⟨f34,f35⟩⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,⟨f40,f41⟩⟩,⟨f42,⟨f43,f44⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f45,f46⟩,⟨f47,⟨f48,f49⟩⟩⟩,⟨⟨f50,⟨f51,f52⟩⟩,⟨f53,⟨f54,f55⟩⟩⟩⟩,⟨⟨⟨f56,⟨f57,f58⟩⟩,⟨f59,⟨f60,f61⟩⟩⟩,⟨⟨f62,⟨f63,f64⟩⟩,⟨f65,⟨f66,f67⟩⟩⟩⟩⟩,⟨⟨⟨⟨f68,f69⟩,⟨f70,⟨f71,f72⟩⟩⟩,⟨⟨f73,⟨f74,f75⟩⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩,⟨⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩,⟨⟨f85,⟨f86,f87⟩⟩,⟨f88,⟨f89,f90⟩⟩⟩⟩⟩⟩⟩
end Polar78EW

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900

theorem contactRowB78 {a k p v r i l j o z u:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ev:v%2=0) (ll:0≤ l) (hl:l≤1) (hi:0≤ i) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (rp:(r+p)%2=0) (a0:a≤2*o+2)
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (dd:z-z%2≤u) :
 0≤a+4*p-2*r+10*l-j-a%2+2*u ∧ 0≤a+2*p+v-r+9*l-5*j-a%2+u:=by
 lia

theorem contactTop78 (d:Data) {H W:E}
   (fl:rationalDerivative (d.R*d.T)=0)
   (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4) (hn:H≠0)
   (hw:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
   (wd:rationalDerivative W≠0):
   8*spatialDegree (rationalDerivative W) ≤ spatialDegree H-spatialDegree d.a-6291456-4*spatialDegree d.T ∨
   8*spatialDegree (rationalDerivative W) ≤ 15 ∨
   2*spatialDegree (rationalDerivative W) ≤ spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P:=by
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨w,ws⟩:=(uh9 _).mp wr
 let B:=W+w
 have be:B^2=d.R*d.V^2/d.P^3:=by
  have eq:d.k*d.R/d.P=d.R/d.T:=by
   unfold P
   field_simp [d.kn,d.tn]
  unfold B
  rw[add_pow_char _ _ 2,hw,eq,←ws,add_comm (d.R/d.T),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have bn:B≠0:=fun z=>div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)
   (by rw[←be,z,zero_pow (by decide)])
 have bdeg:=congrArg spatialDegree be
 rw[udA bn,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
  uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at bdeg
 have de:rationalDerivative W=rationalDerivative B+rationalDerivative w:=by
  unfold B;rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases we:rationalDerivative w=0
 ·rw[we,add_zero] at de
  have j:=ujh B (by rwa[←de])
  rw[←de] at j
  clear * - j bdeg;omega
 have up:=d.wUpper75 norm hn ws.symm we
 by_cases bd:rationalDerivative B=0
 ·rw[bd,zero_add] at de
  rw[de]
  clear * - up;omega
 have h:=ukm (show rationalDerivative B+rationalDerivative w≠0 by rwa[←de])
 rw[←de] at h
 have j:=ujh B bd
 clear * - h j up bdeg;omega

private theorem tripleE79 {a k p v r o q c h z y b n:ℤ}
 (ha:0≤a) (ho:0≤o) (hq:0≤q) (keep:a≤2*o+2)
 (hk:4≤k) (hp:4≤p) (hv:8≤2*v+a) (fv:4≤v+max 0 (-(a+2*r)))
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (hh:2*h=2*c+o-2*p) (co:8≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k) (tk:min k (2*a+4*r)≤q+(v-k))
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (bs:2*b=o+v+3*p-5*r) (db₀:b-b%2≤n) (bd:y=n+z) (dy₀:h-h%2≤y) :
 0≤ -p+v+2*r-2+n:=by
 have dy:h-1≤y:=by clear * - dy₀;omega
 have db:b-1≤n:=by clear * - db₀;omega
 by_contra! ng
 have bad:-p+v+2*r+n≤1:=by clear * - ng;omega
 have ff:4≤v ∨ 4≤v-a-2*r:=by clear * - fv;omega
 rcases ff with fv|fv
 ·rcases min_le_iff.mp tv with tv|tv
  ·linarith only[hk,bad,bs,ho,tv,db,fv,hp]
  rcases min_le_iff.mp tk with tk|tk
  ·rcases min_le_iff.mp zu with zu|zu
   ·linarith only[zu,bd,bad,co,hp,dy,ho,db,tv,hh,bs,hk,tk]
   linarith only[zu,tv,ho,bad,tk,db,bs,ha,hk,hp]
  linarith only[ho,tk,fv,bs,hp,bad,tv,db,ha]
 by_cases tt:a+2*r< -1
 ·linarith only[keep,bad,bs,db,po tt,fv,hq,hv,hp]
 have p0:-1≤a+2*r:=le_of_not_gt tt
 linarith only[bs,fv,p0,bad,db,keep,hv,hp]

set_option maxHeartbeats 3400000 in
theorem contactSite78 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) :
  let a:=atX x d.a
  let p:=atX x d.P
  let v:=atX x d.V
  let r:=atX x d.R
  let z:=atX x W
  let y:=atX x (rationalDerivative H)
  (∀ b n:ℤ,z%2=0→2*b=atX x d.o+v+3*p-5*r→b-b%2≤n→y=n+z→0≤ -p+v+2*r+7*l-2*j+n) ∧
  (∀u:ℤ,z-z%2≤u→0≤6*p+v-3*r-2*i+25*l-17*j+y+3*u ∧
   0≤a+4*p-2*r+10*l-j-a%2+2*u ∧ 0≤a+2*p+v-r+9*l-5*j-a%2+u):=by
 dsimp only
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 constructor
 ·intro b n wz bs db bd
  rcases credit with hj|⟨hj,hk,hp₀,fv₀⟩
  ·have raw:=Polar78EU.row s.ha s.hk s.ek s.ev ll1 ii s.sub jj hp hv fv rp s.ho ex.1.2 po u2 u3 v3
    (even70 x d.qn qd) (even70 x d.onz d.od) ex.1.1 s.fj s.keep71 hh ce dy co u1 v1 zz zu v2 zv wz bs db bd
   linarith only[raw,hj]
  have hl:l=0:=dj.resolve_right (by clear * - hj;omega)
  have t79:=tripleE79 (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) s.ha s.ho s.hq s.keep71 (by linarith only[hk,hl])
    (by linarith only[hp₀,hl]) (by linarith only[hv,ii,hl,hj]) fv₀ po hh
    (by linarith only[co,ii,hl,hj]) u1 v1 zu bs db bd dy
  linarith only[t79,hl,hj]
 intro u dd
 exact ⟨Polar78EW.row s.ha s.hk s.ek s.ev ll1 ii s.sub jj hp hv fv rp s.ho ex.1.2 po u2 u3 v3
   (even70 x d.qn qd) (even70 x d.onz d.od) ex.1.1 s.fj s.keep71 hh ce dy co u1 v1 zz zu v2 zv jw cv dd,
   contactRowB78 s.ha s.hk s.ev ll0 ll1 ii jj hp hv s.fj rp s.keep71 zz dd⟩

namespace HBZero79
open ugQ
set_option maxHeartbeats 3200000
set_option maxRecDepth 4900
private theorem step78 (a:ℤ):0≤a ∨ 0≤ -a-1:=by omega
private def tbl : Lean.RArray Formula := (.branch 35 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.mulL (-2) (.var 3)))) (.le (.num 0) (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.mulL (-2) (.var 4)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 5))) (.var 6))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-1)) (.neg (.var 5))) (.var 6))) (.num 1)))))) (.branch 3 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.var 7) (.num (-1)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.neg (.var 9))) (.mulL (-2) (.var 10))) (.mulL (-3) (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 2))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (-2) (.var 12))) (.mulL (-2) (.var 2))) (.neg (.var 10))) (.mulL (-2) (.var 1))) (.mulL (-2) (.var 11))))))))) (.branch 6 (.branch 5 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (-1)) (.neg (.var 3))) (.var 13)) (.var 6)) (.mulL (-3) (.var 14)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (-1)) (.neg (.var 3))) (.var 13)) (.var 6)) (.mulL (-3) (.var 14)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.add (.neg (.var 12)) (.mulL (-2) (.var 1))) (.neg (.var 15))))))) (.branch 7 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 11) (.neg (.var 9))) (.neg (.var 10))) (.mulL (-2) (.var 1)))) (.le (.num 0) (.add (.add (.add (.var 11) (.var 9)) (.neg (.var 16))) (.mulL (-2) (.var 2)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.mulL (2) (.var 9)) (.neg (.var 16))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.var 9) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 1))))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 12)))) (.le (.num 0) (.add (.var 12) (.num (-2)))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 14)) (.neg (.var 11)))) (.le (.num 0) (.add (.mulL (-2) (.var 14)) (.var 11)))))) (.branch 11 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.add (.add (.add (.var 11) (.var 15)) (.mulL (-4) (.var 17))) (.mulL (4) (.var 7))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 13)) (.neg (.var 1))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 13)) (.var 1)) (.var 2))))) (.leaf (.le (.num 0) (.var 10)))) (.branch 15 (.leaf (.le (.num 0) (.var 18))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 16)) (.neg (.var 12))) (.var 18)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.mulL (2) (.var 2))) (.neg (.var 11))) (.mulL (-2) (.var 19)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 8)) (.mulL (-2) (.var 2))) (.var 11)) (.mulL (2) (.var 19))))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 6)) (.neg (.var 12))) (.var 18))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 6)) (.var 12)) (.neg (.var 18)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 3)) (.num (1))) (.neg (.var 19)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.var 11) (.neg (.var 9)))) (.le (.num 0) (.add (.add (.var 9) (.neg (.var 11))) (.num (-2)))))) (.leaf (.le (.num 0) (.add (.var 7) (.neg (.var 20))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 10)) (.num (2))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.var 6)) (.mulL (-3) (.var 14))) (.mulL (-12) (.var 7))) (.mulL (2) (.var 20))) (.mulL (6) (.var 17)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 10) (.mulL (2) (.var 1))) (.neg (.var 11))) (.var 9))) (.le (.num 0) (.add (.add (.add (.add (.var 10) (.mulL (2) (.var 1))) (.neg (.var 16))) (.mulL (-2) (.var 2))) (.mulL (2) (.var 9)))))) (.branch 25 (.leaf (.le (.num 0) (.add (.add (.var 2) (.mulL (-4) (.var 17))) (.mulL (3) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 16) (.var 11)) (.mulL (-2) (.var 9)))) (.le (.num 0) (.add (.add (.add (.add (.var 16) (.var 11)) (.neg (.var 9))) (.mulL (-2) (.var 12))) (.mulL (-4) (.var 1)))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.both (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 8)) (.var 10)) (.mulL (-2) (.var 2))) (.mulL (-2) (.var 21)))) (.le (.num 0) (.add (.add (.add (.mulL (-2) (.var 8)) (.neg (.var 10))) (.mulL (2) (.var 2))) (.mulL (2) (.var 21)))))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.neg (.var 21))) (.num (1)))))) (.branch 29 (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 5)) (.num (1))) (.neg (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.add (.var 11) (.mulL (-4) (.var 17))) (.mulL (4) (.var 7)))) (.le (.num 0) (.add (.var 15) (.num (-2)))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 15)))) (.le (.num 0) (.add (.add (.add (.add (.mulL (4) (.var 10)) (.mulL (4) (.var 1))) (.num (7))) (.neg (.var 16))) (.neg (.var 15)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 12)) (.mulL (4) (.var 1))) (.neg (.var 16))) (.neg (.var 11))) (.var 9))) (.le (.num 0) (.add (.add (.mulL (2) (.var 12)) (.mulL (4) (.var 1))) (.neg (.var 9))))))) (.branch 33 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 11)) (.mulL (8) (.var 7))) (.var 12)) (.mulL (-8) (.var 17))) (.neg (.var 20))))) (.branch 34 (.leaf (.le (.num 0) (.add (.var 9) (.mulL (2) (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 12) (.neg (.var 18))) (.mulL (2) (.var 7))) (.mulL (-2) (.var 15))))))))))) (.branch 52 (.branch 43 (.branch 39 (.branch 37 (.branch 36 (.leaf (.le (.num 0) (.var 15))) (.leaf (.le (.num 0) (.var 7)))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.neg (.var 20))) (.mulL (8) (.var 7))) (.mulL (-8) (.var 17))))) (.leaf (.le (.num 0) (.var 12))))) (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.var 20))) (.leaf (.le (.num 0) (.add (.add (.var 15) (.var 12)) (.mulL (2) (.var 1)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.neg (.var 2))) (.var 14)) (.mulL (2) (.var 3)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 8)) (.neg (.var 2))) (.var 14)) (.mulL (2) (.var 3)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-1)) (.neg (.var 3))) (.var 8))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-1)) (.neg (.var 3))) (.var 8))) (.num 1)))))))) (.branch 47 (.branch 45 (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 6)) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.neg (.var 7)))))) (.branch 46 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (-4)) (.neg (.var 3))) (.var 4))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-4)) (.neg (.var 3))) (.var 4))) (.num 1))))))) (.branch 49 (.branch 48 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.add (.var 12) (.var 2)) (.mulL (-2) (.var 4)))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.var 13))) (.le (.num 0) (.sub (.neg (.add (.neg (.var 4)) (.var 13))) (.num 1))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.var 9) (.num (4))) (.mulL (-2) (.var 15))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 4)) (.num (1))) (.neg (.var 12))) (.neg (.var 2)))))))))) (.branch 61 (.branch 56 (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 22))) (.le (.num 0) (.sub (.neg (.neg (.var 22))) (.num 1))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 22)) (.neg (.var 16)))) (.le (.num 0) (.add (.mulL (-2) (.var 22)) (.var 16)))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (1)) (.neg (.var 6))) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (1)) (.neg (.var 6))) (.neg (.var 11))) (.mulL (-4) (.var 7))) (.mulL (4) (.var 17)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num (1)) (.neg (.var 4))) (.var 13))) (.le (.num 0) (.sub (.neg (.add (.add (.num (1)) (.neg (.var 4))) (.var 13))) (.num 1))))))) (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.add (.num (-2)) (.neg (.var 23))) (.var 15))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-2)) (.neg (.var 23))) (.var 15))) (.num 1))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 23)) (.neg (.var 9)))) (.le (.num 0) (.add (.mulL (-2) (.var 23)) (.var 9)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.add (.num (-3)) (.neg (.var 5))) (.var 6))) (.le (.num 0) (.sub (.neg (.add (.add (.num (-3)) (.neg (.var 5))) (.var 6))) (.num 1))))) (.branch 60 (.leaf (.le (.num 0) (.add (.var 0) (.mulL (-2) (.var 5))))) (.leaf (.le (.num 0) (.add (.var 21) (.mulL (-2) (.var 5))))))))) (.branch 65 (.branch 63 (.branch 62 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 6)) (.var 15))) (.le (.num 0) (.sub (.neg (.add (.neg (.var 6)) (.var 15))) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.var 16)) (.neg (.var 15)))))) (.branch 64 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 17))))) (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.num (-1)) (.neg (.var 4)))) (.num 1))))))) (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.add (.num (-1)) (.neg (.var 0))) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.num 1))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 16)) (.num (1))) (.neg (.var 12)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.add (.num (2)) (.neg (.var 3))) (.var 8))) (.le (.num 0) (.sub (.neg (.add (.add (.num (2)) (.neg (.var 3))) (.var 8))) (.num 1))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.le (.num 0) (.sub (.neg (.add (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2)) (.mulL (2) (.var 4)))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 16) (.mulL (2) (.var 2))) (.neg (.var 9))) (.neg (.var 11)))) (.le (.num 0) (.add (.add (.add (.add (.var 16) (.mulL (2) (.var 2))) (.mulL (-2) (.var 9))) (.neg (.var 10))) (.mulL (-2) (.var 1)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 0 (.step 1 (.step 2 (.step 3 (.step 4 (.step 5 (.step 6 (.step 7 (.step 8 (.sum 18 17 0xc1e04018100c040381421060401c1c09064242309090341a100206412200288416800120414) (.step 19 (.sum 16 16 0x806080c0c211419141e142314241c1a2008200e280a2c1630263412a004a414) (.sum 16 17 0x8101006100c141c142114231c2a200020262424242c341240044428600a6416c414))) (.step 23 (.sum 18 16 0x20b80c1a04038142a060181c210d064341c0d08c342418020941232028cc16c80132414) (.sum 20 18 0xc1e0102e0241a024300300e03c2a050060542109c1c0a4190a4230a424140081e4122800a28416a6004a8414))) (.step 25 (.sum 18 16 0x90e04002120184c35170785c231a0c8742c1d0d880042b048dc1a390a1180c690c3e414) (.sum 18 18 0x20c80c1e030a81006050681421060301c1c09064242309090343010020600a190486416840124414))) (.step 23 (.step 29 (.sum 17 15 0x2018105c0c1a061084028282c14190a0e0508c284820081a090e0ea40092414) (.step 30 (.sum 12 2 0x83a83c) (.step 31 (.sum 17 18 0x1838103c0e0f08018407c242112118f1008000403a2212110b090084c282a0b1904900158414) (.sum 13 5 0x83e621401201503a)))) (.step 6 (.step 29 (.sum 19 18 0x60f00c2a0205c08018120d02421048600c0281a0b03c1c088321108c22120800818824340ea300248414) (.step 30 (.sum 12 2 0x83a83c) (.sum 15 19 0x2018405083c18383084611900020085078a12142c288860b8e0924285018c0e9a186414))) (.step 30 (.step 29 (.sum 17 21 0xc350a0f050e030141c1c0e10871184004200610060b08c600034241a160d0c098244c1a32141c010e0756414) (.sum 12 2 0x83a83c)) (.step 29 (.sum 18 21 0x141e050c01c35080b82c210d0e04006120284c1613070500015090542c1708c60021f0487c1a290a0c83a54012a414) (.sum 17 19 0x20101838103c0a0b07078400c200c12108908c788040002005100e88848442c2218130a0c8258414)))))) (.step 5 (.step 6 (.step 7 (.sum 19 19 0x60280e0b01c1e048340907012150300e0784615060300606421140102b04862120c44a22000450b0b21450448) (.sum 18 18 0x3130180a06030180e070581c1a0b0702c23110604c211f048800825090944a34000d42c450a3d448)) (.sum 16 19 0x1c1e20002418241a242c3006300a300c3413341634353c1c3c2a40084428542364388448c002)) (.sum 20 18 0x480604c420544006c1c06c230941a0a4180b80a0bc160bc210e44a13c121400817424210002142c2f4288e448))) (.step 3 (.sum 16 12 0xc2a0c400c4e10061435241c2423243024384002a004c414) (.step 5 (.sum 16 19 0xc210c350c50100010061424142c143014381c121c1a1c1c1c23200224283416380a5004a414) (.step 29 (.sum 17 19 0x3110286a14500e10890e0500c30001a120d0b068603c1a1e119000888384c123214200e98009a414) (.step 30 (.sum 12 2 0x83a83c) (.step 41 (.sum 18 16 0x3078103c06010200a0d0583c1c1001844231b1008000201488412210b08430270a30414) (.step 42 (.sum 15 13 0x80a182c30706119000284250b0a181c1240a890912145448) (.sum 18 12 0x30780c44040f0245010018441219100644e201490054c10531004)))))))) (.step 3 (.step 6 (.step 43 (.step 44 (.step 5 (.sum 15 10 0x6110c2a18b440288061056288451410024058) (.step 29 (.step 46 (.sum 16 16 0x80a0c220c460c5a10001421142c14601c122056205c2424244a283a645ec414) (.step 49 (.sum 17 13 0x241912330b1906844345a1e2110188a8a0600c302b1906a20098058) (.sum 15 10 0x8001056283050b0e09205c40c490a141d4004))) (.sum 15 10 0x6110c2a18b4403081d105628a051920024058))) (.sum 12 2 0x804858)) (.step 29 (.step 23 (.step 44 (.step 7 (.step 52 (.sum 16 17 0x1006100c100e14211c2a1c4c20002424242c34123c1e3c2344285056646a8414c068) (.step 31 (.sum 16 18 0x103e20042006241c24212423280e3c6b4000400c4424442a442c641270688428983ae414) (.sum 16 18 0x103e20042006241c24212423380e3c6b4000400c4424442a442c641270688428983ae414))) (.step 54 (.step 55 (.step 8 (.sum 16 16 0x82e100e18061c21245e2c1a30003424342c38104c125c1c5c2364288056e414) (.sum 16 12 0xc220c5a100c100e106c141a40044058641964668810c06e)) (.sum 19 17 0x380e0a05c190a8440308c211a8303518088001106c22848450b0a22f19c12340dc890a2041d58414)) (.sum 17 16 0x81708038585430061a1091178c000642432161b070d846706c481d250498851c414))) (.sum 12 2 0x804858)) (.step 56 (.step 5 (.sum 13 5 0xc42639402a0e145e) (.sum 17 20 0xa3907078400c200a1038090844854300c1817100008838442422161708cc8246430322f1c1590851c414)) (.sum 16 20 0xc5a147318061c211c231c2a2070241e245030003424342c3c1a402e4c1260046428780c8430e414))) (.step 30 (.sum 12 2 0x83a83c) (.step 44 (.sum 16 18 0xc1c0c1e0c2a1006103c14211423200024162424242c300c3412405844284464703ac004) (.sum 12 2 0x804858))))) (.step 25 (.step 58 (.sum 18 16 0x90e04074120184c35170785c231a0c8742c1d0d8845e2b048dc1a390a1180c690c3e414) (.sum 16 14 0xc1e103214221c4c1c5a200c242c2476341240744414442844308004)) (.step 30 (.step 58 (.step 8 (.sum 16 16 0xc1e10061032143518101c1c200c203c2423243024382450341a4074645e8414) (.step 56 (.sum 17 20 0x80304040283c14210a118517828e418321000081c0483424241216091406824380c201e110a0e8610414) (.sum 16 19 0x1006141c1421142314732000203c2070241a2424242c280c2832341244284450500454308414))) (.sum 16 14 0x80c0832103c1422143014401450145a242c2476341234284074a004)) (.step 58 (.step 8 (.sum 18 16 0xb078442c110d85006140305435170706412190e0842321100c07436040f41a4117a8414) (.step 29 (.sum 17 19 0x30702008103c0a2807078400c242112118a0c8607438102000110908858480c3209210a128618414) (.sum 18 19 0x1c1e080f02c1c0d1904006100c844211108c500c171008000200e88424210b0a4302b0a0b8043104a4414))) (.sum 18 21 0x100605190243409140280c0a0c83421111e05422151686000190908440211d89430390b10414510a15412601d39004))))) (.step 3 (.step 58 (.step 43 (.step 5 (.sum 16 15 0x1006141a142c143514361438180a1c121c162074243024403056445ec414) (.sum 19 18 0xa1b02c1a0586a0c0281a108344608870160183000064240e858201d056090e4401e0ac450c09a2f4e414)) (.step 7 (.step 6 (.sum 17 17 0xc1e0807080184018241a12109000088384424221611178984650563209210a10861c414) (.step 25 (.sum 17 16 0x60f040c8400c200c120d090d48838442c221b11178984650563209210a10861c414) (.sum 17 18 0x101808320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414))) (.step 25 (.step 6 (.sum 17 18 0x1018080e061a85068286c1c2110030c0006848442c2a0e1508ca8bc605632091d0c10851c414) (.sum 17 19 0x2030101c08320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414)) (.step 6 (.sum 17 18 0x1018080e061a85068286c1c2110030c0006848442c2a0e1508ca8bc605632091d0c10851c414) (.sum 17 18 0x101808320a0d05084286a2000100309090486c442c2a0e1508ca8bc605632091d0c10851c414))))) (.step 5 (.sum 15 11 0x202860b0c2218803168a161476382470a103a4804) (.sum 16 17 0x806080a0c160c210c220c5a10001424243024402476342c407444284c1280048414))) (.step 5 (.step 6 (.step 7 (.sum 16 19 0xc1e1004100e141c18061c211c23200c245030003424342c34303c1a4c1254166428700ae414) (.sum 15 18 0x403080c101c30706108c2320004010a0d1424285850c0e091c1638a090a18054414)) (.step 25 (.sum 18 18 0x707028040b0782c4010018400a1108c443511140503221068842c210d8a00c31048dc28510c34414) (.sum 16 16 0x1006141c14231435241a242c2436280c28323412442850045430600a64508414))) (.step 25 (.step 6 (.step 7 (.step 29 (.step 58 (.step 61 (.step 23 (.step 31 (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 17 18 0x1834102e0819040f8300c1c2118000c02860f434241a160d0c080204c1232141c0e8e8bd6414)) (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 17 17 0xc1a0817040f8300c1c2118000c02860f434241a160d0c080204c1232141c0e8e8bd6414))) (.sum 18 16 0x30780c50031f0300c1001844351306850321a0b87c1c2108c8438350c100749d17b4414)) (.sum 16 19 0xc1e1006100e14211c1c1c2a20002004200c207a24232424242c24302450303a341244288414)) (.sum 16 17 0x80c0c210c340c4210001422142414301440145a14761478242c3412342840749004)) (.step 30 (.sum 12 2 0x83a83c) (.sum 15 18 0x4030832107830706108c2318a04000a12142c28606030e09242848fcb19281d7004))) (.step 30 (.step 58 (.step 29 (.step 43 (.sum 14 12 0x201880c30d4c6450e1450706a05681d2414917a83a) (.step 64 (.step 65 (.sum 16 19 0xc35142c14361c1224282c213006303c341c342334503c1a5000505650825424a080a45ee414) (.sum 19 17 0x14350486c0912814060280e078343c2087a331142c288385108ca22f1705633824710c1021476414)) (.sum 15 16 0x185430c0803141c2842508ce302000484890b14023080682500ea2146414))) (.sum 12 2 0x83a83c)) (.sum 15 11 0x20f060b0c2218803168a161476382470a103a4804)) (.step 29 (.step 43 (.step 58 (.sum 16 13 0xc220c4410061435144c1450241a243840745056703a8414945e) (.sum 15 10 0x6110c4c18b450b0a3b183a382481d12144004)) (.sum 20 19 0xc1e030320403c044500600e0c03a10006104211445e20000204242042c204302841c28c23304123105640428b4414)) (.sum 15 18 0x403083c182c30706108c2318a031f08001424285850c0c061c1238c890a181d5004)))) (.step 58 (.step 23 (.sum 19 16 0x18c8050780a280502e0c00c190d43a0d07832130182d07062118c43826860601d1ca2f4c414) (.sum 19 16 0x18c8050780a280480c0a05c18018321a8741a0f0642d07062118c43826860601d1ca2f4c414)) (.sum 18 14 0x32101032080304414110884430111684c40210b084762f0a0c412401d24804))) (.step 6 (.step 44 (.step 29 (.step 7 (.step 58 (.step 30 (.step 31 (.step 8 (.sum 15 14 0x403080a186a3118a0f14232870510901f207448bca041806441a) (.step 55 (.sum 16 19 0xc1c0c210c231000100c100e1032141a14241428142c144a1c1224143004541954666810a06e) (.sum 16 19 0x83c0c2a0c5010061418141c1421142314602000206e2424242c2430245e3412403a4428c414))) (.step 8 (.sum 16 13 0x100614351c42241e24232438345e383e400e40745010600c841a) (.step 23 (.step 64 (.step 65 (.sum 16 13 0x82e083e141a18061c212010203a30003082342460808414845e) (.sum 17 16 0x60f040383838200c120d0908c5020408222161117888cc503a3209210a10861c414)) (.sum 15 16 0x1008201860d0c1c1842308c6180c6020004200a12142c382480e92144414)) (.sum 17 18 0x2020103a081f05178300c1c1e0e108708c6000302e1a120d0b078344c122806190a128616414)))) (.step 23 (.step 8 (.sum 16 13 0xc1e100e3006343554645c1c64236438700c9810a450c074d41a) (.sum 19 19 0x20b808070183c038a00a0c8340306c1c0d8421b08c4a2f0a0101a000350906a160d43027824640e8d2144a414)) (.step 31 (.step 8 (.sum 15 14 0x403080a186a3118a0f14232870510901f207448bca041806441a) (.sum 17 18 0x105c083c0628040c8500c2c1c16108b08c8020445e280015090a85864303e09240e94851e414)) (.sum 19 18 0x2215064381300c270d45c1f0c0741983c3308c6a160d4362782451178c60d1902e348509a03192187a414)))) (.sum 17 18 0x10180c21061a03190200014160a12050c028f0242212200916868ec442c3209190a100e93004)) (.step 65 (.step 43 (.step 58 (.sum 16 16 0x8060c210c351000141a1424142c14381440144a1c122074303a3056445ea414) (.sum 15 15 0x203060d0c2118844000a12144a28ec80e903a242c6824d0a20024414)) (.step 64 (.step 30 (.sum 16 19 0xc35142c14361c1224282c213006303c341c342334503c1a5000505650825424a080a45ee414) (.sum 18 19 0x83c031f01450090684006102084421110b0443019048741c1d08c8000202008424210a0a0563117a0414)) (.sum 15 16 0x1008201860d0c1c1842308c6180c6020004200a12142c382480e92144414))) (.step 8 (.step 49 (.sum 16 19 0xc641450341c34213423441944665c426000600c641a64246428642c644a700480629412c414) (.sum 15 17 0x141c28467108e322082483090b180634126834d1420084062882910a22185004)) (.sum 17 15 0x2030101c0c1a0e0e0708c502030821a160d1988074445e2609190a0c8616414)))) (.step 30 (.sum 12 2 0x83a83c) (.sum 18 19 0x144a07070241e0c0183c210f08c403c1314064301c00074241d0b0a0582b048d00c350a0d464660ead004))) (.sum 12 2 0x804858)) (.step 30 (.step 8 (.step 43 (.step 58 (.sum 15 14 0x4030c3518985068a1c145e301860c902b20746860e0f1e284414) (.sum 16 14 0x1422144c145a180c1832242c2476303c34123430345040744428b004)) (.sum 16 14 0x1006103c14351450241a242c2436281034123c1c3c23442850568414)) (.step 65 (.step 55 (.sum 16 20 0x141c1423242a242c34123430380c383240064421442860826419703c7450800084249010b004c06e) (.sum 16 20 0xc2a10061418141c14211423146020002004200c2032206e2424242c34124428483c4c506430c414)) (.sum 17 15 0x50702846145e0c06060c84020203c1041090b048a024661a09110a0e8610414))) (.step 8 (.step 43 (.step 58 (.sum 18 18 0x30680c35050e0145e080302032081d030100d0c044211d100800021090842c25128a0563104b4414) (.sum 16 16 0x80c0832101014211430200024242440244a247640744428442c64129004c414)) (.sum 16 15 0xc44100614351450145e241a242c2436301034123c23441c442850568414)) (.step 29 (.sum 18 19 0xc1e040f014500603018320f0704006110844423151786810200008424210b0b43031048d03a410a30414) (.step 31 (.step 43 (.step 56 (.step 67 (.sum 16 18 0x80c141e14231440183e20002421242c24723412342834304004400a4070408644248414) (.sum 18 17 0x80c020c80c1e040f01450070701c280908c400010018442c150c064121b10080865317b0414)) (.step 67 (.sum 16 13 0x80c08321440200020562421242c34123428343040864424c004) (.sum 18 18 0x2030103c051cc1832081c0241c0908c24280d140400010018442c150c064121910080864517ac414))) (.sum 18 18 0x3210103c05140180c060c8400611084545e200008424210b0ac1c2b08cb43031048d056410a30414)) (.sum 13 5 0x83e621402a07545e))))))))))) (.step 3 (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 20 0x8060c421434180a1c211c221c401c44243024762478300034244c16542c7c12800284148c28bc48)) (.step 3 (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 17 0x806080a0c210c220c44100014241c161c4024302476342c40024c124c286c488414)) (.step 5 (.sum 14 10 0x2028c22311142c51d9c12705a00290a3448) (.sum 16 19 0x806080a0c220c340c441421147614781c161c40200024242430342c40024c124c286c488414))))) (.step 5 (.step 1 (.step 6 (.step 2 (.sum 17 19 0x30d4201814380a210512838342000100108028482c241c1211890b048cc34121a140d0c0c0090414) (.step 7 (.sum 14 17 0xc1a3078c233109000403942a50b1466704a00a905242890c2450a033004) (.sum 15 16 0x183430706118c2a200050b0a33180c301c704920a2428486100120054450))) (.step 25 (.step 3 (.step 58 (.sum 18 16 0x90e04074120184c35170785c231a0c8742c1d0d8845e2b048dc1a390a1180c690c3e414) (.step 2 (.sum 18 16 0x90e04002120184c35170785c231a0c8742c1d0d880042b048dc1a390a1180c690c3e414) (.sum 16 16 0xc1e0c231006100c1435147620742436341a342c40044c126428680a6c168414))) (.step 3 (.step 58 (.sum 19 17 0x142c0286c070480e0f0244a06064180303c0308c1a1186a3d070821c10c2332860801d27a2f6e414) (.step 2 (.sum 15 12 0x100c202860b0c1a186a5070a1194302870800a8026414) (.sum 15 11 0x202860b0c2218803168a161476382470a103a4804))) (.sum 21 19 0x150e01400410c1c0a22005b0784900c2480a1261a8931404e8462d032222161110d8928345a00c332091d10a168861d8414))) (.sum 20 19 0x54380a0020bc1a0bc350e0000e466124361541c154231744a1800c180322042c2900a29428294503041235430cc414))) (.sum 15 11 0x202860b0c2218803168a161476382470a10014c48)) (.step 1 (.step 2 (.sum 18 18 0x30680c35050e0144a08008200a09118341c0d08c3440100004428110b04466190487430240124414) (.step 3 (.step 6 (.step 7 (.step 49 (.sum 18 20 0x80002006090d42450091f0341e0d08c443613100642c1f0a0800e25048e00c47131441a59065846672012c062) (.step 29 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414))) (.step 49 (.sum 17 19 0x2018186a14361a0e0d08c68c844192800190b0c8a080624221250492860946654063106988511004) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)))) (.step 29 (.step 8 (.step 43 (.step 49 (.sum 18 17 0xc2808000241a090d4280a0b11834190e0104436111285466181586062190b07c402504a0414) (.sum 18 15 0xc280800024180906824350e0104062110d8444a18158642c1e0407c402504a0414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 25 (.sum 17 16 0x60e03078201410320a11851184000200c1216091985020341222141117908614414) (.sum 17 14 0x101808320a0e0508c40002010101d090b048cc34121a2f110a0a8610414))) (.sum 19 18 0x40300c35018c8050d80e0d0400a098381308c281d07c400f8bc2000042330942c15850370487a1842414))) (.step 3 (.step 30 (.step 49 (.step 6 (.sum 18 18 0xa018380c0f108541c1508c54351512874191d1007466210a08c1a24010a42c290d8e0623d04a4414) (.step 25 (.step 68 (.sum 18 18 0x6018341c0f0786c231c0c870881d064942829068a4352c010d42c38030e062451293c12510dba414) (.step 43 (.sum 18 16 0x30680c35050d8144a0a0282c460b1783c2814220546618158642c1f1009412250c2c414) (.sum 18 17 0xc1a030d4143605128280a0b118508815198642c1f0707c23241589412250c0a45e2d0a2c414))) (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414))) (.step 6 (.step 7 (.step 29 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 12 2 0x83a83c)) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 12 2 0x83a83c))) (.step 25 (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414) (.sum 18 16 0x9198341c0d08c345e11060480c120c86000190b0803c20188845025048c428550c30414)))) (.step 25 (.step 49 (.step 6 (.sum 18 18 0xa018380c0f108541c1508c54351512874191d1007466210a08c1a24010a42c290d8e0623d04a4414) (.step 68 (.sum 18 18 0x6018341c0f0786c231c0c870881d064942829068a4352c010d42c38030e062451293c12510dba414) (.step 43 (.sum 17 13 0xc4c08050511838501c5e102b082204858246616200d04888610414) (.sum 17 14 0x1898100a0a230822048582466160e0b08c60ac34122214110c088bd0414)))) (.step 7 (.step 29 (.step 6 (.sum 19 17 0xc1e0201c08030120d0441c088cc1308c2a0c090001285828188641d0dc121c8bc490a0921844414) (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414)) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)) (.step 6 (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414)) (.sum 18 17 0x80a031181466070701c1e0c0c8342315060600018030642c25048a062310a0c45e610c3c414)))) (.step 7 (.step 49 (.step 6 (.sum 20 19 0x380c0380e03832088061141c11423114351144a14c1a154191546617428190041c4402242c224362a062334129c414) (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414)) (.step 29 (.sum 19 20 0x101c020f0062801032028cc08018121a844360d8381b08c420c090001a858401889e091445e2a074590c0d2145e414) (.sum 18 15 0x141808188280a0a0e8341c0d08c4c40151986000190b07c281f1789412310c30414))) (.step 6 (.step 31 (.step 29 (.step 8 (.step 49 (.sum 15 19 0x30d48001419283c508ca1814362894804101f206248589199a093428688500128065c1a) (.sum 16 17 0x8040c40141e14232000203e2418242c244234123c28400c4062441a443048108414)) (.sum 17 15 0x2030101c0c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414)) (.sum 17 17 0x80c041f0306818f8141c0a118602838802000101d090b048cc2c28162f0d04888610414)) (.step 49 (.sum 18 19 0x344018018641c1908c64351b190a41929198bc42310b0c430310d8d4504803124125018954286106a8004) (.step 29 (.sum 18 16 0x2030080e030683466110704423150608000210b0a0622e0e8c412391790428410c3e414) (.sum 13 5 0x83e621402a07545e)))) (.step 31 (.step 49 (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414) (.step 69 (.step 29 (.sum 18 15 0x80c020c824660d0703423110606000190b0803a2018894122d178c428350c30414) (.sum 17 15 0x20f81114141c0a11880004014203a1214090b0488024661a090d0c068bd0414)) (.sum 19 17 0x144008830120f83a0f07423100c42117852330e0001c114390687216154122f0186d0a17a1870414))) (.step 49 (.sum 19 18 0x1c06038320900c33068660e0cc231986a3906472330f80420894430a08e201942c3286c701892e0976414) (.sum 21 16 0x3233021078128381003e08a118460c8388302180c110000890b0668243806220a2f1110a10e86150414))))))) (.step 25 (.step 6 (.step 8 (.step 43 (.step 49 (.sum 16 16 0x100614351c28200c2056242c243624422c403412441a5c4c641964666804c062) (.sum 17 12 0xe140717840002056120c090b050202c401a091018888610414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 7 (.step 29 (.sum 17 16 0x60f040383838200c120d0908c5020400022161117888cc503a3209210a10861c414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)) (.step 29 (.sum 17 15 0x2030101c0c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)))) (.step 49 (.sum 16 16 0xc4c1006141c142314351c282419241a242c2436246628042c40341240628414) (.sum 18 20 0x50781806070701c35071401c7c0800024180b08c341a0d0d8383210188445e150b0700c1f048a428490c2a414))) (.step 7 (.step 6 (.step 29 (.step 8 (.step 49 (.sum 15 18 0x60e0c23200050b0a26180e38247140e3e2414483290a1218300c6834d19a0024062) (.sum 17 13 0x141c0a11871004000241812160a04058502c5e1a091018888610414)) (.sum 17 16 0x4060203810640c1a0e0e0708c502030001a160d1988074445e2609190a0c8616414)) (.sum 17 14 0x1888100a0a118707038802000101d090b048cc2c281a090f17888610414)) (.step 8 (.step 43 (.step 49 (.sum 18 17 0xc220311014500d0a070061d0d4c41931198e41a390b0e4363c1595412600118062651038414) (.sum 17 12 0xe140717840002056120c090b050202c401a091018888610414)) (.sum 18 17 0x100a05118200009068243509198443611128445e12040642c1f0707c23210a090562504a0414)) (.step 29 (.sum 17 14 0x101808320a0e0508c40002010101d090b048cc34121a2f110a0a8610414) (.sum 17 14 0x1020100a081d0507028461c401000090b048cc2c28162f0d04888610414)))) (.step 43 (.step 49 (.sum 16 15 0xc280c4c1006143520562419241a242c24362466341238043c4040628414) (.step 6 (.sum 19 15 0x906014060280e0583410188222f0e4281e8cc44000882b1142c288806704912187e414) (.sum 19 14 0x1406028320883020188422f0a4661a85038000702b0e42c1e880550490a1870414))) (.step 6 (.sum 19 17 0x14350486c0912814060280e078343c0007a331142c288385108ca22f1705633824710c1021476414) (.sum 19 17 0x241a0486a0a030141904436088942800052330e42c1e8383d08c7a2f100562a824550c0c21460414)))))))) (.sum 17 14 0x1898100a0a0b0800048cc2476162010008885844302e1419048d8910414))))
  h (by decide +kernel)
theorem row {a k p v r i l j o q c h w y z u:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (qev:q%2=0) (oev:o%2=0) (high:2*max 0 (-(a+2*r))≤k+4)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (keep:a≤2*o+2)
 (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c∨2*a+4*p+v≤2*c∨2*a+2*p+o+2*r+2*v≤2*c)
 (dy:h-h%2≤y) (co:i-8*l+8*j≤c)
 (tv:min (o+2*r) (q+2*(p-k))≤v-k)
 (tk:min k (2*a+4*r)≤q+(v-k))
 (zz:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*z)
 (zu:min (2*z-3*(r-p)) (2*a+2*r+2*p)≤k+o+v)
 (tv2:min (q+(v-k)) (2*a+4*r)≤k)
 (zv:min (2*z-3*(r-p)) (k+o+v)≤2*a+2*r+2*p)
 (jw:2*w=2*c+2*p-v)
 (cv:w-w%2≤y+r+p ∨ 2*p+(a+p-(a+p)%2)≤y+r+p)
 (dd:z-z%2≤u)
 (qq:a-a%2≤2*q) (dj:l=0∨j=0) (jj:j=0∨j=1) :
 a-a%2≤2*y+3*v+24*l-4*i-11*j:=by
 by_contra! bad
 have f0 : 0 ≤ y+r+p+(-2)*(w/2) ∨ 0 ≤ y+r+(-p)+(-2)*((a+p)/2) := by clear * - cv;omega
 have f1 := step78 ((-1)+(-(h/2))+(a/2))
 have f2 : 0 ≤ (-l) ∨ 0 ≤ l+(-1) := by clear * - hl hi il;omega
 have f3 : 0 ≤ (2)*c+(-k)+(-2)*o+(-3)*v ∨ 0 ≤ (2)*c+(-2)*a+(-4)*p+(-v) ∨ 0 ≤ (2)*c+(-2)*a+(-2)*p+(-o)+(-2)*r+(-2)*v := by clear * - cc;omega
 have f4 := step78 ((-1)+(-(w/2))+((r+p)/2)+(a/2)+(-3)*(v/2))
 have f5 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - ha;omega
 have f6 : 0 ≤ v+(-k)+(-o)+(-2)*r ∨ 0 ≤ v+k+(-q)+(-2)*p := by clear * - tv;omega
 have f7 : 0 ≤ (2)*k+(-q)+(-v) ∨ 0 ≤ k+(-2)*a+(-4)*r := by clear * - tv2;omega
 have f8 : 0 ≤ (1)+(-a) ∨ 0 ≤ a+(-2) := by clear * - ha;omega
 have f9 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f10 : 0 ≤ j := by clear * - hj;omega
 have f11 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - fv;omega
 have f12 : (0 ≤ (2)*((r+p)/2)+(-r)+(-p) ∧ 0 ≤ (-2)*((r+p)/2)+r+p) := by clear * - rp;omega
 have f13 : 0 ≤ o := by clear * - ho;omega
 have f14 : 0 ≤ (a%2) := by clear * - ha;omega
 have f15 : 0 ≤ (2)*q+(-a)+(a%2) := by clear * - qq;omega
 have f16 : (0 ≤ (2)*c+(2)*p+(-v)+(-2)*w ∧ 0 ≤ (-2)*c+(-2)*p+v+(2)*w) := by clear * - jw;omega
 have f17 : (0 ≤ (2)*(a/2)+(-a)+(a%2) ∧ 0 ≤ (-2)*(a/2)+a+(-(a%2))) := by clear * - ha;omega
 have f18 : 0 ≤ (2)*(w/2)+(1)+(-w) := by clear * - ha;omega
 have f19 : 0 ≤ v+(-k) ∨ 0 ≤ k+(-v)+(-2) := by clear * - ek ev;omega
 have f20 : 0 ≤ l+(-i) := by clear * - il;omega
 have f21 : 0 ≤ (2)*o+(2)+(-a) := by clear * - keep;omega
 have f22 : 0 ≤ (-1)+(-y)+(a/2)+(-3)*(v/2)+(-12)*l+(2)*i+(6)*j := by clear * - bad ev hj;omega
 have f23 : 0 ≤ o+(2)*r+(-v)+k ∨ 0 ≤ o+(2)*r+(-q)+(-2)*p+(2)*k := by clear * - t1;omega
 have f24 : 0 ≤ p+(-4)*j+(3)*l := by clear * - hp;omega
 have f25 : 0 ≤ q+v+(-2)*k ∨ 0 ≤ q+v+(-k)+(-2)*a+(-4)*r := by clear * - tk;omega
 have f26 : (0 ≤ (2)*c+o+(-2)*p+(-2)*h ∧ 0 ≤ (-2)*c+(-o)+(2)*p+(2)*h) := by clear * - hh;omega
 have f27 : 0 ≤ y+(-h)+(1) := by clear * - dy;omega
 have f28 : 0 ≤ (2)*(h/2)+(1)+(-h) := by clear * - ha;omega
 have f29 : 0 ≤ v+(-4)*j+(4)*l ∨ 0 ≤ (max 0 (-(a+2*r)))+(-2) := by clear * - fv ev;omega
 have f30 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ 0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))) := by clear * - po;omega
 have f31 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - t3;omega
 have f32 : 0 ≤ (2)*v+(8)*l+a+(-8)*j+(-i) := by clear * - hv;omega
 have f33 : 0 ≤ k+(2)*l := by clear * - hk;omega
 have f34 : 0 ≤ a+(-(a%2))+(2)*l+(-2)*(max 0 (-(a+2*r))) := by clear * - fj;omega
 have f35 : 0 ≤ (max 0 (-(a+2*r))) := by clear * - ha;omega
 have f36 : 0 ≤ l := by clear * - hl hi il;omega
 have f37 : 0 ≤ c+(-i)+(8)*l+(-8)*j := by clear * - co;omega
 have f38 : 0 ≤ a := by clear * - ha;omega
 have f39 : 0 ≤ i := by clear * - hi;omega
 have f40 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - ha;omega
 have f41 := step78 ((-c)+(-p)+(v/2)+(2)*(w/2))
 have f42 := step78 ((-1)+(-(w/2))+c)
 have f43 := step78 ((-(a/2))+(-v)+(-4)*l+(4)*j)
 have f44 : 0 ≤ (-j) ∨ 0 ≤ (-l) := by clear * - dj;omega
 have f45 : 0 ≤ (1)+(-(a%2)) := by clear * - ha;omega
 have f46 := step78 ((-4)+(-(w/2))+((a+p)/2))
 have f47 : 0 ≤ (1)+(-l) := by clear * - hl hi il;omega
 have f48 : 0 ≤ a+p+(-2)*((a+p)/2) := by clear * - ha;omega
 have f49 := step78 ((-((a+p)/2))+((r+p)/2))
 have f50 : 0 ≤ k+(4)+(-2)*(max 0 (-(a+2*r))) := by clear * - high;omega
 have f51 : 0 ≤ (2)*((a+p)/2)+(1)+(-a)+(-p) := by clear * - ha;omega
 have f52 := step78 ((-(q/2)))
 have f53 : (0 ≤ (2)*(q/2)+(-q) ∧ 0 ≤ (-2)*(q/2)+q) := by clear * - qev;omega
 have f54 := step78 ((1)+(-(a/2))+(-v)+(-4)*l+(4)*j)
 have f55 := step78 ((1)+(-((a+p)/2))+((r+p)/2))
 have f56 := step78 ((-2)+(-(k/2))+(max 0 (-(a+2*r))))
 have f57 : (0 ≤ (2)*(k/2)+(-k) ∧ 0 ≤ (-2)*(k/2)+k) := by clear * - ek;omega
 have f58 := step78 ((-3)+(-(h/2))+(a/2))
 have f59 : 0 ≤ y+(-2)*(h/2) := by clear * - dy;omega
 have f60 : 0 ≤ h+(-2)*(h/2) := by clear * - ha;omega
 have f61 := step78 ((-(a/2))+(max 0 (-(a+2*r))))
 have f62 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - hq;omega
 have f63 : 0 ≤ (1)+(-j) := by clear * - jj;omega
 have f64 := step78 ((-1)+(-((a+p)/2)))
 have f65 := step78 ((-1)+(-y)+(-r)+p+(2)*((a+p)/2))
 have f66 : 0 ≤ (2)*q+(1)+(-a) := by clear * - qq;omega
 have f67 := step78 ((2)+(-(w/2))+c)
 have f68 := step78 ((-y)+(-r)+p+(2)*((a+p)/2))
 have f69 : 0 ≤ q+(2)*p+(-k)+(-v) ∨ 0 ≤ q+(2)*p+(-2)*k+(-o)+(-2)*r := by clear * - t2;omega
 exact cert (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf y) (.branch 2 (.leaf r) (.leaf p))) (.branch 4 (.leaf (w/2)) (.branch 5 (.leaf ((a+p)/2)) (.leaf (h/2))))) (.branch 9 (.branch 7 (.leaf (a/2)) (.branch 8 (.leaf l) (.leaf c))) (.branch 10 (.leaf k) (.branch 11 (.leaf o) (.leaf v))))) (.branch 18 (.branch 15 (.branch 13 (.leaf a) (.branch 14 (.leaf ((r+p)/2)) (.leaf (v/2)))) (.branch 16 (.leaf (max 0 (-(a+2*r)))) (.branch 17 (.leaf q) (.leaf j)))) (.branch 21 (.branch 19 (.leaf (a%2)) (.branch 20 (.leaf w) (.leaf i))) (.branch 22 (.leaf h) (.branch 23 (.leaf (q/2)) (.leaf (k/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩⟩⟩,⟨⟨⟨⟨f17,f18⟩,⟨f19,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f24,f25⟩⟩⟩⟩,⟨⟨⟨f26,f27⟩,⟨f28,f29⟩⟩,⟨⟨f30,f31⟩,⟨f32,⟨f33,f34⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f35,f36⟩,⟨f37,f38⟩⟩,⟨⟨f39,f40⟩,⟨f41,f42⟩⟩⟩,⟨⟨⟨f43,f44⟩,⟨f45,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩⟩,⟨⟨⟨⟨f52,f53⟩,⟨f54,f55⟩⟩,⟨⟨f56,f57⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,f62⟩,⟨f63,f64⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩⟩⟩⟩
end HBZero79

set_option maxHeartbeats 3200000
set_option maxRecDepth 4900

namespace HBMiddle79
open ugQ
private theorem step78 (a:ℤ):0≤a ∨ 0≤ -a-1:=by omega
private def tbl : Lean.RArray Formula := (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 2))) (.var 3))) (.le (.num 0) (.add (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 4))) (.mulL (-2) (.var 5))) (.mulL (2) (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.neg (.var 3))) (.mulL (-2) (.var 0))) (.mulL (-3) (.var 2)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-4) (.var 5))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.add (.add (.add (.mulL (2) (.var 6)) (.mulL (-2) (.var 7))) (.mulL (-2) (.var 5))) (.neg (.var 0))) (.mulL (-2) (.var 1))) (.mulL (-2) (.var 2)))))))) (.branch 3 (.leaf (.alt (.le (.num 0) (.add (.add (.var 2) (.mulL (-4) (.var 8))) (.mulL (4) (.var 9)))) (.le (.num 0) (.add (.var 10) (.num (-2)))))) (.leaf (.le (.num 0) (.var 11))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.var 3) (.mulL (2) (.var 9))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.neg (.var 11))) (.mulL (8) (.var 9))) (.mulL (-8) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.neg (.var 9))) (.neg (.var 8)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num (-1)) (.mulL (-2) (.var 6))) (.var 2)) (.neg (.var 1))) (.mulL (-11) (.var 9))) (.mulL (12) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.mulL (-2) (.var 1))) (.neg (.var 10))))))) (.branch 11 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 7)) (.mulL (4) (.var 1))) (.neg (.var 4))) (.neg (.var 2))) (.var 3))) (.le (.num 0) (.add (.add (.mulL (2) (.var 7)) (.mulL (4) (.var 1))) (.neg (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.mulL (4) (.var 0)) (.mulL (4) (.var 1))) (.num (7))) (.neg (.var 4))) (.neg (.var 10)))))))) (.branch 14 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.num (-1)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (-1)) (.neg (.var 12)))) (.num 1))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 15 (.leaf (.le (.num 0) (.add (.num (1)) (.neg (.var 9))))) (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 12)) (.neg (.var 3)))) (.le (.num 0) (.add (.mulL (-2) (.var 12)) (.var 3))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 2) (.var 10)) (.mulL (-4) (.var 8))) (.mulL (4) (.var 9))))) (.leaf (.le (.num 0) (.add (.add (.num (1)) (.var 4)) (.neg (.var 10)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 2)) (.mulL (8) (.var 9))) (.var 7)) (.neg (.var 11))) (.mulL (-8) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 4) (.mulL (2) (.var 5))) (.neg (.var 3))) (.neg (.var 2)))) (.le (.num 0) (.add (.add (.add (.add (.var 4) (.mulL (2) (.var 5))) (.mulL (-2) (.var 3))) (.neg (.var 0))) (.mulL (-2) (.var 1)))))))) (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.sub (.neg (.neg (.var 9))) (.num 1))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 5) (.mulL (-4) (.var 8))) (.mulL (3) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num (-2)) (.neg (.var 13)))) (.le (.num 0) (.sub (.neg (.add (.num (-2)) (.neg (.var 13)))) (.num 1)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.both (.le (.num 0) (.add (.add (.mulL (2) (.var 13)) (.neg (.var 1))) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 13)) (.var 1)) (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 7)) (.mulL (2) (.var 1)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 10)))) (.both (.le (.num 0) (.add (.var 10) (.num (-2)))) (.le (.num 0) (.add (.add (.neg (.var 7)) (.mulL (-2) (.var 1))) (.neg (.var 10))))))) (.leaf (.alt (.le (.num 0) (.add (.num (-3)) (.neg (.var 14)))) (.le (.num 0) (.sub (.neg (.add (.num (-3)) (.neg (.var 14)))) (.num 1))))))) (.branch 30 (.branch 29 (.leaf (.both (.le (.num 0) (.add (.mulL (2) (.var 14)) (.neg (.var 2)))) (.le (.num 0) (.add (.mulL (-2) (.var 14)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num (1)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (1)) (.neg (.var 12)))) (.num 1)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.neg (.neg (.var 8))) (.num 1))))) (.branch 32 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.add (.num (3)) (.neg (.var 12)))) (.le (.num 0) (.sub (.neg (.add (.num (3)) (.neg (.var 12)))) (.num 1)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl) : False :=
 sumFalse c tbl
  (.step 0 (.step 1 (.step 2 (.sum 15 9 0xc0830008009203240c481cb029a084804) (.step 9 (.sum 12 2 0x804812) (.step 10 (.step 11 (.sum 12 2 0x804816) (.step 12 (.sum 14 9 0x8143078c2030890044049018906a41c) (.sum 16 13 0xc1f101820162406240e24243814400244105c227c2090049012))) (.sum 13 5 0x814604401202541c)))) (.step 1 (.step 10 (.step 19 (.step 20 (.sum 15 10 0x40a0826200450a9203240c4820c0a1a16441a) (.step 23 (.sum 17 11 0x4050204c14060a120600838202c3028171b0b16839041a) (.sum 13 7 0x2009820c3181440ba855c2c))) (.step 23 (.sum 17 14 0x104c0c0606050308818480c32080a0600838202c3028171f0b14839041a) (.sum 16 13 0xc060c24101410261408140a1431202e300234103c2a441a942c))) (.step 20 (.sum 16 8 0x8140c08200224103028342a841a842c) (.step 23 (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a) (.sum 13 7 0x2009820c3181440ba855c2c)))) (.step 10 (.step 19 (.step 26 (.step 2 (.sum 13 11 0x205104c8346033091865002802502a82142c) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.step 27 (.sum 15 14 0x40a0816104c3088a191438400480d920324104848d071a16441a) (.step 20 (.step 29 (.sum 14 9 0x8143078c20308903440d503a80a241a) (.step 30 (.sum 15 13 0x1016283e50c8c0a203a504cd0b1a1f40028079101a2084424) (.step 32 (.sum 14 9 0x8143078c20308903440d504080a203c) (.sum 15 13 0x1016283e50c8c0a2040504cd0b20014406881d1042212743e)))) (.sum 17 12 0xa0305090285818140c1308008481424101a1c980d9881d7028))))) (.step 26 (.step 2 (.sum 15 12 0x180c3090a1f1826384470c980a4002882150b2e056004) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.sum 15 12 0x106a4058813143e402890896032c246004d041c1a442c)))) (.sum 15 9 0x140628385090c0a1c0840049029208442c)))) (.step 9 (.step 1 (.sum 14 8 0x2000c22400941050b1812702a420) (.step 1 (.step 23 (.sum 16 9 0x8020c10101214321c30302e3c2c541c841a) (.sum 15 9 0x812186230c881718023820b0aa20d5c2c)) (.sum 14 9 0xc2a400940a504142050f9c3290b2812))) (.step 1 (.step 2 (.sum 13 8 0x4003081845002a0850b3009c0a) (.step 11 (.sum 12 2 0x804816) (.sum 15 11 0x605900024206024d019a123c22800510422166004))) (.step 1 (.step 19 (.step 23 (.step 10 (.sum 17 11 0x4050204c14060a120600838202c3028171b0b16839041a) (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a)) (.step 10 (.sum 16 11 0x81408260c060c241c31302e38023c105c2a841abc2c) (.sum 16 9 0x8140c081c31302e38023c10642a841acc2c))) (.step 10 (.step 23 (.sum 17 14 0x104c0c0606050308818480c32080a0600838202c3028171f0b14839041a) (.sum 17 14 0x104c0c0606050308818480c32080a0b0c4a05c68023608290aa08356c2c)) (.step 20 (.sum 16 8 0x8140c08200224103028342a841a842c) (.step 23 (.sum 16 9 0x80208140c080c101c30302e3c2c641c841a) (.sum 13 7 0x2009820c3181440ba855c2c))))) (.step 10 (.step 19 (.step 26 (.step 2 (.sum 13 11 0x205104c8346033091865002802502a82142c) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.step 27 (.sum 15 14 0x40a0816104c3088a191438400480d920324104848d071a16441a) (.step 20 (.step 29 (.sum 14 9 0x8143078c20308903440d503a80a241a) (.step 30 (.sum 15 13 0x1016283e50c8c0a203a504cd0b1a1f40028079101a2084424) (.step 32 (.sum 14 9 0x8143078c20308903440d504080a203c) (.sum 15 13 0x1016283e50c8c0a2040504cd0b20014406881d1042212743e)))) (.sum 16 14 0x8160c081035181418341c39200220262406241024243036840ed028))))) (.step 26 (.step 2 (.sum 15 12 0x180c3090a1f1826384470c980a4002882150b2e056004) (.sum 12 2 0x804834)) (.step 11 (.sum 12 2 0x816834) (.sum 15 12 0x302c80992103035680cd091e114002802910422166034)))) (.sum 15 9 0x140628385090c0a1c0840049029208442c))))))
  h (by decide +kernel)
theorem row {a k p v r i l j o q c h:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (oev:o%2=0) (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c∨2*a+4*p+v≤2*c∨2*a+2*p+o+2*r+2*v≤2*c)
 (co:i-8*l+8*j≤c) (lj:l+j≤1)
 :
 0≤2*c-v+r+11*l-12*j:=by
 by_contra! bad
 have f0 : 0 ≤ o+(2)*r+(-v)+k ∨ 0 ≤ o+(2)*r+(-q)+(-2)*p+(2)*k := by clear * - t1;omega
 have f1 : 0 ≤ (2)*c+(-k)+(-2)*o+(-3)*v ∨ 0 ≤ (2)*c+(-2)*a+(-4)*p+(-v) ∨ 0 ≤ (2)*c+(-2)*a+(-2)*p+(-o)+(-2)*r+(-2)*v := by clear * - cc;omega
 have f2 : 0 ≤ v+(-4)*j+(4)*l ∨ 0 ≤ (max 0 (-(a+2*r)))+(-2) := by clear * - fv ev;omega
 have f3 : 0 ≤ i := by clear * - hi;omega
 have f4 : 0 ≤ k+(2)*l := by clear * - hk;omega
 have f5 : 0 ≤ o := by clear * - ho;omega
 have f6 : 0 ≤ c+(-i)+(8)*l+(-8)*j := by clear * - co;omega
 have f7 : 0 ≤ (1)+(-l)+(-j) := by clear * - lj;omega
 have f8 : 0 ≤ (-1)+(-2)*c+v+(-r)+(-11)*l+(12)*j := by clear * - bad;omega
 have f9 : 0 ≤ (-(max 0 (-(a+2*r)))) ∨ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r)))) := by clear * - ha;omega
 have f10 : 0 ≤ (2)*a+(4)*r+(-q)+(-v)+k ∨ 0 ≤ (2)*a+(4)*r+(-k) := by clear * - t3;omega
 have f11 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ 0 ≤ (4)*o+(4)*r+(7)+(-q)+(-(max 0 (-(a+2*r)))) := by clear * - po;omega
 have f12 := step78 ((-1)+(-(k/2)))
 have f13 : 0 ≤ j := by clear * - hj;omega
 have f14 : 0 ≤ (1)+(-l) := by clear * - hl;omega
 have f15 : (0 ≤ (2)*(k/2)+(-k) ∧ 0 ≤ (-2)*(k/2)+k) := by clear * - ek;omega
 have f16 : 0 ≤ v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l := by clear * - fv;omega
 have f17 : 0 ≤ (1)+q+(-(max 0 (-(a+2*r)))) := by clear * - hq;omega
 have f18 : 0 ≤ (2)*v+(8)*l+a+(-i)+(-8)*j := by clear * - hv;omega
 have f19 : 0 ≤ q+(2)*p+(-k)+(-v) ∨ 0 ≤ q+(2)*p+(-2)*k+(-o)+(-2)*r := by clear * - t2;omega
 have f20 := step78 ((-l))
 have f21 : 0 ≤ a := by clear * - ha;omega
 have f22 : 0 ≤ p+(-4)*j+(3)*l := by clear * - hp;omega
 have f23 := step78 ((-2)+(-((r+p)/2)))
 have f24 : (0 ≤ (2)*((r+p)/2)+(-r)+(-p) ∧ 0 ≤ (-2)*((r+p)/2)+r+p) := by clear * - rp;omega
 have f25 : 0 ≤ (max 0 (-(a+2*r)))+a+(2)*r := by clear * - ha;omega
 have f26 : 0 ≤ (1)+(-(max 0 (-(a+2*r)))) ∨ (0 ≤ (max 0 (-(a+2*r)))+(-2) ∧ 0 ≤ (-a)+(-2)*r+(-(max 0 (-(a+2*r))))) := by clear * - ha;omega
 have f27 := step78 ((-3)+(-(v/2)))
 have f28 : (0 ≤ (2)*(v/2)+(-v) ∧ 0 ≤ (-2)*(v/2)+v) := by clear * - ev;omega
 have f29 := step78 ((1)+(-(k/2)))
 have f30 := step78 ((-j))
 have f31 : 0 ≤ l := by clear * - hi il;omega
 have f32 := step78 ((3)+(-(k/2)))
 exact cert (.branch 7 (.branch 3 (.branch 1 (.leaf o) (.branch 2 (.leaf r) (.leaf v))) (.branch 5 (.branch 4 (.leaf k) (.leaf q)) (.branch 6 (.leaf p) (.leaf c)))) (.branch 11 (.branch 9 (.branch 8 (.leaf a) (.leaf j)) (.branch 10 (.leaf l) (.leaf (max 0 (-(a+2*r)))))) (.branch 13 (.branch 12 (.leaf i) (.leaf (k/2))) (.branch 14 (.leaf ((r+p)/2)) (.leaf (v/2)))))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f14,f15⟩⟩⟩⟩,⟨⟨⟨⟨f16,f17⟩,⟨f18,f19⟩⟩,⟨⟨f20,f21⟩,⟨f22,f23⟩⟩⟩,⟨⟨⟨f24,f25⟩,⟨f26,f27⟩⟩,⟨⟨f28,f29⟩,⟨f30,⟨f31,f32⟩⟩⟩⟩⟩⟩
end HBMiddle79

private theorem liveHB79 {a k p v r i l j o q c h b n:ℤ}
 (ha:0≤a) (hk:-2*l≤k) (ek:k%2=0) (ev:v%2=0) (hl:l≤1) (hi:0≤ i) (il:i≤ l) (hj:0≤ j)
 (hp:4*j-3*l≤p) (hv:i+8*j≤2*v+8*l+a) (fv:4*j-4*l≤v+max 0 (-(a+2*r)))
 (rp:(r+p)%2=0) (ho:0≤o) (hq:max 0 (-(a+2*r))≤1+q)
 (po:a+2*r< -1→q-a-2*r≤4*o+4*r+7)
 (t1:min (v-k) (q+2*(p-k))≤o+2*r) (t2:min (v-k) (o+2*r)≤q+2*(p-k))
 (t3:min (q+(v-k)) k≤2*a+4*r)
 (oev:o%2=0) (hh:2*h=2*c+o-2*p)
 (cc:k+2*o+3*v≤2*c∨2*a+4*p+v≤2*c∨2*a+2*p+o+2*r+2*v≤2*c)
 (co:i-8*l+8*j≤c) (lj:l+j≤1)
 (bs:2*b=o+v+3*p-5*r) (df:h+b-(h+b)%2≤n) :
 0≤ -o-v+3*r+7*l-8*j+n:=by
 have w:=HBMiddle79.row ha hk ek ev hl hi il hj hp hv fv rp ho hq po t1 t2 t3 oev hh cc co lj
 have ll:2*(o+v-3*r-7*l+8*j)+(p+3*l-4*j)≤2*(h+b):=by
  linarith only[w,hh,bs]
 have u:o+v-3*r-7*l+8*j≤h+b:=by clear * - ll hp;omega
 rcases u.lt_or_eq with lt|eq
 ·clear * - lt df;omega
 have pt:p=4*j-3*l:=by clear * - ll hp eq;omega
 have e:h+b=2*(o/2+v/2-3*((r+p)/2)+10*j-8*l):=by
  clear * - eq pt rp ev oev;omega
 have em:(h+b)%2=0:=by rw[e];omega
 rw[em,sub_zero] at df
 linarith only[eq,df]

set_option maxHeartbeats 4800000 in
private theorem contactHBSite79 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) :
  (rationalDerivative (H*B)=0 → 0≤ -atX x d.a-atX x d.o+5*atX x d.P-3*atX x d.R+24*l-4*i-11*j+atX x d.a%2+2*atX x (rationalDerivative W)+2*atX x H) ∧
  (rationalDerivative (H*B)≠0 → 0≤ -atX x d.o-atX x d.V+3*atX x d.R+7*l-8*j+atX x (rationalDerivative (H*B))):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 constructor
 ·intro hb
  have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
   rw[hb,zero_mul] at de
   exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have db' :=congrArg (atX x) db
  rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
     zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
     zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
     zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
  norm_num only [Nat.cast_ofNat] at db'
  have ez:=HBZero79.row s.ha s.hk s.ek s.ev ll1 ii s.sub jj hp hv fv rp s.ho ex.1.2 po u2 u3 v3
   (even70 x d.qn qd) (even70 x d.onz d.od) ex.1.1 s.fj s.keep71 hh ce dy co u1 v1 zz zu v2 zv jw cv (zls x wn wd) s.qord dj jcase
  linarith only[db',bb,ez]
 intro hb
 have df:=zls x (mul_ne_zero hn bn) hb
 rw[zln x hn bn] at df
 exact liveHB79 s.ha s.hk s.ek s.ev ll1 ii s.sub jj hp hv fv rp s.ho ex.1.2 po u2 u3 v3
  (even70 x d.onz d.od) hh ce co lj bb df

def CloserPay80 (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤4*(-o+6*p-2*r+26*l-8*i-4*j+2*(a+2*p-r))+(t+4*ε-a-2097156-4*T) ∨
 0≤8*(2*p-r+5*l-131072)+(t+4*ε-a-2097156-4*T) ∨
 0≤16*(4*p-3*r+11*l-2*i-7*j)+3*(t+4*ε-a-2097156-4*T)+2*(o+3*v+3*r-5*p)+8*131072

def GL80 (a o k p v r l i j z T t ε:ℤ):Prop:=
 let g:=2*(k+r-p)
 let u:=t+4*ε-a-2097156-4*T
 let f:=4*(o+3*v+3*r-5*p)
 let d:=2*(o+3*v+3*r-5*p)
 let s:=4*(r+2*v-3*p)
 let c:=8*(14*p-v-10*r+28*l-25*j)+6*u
 0≤c+(d+u+f) ∨ 0≤c+(g+2*u) ∨ 0≤c+(g+s+2*d) ∨
 0≤8*(-a+z+9*p-8*r+19*l-17*j)+2*u+4*g+2*(g+s-f) ∨
 0≤8*(-a+z+9*p+v-9*r+22*l-20*j)+u+4*g+2*(g+u-f)
def QPrice80 (a o k p v r l i j z T t ε:ℤ):Prop:=
 let y:=t+4*ε-a-2097156-4*T
 let f:=o+3*v+3*r-5*p
 let b:=o+v+3*p-5*r
 let s:=r+2*v-3*p
 let c:=8*(2*o+30*p-2*v-25*r+41*l-34*j)+9*y-16*b+6*f+8*s
 0≤4*(2*a+2*o+10*p+4*v-12*r+18*l-17*j-2*z)+y-8*b+f-4*131072+2*s ∨
 0≤c+8*131072+4*s ∨ 0≤c-8*131072+y+4*f ∨
 (32*131072+4*s≤3*y ∨ 0≤3*(3*p-2*r+7*l-5*j)+2*131072+s) ∨
 0≤4*(o+17*p-2*v-13*r+26*l-4*i-19*j)+3*y-4*b-4*131072+2*s+3*f ∨
 0≤8*(a+4*o+29*p+v-29*r+38*l-8*i-27*j-z-131072-4*b+2*s)+5*y+6*f ∨
 0≤4*(a+4*o+29*p+v-29*r+38*l-8*i-27*j-z+131072-4*b)+2*y+10*s+f ∨
 0≤8*(-4*a+10*o+107*p-11*v-100*r+145*l-48*i-71*j+4*z+3*131072-10*b+4*s)+27*y+26*f ∨
 0≤8*(-a+2*o+18*p+v-20*r+26*l-4*i-16*j+z+4*131072-2*b)+3*y+4*s
def CloserGuard80 (a o k p v r l i j z T t ε:ℤ) (last:Prop):Prop:=
 k+r-p=524288 → o+3*v+3*r-5*p<524288 →
 r+2*v-3*p≤o+3*v+3*r-5*p → 31≤4*(o+3*v+3*r-5*p) →
 t+4*ε-a-2097156-4*T≤4*(o+3*v+3*r-5*p) →
 4*(r+2*v-3*p)≤t+4*ε-a-2097156-4*T → 127≤t+4*ε-a-2097156-4*T →
 CloserPay80 a o k p v r l i j z T t ε ∨ GL80 a o k p v r l i j z T t ε ∨ last
def More80 (a o k p v r l i j z T t ε:ℤ):Prop:=
 let y:=t+4*ε-a-2097156-4*T
 let f:=o+3*v+3*r-5*p
 let b:=o+v+3*p-5*r
 let s:=r+2*v-3*p
 0≤8*(-a+16*p+v-14*r+42*l-4*i-26*j+z)+5*y+2*f+40*131072 ∨
 0≤8*(11*p-v-8*r+21*l-17*j)+5*y+4*f+4*131072 ∨
 0≤4*(-3*a-2*o+47*p-8*v-31*r+96*l-2*i-74*j+3*z)+12*y+40*131072+8*b+f+4*s ∨
 0≤4*(-a+o+26*p-5*v-20*r+38*l-8*i-20*j+z)+4*y-4*131072-4*b+7*f+2*s
def HBPrice79 (a o k p v r l i j z T t ε:ℤ):Prop:=
 8*(o+v-3*r-7*l+8*j)≤(t+4*ε-a-2097156-4*T)+4*(o+v+3*p-5*r)+8*(a+2*p-r)-4*(k+r-p) ∨
 2*(o+v-3*r-7*l+8*j)≤2*(o+2*v-r-p)+(4*p+t+o-4*r)-(k+r-p) ∨
 0≤4*(-a-o+5*p-3*r+24*l-4*i-11*j+z)+(t+4*ε-a-2097156-4*T)+8*(a+2*p-r) ∧
 CloserGuard80 a o k p v r l i j z T t ε (More80 a o k p v r l i j z T t ε ∨ QPrice80 a o k p v r l i j z T t ε)

def ExtraE78 (a o k p v r l i j z T t ε:ℤ):Prop:=
 2*v=k+2*p ∨
 0≤3*p+2*v+14*l-4*j+t+o-k-r ∨
 (0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*(t+4*ε-a-2097156-4*T) ∧ HBPrice79 a o k p v r l i j z T t ε) ∨
 0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*15 ∨
 0≤8*(6*p+v-3*r-2*i+25*l-17*j)+4*(4*p+t+o-4*r)+3*(4*(r+2*v-3*p))

private theorem contactHB79 (d:Data) {C O H W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (wn:W≠0) (fr:rationalDerivative (d.R*d.P)=0) :
    ∃ B:E,B≠0 ∧ B^2=d.o*d.V*d.P^3/d.R^5 ∧ W*B=H+d.o*d.V^2/(d.R*d.P) ∧
     rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
 have p:=d.pn
 have r:=d.rn
 let t:=d.o*d.V^2/(d.R*d.P)
 let B:=(H+t)/W
 have h:=d.zIdentity78 cc oo eq hw
 have rel:H*(d.R/d.P)+d.o*d.V^2/d.P^2=(H+t)*(d.R/d.P):=by
  unfold t
  field_simp
  <;>ring
 rw[rel,mul_pow,div_pow] at h
 have bb:B^2=d.o*d.V*d.P^3/d.R^5:=by
  unfold B
  rw[div_pow]
  field_simp at h ⊢
  <;>linear_combination -h
 have bn:B≠0:=fun e=>div_ne_zero (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 p))
    (pow_ne_zero 5 r) (by rw[←bb,e,zero_pow (by decide)])
 have td:rationalDerivative t=0:=by
  unfold t
  rw[uv7 _ _ (mul_ne_zero r p),ugO,d.od,uhJ,fr]
  ring
 have be:W*B=H+t:=by rw[mul_comm];exact div_mul_cancel₀ _ wn
 refine ⟨B,bn,bb,be,?_⟩
 change rationalDerivative (H*B)*W=rationalDerivative W*B*H+t*rationalDerivative H
 have eqp:H*B*W=H^2+t*H:=by rw[show H*B*W=H*(W*B) by ring,be];ring
 have ep:=congrArg rationalDerivative eqp
 rw[ugO,ufR,uhJ,zero_add,ugO t,td,zero_mul,zero_add] at ep
 rw[←ep,show rationalDerivative W*B*H=H*B*rationalDerivative W by ring,
   ←add_assoc,add_comm (H*B*rationalDerivative W) (rationalDerivative (H*B)*W),
   add_assoc,CharTwo.add_self_eq_zero,add_zero]

private theorem contactHBLimit79 (d:Data) {C O H W B:E}
    (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
    (oo:O^2=d.o) (eq:H*d.P=C*O)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (dh:rationalDerivative H≠0) (wd:rationalDerivative W≠0) (hb:rationalDerivative (H*B)≠0) :
    2*(spatialDegree (rationalDerivative (H*B))+spatialDegree W)≤
      2*spatialDegree (rationalDerivative W)+(spatialDegree d.o+spatialDegree d.V+3*spatialDegree d.P-5*spatialDegree d.R)+
      2*(spatialDegree d.a+2*spatialDegree d.P-spatialDegree d.R) ∨
    spatialDegree (rationalDerivative (H*B))+spatialDegree W≤
      spatialDegree d.o+2*spatialDegree d.V-spatialDegree d.R-spatialDegree d.P+spatialDegree (rationalDerivative H):=by
 have zn:=mul_ne_zero hb wn
 have nn:=mul_ne_zero (mul_ne_zero wd bn) hn
 have tn:=div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)
 have dl:=ukm (show rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H≠0 by rwa[←de])
 rw[←de,uc8 hb wn,uc8 (mul_ne_zero wd bn) hn,uc8 wd bn,
    uc8 tn dh,ufz (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn),
    uc8 d.onz (pow_ne_zero 2 d.vn),udA d.vn,uc8 d.rn d.pn] at dl
 have bo:=congrArg spatialDegree bs
 rw[udA bn,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 d.pn)) (pow_ne_zero 5 d.rn),
    uc8 (mul_ne_zero d.onz d.vn) (pow_ne_zero 3 d.pn),uc8 d.onz d.vn,udA d.pn,udA d.rn] at bo
 have oe:=congrArg spatialDegree oo
 rw[udA on] at oe
 have ce:=congrArg spatialDegree eq
 rw[uc8 hn d.pn,uc8 cn on] at ce
 norm_num only [Nat.cast_ofNat] at dl bo oe
 clear * - dl bo oe ce nc
 omega

private theorem w1eq78 {a o k p v r l i j u:ℤ}
   (h:0≤a+2*p+v-r+9*l-5*j-a%2+u):
   0≤1*a+0*o+0*k+2*p+1*v+(-1)*r+9*l+0*i+(-5)*j+(-1)*(a%2)+1*u:=by omega
private theorem w2eq78 {a o k p v r l i j u:ℤ}
   (h:0≤a+4*p-2*r+10*l-j-a%2+2*u):
   0≤1*a+0*o+0*k+4*p+0*v+(-2)*r+10*l+0*i+(-1)*j+(-1)*(a%2)+2*u:=by omega
private theorem w1out78 {a o k p v r l i j z u:ℤ}
   (h:0≤1*a+0*o+0*k+2*p+1*v+(-1)*r+9*l+0*i+(-5)*j+(-1)*z+1*u) (b:8*u≤15):
   0≤8*(a+2*p+v-r+9*l-5*j-z)+15:=by omega
private theorem w2out78 {a o k p v r l i j z u:ℤ}
   (h:0≤1*a+0*o+0*k+4*p+0*v+(-2)*r+10*l+0*i+(-1)*j+(-1)*z+2*u) (b:2*u≤r+2*v-3*p):
   0≤a+4*p-2*r+10*l-j-z+(r+2*v-3*p):=by omega

private theorem fourMax80 {a b c d:E} (hn:a+b+c+d≠0) (ha:a≠0) (hb:b≠0) :
 spatialDegree (a+b+c+d)≤max (max (spatialDegree a) (spatialDegree b)) (max (spatialDegree c) (spatialDegree d)):=by
 rw [add_assoc (a+b)] at hn ⊢
 by_cases r:a+b=0
 ·rw[r,zero_add] at hn ⊢
  exact (ukm hn).trans (le_max_right _ _)
 by_cases s:c+d=0
 ·rw[s,add_zero]
  exact (ukm r).trans (le_max_left _ _)
 exact (ukm hn).trans (max_le_max (ukm r) (ukm s))

private theorem gUpper80 (d:Data) {N w L0 F g:E}
    (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (nn:N≠0) (ws:w^2=d.R/d.T) (ln:L0≠0) (fn:F≠0) (gg:g^2=w+L0+F) (gd:rationalDerivative g≠0) :
    16*spatialDegree (rationalDerivative g) ≤
    max (max (spatialDegree N-spatialDegree d.a-6291456-4*spatialDegree d.T) 31)
      (max (8*spatialDegree L0) (8*spatialDegree F)):=by
 obtain ⟨l,j,lp,ls,_,de⟩:=usP 5 (by decide)
 change l.natDegree<32 at ls
 change Ndom=l+j^32 at de
 have low:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:N/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^8+M≠0:=by intro z;exact div_ne_zero nn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz nn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=g+(planeMap j)^2
 have hd:rationalDerivative h=rationalDerivative g:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact gd (by rw[←hd,z,umm])
 have eq:h^16=w^8+M+planeMap l+L0^8+F^8:=by
  have eq1:M=planeMap l+(planeMap j)^32:=by unfold M;rw[de,map_add,map_pow]
  have eq2:g^16=w^8+L0^8+F^8:=by
   rw[show 16=2*8 by rfl,pow_mul,gg,show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  unfold h
  rw[show 16=(2:ℕ)^4 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  change g^16+(planeMap j)^32=_
  rw[eq2]
  linear_combination -planeMap l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=fourMax80 (show w^8+M+planeMap l+L0^8+F^8≠0 by rw[←eq];exact pow_ne_zero _ hz) wn low
 rw[←eq,udA hz,spatialDegree_algebraMap,udA ln,udA fn] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega

private theorem threeMax80 {a b c:E} (hn:a+b+c≠0) :
 spatialDegree (a+b+c) ≤ max (max (spatialDegree a) (spatialDegree b)) (spatialDegree c):=by
 by_cases ab:a+b=0
 ·rw[ab,zero_add];exact le_max_right _ _
 exact (ukm hn).trans (max_le_max (ukm ab) le_rfl)

theorem rootsHB80 (d:Data) {N H W B:E}
    (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (nn:N≠0) (hn:H≠0) (bn:B≠0)
    (fl:rationalDerivative (d.R*d.T)=0)
    (hw':W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (hb:rationalDerivative (H*B)=0)
    (same:spatialDegree d.k+spatialDegree d.R-spatialDegree d.P=524288)
    (big:spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P<524288)
    (dom:spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P≤
      spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P)
    (lower:31≤4*(spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (cap:spatialDegree N-spatialDegree d.a-6291456-4*spatialDegree d.T≤
      4*(spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P)) :
    ∃ X0 L0 F g:E, X0≠0 ∧ L0≠0 ∧ F≠0 ∧ g≠0 ∧ X0^2=d.R/d.T ∧
      L0^2=d.R*d.V^2/d.P^3 ∧ W=X0+L0 ∧ F=d.o*d.V^2/(d.R*d.P)/B ∧
      g^2=H/B ∧ g^2=W+F ∧
      2*spatialDegree X0=524288 ∧ 2*spatialDegree L0=spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P ∧
      2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P ∧
      4*spatialDegree g=524288 ∧
      (rationalDerivative g≠0 → 4*spatialDegree (rationalDerivative g)≤
       spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P):=by
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨X0,xsq⟩:=(uh9 _).mp wr
 have xs:=xsq.symm
 have xn:X0≠0:=fun x=>div_ne_zero d.rn d.tn (by rw[xsq,x,zero_pow (by decide)])
 have xx:X0^2=d.k*d.R/d.P:=by
  rw[xs]; unfold P
  field_simp [d.kn,d.tn]
 let L0:=W+X0
 have wx:W=X0+L0:=by unfold L0;rw[←add_assoc,add_comm X0 W,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ls:L0^2=d.R*d.V^2/d.P^3:=by
  unfold L0
  rw[add_pow_char _ _ 2,hw',xx,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have vl:=mul_ne_zero d.rn (pow_ne_zero 2 d.vn)
 have ln:L0≠0:=fun x=>div_ne_zero vl (pow_ne_zero 3 d.pn) (by rw[←ls,x,zero_pow (by decide)])
 let F:=d.o*d.V^2/(d.R*d.P)/B
 have fo:=mul_ne_zero d.onz (pow_ne_zero 2 d.vn)
 have fn:F≠0:=div_ne_zero (div_ne_zero fo (mul_ne_zero d.rn d.pn)) bn
 have rh:rationalDerivative (H/B)=0:=by rw[uv7 _ _ bn,←ugO,hb,zero_div]
 obtain ⟨g,hg⟩:=(uh9 _).mp rh
 have gn:g≠0:=fun x=>div_ne_zero hn bn (by rw[hg,x,zero_pow (by decide)])
 have gw:g^2=W+F:=by
  have e:=congrArg (fun a:E=>a/B) be
  rw[mul_div_cancel_right₀ _ bn,add_div] at e
  rw[e,add_assoc,show d.o*d.V^2/(d.R*d.P)/B=F from rfl,CharTwo.add_self_eq_zero,add_zero,hg]
 have dx:=congrArg spatialDegree xx
 rw[udA xn,ufz (mul_ne_zero d.kn d.rn) d.pn,uc8 d.kn d.rn] at dx
 have dl:=congrArg spatialDegree ls
 rw[udA ln,ufz vl (pow_ne_zero _ d.pn),uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at dl
 have db:=congrArg spatialDegree bs
 rw[udA bn,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
   uc8 (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),uc8 d.onz d.vn,udA d.pn,udA d.rn] at db
 have df:2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P:=by
  unfold F
  rw[ufz (div_ne_zero fo (mul_ne_zero d.rn d.pn)) bn,ufz fo (mul_ne_zero d.rn d.pn),
   uc8 d.onz (pow_ne_zero _ d.vn),udA d.vn,uc8 d.rn d.pn]
  clear * - db
  omega
 have eq:g^2=X0+L0+F:=gw.trans (congrArg (·+F) wx)
 have dg:4*spatialDegree g=524288:=by
  have xg:X0=g^2+F+L0:=by rw[eq,add_assoc (X0+L0),CharTwo.add_self_eq_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have up:=threeMax80 (show X0+L0+F≠0 by rw[←eq];exact pow_ne_zero 2 gn)
  have down:=threeMax80 (show g^2+F+L0≠0 by rw[←xg];exact xn)
  rw[←eq,udA gn] at up
  rw[←xg,udA gn] at down
  clear * - up down df dl dx same big dom
  omega
 refine ⟨X0,L0,F,g,xn,ln,fn,gn,xs,ls,wx,rfl,hg.symm,gw,by omega,by omega,df,dg,?_⟩
 intro gd
 have du:=gUpper80 d norm nn xs ln fn eq gd
 clear * - du dl df cap dom lower
 omega
private theorem oddHB80 (x:L) {a:E} (an:a≠0) (h:atX x a%2=1) :
 atX x (rationalDerivative a)=atX x a-1:=by
 unfold atX
 rw[←uh8]
 exact (uq2 x (en70 an) h).2

private theorem evenD80 (x:L) {a:E} (an:rationalDerivative a≠0) :
 atX x (rationalDerivative a)%2=0:=by
 apply even70 x an
 exact uhJ (rationalOdd a)

set_option maxHeartbeats 4800000 in
private theorem closerSite80 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3) :
  (rationalDerivative g=0 → 0≤ -atX x d.o+6*atX x d.P-2*atX x d.R+26*l-8*i-4*j+
    2*atX x (rationalDerivative W)+2*atX x H) ∧
  (rationalDerivative g≠0 → rationalDerivative (W*g)=0 →
    0≤2*atX x d.P-atX x d.R+5*l+atX x (rationalDerivative g)) ∧
  (rationalDerivative g≠0 → ∀ U:E,U≠0 → rationalDerivative (W*g)=rationalDerivative g*U^2 →
    rationalDerivative U≠0 → 0≤4*atX x d.P-3*atX x d.R+11*l-2*i-7*j+
    atX x (rationalDerivative W)+atX x (rationalDerivative g)+atX x (rationalDerivative U)):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 constructor
 ·intro dg
  exact Closer0HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.1 t1 t2 t3 hh ce co dw eu s.reg s.neg dy ey jw cv bb db' gg tb hy tw (even70 x gn dg)
 constructor
 ·intro dg zero
  have dz:=zero
  rw[ugO,show (0:E)=W*rationalDerivative g+W*rationalDerivative g from (CharTwo.add_self_eq_zero _).symm] at dz
  have dj:=congrArg (atX x) (add_right_cancel dz)
  rw[zln x wd gn,zln x wn dg,add_comm (atX x W)] at dj
  have gz:atX x (W*g)%2=0:=even70 x (mul_ne_zero wn gn) zero
  rw[zln x wn gn] at gz
  exact Closer1HB80.row s.ha s.ho ll0 ll1 ii jj s.ek QE ca hp hv fv s.keep71 s.qord ex.1.1 s.fj po t1 t2 t3 hh ce co dw dy ey jw cv bb db' gg tb hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) dj
 intro dg U un rel ud
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt
 exact Closer2HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj OE s.ev rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po t1 t2 t3 hh ce co dw eu s.neg dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt ht (zls x un ud) (evenD80 x ud)
set_option maxHeartbeats 4800000 in
private theorem closerSiteB80 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0) :
  (rationalDerivative (g*V0)≠0 →
    0≤ -atX x d.a+16*atX x d.P+atX x d.V-14*atX x d.R+42*l-4*i-26*j+atX x d.a%2+
      4*atX x (rationalDerivative W)+2*atX x (rationalDerivative g)+4*atX x (rationalDerivative (g*V0)) ∧
    0≤11*atX x d.P-atX x d.V-8*atX x d.R+21*l-17*j+
      5*atX x (rationalDerivative W)+atX x (rationalDerivative g)+atX x (rationalDerivative (g*V0))) ∧
  (∀ T0:E,T0≠0 → T0^2=g*V0 →
   (rationalDerivative T0=0 →
     0≤ -3*atX x d.a-2*atX x d.o+47*atX x d.P-8*atX x d.V-31*atX x d.R+96*l-2*i-74*j+
      3*(atX x d.a%2)+24*atX x (rationalDerivative W)+4*atX x H+atX x (rationalDerivative g)+2*atX x (rationalDerivative (g*L0))) ∧
   (rationalDerivative T0≠0 →
     0≤ -atX x d.a+atX x d.o+26*atX x d.P-5*atX x d.V-20*atX x d.R+38*l-8*i-20*j+
       atX x d.a%2+8*atX x (rationalDerivative W)-2*atX x H+3*atX x (rationalDerivative g)+atX x (rationalDerivative (g*L0))+8*atX x (rationalDerivative T0))) :=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 constructor
 ·intro dx
  have xo:=zls x (mul_ne_zero gn vn) dx
  have xe:=evenD80 x dx
  have xi:=oddHB80 x (mul_ne_zero gn vn)
  rw[zln x gn vn] at xo xi
  exact ⟨Closer3HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh ce co dw eu s.reg dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv xo xe,Closer4HB80.row s.ha s.ho s.hq ll0 ll1 ii jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh ce co dw eu dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv xo xe⟩
 intro T0 tn ts
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 constructor
 ·intro td
  exact Closer11HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh co dw eu s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv (even70 x tn td) tt xx xl dl dn2 do2 mp
 intro td
 have xo:=zls x tn td
 have xe:=evenD80 x td
 have xi:=oddHB80 x tn
 exact Closer13HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.1 t1 t2 t3 hh ce co dw eu s.reg s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv xo xe xi tt xx xl dl dn2 do2 mp
set_option maxHeartbeats 4200000 in
theorem closerSplit80 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hw':W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (hb:rationalDerivative (H*B)=0)
    (same:spatialDegree d.k+spatialDegree d.R-spatialDegree d.P=524288)
    (big:spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P<524288)
    (dom:spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P≤
      spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P)
    (lower:31≤4*(spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (capY:t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T≤
      4*(spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (small:4*(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (yy:31≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T) :
    CloserPay80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε ∨
    ∃ X0 L0 g0 U F:E, F≠0 ∧ g0^2=W+F ∧ 2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P ∧ X0≠0 ∧ L0≠0 ∧ g0≠0 ∧ U≠0 ∧ X0^2=d.R/d.T ∧
      L0^2=d.R*d.V^2/d.P^3 ∧ W=X0+L0 ∧ g0^2=H/B ∧
      2*spatialDegree W=524288 ∧ 4*spatialDegree g0=524288 ∧
      rationalDerivative g0≠0 ∧ 4*spatialDegree (rationalDerivative g0)≤
       spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P ∧
      rationalDerivative U=0 ∧ rationalDerivative (W*g0)=rationalDerivative g0*U^2:=by
 have cN:spatialDegree N-spatialDegree d.a-6291456-4*spatialDegree d.T≤
       t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T:=by linarith only[nd]
 obtain ⟨X0,L0,F,g0,xn,ln,fn,gn,xs,ls,wx,fe,gs,gw,dx,dl,df,dg,gdUp⟩:=
  d.rootsHB80 norm nn hn bn fl hw' bs be hb same big dom lower (cN.trans capY)
 have ew:2*spatialDegree W=524288:=by
  have e₁:=ukm (show W+F≠0 by rw[←gw];exact pow_ne_zero 2 gn)
  have fw:W=g0^2+F:=by rw[gw,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have e₂:=ukm (show g0^2+F≠0 by rwa[←fw])
  rw[←gw,udA gn] at e₁
  rw[←fw,udA gn] at e₂
  clear * - e₁ e₂ dg df big
  omega
 have rows (x:L):=d.closerSite80 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
   qd fr dn an cn on hn wn bn cc oo eq hw dh wd bs be de (cv x) hb gn gs hw'
 by_cases gd:rationalDerivative g0=0
 ·left;left
  have sum:=d.abSum77 D ad cap _ (mul_ne_zero wd hn) 0 (-1) 0 6 0 (-2) 26 (-8) (-4) 0 2 (fun x=>by
    rw[zln x wd hn];linarith only[(rows x).1 gd]) (by decide)
  rw[uc8 wd hn] at sum
  have oe:=congrArg spatialDegree oo
  rw[udA on,show ((2:ℕ):ℤ)=2 by rfl] at oe
  have ce:=congrArg spatialDegree eq
  rw[uc8 hn d.pn,uc8 cn on] at ce
  linarith only[sum,oe,ce,nc,dw]
 have gu:=gdUp gd
 by_cases wg:rationalDerivative (W*g0)=0
 ·left;right;left
  have sum:=d.abSum77 D ad cap _ gd 0 0 0 2 0 (-1) 5 0 0 0 1 (fun x=>by
    linarith only[(rows x).2.1 gd wg]) (by decide)
  rw[ugO,show (0:E)=W*rationalDerivative g0+W*rationalDerivative g0 from (CharTwo.add_self_eq_zero _).symm] at wg
  have eqd:=congrArg spatialDegree (add_right_cancel wg)
  rw[uc8 wd gn,uc8 wn gd] at eqd
  linarith only[sum,ew,dg,eqd,dw]
 obtain ⟨U,uu⟩:=(uh9 _).mp (show rationalDerivative (rationalDerivative (W*g0)/rationalDerivative g0)=0 by
   rw[uv7 _ _ gd,show rationalDerivative (rationalDerivative (W*g0))=0 from uhJ (rationalOdd _),
     show rationalDerivative (rationalDerivative g0)=0 from uhJ (rationalOdd _)]
   ring)
 have un:U≠0:=by intro e;apply div_ne_zero wg gd;rw[uu,e,zero_pow (by decide)]
 have uu':rationalDerivative (W*g0)=rationalDerivative g0*U^2:=by rw[←uu,mul_div_cancel₀ _ gd]
 by_cases ud:rationalDerivative U=0
 ·exact .inr ⟨X0,L0,g0,U,F,fn,gw,df,xn,ln,gn,un,xs,ls,wx,gs,ew,dg,gd,gu,ud,uu'⟩
 left;right;right
 have hh:U^2=X0+L0+g0*rationalDerivative W/rationalDerivative g0:=by
  rw[←uu,←wx,ugO,mul_comm (rationalDerivative W),add_comm,add_div,mul_div_cancel_right₀ _ gd]
 have du:=d.gUpper80 norm nn xs ln (div_ne_zero (mul_ne_zero gn wd) gd) hh ud
 rw[ufz (mul_ne_zero gn wd) gd,uc8 gn wd] at du
 have up:8*(2*spatialDegree (rationalDerivative U)+spatialDegree (rationalDerivative g0))≤
     8*spatialDegree g0+(t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T):=by
  have bound:=ujh g0 gd
  clear * - du dw cN yy small dl bound
  omega
 have sum:=d.abSum77 D ad cap _ (mul_ne_zero (mul_ne_zero wd gd) ud) 0 0 0 4 0 (-3) 11 (-2) (-7) 0 1 (fun x=>by
   rw[zln x (mul_ne_zero wd gd) ud,zln x wd gd]
   linarith only[(rows x).2.2 gd U un uu' ud]) (by decide)
 rw[uc8 (mul_ne_zero wd gd) ud,uc8 wd gd] at sum
 linarith only[sum,dw,gu,up,dg]
private theorem contactAux80 {X0 L0 F J0 Z0:E} {y:ℤ} (k:ℕ)
 (h:Z0^(k:ℕ)=X0+L0+F) (nzZ:Z0≠0) (ln:L0≠0) (fn:F≠0)
 (u:X0^8+J0^128≠0 → spatialDegree (X0^8+J0^128)≤y)
 (lu:8*spatialDegree L0≤y)
 (tt:k=2∨k=4) (m:ℕ) (me:m*k=16) (kn:Z0+J0^m≠0) :
 ((8*k:ℕ):ℤ)*spatialDegree (Z0+J0^m)≤max y (8*spatialDegree F):=by
 have e:(Z0+J0^m)^(8*k)=X0^8+J0^128+L0^8+F^8:=by
  rw[mul_comm 8 k,pow_mul]
  have r:(Z0+J0^m)^k=Z0^k+(J0^m)^k:=by
   rcases tt with rfl|rfl
   ·exact add_pow_char _ _ 2
   exact add_pow_char_pow _ _ 2 2
  rw[r,h,←pow_mul,me,show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,
    add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,←pow_mul]
  ring
 have ub:=threeMax80 (show X0^8+J0^128+L0^8+F^8≠0 by rw[←e];exact pow_ne_zero _ kn)
 by_cases z:X0^8+J0^128=0
 ·rw[z,zero_add] at e
  have t:=ukm (show L0^8+F^8≠0 by rw[←e];exact pow_ne_zero _ kn)
  rw[←e,udA kn,udA ln,udA fn] at t
  exact t.trans (max_le_max lu le_rfl)
 rw[←e,udA kn,udA ln,udA fn] at ub
 exact ub.trans (max_le_max (max_le (u z) lu) le_rfl)
private theorem upperV80 (d:Data) {N X0 L0 W F g0 U V0:E} {y:ℤ}
  (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
  (nn:N≠0) (ws:X0^2=d.R/d.T) (ln:L0≠0) (wx:W=X0+L0)
  (gn:g0≠0) (dg:4*spatialDegree g0=524288) (gd:rationalDerivative g0≠0)
  (fn:F≠0) (ff:g0^2=W+F)
  (wd:rationalDerivative W≠0) (uu:rationalDerivative (W*g0)=rationalDerivative g0*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (dwY:8*spatialDegree (rationalDerivative W)≤y)
  (cn:spatialDegree N-spatialDegree d.a-6291456-4*spatialDegree d.T≤y)
  (ews:spatialDegree W=262144) (yy:127≤y) (ly:8*spatialDegree L0≤y) (fy:y≤8*spatialDegree F) :
  (rationalDerivative (g0*V0)≠0 →
    4*spatialDegree (rationalDerivative (g0*V0))+spatialDegree (rationalDerivative g0)≤5*spatialDegree g0+y/8 ∨
    2*spatialDegree (rationalDerivative (g0*V0))≤2*spatialDegree (rationalDerivative g0)+spatialDegree g0) ∧
  (∀T0:E,T0≠0 → T0^2=g0*V0 → rationalDerivative T0≠0 →
   8*(8*spatialDegree (rationalDerivative T0)+spatialDegree (rationalDerivative g0))≤40*spatialDegree g0+y ∨
   8*spatialDegree (rationalDerivative T0)≤2*spatialDegree F+2*spatialDegree g0):=by
 obtain ⟨l,j,lp,ls,_,de⟩:=usP 7 (by decide)
 change l.natDegree<128 at ls
 change Ndom=l+j^128 at de
 let P0:=planeMap j
 have low:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:N/d.a=M^3*((X0^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:X0^8+M≠0:=by intro z;exact div_ne_zero nn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz nn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 have eq1:M=planeMap l+P0^128:=by unfold M P0;rw[de,map_add,map_pow]
 have eq2:P0^128=M+planeMap l:=by rw[eq1,add_comm (planeMap l),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have pn:P0≠0:=by
  intro he
  rw[he,zero_pow (by decide),add_zero] at eq1
  rw[eq1,spatialDegree_algebraMap] at ds
  omega
 have ps:spatialDegree P0≤16384:=by
  have t:=ukm (show M+planeMap l≠0 by rw[←eq2];exact pow_ne_zero 128 pn)
  rw[←eq2,udA pn,ds,spatialDegree_algebraMap l] at t
  clear * - t ls;omega
 have ue (hn:X0^8+P0^128≠0):spatialDegree (X0^8+P0^128)≤y:=by
  rw[eq2,←add_assoc] at hn ⊢
  have t:=ukm hn
  rw[spatialDegree_algebraMap] at t
  clear * - t dw cn yy ls;omega
 let J:=g0*rationalDerivative W/rationalDerivative g0
 have jn:J≠0:=div_ne_zero (mul_ne_zero gn wd) gd
 have sj:spatialDegree J=spatialDegree g0+spatialDegree (rationalDerivative W)-spatialDegree (rationalDerivative g0):=by
  unfold J;rw[ufz (mul_ne_zero gn wd) gd,uc8 gn wd]
 have v4:V0^4=X0+L0+J:=by
  rw[show 4=2*2 by rfl,pow_mul,vs,←wx]
  have v:=uu
  rw[ugO] at v
  unfold J
  field_simp
  <;>linear_combination -v
 have gU:=ujh g0 gd
 have vbig:4*spatialDegree V0≤max (2*spatialDegree g0) (spatialDegree J):=by
  have t:=ukm (show W+J≠0 by rw[wx,←v4];exact pow_ne_zero 4 vn)
  rw[wx,←v4,udA vn] at t
  have ew:spatialDegree (X0+L0)≤2*spatialDegree g0:=by rw[←wx,ews];clear * - dg;omega
  exact t.trans (max_le_max ew le_rfl)
 have ce (h:V0+P0^4≠0):32*spatialDegree (V0+P0^4)≤8*spatialDegree g0+y-8*spatialDegree (rationalDerivative g0):=by
  have t:=contactAux80 4 v4 vn ln jn ue ly (Or.inr rfl) 4 rfl h
  clear * - t sj gU dwY
  omega
 constructor
 ·intro vdn
  rw[ugO] at vdn ⊢
  have aj:=uc8 gd vn
  by_cases vd:rationalDerivative V0=0
  ·rw[vd,mul_zero,add_zero,aj]
   clear * - vbig sj gU dwY;omega
  have t:=ukm vdn
  rw[aj,uc8 gn vd] at t
  have hd:rationalDerivative (V0+P0^4)=rationalDerivative V0:=by rw[ufR,show 4=2*2 by rfl,pow_mul,uhJ,add_zero]
  have ht:=ujh (V0+P0^4) (by rwa[hd])
  rw[hd] at ht
  have ct:=ce (by intro z;apply vd;rw[←hd,z,umm])
  clear * - ct ht t vbig sj dwY gU
  omega
 intro T0 tn ts td
 have deq:rationalDerivative (T0+P0^6)=rationalDerivative T0:=by rw[ufR,show 6=3*2 by rfl,pow_mul,uhJ,add_zero]
 have bound:=ujh (T0+P0^6) (by rwa[deq])
 rw[deq] at bound
 have nz0:T0+P0^6≠0:=by intro z;apply td;rw[←deq,z,umm]
 have gn0:g0+P0^8≠0:=by
  intro z
  apply gd
  have h:=congrArg rationalDerivative z
  rw[ufR,show 8=4*2 by rfl,pow_mul,uhJ,add_zero,umm] at h
  exact h
 have cg:=contactAux80 2 (ff.trans (by rw[wx])) gn ln fn ue ly (Or.inl rfl) 8 rfl gn0
 have hq:(T0+P0^6)^2=g0*(V0+P0^4)+(g0+P0^8)*P0^4:=by
  rw[add_pow_char _ _ 2,ts]
  linear_combination -g0*P0^4*CharTwo.two_eq_zero (R:=E)
 have np:=pow_ne_zero 4 pn
 by_cases vz:V0+P0^4=0
 ·rw[vz,mul_zero,zero_add] at hq
  have e:=congrArg spatialDegree hq
  rw[udA nz0,uc8 gn0 np,udA pn] at e
  right;clear * - e bound cg fy ps dg;omega
 have bd:=ukm (show g0*(V0+P0^4)+(g0+P0^8)*P0^4≠0 by rw[←hq];exact pow_ne_zero _ nz0)
 rw[←hq,udA nz0,uc8 gn vz,uc8 gn0 np,udA pn] at bd
 have ct:=ce vz
 clear * - bd ct bound cg fy ps dg
 omega
set_option maxHeartbeats 4800000 in
private theorem glSite80 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  (dg:rationalDerivative g≠0)
  {U X0 L0:E} (un:U≠0) (ud:rationalDerivative U=0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (xn:X0≠0) (ln:L0≠0) (wx:W=X0+L0) (xx:X0^2=d.k*d.R/d.P)
  (lle:L0^2=d.R*d.V^2/d.P^3) (gl0:rationalDerivative (g*L0)=0)
  (ld:rationalDerivative L0≠0) (dl:rationalDerivative L0*g=rationalDerivative g*L0) :
  let Zr:=rationalDerivative g*(rationalDerivative W*U^2+g^2*rationalDerivative X0)
  (Zr≠0 → 0≤14*atX x d.P-atX x d.V-10*atX x d.R+28*l-25*j+6*atX x (rationalDerivative W)+atX x Zr) ∧
  (Zr=0 →
    0≤ -atX x d.a+atX x d.a%2+9*atX x d.P-8*atX x d.R+19*l-17*j+
      4*atX x (rationalDerivative W)+4*atX x g-2*atX x (rationalDerivative g) ∧
    0≤ -atX x d.a+atX x d.a%2+9*atX x d.P+atX x d.V-9*atX x d.R+22*l-20*j+
      atX x (rationalDerivative W)+4*atX x g+2*atX x (rationalDerivative g)):=by
 intro Zr
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 norm_num only [Nat.cast_ofNat] at ht
 have xo:=congrArg (atX x) xx
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xo
 have no:=congrArg (atX x) lle
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
   zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at no
 norm_num only [Nat.cast_ofNat] at xo no
 have ge:(atX x g+atX x L0)%2=0:=by
  rw[←zln x gn ln]
  exact even70 x (mul_ne_zero gn ln) gl0
 have ze:atX x U%2=0:=even70 x un ud
 have Xz:rationalDerivative (X0*g)=rationalDerivative g*U^2:=by
  rw[wx,add_mul,ufR,mul_comm L0,gl0,add_zero] at rel
  exact rel
 have kt:=zls x (mul_ne_zero xn gn) (show rationalDerivative (X0*g)≠0 by rw[Xz];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x xn gn,Xz,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at kt
 constructor
 ·intro nz
  have subn:rationalDerivative W*U^2+g^2*rationalDerivative X0≠0:=fun h=>nz (by unfold Zr;rw[h,mul_zero])
  have ng:atX x g-atX x L0%2≤atX x (rationalDerivative g):=by
   have q:=zls x gn dg;clear * - q ge;omega
  have ngo:atX x L0%2=1→atX x (rationalDerivative g)=atX x g-1:=by
   have q:=oddHB80 x gn;clear * - q ge;omega
  have gx:(atX x g+atX x X0)%2=(atX x X0+atX x L0)%2:=by clear * - ge;omega
  have gt:atX x X0+atX x g-(atX x X0+atX x L0)%2≤atX x (rationalDerivative g)+2*atX x U:=by clear * - ge kt;omega
  have eqg:atX x g%2=atX x L0%2:=by clear * - ge;omega
  have eqh:atX x H%2=atX x B%2:=by clear * - gg;omega
  have hb2:atX x H-atX x B%2≤atX x (rationalDerivative H):=by clear * - eqh dy;omega
  have mu:atX x (rationalDerivative g)+atX x (rationalDerivative W)+2*atX x U≤atX x Zr ∨
    atX x (rationalDerivative g)+2*atX x g+(atX x X0-atX x X0%2)≤atX x Zr:=by
   unfold Zr
   rw[zln x dg subn]
   by_cases xd:rationalDerivative X0=0
   ·left;rw[xd,mul_zero,add_zero,zln x wd (pow_ne_zero _ un),zlp x un,add_assoc];rfl
   have tt:=zlw x subn (mul_ne_zero wd (pow_ne_zero _ un)) (mul_ne_zero (pow_ne_zero _ gn) xd) rfl
   rw[zln x wd (pow_ne_zero _ un),zlp x un,zln x (pow_ne_zero _ gn) xd,zlp x gn] at tt
   norm_num only [Nat.cast_ofNat] at tt
   have q:=zls x xn xd;clear * - tt q;omega
  exact ILocal3HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh ce co dw eu dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) xo no ge ze ht kt mu ng ngo gt hb2 gx eqg eqh
 intro ez
 have eh:rationalDerivative W*U^2=g^2*rationalDerivative X0:=by
  have eq0:= (mul_eq_zero.mp ez).resolve_left dg
  exact add_right_cancel (eq0.trans (CharTwo.add_self_eq_zero _).symm)
 have xd:rationalDerivative X0≠0:=fun e=>mul_ne_zero wd (pow_ne_zero _ un) (by rw[eh,e,mul_zero])
 have zeq:=congrArg (atX x) eh
 rw[zln x wd (pow_ne_zero _ un),zlp x un,zln x (pow_ne_zero _ gn) xd,zlp x gn,
    add_comm (atX x (rationalDerivative W))] at zeq
 norm_num only [Nat.cast_ofNat] at zeq
 have dlv:=congrArg (atX x) dl
 rw[zln x ld gn,zln x dg ln] at dlv
 have dxw:rationalDerivative X0=rationalDerivative W+rationalDerivative L0:=by
  rw[wx,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ds:=zlw x xd wd ld dxw
 rw[show atX x (rationalDerivative L0)=atX x (rationalDerivative g)+atX x L0-atX x g by clear * - dlv;omega] at ds
 exact ⟨ILocal4HB80.row s.ha s.ho s.hq ll0 ll1 ii jj lj s.ek s.ev QE ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh ce co dw eu dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) xo no ge ze ht kt (zls x xn xd) zeq ds,ILocal5HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh ce co dw eu dy ey jw cv bb db' gg tb uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) xo no ze ht kt (zls x xn xd) zeq ds⟩
set_option maxHeartbeats 8000000 in
theorem glClose80 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B X0 L0 G0:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0) (xn:X0≠0) (ln:L0≠0) (gn:G0≠0) (gd:rationalDerivative G0≠0)
    (wx:W=X0+L0) (xx:X0^2=d.k*d.R/d.P) (ll:L0^2=d.R*d.V^2/d.P^3)
    (gg:G0^2=H/B) (bb:B^2=d.o*d.V*d.P^3/d.R^5)
    (ws:2*spatialDegree W=spatialDegree d.k+spatialDegree d.R-spatialDegree d.P) (gs:2*spatialDegree G0=spatialDegree W)
    (dg:4*spatialDegree (rationalDerivative G0) ≤ (spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (gl0:rationalDerivative (G0*L0)=0)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hb:rationalDerivative (H*B)=0)
    {U:E} (un:U≠0) (ud:rationalDerivative U=0) (uu:rationalDerivative (W*G0)=rationalDerivative G0*U^2)
    {F:E} (fn:F≠0) (ff:G0^2=W+F) (fs:2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P) :
    GL80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε:=by
 have dl:rationalDerivative L0*G0=rationalDerivative G0*L0:=by
  rw[ugO,mul_comm G0,add_comm] at gl0
  exact add_right_cancel (gl0.trans (CharTwo.add_self_eq_zero _).symm)
 have ld:rationalDerivative L0≠0:=fun e=>mul_ne_zero gd ln (by rw[←dl,e,zero_mul])
 have w2:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by rw[wx,add_pow_char _ _ 2,xx,ll]
 let M:=rationalDerivative G0
 let Y₀:=rationalDerivative W
 let Zr:=M*(Y₀*U^2+G0^2*rationalDerivative X0)
 have mn:M≠0:=gd
 have yn:Y₀≠0:=wd
 have dwx:rationalDerivative X0=Y₀+rationalDerivative L0:=by
  unfold Y₀
  rw[wx,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have zz:Zr=G0*Y₀^2+G0*L0*M^2+F*(M*Y₀):=by
  have uq:M*U^2=Y₀*G0+W*M:=by unfold Y₀ M;rw[←ugO,uu]
  have gf:W+G0^2=F:=by rw[ff,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  change rationalDerivative L0*G0=M*L0 at dl
  calc
   Zr=(M*U^2)*Y₀+M*G0^2*rationalDerivative X0:=by unfold Zr;ring
   _=G0*Y₀^2+G0*M*(rationalDerivative L0*G0)+(W+G0^2)*(M*Y₀):=by rw[uq,dwx];ring
   _=_:=by rw[dl,gf];ring
 have sn:=mul_ne_zero mn yn
 have fn0:=mul_ne_zero fn sn
 have n1:=mul_ne_zero gn (pow_ne_zero 2 yn)
 have n2:=mul_ne_zero (mul_ne_zero gn ln) (pow_ne_zero 2 mn)
 have o1:=uc8 gn (pow_ne_zero 2 yn)
 rw[udA yn] at o1
 have o2:=uc8 (mul_ne_zero gn ln) (pow_ne_zero 2 mn)
 rw[uc8 gn ln,udA mn] at o2
 have o3:=uc8 fn sn
 rw[uc8 mn yn] at o3
 have ol:=congrArg spatialDegree ll
 rw[udA ln,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at ol
 norm_num only [Nat.cast_ofNat] at o1 o2 ol
 have row (x:L):=d.glSite80 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
   qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg w2 gd un ud uu xn ln wx xx ll gl0 ld dl
 change 4*spatialDegree M≤_ at dg
 change 8*spatialDegree Y₀≤_ at dw
 unfold GL80
 by_cases nz:Zr≠0
 ·have out:=mul_ne_zero (pow_ne_zero 6 yn) nz
  have sum:=d.abSum77 D ad cap _ out 0 0 0 14 (-1) (-10) 28 0 (-25) 0 1 (fun x=>by
   rw[zln x (pow_ne_zero _ yn) nz,zlp x yn]
   norm_num only [Nat.cast_ofNat]
   have h:= (row x).1 nz
   change 0≤14*atX x d.P-atX x d.V-10*atX x d.R+28*ucY D x-25*uk3 D x+6*atX x Y₀+atX x Zr at h
   linarith only[h]) (by decide)
  rw[uc8 (pow_ne_zero _ yn) nz,udA yn] at sum
  norm_num only[Nat.cast_ofNat] at sum
  have ub:=zlL (show G0*Y₀^2+G0*L0*M^2+F*(M*Y₀)≠0 by rwa[←zz]) _ _ _
    (fun _=>le_of_eq o1) (fun _=>le_of_eq o2) (fun _=>le_of_eq o3)
  rw[←zz] at ub
  rcases ub with v|v|v
  ·right;left;linarith only[ws,gs,sum,v,dw]
  ·right;right;left;linarith only[ws,gs,sum,v,dw,dg,ol]
  ·left;linarith only[sum,v,dw,dg,fs]
 replace nz:Zr=0:=not_ne_iff.mp nz
 have rel0:G0*Y₀^2+G0*L0*M^2=F*(M*Y₀):=by
  exact add_right_cancel ((zz.symm.trans nz).trans (CharTwo.add_self_eq_zero _).symm)
 have up:=ukm (show G0*Y₀^2+G0*L0*M^2≠0 by rwa[rel0])
 rw[rel0,o1,o2,o3] at up
 right;right;right
 rcases le_max_iff.mp up with c|c
 ·right
  have out:=mul_ne_zero (mul_ne_zero yn (pow_ne_zero 4 gn)) (pow_ne_zero 2 mn)
  have sum:=d.abSum77 D ad cap _ out (-1) 0 0 9 1 (-9) 22 0 (-20) 1 1 (fun x=>by
   rw[zln x (mul_ne_zero yn (pow_ne_zero _ gn)) (pow_ne_zero _ mn),zln x yn (pow_ne_zero _ gn),zlp x gn,zlp x mn]
   norm_num only [Nat.cast_ofNat]
   linarith only[((row x).2 nz).2]) (by decide)
  rw[uc8 (mul_ne_zero yn (pow_ne_zero _ gn)) (pow_ne_zero _ mn),uc8 yn (pow_ne_zero _ gn),udA gn,udA mn] at sum
  norm_num only [Nat.cast_ofNat] at sum
  linarith only[ws,gs,sum,c,dw,fs]
 ·left
  have out:=div_ne_zero (mul_ne_zero (pow_ne_zero 4 yn) (pow_ne_zero 4 gn)) (pow_ne_zero 2 mn)
  have sum:=d.abSum77 D ad cap _ out (-1) 0 0 9 0 (-8) 19 0 (-17) 1 1 (fun x=>by
   rw[zlq x (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ gn)) (pow_ne_zero _ mn),
      zln x (pow_ne_zero _ yn) (pow_ne_zero _ gn),zlp x yn,zlp x gn,zlp x mn]
   norm_num only [Nat.cast_ofNat]
   linarith only[((row x).2 nz).1]) (by decide)
  rw[ufz (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ gn)) (pow_ne_zero _ mn),
     uc8 (pow_ne_zero _ yn) (pow_ne_zero _ gn),udA yn,udA gn,udA mn] at sum
  norm_num only [Nat.cast_ofNat] at sum
  linarith only[ws,gs,sum,c,dw,fs,ol]
private def crt80 (g a b:E):Prop:=rationalDerivative (g*a)=rationalDerivative g*b^2

private theorem crtGet80 {g:E} (gd:rationalDerivative g≠0) (a:E) : ∃b,crt80 g a b:=by
 obtain ⟨b,eq⟩:=(uh9 _).mp (show rationalDerivative (rationalDerivative (g*a)/rationalDerivative g)=0 by
   rw[uv7 _ _ gd,show rationalDerivative (rationalDerivative (g*a))=0 from uhJ (rationalOdd _),
     show rationalDerivative (rationalDerivative g)=0 from uhJ (rationalOdd _)]
   ring)
 exact ⟨b,by unfold crt80;rw[←eq,mul_div_cancel₀ _ gd]⟩

private theorem crtAdd80 {g a b c e:E} (h:crt80 g a b) (k:crt80 g c e):
 crt80 g (a+c) (b+e):=by
 unfold crt80 at *
 rw[mul_add,ufR,h,k,add_pow_char _ _ 2,mul_add]

private theorem crtOrd80 {g a b:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (h:crt80 g a b) (bn:b≠0) :
 a≠0 ∧ (∀x:L,atX x g+atX x a-1≤atX x (rationalDerivative g)+2*atX x b) ∧
  spatialDegree (rationalDerivative g)+2*spatialDegree b≤spatialDegree g+spatialDegree a:=by
 unfold crt80 at h
 have n:rationalDerivative (g*a)≠0:=by rw[h];exact mul_ne_zero gd (pow_ne_zero 2 bn)
 have an:a≠0:=by intro z;apply n;rw[z,mul_zero,umm]
 refine ⟨an,?_,?_⟩
 ·intro x
  have v:=zls x (mul_ne_zero gn an) n
  rw[h,zln x gd (pow_ne_zero _ bn),zlp x bn,zln x gn an] at v
  norm_num only [Nat.cast_ofNat] at v
  omega
 ·have v:=ujh _ n
  rw[h,uc8 gd (pow_ne_zero _ bn),udA bn,uc8 gn an] at v
  norm_num only [Nat.cast_ofNat] at v
  omega

private theorem c3data80 {g a b c e:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (u:crt80 g a b) (v:crt80 g b c) (w:crt80 g c e) (en:e≠0) :
 (∀x:L,7*atX x g+atX x a-7≤7*atX x (rationalDerivative g)+8*atX x e) ∧
 7*spatialDegree (rationalDerivative g)+8*spatialDegree e≤7*spatialDegree g+spatialDegree a:=by
 obtain ⟨cn,hw,sw⟩:=crtOrd80 gn gd w en
 obtain ⟨bn,hv,sv⟩:=crtOrd80 gn gd v cn
 obtain ⟨_,hu,su⟩:=crtOrd80 gn gd u bn
 exact ⟨fun x=>by linarith only[hu x,hv x,hw x],by linarith only[su,sv,sw]⟩

private theorem c3descent80 {g X0 L0 W U V0 T0:E} (gd:rationalDerivative g≠0)
 (wx:W=X0+L0) (uu:rationalDerivative (W*g)=rationalDerivative g*U^2)
 (vs:V0^2=U) (ts:T0^2=g*V0) (ud:rationalDerivative U=0) :
 ∃R R2 R3:E, crt80 g L0 R ∧ crt80 g R R2 ∧ crt80 g R2 R3 ∧
  crt80 g X0 (U+R) ∧ crt80 g (U+R) (V0+R2) ∧ crt80 g (V0+R2) R3:=by
 obtain ⟨R,h⟩:=crtGet80 gd L0
 obtain ⟨R2,k⟩:=crtGet80 gd R
 obtain ⟨R3,u⟩:=crtGet80 gd R2
 have r:crt80 g W U:=by unfold crt80;rw[mul_comm g];exact uu
 have s:crt80 g U V0:=by unfold crt80;rw[ugO,ud,mul_zero,add_zero,vs]
 have t:crt80 g V0 0:=by unfold crt80;rw[←ts,uhJ,zero_pow (by decide),mul_zero]
 refine ⟨R,R2,R3,h,k,u,?_,crtAdd80 s k,?_⟩
 ·have hv:=crtAdd80 r h
  rwa[wx,add_assoc,CharTwo.add_self_eq_zero,add_zero] at hv
 ·have hv:=crtAdd80 t u
  rwa[zero_add] at hv
private theorem c2bounds80 {g a b c:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (u:crt80 g a b) (v:crt80 g b c) (cn:c≠0) :
 (∀x:L,3*atX x g+atX x a-3≤3*atX x (rationalDerivative g)+4*atX x c) ∧
 3*spatialDegree (rationalDerivative g)+4*spatialDegree c≤3*spatialDegree g+spatialDegree a:=by
 obtain ⟨bn,hv,sv⟩:=crtOrd80 gn gd v cn
 obtain ⟨_,hu,su⟩:=crtOrd80 gn gd u bn
 exact ⟨fun x=>by linarith only[hu x,hv x],by linarith only[su,sv]⟩
private theorem txdeg80 {g a b c e TX T0:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (u:crt80 g a b) (v:crt80 g b c) (ts:T0^2=g*e) (t0:rationalDerivative T0≠0)
 (tx:TX^2=g*(e+c)) (dt:rationalDerivative TX≠0) :
 8*spatialDegree (rationalDerivative TX)+3*spatialDegree (rationalDerivative g)≤7*spatialDegree g+spatialDegree a ∨
 spatialDegree (rationalDerivative TX)≤spatialDegree (rationalDerivative T0):=by
 have s:(TX+T0)^2=g*c:=by rw[add_pow_char _ _ 2,tx,ts,mul_add,add_comm _ (g*c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have e0:rationalDerivative (TX+T0)+rationalDerivative T0=rationalDerivative TX:=by rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases w:rationalDerivative (TX+T0)=0
 ·right;rw[w,zero_add] at e0;rw[e0]
 have jn:TX+T0≠0:=fun z=>w (by rw[z,umm])
 have cn:c≠0:=by intro z;apply pow_ne_zero 2 jn;rw[s,z,mul_zero]
 have r:=congrArg spatialDegree s
 rw[udA jn,uc8 gn cn] at r
 norm_num only[Nat.cast_ofNat] at r
 have i:=ukm (show rationalDerivative (TX+T0)+rationalDerivative T0≠0 by rwa[e0])
 rw[e0] at i
 rcases le_max_iff.mp i with h|h
 ·left;linarith only[h,r,ujh _ w,(c2bounds80 gn gd u v cn).2]
 right;exact h
private theorem qApp80 (d:Data) {N X0 L0 W F g0:E} {y:ℤ}
  (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
  (nn:N≠0) (ws:X0^2=d.R/d.T) (ln:L0≠0) (wx:W=X0+L0)
  (gn:g0≠0) (dg:4*spatialDegree g0=524288) (gd:rationalDerivative g0≠0)
  (fn:F≠0) (ff:g0^2=W+F)
  (cn:spatialDegree N-spatialDegree d.a-6291456-4*spatialDegree d.T≤y)
  (yy:127≤y) (ly:8*spatialDegree L0≤y) (fy:y≤8*spatialDegree F) :
 ∃A:E,A≠0 ∧ spatialDegree A=16384 ∧ g0+A^8≠0 ∧ 2*spatialDegree (g0+A^8)≤spatialDegree F:=by
 obtain ⟨l,j,lp,ls,_,de⟩:=usP 7 (by decide)
 change l.natDegree<128 at ls
 change Ndom=l+j^128 at de
 let P0:=planeMap j
 have low:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:N/d.a=M^3*((X0^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:X0^8+M≠0:=by intro z;exact div_ne_zero nn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz nn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 have eq1:M=planeMap l+P0^128:=by unfold M P0;rw[de,map_add,map_pow]
 have eq2:P0^128=M+planeMap l:=by rw[eq1,add_comm (planeMap l),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have pn:P0≠0:=by
  intro he
  rw[he,zero_pow (by decide),add_zero] at eq1
  rw[eq1,spatialDegree_algebraMap] at ds
  omega
 have ps:spatialDegree P0≤16384:=by
  have t:=ukm (show M+planeMap l≠0 by rw[←eq2];exact pow_ne_zero 128 pn)
  rw[←eq2,udA pn,ds,spatialDegree_algebraMap l] at t
  clear * - t ls;omega
 have ue (hn:X0^8+P0^128≠0):spatialDegree (X0^8+P0^128)≤y:=by
  rw[eq2,←add_assoc] at hn ⊢
  have t:=ukm hn
  rw[spatialDegree_algebraMap] at t
  clear * - t dw cn yy ls;omega
 have ps0:spatialDegree P0=16384:=by
  have t:=ukm (show planeMap l+P0^128≠0 by rw[←eq1];exact mn)
  rw[←eq1,udA pn,ds,spatialDegree_algebraMap] at t
  norm_num only[Nat.cast_ofNat] at t
  clear * - t ps ls;omega
 have nu:g0+P0^8≠0:=by
  intro z;apply gd
  have u:=congrArg rationalDerivative z
  rw[ufR,show 8=4*2 by rfl,pow_mul,uhJ,add_zero,umm] at u
  exact u
 refine ⟨P0,pn,ps0,nu,?_⟩
 rw[wx] at ff
 have r:=contactAux80 2 ff gn ln fn ue ly (Or.inl rfl) 8 rfl nu
 clear * - r fy;omega
private theorem yBuild80 {g R R2:E} (gd:rationalDerivative g≠0)
 (w:crt80 g R R2) : ∃Y0:E,Y0^2=g*(R+R2^2):=by
 obtain ⟨Y0,h⟩:=(uh9 _).mp (show rationalDerivative (g*(R+R2^2))=0 by
  rw[mul_add,ufR,w,ugO,uhJ,mul_zero,add_zero,CharTwo.add_self_eq_zero])
 exact ⟨Y0,h.symm⟩
private theorem yLocal80 {g S R R2 X0 U Y0:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (x0:crt80 g X0 S) (w1:crt80 g R R2) (ud:rationalDerivative U=0) (su:S=U+R)
 (yy:Y0^2=g*(R+R2^2)) (yd:rationalDerivative Y0≠0) (x:L) :
 5*atX x g+atX x X0-7≤4*atX x (rationalDerivative Y0)+3*atX x (rationalDerivative g):=by
 have yn:Y0≠0:=by intro z;apply yd;rw[z,umm]
 have z:rationalDerivative g*Y0^2=g^2*rationalDerivative S:=by
  have ww:=w1
  unfold crt80 at ww
  rw[ugO] at ww
  rw[yy,su,ufR,ud,zero_add]
  calc
   _=g*(rationalDerivative g*R+rationalDerivative g*R2^2):=by ring
   _=_:=by rw[←ww,←add_assoc,CharTwo.add_self_eq_zero,zero_add];ring
 have sn:rationalDerivative S≠0:=by intro e;apply mul_ne_zero gd (pow_ne_zero 2 yn);rw[z,e,mul_zero]
 have ns:S≠0:=by intro e;apply sn;rw[e,umm]
 have a:=(crtOrd80 gn gd x0 ns).2.1 x
 have b:=congrArg (atX x) z
 rw[zln x gd (pow_ne_zero 2 yn),zln x (pow_ne_zero 2 gn) sn,zlp x yn,zlp x gn] at b
 norm_num only[Nat.cast_ofNat] at b
 have c:=zls x ns sn;have e:=zls x yn yd
 clear * - a b c e;omega
private theorem yDeg80 {g R R2 L0 A Y0:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (w0:crt80 g L0 R) (w1:crt80 g R R2) (yh:Y0^2=g*(R+R2^2))
 (zz:rationalDerivative (g*R2)=0) (yd:rationalDerivative Y0≠0)
 (an:A≠0) (bn:g+A^8≠0) (ag:8*spatialDegree A=spatialDegree g)
 (f:ℤ) (fa:2*spatialDegree (g+A^8)≤f) (df:2*spatialDegree (rationalDerivative g)≤f) :
  4*spatialDegree (rationalDerivative Y0)+3*spatialDegree (rationalDerivative g)≤3*spatialDegree g+spatialDegree L0+f:=by
 have rn:R≠0:=by
  intro z
  have b:rationalDerivative g*R2^2=0:=by rw[←w1,z,mul_zero,umm]
  have c:= (mul_eq_zero.mp b).resolve_left gd
  have h:Y0^2=0:=by rw[yh,z,c,zero_add,mul_zero]
  apply yd;rw[eq_zero_of_pow_eq_zero h,umm]
 have sd:=(crtOrd80 gn gd w0 rn).2.2
 let T:=A^4*Y0+g*R2
 have de:rationalDerivative T=A^4*rationalDerivative Y0:=by
  unfold T;rw[ufR,ugO,zz,add_zero,show 4=2*2 by rfl,pow_mul,uhJ,zero_mul,zero_add]
 have du:rationalDerivative T≠0:=by rw[de];exact mul_ne_zero (pow_ne_zero 4 an) yd
 have dd:=ujh _ du
 rw[de,uc8 (pow_ne_zero _ an) yd,udA an] at dd
 have tn:T≠0:=by intro e;apply du;rw[e,umm]
 have e:T^2=A^8*g*R+g*(g+A^8)*R2^2:=by
  unfold T;rw[add_pow_char _ _ 2,mul_pow,mul_pow,yh];ring
 have le:2*spatialDegree T≤spatialDegree (A^8*g*R) ∨
   R2≠0 ∧ 2*spatialDegree T≤spatialDegree (g*(g+A^8)*R2^2):=by
  have s:=ukm (show A^8*g*R+g*(g+A^8)*R2^2≠0 by rw[←e];exact pow_ne_zero 2 tn)
  by_cases h:R2=0
  ·rw[h,zero_pow (by decide),mul_zero,add_zero] at e
   left;rw[←e,udA tn];exact le_rfl
  rw[←e,udA tn] at s
  exact (le_max_iff.mp s).imp_right (fun k=>⟨h,k⟩)
 norm_num only[Nat.cast_ofNat] at dd
 rcases le with u|⟨h,u⟩
 ·rw[uc8 (mul_ne_zero (pow_ne_zero 8 an) gn) rn,uc8 (pow_ne_zero 8 an) gn,udA an] at u
  norm_num only[Nat.cast_ofNat] at u
  linarith only[dd,u,sd,ag,df]
 rw[uc8 (mul_ne_zero gn bn) (pow_ne_zero 2 h),uc8 gn bn,udA h] at u
 norm_num only[Nat.cast_ofNat] at u
 linarith only[dd,u,ag,fa,(c2bounds80 gn gd w0 w1 h).2]
private theorem ksLocal80 {g S X0 R R2 L0 U V0 Y0 J0 T0 TX K0:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (x0:crt80 g X0 S) (x1:crt80 g S (V0+R2)) (w0:crt80 g L0 R) (w1:crt80 g R R2)
 (ud:rationalDerivative U=0) (su:S=U+R)
 (yy:Y0^2=g*(R+R2^2)) (jq:J0^2=Y0) (en:V0+R2≠0)
 (tn:T0≠0) (ttn:TX≠0) (tx:TX^2=g*(V0+R2))
 (ll:(TX+T0)^2=g*R2) (ln:TX+T0≠0)
 (kn:K0≠0) (ke:K0=g*J0+TX*(TX+T0)) (x:L) :
 ∃r₀:ℤ, 5*atX x g+atX x X0-3≤8*r₀+3*atX x (rationalDerivative g) ∧
    7*atX x g+atX x X0-3≤8*atX x TX+3*atX x (rationalDerivative g) ∧
    6*atX x g+atX x (rationalDerivative (g*L0))-2≤8*atX x (TX+T0)+3*atX x (rationalDerivative g) ∧
    min (atX x TX) (atX x T0)≤atX x (TX+T0) ∧
    min (atX x g+r₀) (atX x TX+atX x (TX+T0))≤atX x K0:=by
 have z:rationalDerivative g*Y0^2=g^2*rationalDerivative S:=by
  have ww:=w1
  unfold crt80 at ww
  rw[ugO] at ww
  rw[yy,su,ufR,ud,zero_add]
  calc
   _=g*(rationalDerivative g*R+rationalDerivative g*R2^2):=by ring
   _=_:=by rw[←ww,←add_assoc,CharTwo.add_self_eq_zero,zero_add];ring
 have rt: R2≠0:=by intro e;apply pow_ne_zero 2 ln;rw[ll,e,mul_zero]
 obtain ⟨rn,hv,_⟩:=crtOrd80 gn gd w1 rt
 have ie:=congrArg (atX x) ll
 have jt:=congrArg (atX x) tx
 have n:=show rationalDerivative (g*L0)=rationalDerivative g*R^2 from w0
 have no:=congrArg (atX x) n
 rw[zln x gd (pow_ne_zero _ rn),zlp x rn] at no
 rw[zlp x ln,zln x gn rt] at ie
 rw[zlp x ttn,zln x gn en] at jt
 norm_num only[Nat.cast_ofNat] at ie jt no
 have aux:∃r₀:ℤ, 5*atX x g+atX x X0-3≤8*r₀+3*atX x (rationalDerivative g) ∧
    min (atX x g+r₀) (atX x TX+atX x (TX+T0))≤atX x K0:=by
  by_cases j:J0=0
  ·rw[j,mul_zero,zero_add] at ke
   refine ⟨max 0 (5*atX x g+atX x X0-3-3*atX x (rationalDerivative g)),?_,?_⟩
   ·clear * - x X0 g;omega
   rw[ke,zln x ttn ln];exact min_le_right _ _
  have yn:Y0≠0:=jq ▸ pow_ne_zero 2 j
  have sn:rationalDerivative S≠0:=by intro e;apply mul_ne_zero gd (pow_ne_zero 2 yn);rw[z,e,mul_zero]
  have ns:S≠0:=by intro e;apply sn;rw[e,umm]
  have a:=(crtOrd80 gn gd x0 ns).2.1 x
  have b:=congrArg (atX x) z
  have c:=congrArg (atX x) jq
  rw[zln x gd (pow_ne_zero 2 yn),zln x (pow_ne_zero 2 gn) sn,zlp x yn,zlp x gn] at b
  rw[zlp x j] at c
  norm_num only[Nat.cast_ofNat] at b c
  refine ⟨atX x J0,?_,?_⟩
  ·have e:=zls x ns sn
   clear * - a b c e;omega
  have w:=(zlw x kn (mul_ne_zero gn j) (mul_ne_zero ttn ln) ke).1
  rwa[zln x gn j,zln x ttn ln] at w
 obtain ⟨r,h,k⟩:=aux
 refine ⟨r,h,?_,?_,(zlw x ln ttn tn rfl).1,k⟩
 ·linarith only[jt,(c2bounds80 gn gd x0 x1 en).1 x]
 linarith only[ie,no,hv x]
private theorem kDeg80 {g W U V0 R R2 L0 F J0 TX T0 K0:E} (gn:g≠0) (gd:rationalDerivative g≠0)
 (w0:crt80 g L0 R) (w1:crt80 g R R2)
 (ff:g^2=W+F) (fn:F≠0) (wd:rationalDerivative W≠0) (ud:rationalDerivative U=0)
 (uu:rationalDerivative (W*g)=rationalDerivative g*U^2)
 (vs:V0^2=U) (jq:J0^4=g*(R+R2^2))
 (tx:TX^2=g*(V0+R2)) (ll:(TX+T0)^2=g*R2) (ln:TX+T0≠0)
 (kn:K0≠0) (ke:K0=g*J0+TX*(TX+T0))
 (dg:2*spatialDegree (rationalDerivative g)≤spatialDegree F) :
 8*spatialDegree K0+3*spatialDegree (rationalDerivative g)≤11*spatialDegree g+spatialDegree L0+spatialDegree F ∨
 8*spatialDegree K0+4*spatialDegree (rationalDerivative g)≤12*spatialDegree g+spatialDegree L0+spatialDegree (rationalDerivative W) ∨
 8*spatialDegree K0+6*spatialDegree (rationalDerivative g)≤14*spatialDegree g+2*spatialDegree L0:=by
 have rn:R2≠0:=by intro z;apply pow_ne_zero 2 ln;rw[ll,z,mul_zero]
 obtain ⟨nr,_,sr⟩:=crtOrd80 gn gd w1 rn
 have sl:=(crtOrd80 gn gd w0 nr).2.2
 have nu:g+U≠0:=by
  intro z;apply gd
  have h:=congrArg rationalDerivative z
  rwa[ufR,ud,add_zero,umm] at h
 have du:(g+U)^2=F+g*rationalDerivative W/rationalDerivative g:=by
  have e:U^2=W+g*rationalDerivative W/rationalDerivative g:=by
   rw[ugO] at uu
   field_simp
   <;>linear_combination -uu
  rw[add_pow_char _ _ 2,ff,e,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
 have su:=ukm (show F+g*rationalDerivative W/rationalDerivative g≠0 by rw[←du];exact pow_ne_zero 2 nu)
 rw[←du,udA nu,ufz (mul_ne_zero gn wd) gd,uc8 gn wd] at su
 have e:K0^4=g^4*(g*R+(g+U)*R2^2+R2^4):=by
  rw[ke,show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
     ←pow_mul,←pow_mul,mul_pow,show 2*2=4 by decide,jq,show (TX*(TX+T0))^4=((TX*(TX+T0))^2)^2 by ring,
     mul_pow,tx,ll,mul_pow,mul_pow,add_pow_char _ _ 2,vs]
  ring
 have nz:g*R+(g+U)*R2^2+R2^4≠0:=by intro z;apply pow_ne_zero 4 kn;rw[e,z,mul_zero]
 have ek:=congrArg spatialDegree e
 rw[udA kn,uc8 (pow_ne_zero 4 gn) nz,udA gn] at ek
 have hi:=threeMax80 nz
 rw[uc8 gn nr,uc8 nu (pow_ne_zero 2 rn),udA rn,udA rn] at hi
 norm_num only[Nat.cast_ofNat] at ek hi su
 clear * - ek hi su sl sr dg;omega
set_option maxHeartbeats 4800000 in
private theorem siteQ80 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0)
  {T0:E} (tn:T0≠0) (ts:T0^2=g*V0)
  {Z0:E} (hz:7*atX x g+atX x X0-7≤7*atX x (rationalDerivative g)+8*atX x Z0)
  (hl:7*atX x g+atX x L0-7≤7*atX x (rationalDerivative g)+8*atX x Z0) :
  0≤2*atX x d.a+2*atX x d.o+10*atX x d.P+4*atX x d.V-12*atX x d.R+18*l-17*j-2*(atX x d.a%2)+
     2*atX x (rationalDerivative W)-4*atX x H+atX x (rationalDerivative g)+8*atX x Z0+7*atX x (rationalDerivative g):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 exact Closer21HB80.row (E0:=atX x Z0) s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po t1 t2 t3 hh co dw eu dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv tt xx xl dl do2 mp (by linarith only[hz]) (by linarith only[hl])
set_option maxHeartbeats 4800000 in
private theorem siteQ22 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0)
  {T0:E} (tn:T0≠0) (ts:T0^2=g*V0)
  {E0 TX:E} (en:E0≠0) (ttn:TX≠0) (tx:TX^2=g*E0)
  (txd:rationalDerivative TX≠0)
  (he:3*atX x g+atX x X0-3≤3*atX x (rationalDerivative g)+4*atX x E0) :
  0≤2*atX x d.o+30*atX x d.P-2*atX x d.V-25*atX x d.R+41*l-34*j+
   9*atX x (rationalDerivative W)-4*atX x H+3*atX x (rationalDerivative g)+2*atX x (rationalDerivative (g*L0))+
   8*atX x (rationalDerivative TX)+3*atX x (rationalDerivative g):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 have mp2:(atX x g+atX x X0)%2=1 →
   min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≤atX x g+atX x X0-1:=by
  intro ho
  have h:rationalDerivative (g*X0)≠0:=by
   intro he
   have hz:atX x (g*X0)%2=0:=even70 x (mul_ne_zero gn xn) he
   rw[zln x gn xn] at hz
   exact zero_ne_one (hz.symm.trans ho)
  have j1:=oddHB80 x (mul_ne_zero gn xn)
  rw[zln x gn xn] at j1
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  specialize j1 ho
  clear * - ij j1;omega
 have xeq:=congrArg (atX x) tx
 rw[zlp x ttn,zln x gn en] at xeq
 norm_num only [Nat.cast_ofNat] at xeq
 have txo:=zls x ttn txd
 have txe:=evenD80 x txd
 exact Closer22HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh co dw eu dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv tt xx xl dl dn2 do2 mp mp2 (by clear * - he xeq txo;omega) txe
set_option maxHeartbeats 4800000 in
private theorem siteQ23 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3) (dg:rationalDerivative g≠0) :
  0≤3*atX x d.P-2*atX x d.R+7*l-5*j+2*atX x (rationalDerivative g):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 exact Closer23HB80.row s.ha s.ho ll0 ll1 ii jj lj OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 t1 t2 t3 hh ce co dw eu dy jw cv bb db' gg tb uw tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn)
set_option maxHeartbeats 4900000 in
private theorem qZero23 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (qd:rationalDerivative d.Q=0) (t ε:ℤ)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B G0 L0 U V0 R R2:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0) (gn:G0≠0) (gd:rationalDerivative G0≠0)
    (gg:G0^2=H/B) (bb:B^2=d.o*d.V*d.P^3/d.R^5)
    (ws:2*spatialDegree W=524288) (gs:2*spatialDegree G0=spatialDegree W)
    (lh:2*spatialDegree L0=spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hb:rationalDerivative (H*B)=0) (ws0:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (un:U≠0) (uu:rationalDerivative (W*G0)=rationalDerivative G0*U^2)
    (vn:V0≠0) (vs:V0^2=U)
    (w0:crt80 G0 L0 R) (w1:crt80 G0 R R2) (en:V0+R2=0) :
    32*131072+4*(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P)≤3*(t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T) ∨
    0≤3*(3*spatialDegree d.P-2*spatialDegree d.R+7*((D.n0+D.n1:ℕ):ℤ)-5*D.n3)+2*131072+(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P):=by
 have ee:V0=R2:=add_right_cancel (en.trans (CharTwo.add_self_eq_zero R2).symm)
 rw[←ee] at w1
 have cb:=(c2bounds80 gn gd w0 w1 vn).2
 have vu:=congrArg spatialDegree vs
 rw[udA vn,show ((2:ℕ):ℤ)=2 by rfl] at vu
 have eqw:W*rationalDerivative G0=rationalDerivative G0*U^2+rationalDerivative W*G0:=by
  rw[←uu,ugO,add_comm (rationalDerivative W*G0),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have sw:=ukm (show rationalDerivative G0*U^2+rationalDerivative W*G0≠0 by rw[←eqw];exact mul_ne_zero wn gd)
 rw[←eqw,uc8 wn gd,uc8 gd (pow_ne_zero _ un),udA un,uc8 wd gn,show ((2:ℕ):ℤ)=2 by rfl] at sw
 have sum:=d.abSum77 D ad cap _ gd 0 0 0 3 0 (-2) 7 0 (-5) 0 2 (fun x=>by
  have row:=d.siteQ23 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
   qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd
  linarith only[row]) (by decide)
 rcases le_max_iff.mp sw with h|h
 ·right;linarith only[h,ws,gs,lh,cb,vu,sum]
 by_cases s:3*spatialDegree (rationalDerivative G0)≤spatialDegree G0+spatialDegree L0
 ·right;linarith only[sum,s,ws,gs,lh]
 left;linarith only[s,ws,gs,lh,dw,h]
set_option maxHeartbeats 4800000 in
private theorem siteQ24 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0)
  {T0:E} (tn:T0≠0) (ts:T0^2=g*V0)
  {Y0:E} (yd:rationalDerivative Y0≠0)
  (he:5*atX x g+atX x X0-7≤4*atX x (rationalDerivative Y0)+3*atX x (rationalDerivative g)) :
  0≤atX x d.o+17*atX x d.P-2*atX x d.V-13*atX x d.R+26*l-4*i-19*j+
   6*atX x (rationalDerivative W)-2*atX x H+atX x (rationalDerivative g)+
   4*atX x (rationalDerivative Y0)+3*atX x (rationalDerivative g):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 have mp2:(atX x g+atX x X0)%2=1 →
   min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≤atX x g+atX x X0-1:=by
  intro ho
  have h:rationalDerivative (g*X0)≠0:=by
   intro he
   have hz:atX x (g*X0)%2=0:=even70 x (mul_ne_zero gn xn) he
   rw[zln x gn xn] at hz
   exact zero_ne_one (hz.symm.trans ho)
  have j1:=oddHB80 x (mul_ne_zero gn xn)
  rw[zln x gn xn] at j1
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  specialize j1 ho
  clear * - ij j1;omega
 exact Closer24HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh co dw eu s.reg s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv tt xx xl dl dn2 do2 mp mp2 he (evenD80 x yd)
set_option maxHeartbeats 4800000 in
private theorem kSite80 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0)
  {T0:E} (tn:T0≠0) (ts:T0^2=g*V0)
  (td:rationalDerivative T0≠0)
  {TX K0:E} (dt:rationalDerivative TX=0) (ttn:TX≠0)
  (aux:∃r₀:ℤ, 5*atX x g+atX x X0-3≤8*r₀+3*atX x (rationalDerivative g) ∧
    7*atX x g+atX x X0-3≤8*atX x TX+3*atX x (rationalDerivative g) ∧
    6*atX x g+atX x (rationalDerivative (g*L0))-2≤8*atX x (TX+T0)+3*atX x (rationalDerivative g) ∧
    min (atX x TX) (atX x T0)≤atX x (TX+T0) ∧
    min (atX x g+r₀) (atX x TX+atX x (TX+T0))≤atX x K0) :
  (0≤atX x d.a+4*atX x d.o+29*atX x d.P+atX x d.V-29*atX x d.R+38*l-8*i-27*j-atX x d.a%2+
   4*atX x (rationalDerivative W)-8*atX x H+atX x (rationalDerivative g)+3*atX x (rationalDerivative (g*L0))+
   8*atX x K0+6*atX x (rationalDerivative g)) ∧
  (0≤ -4*atX x d.a+10*atX x d.o+107*atX x d.P-11*atX x d.V-100*atX x d.R+145*l-48*i-71*j+4*(atX x d.a%2)+
   24*atX x (rationalDerivative W)-20*atX x H+9*atX x (rationalDerivative g)+6*atX x (rationalDerivative (g*L0))+
   3*(8*atX x (rationalDerivative T0)+atX x (rationalDerivative g))+2*(8*atX x K0+3*atX x (rationalDerivative g))):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 have mp2:(atX x g+atX x X0)%2=1 →
   min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≤atX x g+atX x X0-1:=by
  intro ho
  have h:rationalDerivative (g*X0)≠0:=by
   intro he
   have hz:atX x (g*X0)%2=0:=even70 x (mul_ne_zero gn xn) he
   rw[zln x gn xn] at hz
   exact zero_ne_one (hz.symm.trans ho)
  have j1:=oddHB80 x (mul_ne_zero gn xn)
  rw[zln x gn xn] at j1
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  specialize j1 ho
  clear * - ij j1;omega
 have xo:=zls x tn td
 have xe:=evenD80 x td
 have xi:=oddHB80 x tn
 obtain ⟨r₀,r75,r76,r78,r79,r80⟩:=aux
 have r77:=even70 x ttn dt
 constructor
 ·exact Closer25HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh co dw eu s.reg s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv tt xx xl dl dn2 do2 mp r75 r76 r77 r78 r79 r80
 exact Closer26HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE rp ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh ce co dw eu s.reg s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv xo xe xi tt xx xl dl dn2 do2 mp mp2 r75 r76 r77 r78 r79 r80
set_option maxHeartbeats 4900000 in
private theorem kData80 {G0 L0 R R2 V0 T0 TX J0 Y0 U X0:E}
    (gn:G0≠0) (gd:rationalDerivative G0≠0)
    (w0:crt80 G0 L0 R) (w1:crt80 G0 R R2)
    (x0:crt80 G0 X0 (U+R)) (x1:crt80 G0 (U+R) (V0+R2))
    (ud:rationalDerivative U=0)
    (td:rationalDerivative T0≠0) (ts:T0^2=G0*V0)
    (en:V0+R2≠0) (tx:TX^2=G0*(V0+R2)) (dt:rationalDerivative TX=0)
    (yh:Y0^2=G0*(R+R2^2)) (jq:J0^2=Y0)
    (k0:G0*J0+TX*(TX+T0)=0) :
    TX+T0≠0 ∧
    8*spatialDegree (TX+T0)+3*spatialDegree (rationalDerivative G0)≤7*spatialDegree G0+spatialDegree L0 ∧
    ∀ x:L,
    atX x TX%2=0 ∧
    (min (atX x T0) (atX x TX)≤atX x (TX+T0) ∧
     min (atX x (TX+T0)) (atX x TX)≤atX x T0 ∧
     min (atX x (TX+T0)) (atX x T0)≤atX x TX) ∧
    atX x (TX+T0)-atX x (TX+T0)%2≤atX x (rationalDerivative T0) ∧
    (atX x (TX+T0)%2=1→atX x (rationalDerivative T0)=atX x (TX+T0)-1) ∧
    5*atX x G0+atX x X0-3≤8*(atX x TX+atX x (TX+T0)-atX x G0)+3*atX x (rationalDerivative G0) ∧
    7*atX x G0+atX x X0-3≤8*atX x TX+3*atX x (rationalDerivative G0) ∧
    7*atX x G0+atX x L0-3≤8*atX x (TX+T0)+3*atX x (rationalDerivative G0) ∧
    atX x G0+atX x R-(atX x G0+atX x R)%2≤atX x (rationalDerivative G0)+4*atX x (TX+T0)-2*atX x G0 ∧
    ((atX x G0+atX x R)%2=1→atX x (rationalDerivative G0)+4*atX x (TX+T0)-2*atX x G0=atX x G0+atX x R-1) ∧
    atX x (rationalDerivative (G0*L0))=atX x (rationalDerivative G0)+2*atX x R:=by
 have sn:TX≠0:=fun z=>mul_ne_zero gn en (by rw[←tx,z,zero_pow (by decide)])
 have tn:T0≠0:=by intro z;apply td;rw[z,umm]
 have ds:rationalDerivative (TX+T0)=rationalDerivative T0:=by rw[ufR,dt,zero_add]
 have tl:TX+T0≠0:=by intro z;apply td;rw[←ds,z,umm]
 have tls:(TX+T0)^2=G0*R2:=by
  rw[add_pow_char _ _ 2,tx,ts,mul_add,add_comm _ (G0*R2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have cn:R2≠0:=by intro z;apply pow_ne_zero 2 tl;rw[tls,z,mul_zero]
 have rn:=(crtOrd80 gn gd w1 cn).1
 have kk:G0*J0=TX*(TX+T0):=add_right_cancel (k0.trans (CharTwo.add_self_eq_zero _).symm)
 have jn:J0≠0:=fun z=>mul_ne_zero sn tl (by rw[←kk,z,mul_zero])
 have yn:Y0≠0:=by rw[←jq];exact pow_ne_zero 2 jn
 have z:rationalDerivative G0*Y0^2=G0^2*rationalDerivative (U+R):=by
  have ww:=w1
  unfold crt80 at ww
  rw[ugO] at ww
  rw[yh,ufR,ud,zero_add]
  calc
   _=G0*(rationalDerivative G0*R+rationalDerivative G0*R2^2):=by ring
   _=_:=by rw[←ww,←add_assoc,CharTwo.add_self_eq_zero,zero_add];ring
 have dr:rationalDerivative (U+R)≠0:=fun e=>mul_ne_zero gd (pow_ne_zero 2 yn) (by rw[z,e,mul_zero])
 have sr:U+R≠0:=by intro e;apply dr;rw[e,umm]
 have sd:=congrArg spatialDegree tls
 rw[udA tl,uc8 gn cn,show ((2:ℕ):ℤ)=2 by rfl] at sd
 refine ⟨tl,by linarith only[sd,(c2bounds80 gn gd w0 w1 cn).2],?_⟩
 intro x
 have tri:=zlw x tl tn sn (add_comm _ _)
 have low:=zls x tl (show rationalDerivative (TX+T0)≠0 by rwa[ds])
 have oe:=oddHB80 x tl
 rw[ds] at low oe
 have xh:=congrArg (atX x) tx
 rw[zlp x sn,zln x gn en] at xh
 have lh:=congrArg (atX x) tls
 rw[zlp x tl,zln x gn cn] at lh
 have hh:=congrArg (atX x) kk
 rw[zln x gn jn,zln x sn tl] at hh
 have jh:=congrArg (atX x) jq
 rw[zlp x jn] at jh
 have dh:=congrArg (atX x) z
 rw[zln x gd (pow_ne_zero 2 yn),zln x (pow_ne_zero 2 gn) dr,zlp x gn,zlp x yn] at dh
 have dr0:rationalDerivative (G0*R)≠0:=by rw[show rationalDerivative (G0*R)=_ from w1];exact mul_ne_zero gd (pow_ne_zero 2 cn)
 have rw1:rationalDerivative (G0*R)=rationalDerivative G0*R2^2:=w1
 have rw0:rationalDerivative (G0*L0)=rationalDerivative G0*R^2:=w0
 have wy:=zls x (mul_ne_zero gn rn) dr0
 have we:=oddHB80 x (mul_ne_zero gn rn)
 rw[zln x gn rn,rw1,zln x gd (pow_ne_zero _ cn),zlp x cn] at wy we
 have rr:=congrArg (atX x) rw0
 rw[zln x gd (pow_ne_zero _ rn),zlp x rn] at rr
 norm_num only [Nat.cast_ofNat] at rr xh lh jh dh wy we
 refine ⟨even70 x sn dt,tri,low,oe,?_,?_,?_,?_,?_,rr⟩
 ·have va:=(crtOrd80 gn gd x0 sr).2.1 x
  have vb:=zls x sr dr
  clear * - va vb hh dh jh;omega
 ·linarith only[xh,(c2bounds80 gn gd x0 x1 en).1 x]
 ·linarith only[lh,(c2bounds80 gn gd w0 w1 cn).1 x]
 ·linarith only[lh,wy]
 ·intro e;linarith only[lh,we e]

set_option maxHeartbeats 4800000 in
private theorem siteQ27 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l) (dj:l=0∨j=0)
  (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (ex:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l)
  (po:atX x d.a+2*atX x d.R< -1 → atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
  (qd:rationalDerivative d.Q=0) (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (an:d.aux≠0)
  {C O H W B:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0) (bn:B≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
  (dh:rationalDerivative H≠0)
  (wd:rationalDerivative W≠0)
  (bs:B^2=d.o*d.V*d.P^3/d.R^5) (be:W*B=H+d.o*d.V^2/(d.R*d.P))
  (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
  (curve:∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) 
  (hb:rationalDerivative (H*B)=0)
  {g:E} (gn:g≠0) (gs:g^2=H/B)
  (ws:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
  {U V0 X0 L0:E} (dg:rationalDerivative g≠0) (un:U≠0)
  (rel:rationalDerivative (W*g)=rationalDerivative g*U^2)
  (vn:V0≠0) (vs:V0^2=U)
  (xn:X0≠0) (ln:L0≠0) (xs:X0^2=d.k*d.R/d.P) (ls:L0^2=d.R*d.V^2/d.P^3)
  (wx:W=X0+L0) (nd:rationalDerivative (g*L0)≠0)
  {T0 TX R:E} (tn:T0≠0) (ts:T0^2=g*V0) (td:rationalDerivative T0≠0)
  (ke:    atX x TX%2=0 ∧
    (min (atX x T0) (atX x TX)≤atX x (TX+T0) ∧
     min (atX x (TX+T0)) (atX x TX)≤atX x T0 ∧
     min (atX x (TX+T0)) (atX x T0)≤atX x TX) ∧
    atX x (TX+T0)-atX x (TX+T0)%2≤atX x (rationalDerivative T0) ∧
    (atX x (TX+T0)%2=1→atX x (rationalDerivative T0)=atX x (TX+T0)-1) ∧
    5*atX x g+atX x X0-3≤8*(atX x TX+atX x (TX+T0)-atX x g)+3*atX x (rationalDerivative g) ∧
    7*atX x g+atX x X0-3≤8*atX x TX+3*atX x (rationalDerivative g) ∧
    7*atX x g+atX x L0-3≤8*atX x (TX+T0)+3*atX x (rationalDerivative g) ∧
    atX x g+atX x R-(atX x g+atX x R)%2≤atX x (rationalDerivative g)+4*atX x (TX+T0)-2*atX x g ∧
    ((atX x g+atX x R)%2=1→atX x (rationalDerivative g)+4*atX x (TX+T0)-2*atX x g=atX x g+atX x R-1) ∧
    atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x R) :
  0≤ -atX x d.a+2*atX x d.o+18*atX x d.P+atX x d.V-20*atX x d.R+26*l-4*i-16*j+atX x d.a%2+
   2*atX x (rationalDerivative W)-4*atX x H+
   8*atX x (rationalDerivative T0)+atX x (rationalDerivative g)+
   8*atX x (TX+T0)+3*atX x (rationalDerivative g):=by
 have ll:=s.lo
 have ll0:0≤l:=by clear * - ll;omega
 have ll1:l≤1:=by clear * - ll;omega
 have ii:0≤ i:=by have m:=s.one;clear * - m;omega
 have jj:0≤ j:=by clear * - credit;omega
 have hp:4*j-3*l≤atX x d.P:=by have ht:=s.ht;clear * - ht credit;omega
 have fv:4*j-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  have g:=s.v0;clear * - ll credit g;omega
 have hv:i+8*j≤2*atX x d.V+8*l+atX x d.a:=by
  have g:=s.hv;have f:=s.fj;have il:=s.sub
  clear * - ll credit g f il;omega
 have rp:(atX x d.R+atX x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact even70 x (mul_ne_zero d.rn d.pn) fr
 have t:=congrArg (atX x) cc
 rw[zlp x cn,zln x d.vn an] at t
 have xh:=congrArg (atX x) eq
 rw[zln x hn d.pn,zln x cn on] at xh
 have yo:=congrArg (atX x) oo
 rw[zlp x on] at yo
 norm_num only[Nat.cast_ofNat] at t yo
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by clear * - xh yo;omega
 have co:i-8*l+8*j≤atX x C:=by
  have b:=d.bound x s dn an j credit
  clear * - b t;omega
 have ce:atX x d.k+2*atX x d.o+3*atX x d.V≤2*atX x C ∨
     2*atX x d.a+4*atX x d.P+atX x d.V≤2*atX x C ∨
     2*atX x d.a+2*atX x d.P+atX x d.o+2*atX x d.R+2*atX x d.V≤2*atX x C:=by
  obtain ⟨⟨dg,_⟩,⟨au,_⟩⟩:=zlD d x dn an
  clear * - dg au t;omega
 obtain ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
 have zz:=(zOrder77 d x wn hw).1
 have zu:=(zOrder77 d x wn hw).2.1
 have zv:=(zOrder77 d x wn hw).2.2
 have dy:=zls x hn dh
 obtain ⟨w,jw,cv⟩:=curve
 have jcase:j=0 ∨ j=1:=by clear * - credit;omega
 have lj:l+j≤1:=by clear * - jcase ll1 dj;omega
 have bb:=congrArg (atX x) bs
 rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at bb
 norm_num only [Nat.cast_ofNat] at bb
 have db:rationalDerivative W*B*H=d.o*d.V^2/(d.R*d.P)*rationalDerivative H:=by
  rw[hb,zero_mul] at de
  exact add_right_cancel (de.symm.trans (CharTwo.add_self_eq_zero _).symm)
 have db' :=congrArg (atX x) db
 rw[zln x (mul_ne_zero wd bn) hn,zln x wd bn,
    zln x (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn)) dh,
    zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at db'
 norm_num only [Nat.cast_ofNat] at db'
 have ca:4*j-2*l≤atX x d.k:=by have hk:=s.hk;clear * - hk credit dj;omega
 have t1:=And.intro u1 (And.intro u2 u3)
 have t2:=And.intro v1 (And.intro v2 v3)
 have t3:=And.intro zz (And.intro zu zv)
 have OE:=even70 x d.onz d.od
 have QE:=even70 x d.qn qd
 have dw:=zls x wn wd
 have eu:=evenD80 x wd
 have ey:=evenD80 x dh
 have uw:=oddHB80 x wn
 have hy:=oddHB80 x hn
 have gg:=congrArg (atX x) gs
 rw[zlp x gn,zlq x hn bn] at gg
 have tb:=zlw x (mul_ne_zero wn bn) hn
    (div_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.vn)) (mul_ne_zero d.rn d.pn)) be
 rw[zln x wn bn,zlq x (mul_ne_zero d.onz (pow_ne_zero _ d.vn)) (mul_ne_zero d.rn d.pn),
    zln x d.onz (pow_ne_zero _ d.vn),zlp x d.vn,zln x d.rn d.pn] at tb
 have tw:=zlw x (pow_ne_zero 2 wn) (div_ne_zero (mul_ne_zero d.kn d.rn) d.pn)
    (div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn)) ws
 rw[zlp x wn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn,
    zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at tw
 norm_num only [Nat.cast_ofNat] at gg tb tw
 rw[sub_add_eq_sub_sub] at tb db'
 have dz:=rel
 rw[ugO,add_comm] at dz
 have ht:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) (mul_ne_zero wn dg) (mul_ne_zero wd gn) dz.symm
 rw[zln x dg (pow_ne_zero _ un),zlp x un,zln x wn dg,zln x wd gn,add_comm (atX x (rationalDerivative W))] at ht
 have kt:=zls x (mul_ne_zero wn gn) (show rationalDerivative (W*g)≠0 by rw[rel];exact mul_ne_zero dg (pow_ne_zero _ un))
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at kt
 norm_num only [Nat.cast_ofNat] at ht kt

 have wgodd:=oddHB80 x (mul_ne_zero wn gn)
 rw[zln x wn gn,rel,zln x dg (pow_ne_zero _ un),zlp x un] at wgodd
 have vv:=congrArg (atX x) vs
 rw[zlp x vn] at vv
 norm_num only [Nat.cast_ofNat] at wgodd vv
 have tt:=congrArg (atX x) ts
 rw[zlp x tn,zln x gn vn] at tt
 have xx:=congrArg (atX x) xs
 rw[zlp x xn,zlq x (mul_ne_zero d.kn d.rn) d.pn,zln x d.kn d.rn] at xx
 have xl:=congrArg (atX x) ls
 rw[zlp x ln,zlq x (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    zln x d.rn (pow_ne_zero _ d.vn),zlp x d.vn,zlp x d.pn] at xl
 norm_num only [Nat.cast_ofNat] at tt xx xl
 obtain ⟨hd0,ha0⟩:=zlD d x dn an
 rw[show atX x d.aux=2*atX x C-atX x d.V by clear * - t;omega] at ha0
 have dl:=zls x (mul_ne_zero gn ln) nd
 have dn2:=evenD80 x nd
 have do2:=oddHB80 x (mul_ne_zero gn ln)
 rw[zln x gn ln] at dl do2
 have mi:rationalDerivative g*U^2=rationalDerivative (g*X0)+rationalDerivative (g*L0):=by
  rw[←rel,wx,add_mul,mul_comm X0,mul_comm L0,ufR]
 have mp:min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≥
   atX x g+atX x X0-(atX x g+atX x X0)%2 ∨
   atX x (rationalDerivative (g*L0))=atX x (rationalDerivative g)+2*atX x U:=by
  by_cases h:rationalDerivative (g*X0)=0
  ·right;rw[h,zero_add] at mi
   rw[←mi,zln x dg (pow_ne_zero _ un),zlp x un];rfl
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  have io:=zls x (mul_ne_zero gn xn) h
  rw[zln x gn xn] at io
  clear * - ij io;omega
 have mp2:(atX x g+atX x X0)%2=1 →
   min (atX x (rationalDerivative (g*L0))) (atX x (rationalDerivative g)+2*atX x U)≤atX x g+atX x X0-1:=by
  intro ho
  have h:rationalDerivative (g*X0)≠0:=by
   intro he
   have hz:atX x (g*X0)%2=0:=even70 x (mul_ne_zero gn xn) he
   rw[zln x gn xn] at hz
   exact zero_ne_one (hz.symm.trans ho)
  have j1:=oddHB80 x (mul_ne_zero gn xn)
  rw[zln x gn xn] at j1
  have ij:=zlw x (mul_ne_zero dg (pow_ne_zero 2 un)) h nd mi
  rw[zln x dg (pow_ne_zero _ un),zlp x un] at ij
  norm_num only [Nat.cast_ofNat] at ij
  specialize j1 ho
  clear * - ij j1;omega
 have xo:=zls x tn td
 have xe:=evenD80 x td
 have xi:=oddHB80 x tn
 obtain ⟨j75,j76,j77,j78,j79,j80,j81,j82,j83,j84⟩:=ke
 exact Closer27HB80.row s.ha s.ho s.hq ll0 ll1 ii s.sub jj lj s.ek OE s.ev QE ca hp hv fv s.keep71 s.qord ex.1.1 ex.1.2 s.fj po ex.2.2 ex.2.1 t1 t2 t3 hh ce co dw eu s.neg dy ey jw cv bb db' gg tb hd0 ha0 uw hy tw (zls x gn dg) (evenD80 x dg) (oddHB80 x gn) kt wgodd ht vv xo xe xi tt xx xl dl dn2 do2 mp mp2 j75 j76 j77 j78 j79 j80 j81 j82 j83 j84
set_option maxHeartbeats 7900000 in
private theorem kFinish80 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B X0 L0 G0:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0) (xn:X0≠0) (ln:L0≠0) (gn:G0≠0) (gd:rationalDerivative G0≠0)
    (wx:W=X0+L0) (xx:X0^2=d.k*d.R/d.P) (ll:L0^2=d.R*d.V^2/d.P^3)
    (gg:G0^2=H/B) (bb:B^2=d.o*d.V*d.P^3/d.R^5)
    (ws:2*spatialDegree W=spatialDegree d.k+spatialDegree d.R-spatialDegree d.P) (gs:2*spatialDegree G0=spatialDegree W)
    (dg:4*spatialDegree (rationalDerivative G0) ≤ (spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (gl0:rationalDerivative (G0*L0)≠0)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hb:rationalDerivative (H*B)=0)
    {U:E} (un:U≠0) (ud:rationalDerivative U=0) (uu:rationalDerivative (W*G0)=rationalDerivative G0*U^2)
    {F:E} (fn:F≠0) (ff:G0^2=W+F) (fs:2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P)
    (xs:X0^2=d.R/d.T)
    (same:spatialDegree d.k+spatialDegree d.R-spatialDegree d.P=524288)
    (yy:31≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (small:4*(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (capY:t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T≤8*spatialDegree F)
    (big:spatialDegree F<262144)
    {V0 T0:E} (vn:V0≠0) (vs:V0^2=U) (tn:T0≠0) (ts:T0^2=G0*V0)
    (td:rationalDerivative T0≠0)
    (tc:8*(8*spatialDegree (rationalDerivative T0)+spatialDegree (rationalDerivative G0))≤
        40*spatialDegree G0+(t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T))
    {R R2 TX J0 Y0:E}
    (w0:crt80 G0 L0 R) (w1:crt80 G0 R R2)
    (x0:crt80 G0 X0 (U+R)) (x1:crt80 G0 (U+R) (V0+R2))
    (en:V0+R2≠0) (tx:TX^2=G0*(V0+R2)) (dt:rationalDerivative TX=0)
    (yh:Y0^2=G0*(R+R2^2)) (jq:J0^2=Y0)
    (k0:G0*J0+TX*(TX+T0)=0) :
    0≤8*(-spatialDegree d.a+2*spatialDegree d.o+18*spatialDegree d.P+spatialDegree d.V-20*spatialDegree d.R+
      26*((D.n0+D.n1:ℕ):ℤ)-4*D.n1-16*D.n3+(uby.denominator (D.gj 2)).natDegree+4*131072-
      2*(spatialDegree d.o+spatialDegree d.V+3*spatialDegree d.P-5*spatialDegree d.R))+
      3*(t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)+4*(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P):=by
 have bh:=congrArg spatialDegree bb
 rw[udA bn,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    uc8 (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),uc8 d.onz d.vn,udA d.pn,udA d.rn] at bh
 have gh:=congrArg spatialDegree gg
 rw[udA gn,ufz hn bn] at gh
 have lh:=congrArg spatialDegree ll
 rw[udA ln,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at lh
 norm_num only[Nat.cast_ofNat] at bh gh lh
 have ws0:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by rw[wx,add_pow_char _ _ 2,xx,ll]
 obtain ⟨tl,capT,hx⟩:=kData80 gn gd w0 w1 x0 x1 ud td ts en tx dt yh jq k0
 have rows (x:L):=d.siteQ27 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd un uu vn vs xn ln xx ll wx gl0 tn ts td (hx x)
 have nn1:=mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 4 gd)
 have nn2:=mul_ne_zero (pow_ne_zero 8 td) (pow_ne_zero 8 tl)
 have nn0:=mul_ne_zero nn1 nn2
 have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 4 hn)) (-1) 2 0 18 1 (-20) 26 (-4) (-16) 1 1 (fun x=>by
  rw[zlq x nn0 (pow_ne_zero 4 hn),zln x nn1 nn2,zln x (pow_ne_zero 2 wd) (pow_ne_zero 4 gd),
     zln x (pow_ne_zero 8 td) (pow_ne_zero 8 tl),zlp x wd,zlp x gd,zlp x td,zlp x tl,zlp x hn]
  norm_num only [Nat.cast_ofNat]
  linarith only[rows x]) (by decide)
 rw[ufz nn0 (pow_ne_zero 4 hn),uc8 nn1 nn2,uc8 (pow_ne_zero 2 wd) (pow_ne_zero 4 gd),
    uc8 (pow_ne_zero 8 td) (pow_ne_zero 8 tl),udA wd,udA gd,udA td,udA tl,udA hn] at sum
 norm_num only [Nat.cast_ofNat] at sum
 linarith only[sum,capT,tc,gs,ws,same,dw,gh,bh,lh]
set_option maxHeartbeats 8600000 in
theorem qClose80 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B X0 L0 G0:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0) (xn:X0≠0) (ln:L0≠0) (gn:G0≠0) (gd:rationalDerivative G0≠0)
    (wx:W=X0+L0) (xx:X0^2=d.k*d.R/d.P) (ll:L0^2=d.R*d.V^2/d.P^3)
    (gg:G0^2=H/B) (bb:B^2=d.o*d.V*d.P^3/d.R^5)
    (ws:2*spatialDegree W=spatialDegree d.k+spatialDegree d.R-spatialDegree d.P) (gs:2*spatialDegree G0=spatialDegree W)
    (dg:4*spatialDegree (rationalDerivative G0) ≤ (spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P))
    (gl0:rationalDerivative (G0*L0)≠0)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hb:rationalDerivative (H*B)=0)
    {U:E} (un:U≠0) (ud:rationalDerivative U=0) (uu:rationalDerivative (W*G0)=rationalDerivative G0*U^2)
    {F:E} (fn:F≠0) (ff:G0^2=W+F) (fs:2*spatialDegree F=spatialDegree d.o+3*spatialDegree d.V+3*spatialDegree d.R-5*spatialDegree d.P)
    (xs:X0^2=d.R/d.T)
    (same:spatialDegree d.k+spatialDegree d.R-spatialDegree d.P=524288)
    (yy:127≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (small:4*(spatialDegree d.R+2*spatialDegree d.V-3*spatialDegree d.P)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (capY:t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T≤8*spatialDegree F)
    (big:spatialDegree F<262144)
    {V0 T0:E} (vn:V0≠0) (vs:V0^2=U) (tn:T0≠0) (ts:T0^2=G0*V0)
    (td:rationalDerivative T0≠0)
    (tc:8*(8*spatialDegree (rationalDerivative T0)+spatialDegree (rationalDerivative G0))≤
        40*spatialDegree G0+(t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)) :
    QPrice80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε:=by
 have bh:=congrArg spatialDegree bb
 rw[udA bn,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    uc8 (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),uc8 d.onz d.vn,udA d.pn,udA d.rn] at bh
 have gh:=congrArg spatialDegree gg
 rw[udA gn,ufz hn bn] at gh
 have lh:=congrArg spatialDegree ll
 rw[udA ln,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at lh
 norm_num only[Nat.cast_ofNat] at bh gh lh
 have ws0:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by rw[wx,add_pow_char _ _ 2,xx,ll]
 obtain ⟨R,R2,R3,w0,w1,w2,x0,x1,x2⟩:=c3descent80 gd wx uu vs ts ud
 by_cases nz3:R3=0
 case neg =>
  unfold QPrice80;left
  obtain ⟨hl,sl⟩:=c3data80 gn gd w0 w1 w2 nz3
  have hx:=(c3data80 gn gd x0 x1 x2 nz3).1
  have rows (x:L):=d.siteQ80 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd un uu vn vs xn ln xx ll wx gl0 tn ts (hx x) (hl x)
  have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 8 gd)) (pow_ne_zero 8 nz3)
  have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 4 hn)) 2 2 0 10 4 (-12) 18 0 (-17) (-2) 1 (fun x=>by
    rw[zlq x nn0 (pow_ne_zero 4 hn),zln x (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 8 gd)) (pow_ne_zero 8 nz3),
       zln x (pow_ne_zero 2 wd) (pow_ne_zero 8 gd),zlp x wd,zlp x gd,zlp x nz3,zlp x hn]
    norm_num only [Nat.cast_ofNat]
    linarith only[rows x]) (by decide)
  rw[ufz nn0 (pow_ne_zero 4 hn),uc8 (mul_ne_zero (pow_ne_zero 2 wd) (pow_ne_zero 8 gd)) (pow_ne_zero 8 nz3),
     uc8 (pow_ne_zero 2 wd) (pow_ne_zero 8 gd),udA wd,udA gd,udA nz3,udA hn] at sum
  norm_num only [Nat.cast_ofNat] at sum
  linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,sl]
 have z2:crt80 G0 (V0+R2) 0:=by rwa [nz3] at x2
 unfold crt80 at z2
 rw[zero_pow (by decide),mul_zero] at z2
 obtain ⟨TX,tx0⟩:=(uh9 _).mp z2
 have tx:=tx0.symm
 by_cases en:V0+R2=0
 ·unfold QPrice80;right;right;right;left
  exact d.qZero23 D ad cap sites credits extra po qd t ε dn an cn on hn cc oo eq dh cv fr wn wd bn gn gd gg bb
    (ws.trans same) gs lh dw hw be de hb ws0 un uu vn vs w0 w1 en
 have ttn:TX≠0:=fun z=>mul_ne_zero gn en (by rw[←tx,z,zero_pow (by decide)])
 by_cases dt:rationalDerivative TX=0
 case neg =>
  unfold QPrice80;right
  have hx:=(c2bounds80 gn gd x0 x1 en).1
  have rows (x:L):=d.siteQ22 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd un uu vn vs xn ln xx ll wx gl0 tn ts en ttn tx dt (hx x)
  have nn1:=mul_ne_zero (pow_ne_zero 9 wd) (pow_ne_zero 6 gd)
  have nn2:=mul_ne_zero (pow_ne_zero 2 gl0) (pow_ne_zero 8 dt)
  have nn0:=mul_ne_zero nn1 nn2
  have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 4 hn)) 0 2 0 30 (-2) (-25) 41 0 (-34) 0 1 (fun x=>by
    rw[zlq x nn0 (pow_ne_zero 4 hn),zln x nn1 nn2,zln x (pow_ne_zero 9 wd) (pow_ne_zero 6 gd),
       zln x (pow_ne_zero 2 gl0) (pow_ne_zero 8 dt),zlp x wd,zlp x gd,zlp x gl0,zlp x dt,zlp x hn]
    norm_num only [Nat.cast_ofNat]
    linarith only[rows x]) (by decide)
  rw[ufz nn0 (pow_ne_zero 4 hn),uc8 nn1 nn2,uc8 (pow_ne_zero 9 wd) (pow_ne_zero 6 gd),
     uc8 (pow_ne_zero 2 gl0) (pow_ne_zero 8 dt),udA wd,udA gd,udA gl0,udA dt,udA hn] at sum
  norm_num only [Nat.cast_ofNat] at sum
  have mm:=ujh _ gl0
  rw[uc8 gn ln] at mm
  rcases txdeg80 gn gd w0 w1 ts td tx dt with dv|dv
  ·left;linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,mm,dv]
  right;left;linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,mm,dv,tc]
 obtain ⟨Y0,yh⟩:=yBuild80 gd w1
 by_cases yd:rationalDerivative Y0=0
 case neg =>
  unfold QPrice80;right;right;right;right;left
  have xh:=yLocal80 gn gd x0 w1 ud rfl yh yd
  have rows (x:L):=d.siteQ24 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd un uu vn vs xn ln xx ll wx gl0 tn ts yd (xh x)
  have nn1:=mul_ne_zero (pow_ne_zero 6 wd) (pow_ne_zero 4 gd)
  have nn0:=mul_ne_zero nn1 (pow_ne_zero 4 yd)
  have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 2 hn)) 0 1 0 17 (-2) (-13) 26 (-4) (-19) 0 1 (fun x=>by
    rw[zlq x nn0 (pow_ne_zero 2 hn),zln x nn1 (pow_ne_zero 4 yd),zln x (pow_ne_zero 6 wd) (pow_ne_zero 4 gd),
       zlp x wd,zlp x gd,zlp x yd,zlp x hn]
    norm_num only [Nat.cast_ofNat]
    linarith only[rows x]) (by decide)
  rw[ufz nn0 (pow_ne_zero 2 hn),uc8 nn1 (pow_ne_zero 4 yd),uc8 (pow_ne_zero 6 wd) (pow_ne_zero 4 gd),
     udA wd,udA gd,udA yd,udA hn] at sum
  norm_num only [Nat.cast_ofNat] at sum
  have zv:rationalDerivative (G0*R2)=0:=by rw[w2,nz3,zero_pow (by decide),mul_zero]
  have gg0:4*spatialDegree G0=524288:=by linarith only[ws,gs,same]
  obtain ⟨A0,aa,da,ba,fa⟩:=d.qApp80 norm nn xs ln wx gn gg0 gd fn ff
    (by linarith only[nd]) yy (by linarith only[small,lh]) capY
  have le:=yDeg80 gn gd w0 w1 yh zv yd aa ba (by linarith only[da,gg0]) (spatialDegree F) fa (by linarith only[dg,fs])
  linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,le,fs]
 obtain ⟨J0,j0⟩:=(uh9 _).mp yd
 have jq:=j0.symm
 have ll0:(TX+T0)^2=G0*R2:=by
  rw[add_pow_char _ _ 2,tx,ts,mul_add,add_comm _ (G0*R2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ltn:TX+T0≠0:=by
  intro e;apply td
  have u:=congrArg rationalDerivative e
  rwa[ufR,dt,zero_add,umm] at u
 by_cases k0:G0*J0+TX*(TX+T0)=0
 case pos =>
  unfold QPrice80;right;right;right;right;right
  right;right;right
  exact d.kFinish80 D ad cap sites credits extra po kd qd fl gl nn norm t ε nd dn an cn on hn cc oo eq dh nc upper cv
    fr wn wd bn xn ln gn gd wx xx ll gg bb ws gs dg gl0 dw hw be de hb un ud uu fn ff fs xs same
    (by linarith only[yy]) small capY big vn vs tn ts td tc w0 w1 x0 x1 en tx dt yh jq k0
 case neg =>
  unfold QPrice80;right;right;right;right;right
  have aux:=ksLocal80 gn gd x0 x1 w0 w1 ud rfl yh jq en tn ttn tx ll0 ltn k0 rfl
  have rows (x:L):=d.kSite80 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bb be de (cv x) hb gn gg ws0 gd un uu vn vs xn ln xx ll wx gl0 tn ts td dt ttn (aux x)
  have kv:=kDeg80 gn gd w0 w1 ff fn wd ud uu vs (J0:=J0) (by rw[show 4=2*2 by rfl,pow_mul,jq,yh]) tx ll0 ltn k0 rfl (by linarith only[fs,dg])
  have mm:=ujh _ gl0
  rw[uc8 gn ln] at mm
  rcases kv with v1|v2
  ·right;right;left
   have nn0:=(mul_ne_zero (mul_ne_zero (pow_ne_zero 24 wd) (pow_ne_zero 18 gd)) (mul_ne_zero (pow_ne_zero 6 gl0) (mul_ne_zero (pow_ne_zero 24 td) (pow_ne_zero 16 k0))))
   have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 20 hn)) (-4) 10 0 107 (-11) (-100) 145 (-48) (-71) 4 1 (fun x=>by
     rw[zlq x nn0 (pow_ne_zero 20 hn),
        zln x (mul_ne_zero (pow_ne_zero 24 wd) (pow_ne_zero 18 gd)) (mul_ne_zero (pow_ne_zero 6 gl0) (mul_ne_zero (pow_ne_zero 24 td) (pow_ne_zero 16 k0))),
        zln x (pow_ne_zero 24 wd) (pow_ne_zero 18 gd),
        zln x (pow_ne_zero 6 gl0) (mul_ne_zero (pow_ne_zero 24 td) (pow_ne_zero 16 k0)),
        zln x (pow_ne_zero 24 td) (pow_ne_zero 16 k0),
        zlp x wd,
        zlp x gd,
        zlp x gl0,
        zlp x td,
        zlp x k0,
        zlp x hn]
     norm_num only[Nat.cast_ofNat]
     linarith only[(rows x).2]) (by decide)
   rw[ufz nn0 (pow_ne_zero 20 hn),
        uc8 (mul_ne_zero (pow_ne_zero 24 wd) (pow_ne_zero 18 gd)) (mul_ne_zero (pow_ne_zero 6 gl0) (mul_ne_zero (pow_ne_zero 24 td) (pow_ne_zero 16 k0))),
        uc8 (pow_ne_zero 24 wd) (pow_ne_zero 18 gd),
        uc8 (pow_ne_zero 6 gl0) (mul_ne_zero (pow_ne_zero 24 td) (pow_ne_zero 16 k0)),
        uc8 (pow_ne_zero 24 td) (pow_ne_zero 16 k0),
        udA wd,
        udA gd,
        udA gl0,
        udA td,
        udA k0,
        udA hn] at sum
   norm_num only[Nat.cast_ofNat] at sum
   linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,fs,mm,tc,v1]
  have nn0:=(mul_ne_zero (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 7 gd)) (mul_ne_zero (pow_ne_zero 3 gl0) (pow_ne_zero 8 k0)))
  have sum:=d.abSum77 D ad cap _ (div_ne_zero nn0 (pow_ne_zero 8 hn)) 1 4 0 29 1 (-29) 38 (-8) (-27) (-1) 1 (fun x=>by
    rw[zlq x nn0 (pow_ne_zero 8 hn),
       zln x (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 7 gd)) (mul_ne_zero (pow_ne_zero 3 gl0) (pow_ne_zero 8 k0)),
       zln x (pow_ne_zero 4 wd) (pow_ne_zero 7 gd),
       zln x (pow_ne_zero 3 gl0) (pow_ne_zero 8 k0),
       zlp x wd,
       zlp x gd,
       zlp x gl0,
       zlp x k0,
       zlp x hn]
    norm_num only[Nat.cast_ofNat]
    linarith only[(rows x).1]) (by decide)
  rw[ufz nn0 (pow_ne_zero 8 hn),
       uc8 (mul_ne_zero (pow_ne_zero 4 wd) (pow_ne_zero 7 gd)) (mul_ne_zero (pow_ne_zero 3 gl0) (pow_ne_zero 8 k0)),
       uc8 (pow_ne_zero 4 wd) (pow_ne_zero 7 gd),
       uc8 (pow_ne_zero 3 gl0) (pow_ne_zero 8 k0),
       udA wd,
       udA gd,
       udA gl0,
       udA k0,
       udA hn] at sum
  norm_num only[Nat.cast_ofNat] at sum
  rcases v2 with v2|v2
  ·left;linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,fs,mm,v2]
  right;left;linarith only[sum,bh,gh,lh,ws,gs,same,dw,dg,fs,mm,v2]
set_option maxHeartbeats 12500000 in
theorem closerFinish80 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P))
    {W B:E} (fr:rationalDerivative (d.R*d.P)=0)
    (wn:W≠0) (wd:rationalDerivative W≠0) (bn:B≠0)
    (dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (de:rationalDerivative (H*B)*W=rationalDerivative W*B*H+d.o*d.V^2/(d.R*d.P)*rationalDerivative H)
    (hw':W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
    (bs:B^2=d.o*d.V*d.P^3/d.R^5)
    (be:W*B=H+d.o*d.V^2/(d.R*d.P))
    (hb:rationalDerivative (H*B)=0) :
    CloserGuard80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε
      (More80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε ∨ QPrice80 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε):=by
 intro same big dom lower capY small yy
 rcases d.closerSplit80 D ad cap sites credits extra po kd qd fl gl nn norm t ε nd dn an cn on hn cc oo eq dh nc upper cv
   fr wn wd bn dw hw de hw' bs be hb same big dom lower capY small (by linarith only[yy]) with
   pay|⟨X0,L0,g0,U,F,fn,gw,df,xn,ln,gn,un,xs,ls,wx,gs,ew,dg,gd,gu,ud,uu'⟩
 ·exact .inl pay
 right
 have xx:X0^2=d.k*d.R/d.P:=by rw[xs];unfold P;field_simp [d.kn,d.tn]
 have ws:2*spatialDegree W=spatialDegree d.k+spatialDegree d.R-spatialDegree d.P:=ew.trans same.symm
 have gz:2*spatialDegree g0=spatialDegree W:=by linarith only[ew,dg]
 by_cases ng:rationalDerivative (g0*L0)=0
 ·left
  exact d.glClose80 D ad cap sites credits extra po kd qd fl gl nn norm t ε nd dn an cn on hn cc oo eq dh nc upper cv
    fr wn wd bn xn ln gn gd wx xx ls gs bs ws gz gu ng dw hw be de hb un ud uu' fn gw df
 right
 obtain ⟨V0,vs⟩:=(uh9 _).mp ud
 have vn:V0≠0:=fun e=>un (by rw[vs,e,zero_pow (by decide)])
 have dl:=congrArg spatialDegree ls
 rw[udA ln,ufz (mul_ne_zero d.rn (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at dl
 norm_num only[Nat.cast_ofNat] at dl
 have cs:=d.upperV80 norm nn xs ln wx gn dg gd fn gw wd uu' vn vs.symm dw (by linarith only[nd])
   (by linarith only[ew]) yy (by linarith only[small,dl]) (by linarith only[df,capY])
 have rows (x:L):=d.closerSiteB80 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
   qd fr dn an cn on hn wn bn cc oo eq hw dh wd bs be de (cv x) hb gn gs hw' gd un uu' vn vs.symm xn ln xx ls wx ng
 by_cases dx:rationalDerivative (g0*V0)=0
 case neg =>
  left
  unfold More80
  dsimp only
  rcases cs.1 dx with y|y
  ·left
   have sum:=d.abSum77 D ad cap _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 wd) gd) (pow_ne_zero 2 dx)) (-1) 0 0 16 1 (-14) 42 (-4) (-26) 1 2 (fun x=>by
    rw[zln x (mul_ne_zero (pow_ne_zero _ wd) gd) (pow_ne_zero _ dx),zln x (pow_ne_zero _ wd) gd,zlp x wd,zlp x dx]
    norm_num only [Nat.cast_ofNat]
    linarith only[((rows x).1 dx).1]) (by decide)
   rw[uc8 (mul_ne_zero (pow_ne_zero _ wd) gd) (pow_ne_zero _ dx),uc8 (pow_ne_zero _ wd) gd,udA wd,udA dx] at sum
   have yy':=Int.ediv_mul_le (t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T) (by decide : (8:ℤ)≠0)
   norm_num only [Nat.cast_ofNat] at sum
   linarith only[sum,dw,gu,dg,y,yy']
  right;left
  have sum:=d.abSum77 D ad cap _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wd) gd) dx) 0 0 0 11 (-1) (-8) 21 0 (-17) 0 1 (fun x=>by
   rw[zln x (mul_ne_zero (pow_ne_zero _ wd) gd) dx,zln x (pow_ne_zero _ wd) gd,zlp x wd]
   norm_num only [Nat.cast_ofNat]
   linarith only[((rows x).1 dx).2]) (by decide)
  rw[uc8 (mul_ne_zero (pow_ne_zero _ wd) gd) dx,uc8 (pow_ne_zero _ wd) gd,udA wd] at sum
  norm_num only [Nat.cast_ofNat] at sum
  linarith only[sum,dw,gu,dg,y]
 obtain ⟨T0,ts⟩:=(uh9 _).mp dx
 have tn:T0≠0:=fun e=>mul_ne_zero gn vn (by rw[ts,e,zero_pow (by decide)])
 have db:=congrArg spatialDegree bs
 rw[udA bn,ufz (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
    uc8 (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),uc8 d.onz d.vn,udA d.pn,udA d.rn] at db
 have hh:=congrArg spatialDegree gs
 rw[udA gn,ufz hn bn] at hh
 norm_num only [Nat.cast_ofNat] at db hh
 have dn' :=ujh _ ng
 rw[uc8 gn ln] at dn'
 by_cases td:rationalDerivative T0=0
 ·left
  unfold More80
  dsimp only
  right;right;left
  have sum:=d.abSum77 D ad cap _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 24 wd) (pow_ne_zero 4 hn)) gd) (pow_ne_zero 2 ng)) (-3) (-2) 0 47 (-8) (-31) 96 (-2) (-74) 3 1 (fun x=>by
   rw[zln x (mul_ne_zero (mul_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) gd) (pow_ne_zero _ ng),
     zln x (mul_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) gd,zln x (pow_ne_zero _ wd) (pow_ne_zero _ hn),zlp x wd,zlp x hn,zlp x ng]
   norm_num only [Nat.cast_ofNat]
   linarith only[((rows x).2 T0 tn ts.symm).1 td]) (by decide)
  rw[uc8 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) gd) (pow_ne_zero _ ng),
    uc8 (mul_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) gd,uc8 (pow_ne_zero _ wd) (pow_ne_zero _ hn),udA wd,udA hn,udA ng] at sum
  norm_num only [Nat.cast_ofNat] at sum
  linarith only[sum,dw,gu,dg,db,hh,dn',dl]
 rcases cs.2 T0 tn ts.symm td with tc|tc
 ·right
  exact d.qClose80 D ad cap sites credits extra po kd qd fl gl nn norm t ε nd dn an cn on hn cc oo eq dh nc upper cv
    fr wn wd bn xn ln gn gd wx xx ls gs bs ws gz gu ng dw hw be de hb un ud uu' fn gw df xs same
    (by linarith only[yy]) small (by linarith only[capY,df]) (by linarith only[big,df]) vn vs.symm tn ts.symm td tc
 left
 unfold More80
 dsimp only
 right;right;right
 have sum:=d.abSum77 D ad cap _ (mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 8 wd) (pow_ne_zero 2 hn)) (pow_ne_zero 3 gd)) (mul_ne_zero ng (pow_ne_zero 8 td))) (-1) 1 0 26 (-5) (-20) 38 (-8) (-20) 1 1 (fun x=>by
  rw[zln x (mul_ne_zero (div_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) (pow_ne_zero _ gd)) (mul_ne_zero ng (pow_ne_zero _ td)),
    zln x (div_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) (pow_ne_zero _ gd),zlq x (pow_ne_zero _ wd) (pow_ne_zero _ hn),zln x ng (pow_ne_zero _ td),zlp x wd,zlp x hn,zlp x gd,zlp x td]
  norm_num only [Nat.cast_ofNat]
  linarith only[((rows x).2 T0 tn ts.symm).2 td]) (by decide)
 rw[uc8 (mul_ne_zero (div_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) (pow_ne_zero _ gd)) (mul_ne_zero ng (pow_ne_zero _ td)),
   uc8 (div_ne_zero (pow_ne_zero _ wd) (pow_ne_zero _ hn)) (pow_ne_zero _ gd),ufz (pow_ne_zero _ wd) (pow_ne_zero _ hn),uc8 ng (pow_ne_zero _ td),udA wd,udA hn,udA gd,udA td] at sum
 norm_num only [Nat.cast_ofNat] at sum
 linarith only[sum,dw,gu,dg,db,hh,dn',dl,df,tc]

set_option maxHeartbeats 4700000 in
theorem eJoin78 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
    (sites:∀x:L,Site d x (uem D x) (ucY D x))
    (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
    (fl:rationalDerivative (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {N:E} (nn:N≠0) (norm:N/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (nd:spatialDegree N≤t+4194300+4*ε)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O) (dh:rationalDerivative H≠0)
    (nc:2*spatialDegree C≤2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R)
    (upper:2*spatialDegree (rationalDerivative H)+4*spatialDegree d.R≤4*spatialDegree d.P+(t+spatialDegree d.o))
    (cv:∀x:L,∃w:ℤ,2*w=2*atX x C+2*atX x d.P-atX x d.V ∧
        (w-w%2≤atX x (rationalDerivative H)+atX x d.R+atX x d.P ∨
        2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)≤atX x (rationalDerivative H)+atX x d.R+atX x d.P)) :
    ExtraE78 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k)
      (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε:=by
 unfold ExtraE78
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 obtain ⟨W,hw,hw'⟩:=zRoot77 d kd qd fr gl
 by_cases ne:2*spatialDegree d.V=spatialDegree d.k+2*spatialDegree d.P
 ·exact .inl ne
 right
 have wn:W≠0:=by
  intro hz
  rw[hz,zero_pow (by decide : 2≠0)] at hw'
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=
   add_right_cancel (hw'.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have b:=congrArg spatialDegree h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,uc8 d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at b
  clear * - b ne;omega
 have row (x:L):=d.contactSite78 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x) qd fr dn an
    cn on hn wn cc oo eq hw dh (cv x)
 by_cases wd:rationalDerivative W=0
 ·left
  have vd:rationalDerivative d.V=0:=by
   rw[V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ];ring
  obtain ⟨B,bn,db,bs,de⟩:=d.contactBeta78 cc oo eq hw wn wd fr vd dh
  have s:=d.abSum77 D ad cap _ db 0 0 0 (-1) 1 2 7 0 (-2) 0 1 (fun x=>by
   have o:=congrArg (atX x) bs
   rw[zlp x bn,zlq x (mul_ne_zero (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn)) (pow_ne_zero _ d.rn),
      zln x (mul_ne_zero d.onz d.vn) (pow_ne_zero _ d.pn),zln x d.onz d.vn,zlp x d.pn,zlp x d.rn] at o
   norm_num only[Nat.cast_ofNat] at o
   have q:=congrArg (atX x) de
   rw[zln x wn db,add_comm] at q
   have u:=(row x).1 _ _ (even70 x wn wd) o (zls x bn db) q
   linarith only[u]) (by decide)
  have e:=congrArg spatialDegree de
  rw[uc8 wn db] at e
  have z:=d.contactDeg78 hw' wn ne
  linarith only [upper,s,e,z]
 right
 have sn:=mul_ne_zero dh (pow_ne_zero 3 wd)
 have s:=d.abSum77 D ad cap _ sn 0 0 0 6 1 (-3) 25 (-2) (-17) 0 1 (fun x=>by
  have u:=((row x).2 _ (zls x wn wd)).1
  rw[zln x dh (pow_ne_zero _ wd),zlp x wd,show ((3:ℕ):ℤ)=3 by rfl]
  linarith only[u]) (by decide)
 rw[uc8 dh (pow_ne_zero _ wd),udA wd] at s
 rw[show ((3:ℕ):ℤ)=3 by rfl] at s
 rcases d.contactTop78 fl norm nn hw' wd with b|b|b
 ·left
  refine ⟨by linarith only[s,nd,b,upper],?_⟩
  obtain ⟨B,bn,bs,be,de⟩:=d.contactHB79 cc oo eq hw wn fr
  have bill79 (x:L):=d.contactHBSite79 x (sites x) (disjoint75 D x) (credits x) (extra x) (po x)
    qd fr dn an cn on hn wn bn cc oo eq hw dh wd bs be de (cv x)
  have dw:8*spatialDegree (rationalDerivative W)≤t+4*ε-spatialDegree d.a-2097156-4*spatialDegree d.T:=by
   linarith only[nd,b]
  unfold HBPrice79
  by_cases hb:rationalDerivative (H*B)=0
  ·right;right
   refine ⟨?_,d.closerFinish80 D ad cap sites credits extra po kd qd fl gl nn norm t ε nd dn an cn on hn cc oo eq dh nc upper cv fr wn wd bn dw hw de hw' bs be hb⟩
   have wp:=mul_ne_zero wd hn
   have zz:=d.abSum77 D ad cap _ wp (-1) (-1) 0 5 0 (-3) 24 (-4) (-11) 1 2 (fun x=>by
    rw[zln x wd hn]
    linarith only[(bill79 x).1 hb]) (by decide)
   rw[uc8 wd hn] at zz
   have oe:=congrArg spatialDegree oo
   rw[udA on,show ((2:ℕ):ℤ)=2 by rfl] at oe
   have ce:=congrArg spatialDegree eq
   rw[uc8 hn d.pn,uc8 cn on] at ce
   linarith only[zz,dw,nc,oe,ce]
  have zn:=d.abSum77 D ad cap _ hb 0 (-1) 0 0 (-1) 3 7 0 (-8) 0 1 (fun x=>by
    linarith only[(bill79 x).2 hb]) (by decide)
  have lw:=d.contactDeg78 hw' wn ne
  rcases d.contactHBLimit79 cn on hn wn bn oo eq nc bs de dh wd hb with ha|hb2
  ·left;linarith only[ha,zn,dw,lw]
  ·right;left;linarith only[hb2,zn,upper,lw]
 ·right;left;linarith only[s,b,upper]
 ·right;right;linarith only[s,b,upper]

end Data

def Limit75 (a o k u r T b l i j z t ε:ℤ):Prop:=
 let p:=k+T
 let v:=k+u
 LowEnd75 a o k p v r l i j z T t ε ∨
 ((2*k-4*r≤2*(t+o) ∧ b≤2*t ∧ 7+2*o≤2*t) →
   (-5*v-28*l+4*i+20*j+2*r≤2*p+t+o ∧ ¬ CGate75 a o p v r l i j (t+o) (Data.ExtraZ77 a o k p v r l i j z t) (Data.ExtraE78 a o k p v r l i j z T t ε)))

namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i≤3)
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd

set_option maxHeartbeats 3200000
theorem limit75
    (po:∀x:L,atX x d.a+2*atX x d.R< -1 →
      atX x d.Q-atX x d.a-2*atX x d.R≤4*atX x d.o+4*atX x d.R+7)
    {b H:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
    (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H≤t+4194300+4*ε) (ad:d.a=planeMap (D.gj 2)):
    Limit75 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
     (spatialDegree d.R) (spatialDegree d.T) (spatialDegree b) ((D.n0+D.n1:ℕ):ℤ)
     D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree t ε:=by
 unfold Limit75
 dsimp only
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un
 rw[←dp,←dv]
 by_cases np:rationalDerivative (d.a*d.P)=0
 ·exact .inl (d.low75 D sites cap credits extra kd qd fl gl gd hn norm t ε hd ad np)
 right
 rintro ⟨h1,h2,h3⟩
 have up (h:rationalDerivative (d.a*d.P)≠0):
     2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R≤2*spatialDegree d.P+(t+spatialDegree d.o):=by
  have H1:=d.apUpper75 bg bn gl qd gd kd fl h
  clear * - h1 h2 h3 H1
  omega
 have lo:=d.apLow75 D sites cap credits extra kd qd fl gl gd
 refine ⟨by linarith only [lo np,up np],?_⟩
 intro gt
 apply np
 apply Cflat75 d D sites cap credits (fun x=>(extra x).1.1) kd qd fl gl (t+spatialDegree d.o)
   (d.zJoin77 D ad cap sites credits extra kd qd fl gl bg bn h2 po)
   (d.eJoin78 D ad cap sites credits extra po kd qd fl gl hn norm t ε hd)
 ·simpa only [Nat.cast_add] using gt
 ·exact up
 ·exact lo
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

theorem uCZr {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i≤3) (Rn:R≠0)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  Bound ((D.gj 2).natDegree) (spatialDegree (rationalOdd (udN D)))
    (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
    (spatialDegree R) (spatialDegree T) (D.n0+D.n1) D.n1 (spatialDegree (udN D)) (uby.denominator (D.gj 2)).natDegree D.n3
    (((D.W_F:ℤ)-5242874)+4*max 0 (spatialDegree (planeValue s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*spatialDegree T) ∧
    (FlatGate75 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (spatialDegree (udG p q r))
       (spatialDegree T) ((D.n0+D.n1:ℕ):ℤ) (max 0 (spatialDegree (planeValue s)-wY)) (uby.denominator (D.gj 2)).natDegree →
     Limit75 (D.gj 2).natDegree (spatialDegree (rationalOdd (udN D)))
      (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
      (spatialDegree R) (spatialDegree T) (spatialDegree (udN D))
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
      ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY))):=by
 have bn:D.gj 1≠0:=fun z=> p0 (uAVd s z)
 have bN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let a:=planeMap (D.gj 2)
 let o:=rationalOdd (udN D)
 let lam:=planeMap (C (Ndom.coeff 1))
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.ucc
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qd':rationalDerivative Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:rationalDerivative o=0:=by
  change rationalDerivative (Q*o)=0 at prod
  rw[ugO,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=u4w s p q r p2 q2 r2 R T norm
 have kd':rationalDerivative k=0:=by
  change rationalDerivative k=umN D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:rationalDerivative u=0:=by
  rw[rel,ufR,ugO,ugO,od,qd',
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=> uiZ x _,ld,
  rel,utn s p q r p2 q2 r2 R T norm,od⟩
 have vd:rationalDerivative d.V=0:=by
  change rationalDerivative (k*u)=0
  rw[ugO,kd',ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=u0r s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(planeMap (C γ)^2)^2=lam:=by
  unfold lam
  rw[←γ4,map_pow,map_pow];ring
 have sites (x:L):Data.Site d x (uem D x) (ucY D x) ∧
    (uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤Data.atX x d.k ∧ 4-3*ucY D x≤Data.atX x d.P ∧
     4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R))):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=en70 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (en70 an) (pow_ne_zero _ (mul_ne_zero nn (en70 Rn))),
    ord_pow x (mul_ne_zero nn (en70 Rn)),ord_mul x nn (en70 Rn),uiZ]
   simp
  have fj:2*max 0 (-J)≤A-A%2+2*l:=uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v0: -4*l≤Zk+max 0 (-J)+U:=(uAis s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x≤Zk+3*l:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  have lo:l=0∨l=1:=by unfold l ucY;split<;>simp
  have io:i=0∨i=1:=by unfold i uem;split<;>simp
  have il:i≤l:=(u0v D x).2
  have ha:0≤A:=by unfold A a;rw[ucj];positivity
  have hq:0≤ord x (ext Q):=by unfold Q;rw[ucj];positivity
  have th:0≤uk3 D x:=by unfold uk3;split<;>omega
  have ek:Zk%2=0:=even70 x kn kd'
  have one (h:i=1):1≤2*Zk+2*U+8+A ∧ (A=1→ Zk+U= -4→ Zk= -2):=by
   have l1:l=1:=by clear * - il h lo;omega
   exact uAvF s p0 p q r qn p2 q2 r2 x l1 h R T norm cap (by change 2*max 0 (-J)≤A+2;clear * - fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have tr1:uk3 D x=1:=if_pos tr
    have trb:4≤Zk+max 0 (-J)+U:=uAsC s p0 bn p q r qn p2 q2 r2 cap primitive x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l≤Zk;clear * - t0 tr1;omega
    ·rw[d.atP];change 4-3*l≤Zk+ord x (ext T);clear * - t0 tr1;omega
    ·rw[d.atV];change 4≤Zk+U+max 0 (-(A+2*B));clear * - ja trb;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(uBAL bn On od x).1,(uBAL bn On od x).2,ek,even70 x d.vn vd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l≤Zk;clear * - lo ek t0 th;omega
  ·rw[d.atP];change -3*l≤Zk+ord x (ext T);clear * - t0 th;omega
  ·rw[d.atV];change i≤2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear * - i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3≤Zk+(-J)+U:=uA9j s p0 p q r qn p2 q2 r2 x l1 jp
     clear * - i0 l1 h fj;omega
    clear * - i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   clear * - h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l≤Zk+U+max 0 (-(A+2*B));clear * - ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact uDG4 (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2 a1 v4)
  ·have deriv:rationalDerivative (ext (planeMap (D.gj 2*D.gj 1)))=(ext Q)^2:=by
    rw[uh8,ufU,←q2,map_pow,map_pow]
   have qq:=ugV x (en70 (nz _ (mul_ne_zero D.ucc bn))) (deriv.symm ▸ pow_ne_zero 2 (en70 qN))
   rw[deriv,ord_pow x (en70 qN),map_mul,map_mul,ord_mul x (en70 an) (en70 (nz _ bn)),ucj x (D.gj 1)] at qq
   change A-A%2≤2*ord x (ext Q)
   unfold A
   clear * - qq
   omega
  ·intro h
   rw[d.atV]
   change A+2*B< -1→A+2*B-2≤Zk+U
   have hi:Zk+U< -4→ -2≤Zk+U+max 0 (-J):=(strong75 s p0 p q r qn p2 q2 r2 R T norm x).2 h
   rw[ja] at hi
   clear * - hi
   omega
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue s)
 have mn:M≠0:=Mn
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) an mn Tn mDn mU norm).1
 have h:=uA9p s HN
 change spatialDegree H≤ ((D.W_F:ℤ)-5242874)+4194300+4*max 0 (spatialDegree (planeValue s)-wY) at h
 let X₀:=(d.R/d.T)^4+M
 have he:H = (a*M^3*d.T^4)*X₀:=by
  have e:= (div_eq_iff an).mp norm
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at e
  unfold X₀
  rw[e,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.tn
  calc
   _ = a*M^3*(d.R^4+M*d.T^4) := by ring
   _ = a*M^3*(d.R^4/d.T^4*d.T^4+M*d.T^4) := by rw[div_mul_cancel₀ _ tt]
   _ = _ := by ring
 have xn:X₀≠0:=by intro z;apply HN;rw[he,z,mul_zero]
 have e:=congrArg spatialDegree he
 have aa:spatialDegree a=((D.gj 2).natDegree:ℤ):=spatialDegree_algebraMap _
 have mm:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 rw[uc8 (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn)) xn,
  uc8 (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn),uc8 an (pow_ne_zero 3 mn),udA mn,udA d.tn,aa,mm] at e
 have top:spatialDegree X₀≤((D.W_F:ℤ)-5242874)+4*max 0 (spatialDegree (planeValue s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*spatialDegree T:=by
  change spatialDegree H=(((D.gj 2).natDegree:ℤ)+3*2097152+4*spatialDegree T)+spatialDegree X₀ at e
  clear * - h e
  omega
 have ht:=d.uCMF D rfl (fun x=>(sites x).1) cap (fun x=>(sites x).2) (uAit q q2) bN gl kd' vd qd' xn top
 change Bound (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 refine ⟨ht,?_⟩
 intro g
 have fl:rationalDerivative (d.R*d.T)=0:=by
  apply flat75 d D (fun x=> (sites x).1) rfl kd' norm HN
  rw[Data.P,uc8 d.kn d.tn]
  change 4*(spatialDegree (udG p q r)+spatialDegree T+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree (planeMap (D.gj 2)))+
    max (spatialDegree H-spatialDegree (planeMap (D.gj 2))-6291456) (7+4*spatialDegree T)<4*((uby.denominator (D.gj 2)).natDegree:ℤ)
  rw[spatialDegree_algebraMap]
  unfold FlatGate75 at g
  clear * - g h
  omega
 have extra (x:L):Data.Strong75 (Data.atX x d.a) (Data.atX x d.k) (Data.atX x d.V) (Data.atX x d.R)
       (Data.atX x d.Q) (uem D x) (ucY D x):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=en70 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (en70 an) (pow_ne_zero _ (mul_ne_zero nn (en70 Rn))),
    ord_pow x (mul_ne_zero nn (en70 Rn)),ord_mul x nn (en70 Rn),uiZ]
   simp
  have hi:=strong75 s p0 p q r qn p2 q2 r2 R T norm x
  unfold Data.Strong75
  dsimp only
  rw[d.atV]
  change ((2*max 0 (-(A+2*B))≤Zk+4 ∧ max 0 (-(A+2*B))≤1+ord x (ext Q)) ∧
    (uem D x=1→Zk+U< -4→ -2≤Zk+U+max 0 (-(A+2*B))) ∧
    (ucY D x=1→0<max 0 (-(A+2*B))→ -3≤Zk+U+max 0 (-(A+2*B))))
  rw[←ja]
  refine ⟨hi.1,hi.2,?_⟩
  intro lo lt
  have jn:J<0:=by clear * - lt;omega
  have ge: -3≤Zk+ -J+U:=uA9j s p0 p q r qn p2 q2 r2 x lo jn
  clear * - ge
  omega
 have lim:=d.limit75 D (fun x=>(sites x).1) cap (fun x=>(sites x).2) extra kd' qd' fl gl (uhJ _)
    (polarContact78 s bn p q qn p2 q2 On qd R T Rn norm)
    (uAit q q2) bN HN norm ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY)) h rfl
 change Limit75 (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ _ at lim
 rw[spatialDegree_algebraMap] at lim
 exact lim

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
