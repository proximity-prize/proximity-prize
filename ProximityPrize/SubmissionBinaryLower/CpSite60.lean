import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz₂ (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop {D:KerD45Data} {s:KerD45Syzygy D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):
 IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(inv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem reduced54 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw[extended_polynomial_order,extended_polynomial_order]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem site64 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m π₀:ℤ,ord x (ext (planeMap Ndom))=e∧
    (e=1→squarePolarAllowance D x=0→ ord x (ext (planeMap (D.gj 2)))=1→
      ∀ j:ℤ,ord x (ext (planeMap (D.gj 1)))-e=4*j→2*j<m→m≤1)∧
    (e=1→squarePolarAllowance D x=0→∀ j:ℤ,ord x (ext A.layer.next)=2*j→
      m≤ord x (ext (planeMap (D.gj 2)))∨2*m≤ord x (ext (planeMap (D.gj 1)))-e)∧Cell c (ord x (ext A.layer.next)) (ord x (ext (planeMap A.G)))
    (ord x (ext (planeMap (D.gj 2)))) (ord x (ext (planeMap (D.gj 1)))-e)
    (ord x (ext (planeMap A.Y))) m
    (ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)
    (ord x (ext A.Q)) (-ord x (ext (nativeShiftedQuotient s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (planeMap q)))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.secondPhi B)))) π₀
    (ord x (ext (planeMap B.den))) (squarePolarAllowance D x) e (orderOneCredit D x)
    (alphaThreeCredit D x) (ord x (ext (planeMap A.layer.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,pole66,pair72,boost⟩:=native_alpha_companion_order_rows66 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=one_allowance6430 D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0≤ord x (ext (planeMap A.G)):=by rw[extended_polynomial_order]; positivity
 have par:(-ord x (ext (nativeShiftedQuotient s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z => qn ((IsFractionRing.injective K[X] E) (by
   have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0≤alphaThreeCredit D x:=by unfold alphaThreeCredit; split<;>decide
 have te:ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
   3*squarePolarAllowance D x≥0:=by
  have low:=native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
   ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
  clear * - low
  omega
 have g1:0≤ord x (ext (planeMap (A.secondG B))):=by rw[extended_polynomial_order];positivity
 have h1:alphaThreeCredit D x+squarePolarAllowance D x≤1:=by
  unfold squarePolarAllowance
  split
  ·rename_i low
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
   have l:=(Finset.mem_filter.mp hj).2
   rw[alphaThreeCredit_at D j x hx.symm,if_neg (by omega)]
   decide
  ·unfold alphaThreeCredit;split<;>decide
 have he:alphaThreeCredit D x≤e:=by
  rw[←me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  ·rw[square_polar_order_locator x n]
   unfold alphaThreeCredit;split<;>decide
  rw[square_polar_order_locator_exterior x n,alphaThreeCredit_exterior D x n]
 refine ⟨e,m,piBound,me,pole66,pair72,⟨data,bs,g0,g1,node,par,le_max_left _ _,boost,h0,h1,he,
  te,right41,one_regular39 A qn r p2 q2 r2 Rn x,sharp,sharper,
  by rw[extended_polynomial_order];positivity,
  reduced54 x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.layer.den_ne (cop A),?_,?_,?_⟩⟩
 ·intro k
  have Pzero:=h.same.mp k
  obtain ⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.cross_zero_proportional B Pzero
  have uN:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un))
  have u0:ord x (ext (planeMap (C u)))=0:=extended_constant_order x u
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (alphaY_separable A.layer.coprime).ne_zero)
  have gEq:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw[Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have yEq:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have phiEq:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
  have rel : -ord x (ext (nativeShiftedQuotient s q r)) ≤
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear * - uord phiEq; omega
  refine ⟨gEq,yEq,rel,?_,by intro hp;clear * - phiEq uord hp;omega,?_⟩
  ·intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.wronskian
   have pol:=data.polar_lower
   apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;>
    clear * - g0 i0 m0 a3 h1 z1 rel f so wr pol<;>omega
  rw[hd,map_mul,map_mul,ord_mul x uN ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne)),u0,zero_add]
 ·intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.same.mpr z))
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
   intro z
   have aux:=congrArg ext cross
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
   have h:=congrArg ext cross
   simp only[map_mul,map_pow] at h
   rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
   rfl
  have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw[extended_polynomial_order]; positivity
  have nn:=A.cross_order_nonnegative bn x Pn
  have f0:=(A.factor_orders bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
  have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
   have low:0≤squarePolarAllowance D x∧squarePolarAllowance D x≤1:=by
    unfold squarePolarAllowance;split<;>omega
   clear * - fact f0 nn src pe low
   omega
  have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear * - order pos;omega
  exact ⟨pd,ps,pe,pay Pn⟩
 rw[sub_add_cancel];exact h.atSite x

theorem site {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m π₀:ℤ,Cell c (ord x (ext A.layer.next)) (ord x (ext (planeMap A.G)))
    (ord x (ext (planeMap (D.gj 2)))) (ord x (ext (planeMap (D.gj 1)))-e)
    (ord x (ext (planeMap A.Y))) m
    (ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)
    (ord x (ext A.Q)) (-ord x (ext (nativeShiftedQuotient s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (planeMap q)))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.secondPhi B)))) π₀
    (ord x (ext (planeMap B.den))) (squarePolarAllowance D x) e (orderOneCredit D x)
    (alphaThreeCredit D x) (ord x (ext (planeMap A.layer.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,k,_,_,_,pr⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x h
 exact ⟨e,m,k,pr⟩
