import ProximityPrize.SubmissionBinaryLower.Local48N
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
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
def score (_route:Case) (k l pole₀ a d _o z i _b P _V:ℤ):ℤ:=
 6*k-2*l-6*pole₀+a+3*d-z+22*i+3*P
def scoreB (route:Case) (k l pole₀ a d o z i b P V:ℤ):ℤ:=
 4*k-l-4*pole₀+a+3*d-o-z+14*i+P

private theorem add54 {o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e P:ℤ}
  (p:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e)
  (g0:0≤ g) (gp:0≤ g₁)
  (te:T+k+3*i≥0) (pd:d≤ P) (ps:0≤ P+d)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
  (par:l%2=j) (sharp:0< g→m+i-e≤ a+2*Q):
  0≤2*k-l-2*z₀+o+8*i+2*P:=by
 have hk:=p.determinant
 have cl:=p.companion
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have ha:=p.leading
 have hy:=p.source
 have hf:=p.factor
 by_cases z:z₀≤0
 ·clear * - hk cl hm mt hi z ps hd hj;omega
 by_cases nr:z₀≤-R
 ·by_cases sm:l≤2*i
  ·have b:=p.polar_lower
   clear * - hh hf hm mt hk hy hd b par pd nr sm hi;omega
  clear * - hk cl hm mt hy hj hd ha hh hf wk pp ps pd hi nr sm
  omega
 have far:z₀≤-g₁-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear * - q nr den;omega
 by_cases sm:l≤2*i
 ·clear * - far gp ps sm te hd hj;omega
 have act:l≤2*m-θ+2*i:=by clear * - sm cl;omega
 have sh:g≤0∨m+i-e≤a+2*Q:=or_iff_not_imp_left.mpr fun h=>sharp (lt_of_not_ge h)
 have hp:=p.second_wronskian
 by_cases active:θ-m<(m+1)/2
 ·have rr:=p.polar active
  have odd:=p.leading_odd
  clear * - far hi ha hh hf wk mt act hy hj hd hp rr odd te sh pp active
  omega
 clear * - far hi hh hf wk act hy hp gp te sh pd ps active g0 ha hi
 omega
/-- The unreduced bound is odd on the second source. Rebate one unit there. -/
private theorem sourceParity53 {k l r a d i P j o:ℤ}
  (gain:0≤4*k-l-4*r+a+d-a%2+14*i+P)
  (pe:(P+d)%2=0) (par:l%2=j) (fact:o=2*d+j):
  0≤4*k-l-4*r+a+3*d-o-a%2+14*i+P:=by
 omega
theorem site {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<482481)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) (x:L):
  let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
  let l:= -ord x (ext (nativeShiftedQuotient s q r))
  let pole₀:=max 0 (-ord x (ext (A.secondPhi B)))
  let i:=squarePolarAllowance D x
  let a:=ord x (ext (planeMap (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.layer.next)
  let b:=orderOneCredit D x
  let g:=ord x (ext (planeMap A.G))
  let θ:=ord x (ext (planeMap q))
  ∀ (t:Case) (v:ℤ),k%2=0 →
   t.point k θ a g (ord x (ext R)) (ord x (ext T)) v →
   0≤score t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v ∧
   0≤scoreB t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v:=by
 obtain ⟨e,m,piBound,data,_,_,sharp41,_,pay,node,boost⟩:=native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw [map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=one_allowance6430 D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0≤ord x (ext (planeMap A.G)):=by rw [extended_polynomial_order];positivity
 have par:(-ord x (ext (nativeShiftedQuotient s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 have cross:=A.cross_eq B
 have Wn:ext (planeMap (A.cross B))≠0:=by
  intro z
  have aux:=congrArg ext cross
  simp only [map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
  have h:=congrArg ext cross
  simp only [map_mul,map_pow] at h
  rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
  rfl
 have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw [extended_polynomial_order];positivity
 have g1:0≤ord x (ext (planeMap (A.secondG B))):=by
  rw [extended_polynomial_order];positivity
 have nn:=A.cross_order_nonnegative bn x Pn
 have f0:=(A.factor_orders bn x).1
 have te:ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
   3*squarePolarAllowance D x≥0:=by
  have low:=native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
   ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
  clear * - low
  omega
 dsimp only
 intro t v ke pt
 have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
 have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
  have low:0≤squarePolarAllowance D x∧squarePolarAllowance D x≤1:=by
   unfold squarePolarAllowance;split<;>omega
  clear * - fact f0 nn src pe low
  omega
 have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear * - order pos;omega
 have gain:=location48 data g0 g1 te pd ps pe (pay Pn) par node sharp41
 have gB:=sourceParity53 gain pe par fact
 have up:=add54 data g0 g1 te pd ps (pay Pn) par sharp41
 refine ⟨?_,gB⟩
 unfold score
 linarith only [gB,up]
