import ProximityPrize.SubmissionBinaryLower.TZHFirst70
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option linter.all false
set_option Elab.async false
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
def TOrd47 (x:F) (a:E) (d:ℤ):Prop:=a≠0 → d≤ ord x a
namespace TOrd47
variable {x:F} {a b v:FractionRing F[X]} {m n:ℤ}
theorem mk {d:ℤ} (h:a=0∨d≤ ord x a):TOrd47 x a d :=
 fun hn=>h.resolve_left hn
theorem ws (h:TOrd47 x a m):a=0∨m≤ ord x a:=or_iff_not_imp_left.mpr h
theorem here (x:F) (a:E):TOrd47 x a (ord x a):=fun _=>le_rfl
theorem we (h:TOrd47 x a m) (l:n≤ m):TOrd47 x a n:=fun hn=>l.trans (h hn)
theorem mul (ha:TOrd47 x a m) (hb:TOrd47 x b n):TOrd47 x (a*b) (m+n):=by
 intro hn
 obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
 rw[ord_mul x an bn]
 exact add_le_add (ha an) (hb bn)
theorem add (ha:TOrd47 x a m) (hb:TOrd47 x b n):TOrd47 x (a+b) (min m n) :=
 fun hn=>general_ord_add_lower x hn ha.ws hb.ws
theorem pow (h:TOrd47 x a m) (i:ℕ) (z:i≠0:=by decide):TOrd47 x (a^i) (i*m):=by
 intro hn
 have an:a≠0:=by intro az;rw[az,zero_pow z] at hn;exact hn rfl
 rw[ord_pow x an]
 exact mul_le_mul_of_nonneg_left (h an) (by positivity)
theorem root (h:TOrd47 x a m) (e:rationalDerivative a=b^2):TOrd47 x b (m/2) :=
 mk (terminal_wronskian_order_bound x e _ h.ws)
theorem quotient (h:TOrd47 x a m) (bn:b≠0):TOrd47 x (a/b) (m-ord x b):=by
 intro hn
 have an:a≠0:=by intro z; rw[z,zero_div] at hn;exact hn rfl
 rw[ord_div x an bn]
 have :=h an; omega
theorem numerator (h:TOrd47 x (a^2*v) n) (ha:TOrd47 x a m)
  {r:ℤ} (d:0≤ r) (pr:0< r → v≠0∧ord x v= -r) (ar:n≤2*m) :
  TOrd47 x a ((r+n+1)/2):=by
 intro an
 rcases eq_or_lt_of_le d with z|p
 ·have :=ha an
  omega
 obtain ⟨vn,ov⟩:=pr p
 have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
 rw[ord_mul x (pow_ne_zero _ an) vn,ord_pow x an,ov] at e
 omega
end TOrd47
end
section
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
section
structure TWr47 (x:F) (a b c p q r: E) (d B m:ℤ):Prop where
 p0:TOrd47 x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2≤ ord x q
 r0:TOrd47 x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:TOrd47 x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)≤2*ord x q
 r1:TOrd47 x r ((ord x b+max (d%2) B)/2)
theorem twr47 (x:F) {a b c p q r v m₂ m₁ m₀: E} (qn:q≠0)
  {d B m:ℤ} (dp:1≤ d) (b0:0≤ B) (b1:B≤1)
  (fa:4*d+d%2≤ ord x a) (fb:2*d+d%2≤ ord x b) (fc:TOrd47 x c (max (d%2) B))
  (f₂:TOrd47 x m₂ (3*d+d%2)) (f₁:TOrd47 x m₁ (d+d%2)) (f₀:TOrd47 x m₀ 0)
  (m0:0≤ m) (mv:0< m → v≠0∧ord x v= -m)
  (pd:rationalDerivative (a*c)=p^2) (qd:rationalDerivative (a*b)=q^2)
  (rd:rationalDerivative (b*c)=r^2)
  (pv:p^2*v=a*m₀+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*m₀+c*m₁) :
  TWr47 x a b c p q r d B m:=by
 have oa:=TOrd47.here x a
 have ob:=TOrd47.here x b
 have ap:=(oa.mul fc).root pd
 have aq:=((oa.mul ob).root qd) qn
 have ar:=(ob.mul fc).root rd
 have ha:=oa.we fa
 have hb:=ob.we fb
 have ep:TOrd47 x (p^2*v) (3*d+d%2+max (d%2) B):=by
  rw[pv]
  exact ((ha.mul f₀).add (fc.mul f₂)).we (by omega)
 have eq:TOrd47 x (q^2*v) (5*d+2*(d%2)):=by
  rw[qv]
  exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
 have er:TOrd47 x (r^2*v) (d+d%2+max (d%2) B):=by
  rw[rv]
  exact ((hb.mul f₀).add (fc.mul f₁)).we (by omega)
 have a0:TOrd47 x p (2*d+d%2):=ap.we (by omega)
 have q0:3*d+d%2≤ ord x q:=by omega
 have b2:TOrd47 x r (d+d%2):=ar.we (by omega)
 have cp:=ep.numerator a0 m0 mv (by omega)
 have cq:=eq.numerator ((TOrd47.here x q).we q0) m0 mv (by omega) qn
 have cr:=er.numerator b2 m0 mv (by omega)
 refine ⟨?_,q0,?_,ap,by omega,ar⟩
 ·intro hn
  have :=cp hn
  exact max_le (a0 hn) (by omega)
 ·intro hn
  have :=cr hn
  exact max_le (b2 hn) (by omega)
theorem TWr47.det {x:F} {a b c p q r M k: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B≤1) :
  4*d+2*(d%2)≤ ord x k+2*ord x M∧m+3*d+d%2+B≤ ord x k+2*ord x M ∧
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)≤ ord x k+2*ord x M:=by
 have f (u:ℤ) (pc:p≠0 → u≤2*ord x p) (rc:r≠0 → u≤ ord x q+ord x r) :
   u≤ ord x k+2*ord x M:=by
  have :=terminal_determinant_order_lower x qn Mn kn eq u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p0 hn;omega
 ·intro hn;have :=h.r0 hn;omega
 ·intro hn;have :=h.p1 hn;omega
 ·intro hn;have :=h.r1 hn;omega
end
section
theorem TWr47.shift {x:F} {a b c p q r M v U: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
  (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
  (vo:TOrd47 x v (-m)) :
  -ord x U≤ max (-d-d%2) (2*m-ord x q)+2*ord x M:=by
 have z:=((h.r0.add ((TOrd47.here x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
 rw[←eq,ord_pow x Mn] at z
 have :=z Un
 omega
private theorem odd_scaled_quotient (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0∨v≤ ord x p) :
  rationalOdd (a*p/q)=0∨(ord x a+v-ord x q)/2≤ ord x (rationalOdd (a*p/q)):=by
 apply alpha_odd_order_regular
 by_cases pz:p=0
 ·exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz; omega)
private theorem odd_contact (x:F) (u:E) (h:ℤ)
  (reg:rationalDerivative u=0∨2*h≤ ord x (rationalDerivative u)) :
  rationalOdd u=0∨h≤ ord x (rationalOdd u):=by
 by_cases z:rationalOdd u=0
 ·exact Or.inl z
 have dn:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h≤ ord x ((rationalOdd u)^2) at e
 rw[ord_pow x z] at e
 change 2*h≤2*ord x (rationalOdd u) at e
 exact Or.inr (by omega)
theorem TWr47.middle {x:F} {a b c p q r g R M gamma P v: E} {d B m:ℤ}
  (h:TWr47 x a b c p q r d B m)
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (bD:TOrd47 x (rationalDerivative (b*v)) (d+d%2)) :
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)≤ ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 have left:=odd_contact x (b*v) ((d+1)/2) (bD.we (by omega)).ws
 have right:=odd_scaled_quotient x bn qn (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)≤_ from by omega)).ws
 have sum:term=rationalOdd (b*v)+rationalOdd (b*p/q):=by
  have bb:rationalOdd (b*v)=rationalOdd (b*p/q)+term:=bEq
  rw[bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:=general_ord_add_lower x (sum ▸ termN) left right
 rw[←sum] at z
 unfold term at z
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add] at z
 omega
end
section
theorem t_slope47 (x:F) {a b c v M gamma Y₁ U H g R: E}
  (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:Y₁≠0)
  (Un:U≠0) (gn:g≠0)
  (slope:H=gamma^4*a*M^3*Y₁*U^4)
  (form:H=a*v^4+b*v^2+c) (re:R=g*U)
  {m k:ℤ} (vo:TOrd47 x v (-m)) (co:TOrd47 x c k) :
  4*(ord x g-ord x R)≤ord x Y₁ +
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)):=by
 have hn:H≠0:=slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
 have f:=(((TOrd47.here x a).mul (vo.pow 4)).add
  ((TOrd47.here x b).mul (vo.pow 2))).add co
 rw[←form] at f
 have l:=f hn
 rw[slope,ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
  (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
  ord_mul x (pow_ne_zero 4 γn) an,ord_pow x γn,ord_pow x Mn,ord_pow x Un,γ0] at l
 rw[re,ord_mul x gn Un]
 omega
end
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
structure TInput47 (D:KerD45Data) (t:K[X]):Prop where
 tn:t≠0
 charges:t^3∣Mi D 2∧t∣Mi D 1∧∃A B:K[X],D.gj 2=t^4*A∧D.gj 1=t^2*B∧t∣t.derivative*A ∧
  t∣t.derivative*B∧t∣t.derivative*D.gj 0
 clear:∀i,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0
namespace TInput47
variable {t:K[X]} (f:TInput47 D t)
theorem at_node {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  TOrd47 x (ext (planeMap (D.gj 0))) 1:=by
 rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
 have tx: t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain ⟨_,_,a,b,ea,eb,_⟩:=f.charges
 have h:=native_shifted_slope_contact (D:=D) i
 rw[hi,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only[IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide:(4:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
 intro ne
 have nn:D.gj 0≠0:=by intro z; rw[z,map_zero,map_zero] at ne; exact ne rfl
 have one:=(rootMultiplicity_pos nn).mpr e
 rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
 omega
theorem at_site {x:L} {kind:TerminalSiteKind} (site:TerminalSiteAt D x kind)
  (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
  kind.isNode=kind.lowAllowance∧kind.threeCredit=0 ∧
  ∃ B:ℤ,0≤ B∧B≤ kind.lowAllowance∧(kind=.one → B=1) ∧
   TOrd47 x (ext (planeMap (D.gj 0))) B:=by
 have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2≤ D.k i):False:=by
  rw[xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have c0:TOrd47 x (ext (planeMap (D.gj 0))) 0 :=
  fun _=>by rw[extended_polynomial_order]; positivity
 cases site with
 | high i xi hi _ => exact (nh i xi hi.ge).elim
 | exception i xi ex => exact (nh i xi ex.1.ge).elim
 | three i xi hi => exact (nh i xi (by omega)).elim
 | one i xi hi => exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.at_node hi xi d⟩
 | zero i xi hi => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
 | exterior h => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
end TInput47
end
namespace TInput47
section
theorem nz {u:K[X]} (pn:u≠0):planeMap u≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn
theorem nzL {u:K[X]} (pn:u≠0):ext (planeMap u)≠0 :=
 (_root_.map_ne_zero ext).mpr (nz pn)
theorem nL:ext (planeMap Ndom)≠0:=nzL (fun z=>by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
theorem wrD (D:KerD45Data) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  rationalDerivative (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,
  ←e,map_pow,map_pow]
theorem wrV (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
  ext (planeMap z)^2*ext (planeValue s)=
   ext (planeMap (D.gj i))*ext (planeMap (Mi D j))+
   ext (planeMap (D.gj j))*ext (planeMap (Mi D i)):=by
 have h:=congrArg ext (native_plane_wronskian_product s i j)
 rw[←e] at h
 simpa only [Mi,map_add,map_mul,map_pow] using h
noncomputable def mpole (x:L) (v:EL):ℤ:=max 0 (-ord x v)
theorem mreg (x:L) (v:EL):TOrd47 x v (-mpole x v):=by
 intro vn
 unfold mpole
 omega
theorem mp (x:L) (v:EL) (pos:0< mpole x v):v≠0∧ord x v= -mpole x v:=by
 unfold mpole at pos ⊢
 refine ⟨?_,by omega⟩
 intro z
 rw[z,general_ord_zero] at pos
 omega
theorem wr47 {t:K[X]} (f:TInput47 D t) (s:KerD45Syzygy D) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
  (dp:0< ord x (ext (planeMap t))) (b0:0≤ B) (b1:B≤1)
  (fb:TOrd47 x (ext (planeMap (D.gj 0))) B) :
  let d:=ord x (ext (planeMap t))
  4*d+d%2≤ ord x (ext (planeMap (D.gj 2))) ∧
  2*d+d%2≤ ord x (ext (planeMap (D.gj 1))) ∧
  TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B) ∧
  TOrd47 x (rationalDerivative (ext (planeMap (D.gj 1))*ext (planeValue s))) (d+d%2) ∧
  TWr47 x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
   (ext (planeMap p)) (ext (planeMap q)) (ext (planeMap r)) d B (mpole x (ext (planeValue s))):=by
 intro d
 obtain ⟨fa,fb',fc,fd,fe⟩:=tval47 x f.tn D.g2_ne_zero bn
  (miEven47 D x 2) (miEven47 D x 1) f.charges
 have mul {u:K[X]} {n:ℤ} (h:u=0∨n≤ ord x (ext (planeMap u))):TOrd47 x (ext (planeMap u)) n:=by
  intro hn
  exact h.resolve_left (by intro z;rw[z,map_zero,map_zero] at hn;exact hn rfl)
 have f0:TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
 refine ⟨fa,fb',f0,?_,?_⟩
 ·rw[←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative]
  exact mul fe
 ·exact twr47 x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
   (fun _=>by rw[extended_polynomial_order]; positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
   (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)
end
section
theorem price {t:K[X]} (f:TInput47 D t) (data:A.TerminalData B r) (p0:s.P0≠0)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:TerminalSiteKind)
  (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
  TMove51 0 (2*ord x (ext (planeMap t))) (ord x (ext (planeMap t))) kind (data.pointNumbers x m):=by
 let d:=ord x (ext (planeMap t))
 have dn:0≤ d:=by unfold d; rw[extended_polynomial_order]; positivity
 rcases eq_or_lt_of_le dn with dz|dp
 ·unfold d at dz
  rw[←dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain ⟨low,three,l,l0,li,one,cl⟩:=f.at_site site dp
 have l1:l≤1:=li.trans (by cases kind<;>decide)
 obtain ⟨aa,bb,cc,bd,h⟩:=f.wr47 s bn qn p2 q2 r2 x l dp l0 l1 cl
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let c:=ext (planeMap (D.gj 0))
 let q₀:=ext (planeMap q)
 let p₀:=ext (planeMap p)
 let r₀:=ext (planeMap r)
 let v:=ext (planeValue s)
 let k:=ext (nativeDeterminantValue p q r)
 let M:=ext (planeMap Ndom)
 let γ:=ext (planeMap (C A.gamma))
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let n:=data.pointNumbers x m
 have Mn:M≠0:=nL
 have qn':q₀≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
 have kn':M^2*k=p₀^2+q₀*r₀:=by
  unfold k nativeDeterminantValue
  rw[map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
 have me:ord x M=kind.lowAllowance:=site.site_values.1.trans low
 obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn kn' l1
 have ke:ord x k=2*n.determinantRoot:=pr.det_eq
 have γn:γ≠0:=nzL (C_ne_zero.mpr A.gamma_ne)
 have γz:ord x γ=0:=extended_constant_order x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have gn:ext (planeMap (A.secondG B))≠0:=nzL data.secondG_ne
 have yn:Y₁≠0:=nzL (alphaY_separable B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*Y₁*U^4:=by
  simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have form:H=a*v^4+b*v^2+c:=by
  unfold H
  rw[(mapped_native_contact_forms s).1]
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re:ext R=ext (planeMap (A.secondG B))*U:=by simpa only [U,map_mul] using congrArg ext data.R_eq
 have sp:=t_slope47 x (nzL D.g2_ne_zero) Mn γn γz yn un gn sl form re (mreg x v) cc
 have sh:=(native_shifted_quotient_nonzero s p0 q r q2 r2)
 have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
  simp only[nativeShiftedQuotient,M,v,map_div₀,map_add,map_mul,map_pow]) (mreg x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) eq.symm
 have gne:ext (planeMap A.G)≠0:=by
  have e:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  apply qn'
  unfold q₀
  rw[e,map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have bd':rationalOdd (b*v)=rationalOdd (b*p₀/q₀)+γ*M*ext R/ext (planeMap A.G)*ext A.P:=by
  have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
  rw[mul_div_assoc b p₀ q₀]
  simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,←rationalOdd_extend] using bo
 have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.R_ne)
  ((_root_.map_ne_zero ext).mpr pn) γz bd' bd
 have br:n.middle+kind.lowAllowance=ord x b:=by
  change ord x b-ord x M+kind.lowAllowance=_
  rw[me,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x q₀=n.wronskianOrder:=rfl
 change 4*d+d%2≤ ord x a at aa
 change 2*d+d%2≤ ord x b at bb
 change 4*d+2*(d%2)≤ ord x k+2*ord x M at k0
 change _≤ ord x k+2*ord x M at km ka
 have pt:TPoint47 d kind n l (mpole x v):=by
  refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  ·rw[br]; exact bb
  ·rw[ke,me] at k0;omega
  ·rw[ke,me] at km;exact km
  ·rw[ke,me] at ka;rw[br];exact ka
  ·change 4*(n.secondNumerator-n.firstDirection)≤ n.finalSource+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*mpole x v+3*ord x M)
     (2*mpole x v+n.leading+3*ord x M-ord x b)) at sp
   rw[me,←br,show ∀z:ℤ,z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
    z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
   exact sp
  ·rw[me] at us;exact us
  ·rw[br]
   rw[me] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,mpole x v,pt⟩)
end
end TInput47
end GlobalBridge
end
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfFourthMoveGlobal47

section UnitGroupOfFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace Motion47
section
theorem nm47:Ndom≠0:=by
 intro hn
 have v:=B6407ExteriorNative.locator_degree
 rw[hn,natDegree_zero] at v
 omega
theorem inh (p:K[X]) (h:p≠0):planeMap p≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
noncomputable def omegaM (q:K[X]):K[X]:=(Ndom*q).derivative
noncomputable def jM (a b q:K[X]):K[X]:=((a*b)*(Ndom*q)).derivative
noncomputable def hM (p q r:K[X]):K[X]:=p^2+q*r
theorem omegaM_eq (A:NativeAlphaData s p q R T) :
  planeMap (omegaM q)=(planeMap A.G)^2*A.Q^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 rw[omegaM,←rationalDerivative_algebraMap,map_mul,h,
  show planeMap Ndom*(A.layer.next*(planeMap A.G)^2)=
   (planeMap A.G)^2*(planeMap Ndom*A.layer.next) by ring,
  rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
 rfl
theorem jM_eq (A:NativeAlphaData s p q R T) :
  planeMap (jM (D.gj 2) (D.gj 1) q)=(planeMap Ndom*A.layer.next*planeMap A.G)^2*A.P^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have ab:planeMap (D.gj 2*D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
  unfold nativeBetaCoefficient
  rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (inh _ nm47)]
 have fac:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 rw[jM,←rationalDerivative_algebraMap,map_mul,ab.trans (congrArg (planeMap Ndom * ·) fac),(map_mul planeMap Ndom q).trans (congrArg (planeMap Ndom * ·) h),
  show planeMap Ndom*(A.layer.next^2*planeMap A.Y)*
   (planeMap Ndom*(A.layer.next*(planeMap A.G)^2))=
   (planeMap Ndom*A.layer.next*planeMap A.G)^2*(A.layer.next*planeMap A.Y) by ring,
  rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]
 rfl
theorem hM_eq (data:A.TerminalData B r) :
  planeMap (hM p q r)=(planeMap Ndom)^2*A.terminalK^2:=by
 have h:=data.det
 unfold nativeDeterminantValue at h
 rw[hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ nm47))).mp h,mul_comm]
theorem Gne (A:NativeAlphaData s p q R T) (qn:q≠0):planeMap A.G≠0:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 intro z
 exact inh _ qn (by rw[h,z];ring)
theorem Pnne (data:A.TerminalData B r):A.P≠0:=by
 intro z
 have eq:=A.cross_eq B
 rw[z] at eq
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.cross_ne)) eq.symm
theorem Qnne (data:A.TerminalData B r):A.Q≠0:=by
 have e:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[e]
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.secondG_ne))
theorem factors_ne (data:A.TerminalData B r) (qn:q≠0) :
  hM p q r≠0∧omegaM q≠0∧jM (D.gj 2) (D.gj 1) q≠0:=by
 refine ⟨?_,?_,?_⟩
 ·intro hn
  have e:=hM_eq data
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (inh _ nm47)) (pow_ne_zero 2 data.root_ne) e.symm
 ·intro hn
  have e:=omegaM_eq A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (Gne A qn)) (pow_ne_zero 2 (Qnne data)) e.symm
 ·intro hn
  have e:=jM_eq A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2
   (mul_ne_zero (mul_ne_zero (inh _ nm47) A.layer.next_ne) (Gne A qn)))
   (pow_ne_zero 2 (Pnne data)) e.symm
end
section
noncomputable abbrev ordK (x:L) (p:K[X]):=ord x (ext (planeMap p))
noncomputable abbrev ordE (x:L) (p:E):=ord x (ext p)
theorem lift {a:E} (an:a≠0):ext a≠0:=(_root_.map_ne_zero ext).mpr an
theorem om (x:L) {a b:E} (an:a≠0) (bn:b≠0) :
  ordE x (a*b)=ordE x a+ordE x b:=by
 unfold ordE
 rw[map_mul,ord_mul x (lift an) (lift bn)]
theorem opw (x:L) {a:E} (an:a≠0) (n:ℕ) :
  ordE x (a^n)=(n:ℤ)*ordE x a:=by
 unfold ordE
 rw[map_pow,ord_pow x (lift an)]
theorem km (x:L) {a b:K[X]} (an:a≠0) (bn:b≠0) :
  ordK x (a*b)=ordK x a+ordK x b:=by
 change ordE x _=_
 rw[map_mul,om x (inh _ an) (inh _ bn)]
theorem kpw (x:L) {a:K[X]} (an:a≠0) (n:ℕ) :
  ordK x (a^n)=(n:ℤ)*ordK x a:=by
 change ordE x _=_
 rw[map_pow,opw x (inh _ an)]
structure MoveLoc (D:KerD45Data) (p q r:K[X]) (x:L) (d:ℤ):Prop where
 nm:ordK x Ndom=0
 b:ordK x (D.gj 1)=ordK x (D.gj 2)+2*d
 ql:ordK x q=ordK x (D.gj 2)+d
 hl:ordK x (hM p q r)=2*ordK x (D.gj 2)+4*d
 jl:ordK x (jM (D.gj 2) (D.gj 1) q)=3*(ordK x (D.gj 2)+d)
 wl:ordK x (omegaM q)=ordK x (D.gj 2)+d
theorem MoveLoc.raw (data:A.TerminalData B r) (qn:q≠0)
  {x:L} {d m:ℤ} (w:MoveLoc D p q r x d)
  (pr:TerminalPointRows .exterior (data.pointNumbers x m)) :
  MoveRaw47 d .exterior (data.pointNumbers x m):=by
 obtain ⟨nm,b,ql,hl,jl,wl⟩:=w
 have mg:=Gne A qn
 have nx:=A.layer.next_ne
 have mn:=inh _ nm47
 have cp:=Pnne data
 have cq:=Qnne data
 have nz:=inh _ data.secondG_ne
 have hn:=inh _ (factors_ne data qn).1
 have hD:ordE x (nativeDeterminantValue p q r)=2*ordK x (D.gj 2)+4*d:=by
  have e:nativeDeterminantValue p q r*(planeMap Ndom)^2=planeMap (hM p q r):=by
   rw[data.det,hM_eq data,mul_comm]
  have hn':nativeDeterminantValue p q r≠0:=by
   rw[data.det]
   exact pow_ne_zero _ data.root_ne
  have ee:=congrArg (ordE x) e
  rw[om x hn' (pow_ne_zero _ mn),opw x mn] at ee
  change ordE x (planeMap Ndom)=_ at nm
  change ordE x (planeMap (hM p q r))=_ at hl
  rw[hl,nm] at ee
  simpa using ee
 have e1:=congrArg (ordE x) (jM_eq A)
 rw[om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero mn nx) mg))
   (pow_ne_zero _ cp),opw x (mul_ne_zero (mul_ne_zero mn nx) mg),opw x cp,
  om x (mul_ne_zero mn nx) mg,om x mn nx] at e1
 have e2:=congrArg (ordE x) (omegaM_eq A)
 rw[om x (pow_ne_zero _ mg) (pow_ne_zero _ cq),opw x mg,opw x cq] at e2
 have qq:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[qq,om x B.next_ne (pow_ne_zero _ nz),opw x nz] at e2
 have i1:=pr.first_factor
 have i2:=pr.first_source_simple
 have i3:=pr.second_factor
 have i4:=pr.second_source_simple
 have i5:=pr.wronskian
 change ordK x (D.gj 2)+(ordK x (D.gj 1)-ordK x Ndom)=2*ordE x A.layer.next+ordK x A.Y at i1
 change ordK x A.Y=0∨ordK x A.Y=1 at i2
 change ordE x A.layer.next=2*ordE x B.next+_ at i3
 change ordK x q=ordE x A.layer.next+2*ordE x (planeMap A.G) at i5
 change ordE x (planeMap Ndom)=_ at nm
 change ordE x (planeMap (jM (D.gj 2) (D.gj 1) q))=_ at jl
 change ordE x (planeMap (omegaM q))=_ at wl
 rw[nm,jl] at e1
 rw[wl] at e2
 have nh:ordK x Ndom=0:=nm
 rw[nh] at i1
 refine ⟨rfl,rfl,?_,hD,ql,?_,?_⟩
 ·change ordK x (D.gj 1)-ordK x Ndom=_
  rw[nh,sub_zero]; exact b
 ·change 2*ordE x A.P=ordK x (D.gj 2)+d
  omega
 ·change ordE x (planeMap (A.secondG B))=0
  omega
end
end Motion47
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
section
theorem move_disc_aux47 (A G g U V P Q C D:K[X])
  (gn:g≠0) (gp:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0) :
  V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[derivative_square,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
  zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[←gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
   zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 have norm (X₁ X₂:K[X]) :
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X] => t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X] => t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
theorem move_disc_z47 (z:K) (hz:z∈S) :
  discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
theorem move_disc_transport47 (z y:K) (hz:z∈S) (hy:y∈S) :
  (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y) =
   (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z):=by
 let c:=x q y+x q z
 have gp:p.g*(j.P*c^2)=(p.L*c)^2:=by rw[←mul_assoc,p.lp,mul_pow]
 have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
   f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0:=by
  unfold c
  rw[mul_pow,←pow_mul]
  exact (by convert Reduced.pair_p (p:=p) y z using 1;ring)
 have f0:=move_disc_aux47 _ _ _ _ _ _ _ _ _ p.gn gp e
 rw[p.move_disc_z47 _ hz,p.move_disc_z47 _ hy]
 linear_combination (j.h z)^4*(j.h y)^4*f0
theorem move_prod47 (z:K) (hz:z∈S) :
  f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g):=by
 rw[j.ea _ hz,p.br z hz,xh]
 ring
end
section
theorem move_derive47 {A B C D:K[X]} (f0:(A*B).derivative=0)
  (an:A≠0) (e:A*C=B*D):A*C.derivative=B*D.derivative:=by
 apply mul_left_cancel₀ an
 have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
 rw[derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=A*B),
  f0,zero_mul,zero_add] at t
 convert t using 1<;>ring
theorem move_q47 {z y:K} (hz:z∈S) (hy:y∈S) (m n:K[X])
  (m2:m^2=(f.a z*(f.H*f.b z)).derivative)
  (n2:n^2=(f.a y*(f.H*f.b y)).derivative):p.xh z*n=p.xh y*m:=by
 rw[p.move_prod47 _ hz,derivative_mul,derivative_square,zero_mul,zero_add] at m2
 rw[p.move_prod47 _ hy,derivative_mul,derivative_square,zero_mul,zero_add] at n2
 apply Twin.sq_inj47
 rw[mul_pow,mul_pow,m2,n2]
 ring
theorem move_omega47 {z y:K} (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):p.xh z*omegaM n=p.xh y*omegaM m:=by
 apply move_derive47 flat zn
 linear_combination Ndom*e
theorem move_j47 {z y:K} (hz:z∈S) (hy:y∈S)
  (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m) :
  p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m:=by
 apply move_derive47 _ (pow_ne_zero _ zn)
 ·rw[p.move_prod47 _ hz,p.move_prod47 _ hy]
  linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*Ndom*e
 ·rw[←mul_pow,derivative_pow]
  unfold Pencil.d at flat
  rw[flat,mul_zero]
end
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem kroot47 (x:L₀) {a:K[X]} (an:a≠0) :
  0< ordK x a↔(a.map ι₀).eval x=0:=by
 unfold ordK
 rw[extended_polynomial_order,Int.natCast_pos,rootMultiplicity_pos
  ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr an)]
 rfl
theorem kpos47 (x:L₀) (a:K[X]):0≤ ordK x a:=by
 unfold ordK
 rw[extended_polynomial_order]
 positivity
theorem kcop47 {x:L₀} {a b:K[X]} (an:a≠0) (c:IsCoprime a b) (h:ordK x a≠0) :
  ordK x b=0:=by
 have ha:=(kroot47 x an).mp (lt_of_le_of_ne (kpos47 x a) (Ne.symm h))
 have hb:(b.map ι₀).eval x≠0:=by
  intro hz
  obtain ⟨u,v,e⟩:=c
  have hh:=congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
  simp only[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ha,hz,
   mul_zero,add_zero,Polynomial.map_one,eval_one] at hh
  exact zero_ne_one hh
 have bn:b≠0:=by intro he;rw[he,Polynomial.map_zero,eval_zero] at hb;contradiction
 exact le_antisymm (not_lt.mp (mt (kroot47 x bn).mp hb)) (kpos47 x b)
theorem kout47 {x:L₀} {k:TerminalSiteKind} (h:TerminalSiteAt D x k)
  (n:ordK x Ndom=0):k=.exterior:=by
 have no (i:I) (e:x=ι₀ (BinaryIRSProfile.domain i)):False:=by
  have m:0< ordK x Ndom:=by
   rw[kroot47 x nm47,e,eval_map,eval₂_at_apply,locator_root,map_zero]
  omega
 cases h<;>first | rfl | exact False.elim (no _ (by assumption))
end
section
local notation "L₀" => AlgebraicClosure K
def dj47 (f:Family47 S q) (y:K):=discr (f.a y) (f.H*f.b y) (f.c y)
def uj47 (f:Family47 S q) (y:K) (m:K[X]):=jM (f.a y) (f.H*f.b y) m
def wj47 (p:j.Pencil) (z:K) (m:K[X]):=Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z*omegaM m*uj47 f z m
structure Spec47 (z:K) (m:K[X]):Prop where
 good:p.Good z
 m2:m^2=(f.a z*(f.H*f.b z)).derivative
 mn:m≠0
 dn:dj47 f z≠0
 onz:omegaM m≠0
 jnz:uj47 f z m≠0
variable {p} {z y:K} {m n:K[X]}
theorem dj_square47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w) :
  dj47 f y=hM u v w ^2:=by
 unfold dj47 discr hM
 rw[b.a,b.b,b.c,←h.p2,←h.q2,←h.r2,add_pow_char _ _ 2,mul_pow]
theorem spec47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y):p.Spec47 y v:=by
 obtain ⟨hn,on,jn⟩:=factors_ne data h.qn
 refine ⟨g,by rw[b.a,b.b,h.q2],h.qn,?_,on,?_⟩
 ·rw[dj_square47 b h]
  exact pow_ne_zero _ hn
 ·rw[uj47,b.a,b.b]
  exact jn
theorem Spec47.xhn (s:p.Spec47 z m):p.xh z≠0 :=
 mul_ne_zero (j.hn z s.good.mem) s.good.rn
theorem Spec47.wn (s:p.Spec47 z m):p.wj47 z m≠0 :=
 mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero nm47 j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
  s.onz) s.jnz
theorem Spec47.cap (s:p.Spec47 z m):(p.wj47 z m).natDegree≤40000000:=by
 have ha:=f.ad z s.good.mem
 have hb:=f.bd z s.good.mem
 have hc:=f.cd z s.good.mem
 have hh:=f.hd
 have dh:=f.hu
 have da:=j.ad
 have dg:=p.gd
 have dn47 (a:K[X]):a.derivative.natDegree≤ a.natDegree:=(natDegree_derivative_le _).trans (Nat.sub_le _ _)
 have dm:m.natDegree≤3000000:=by
  have d:=congrArg natDegree s.m2
  rw[natDegree_pow] at d
  have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
  have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
  have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  omega
 have s1:=p.xhd s.good
 have nd:=locator_degree
 have mm (a b:K[X]):(a*b).natDegree≤ a.natDegree+b.natDegree:=natDegree_mul_le
 have s2:=(dn47 (Ndom*m)).trans (mm Ndom m)
 have f1:=mm f.H (f.b z)
 have f2:=mm (f.a z) (f.H*f.b z)
 have s3:=(dn47 ((f.a z*(f.H*f.b z))*(Ndom*m))).trans
   ((mm _ _).trans (Nat.add_le_add (mm _ _) (mm _ _)))
 have d1:=(dn47 (f.a z*f.c z)).trans (mm _ _)
 have d2:=(dn47 (f.a z*(f.H*f.b z))).trans (mm _ _)
 have d3:=(dn47 (f.H*f.b z*f.c z)).trans (mm _ _)
 have d4:(dj47 f z).natDegree≤10000000:=by
  unfold dj47 discr
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·rw[natDegree_pow];omega
  ·exact (mm _ _).trans (by omega)
 unfold wj47
 have k:=mm Ndom j.A
 have k1:=mm (Ndom*j.A) p.g
 have k2:=mm (Ndom*j.A*p.g) f.H
 have k3:=mm (Ndom*j.A*p.g*f.H) (p.xh z)
 have k4:=mm (Ndom*j.A*p.g*f.H*p.xh z) m
 have k5:=mm (Ndom*j.A*p.g*f.H*p.xh z*m) (dj47 f z)
 have k6:=mm (Ndom*j.A*p.g*f.H*p.xh z*m*dj47 f z) (omegaM m)
 apply (mm _ _).trans
 simp only[uj47,omegaM,jM] at *
 omega
end
section
local notation "L₀" => AlgebraicClosure K
variable {p} {z y:K} {m n:K[X]}
theorem Spec47.local47 (s:p.Spec47 z m) (t:p.Spec47 y n)
  (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  (α:L₀) (h:ordK α (p.r y)≠0) :
  ordK α Ndom=0 ∧
  ordK α (f.a y)=ordK α (j.h y) ∧
  ordK α (f.H*f.b y)=ordK α (f.a y)+2*ordK α (p.r y) ∧
  ordK α n=ordK α (f.a y)+ordK α (p.r y) ∧
  ordK α (dj47 f y)=4*ordK α (f.a y)+8*ordK α (p.r y) ∧
  ordK α (uj47 f y n)=3*(ordK α (f.a y)+ordK α (p.r y)) ∧
  ordK α (omegaM n)=ordK α (f.a y)+ordK α (p.r y):=by
 have cop {u:K[X]} (b:IsCoprime (p.r y) u):ordK α u=0:=kcop47 t.good.rn b h
 unfold wj47 at c
 have cj:=cop c.of_mul_right_right
 have c1:=c.of_mul_right_left
 have co:=cop c1.of_mul_right_right
 have c2:=c1.of_mul_right_left
 have cd:=cop c2.of_mul_right_right
 have c3:=c2.of_mul_right_left
 have cm:=cop c3.of_mul_right_right
 have c4:=c3.of_mul_right_left
 have cx:=cop c4.of_mul_right_right
 have c5:=c4.of_mul_right_left
 have ch:=cop c5.of_mul_right_right
 have c6:=c5.of_mul_right_left
 have cg:=cop c6.of_mul_right_right
 have c7:=c6.of_mul_right_left
 have ca:=cop c7.of_mul_right_right
 have cn:=cop c7.of_mul_right_left
 have a:ordK α (f.a y)=ordK α (j.h y):=by
  rw[j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,ca,add_zero]
 have eq:=p.move_q47 s.good.mem t.good.mem m n s.m2 t.m2
 have ea:ordK α (p.xh y)=ordK α (f.a y)+ordK α (p.r y):=by
  rw[xh,km α (j.hn _ t.good.mem) t.good.rn,a]
 refine ⟨cn,a,?_,?_,?_,?_,?_⟩
 ·rw[p.br _ t.good.mem,a,km α f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
    km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
    km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,ch,cg]
  norm_num
 ·have e:=congrArg (ordK α) eq
  rw[km α s.xhn t.mn,km α t.xhn s.mn,cx,ea,cm,zero_add,add_zero] at e
  exact e
 ·have e:=congrArg (ordK α) (p.move_disc_transport47 z y s.good.mem t.good.mem)
  change ordK α (_*_*dj47 f y)=ordK α (_*_*dj47 f z) at e
  have zhn:=j.hn _ s.good.mem
  have yhn:=j.hn _ t.good.mem
  have zr:=s.good.rn
  have yr:=t.good.rn
  rw[km α (mul_ne_zero (pow_ne_zero _ zhn) (pow_ne_zero _ zr)) t.dn,
    km α (mul_ne_zero (pow_ne_zero _ yhn) (pow_ne_zero _ yr)) s.dn,
    km α (pow_ne_zero _ zhn) (pow_ne_zero _ zr),
    km α (pow_ne_zero _ yhn) (pow_ne_zero _ yr),
    kpw α zhn,kpw α yhn,kpw α zr,kpw α yr,cd] at e
  rw[xh,km α zhn zr] at cx
  have :=kpos47 α (j.h z)
  have :=kpos47 α (p.r z)
  omega
 ·have e:=congrArg (ordK α) (p.move_j47 s.good.mem t.good.mem flat s.xhn eq)
  change ordK α (_*uj47 f y n)=ordK α (_*uj47 f z m) at e
  rw[km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
   kpw α s.xhn,kpw α t.xhn,cx,ea,cj] at e
  simpa using e
 ·have e:=congrArg (ordK α) (p.move_omega47 flat s.xhn eq)
  rw[km α s.xhn t.onz,km α t.xhn s.onz,cx,ea,co,zero_add,add_zero] at e
  exact e
end
section
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
theorem Spec47.atMotion {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {α:L₀} (d:ordK α (p.r y)≠0) :
  ordK α (D.gj 2)=ordK α (j.h y)∧MoveLoc D u v w α (ordK α (p.r y)):=by
 obtain ⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.local47 (spec47 b h data g) flat c α d
 rw[b.a] at hl q1 o1
 rw[b.a,b.b] at b1
 rw[uj47,b.a,b.b] at j1
 rw[dj_square47 b h,kpw α (factors_ne data h.qn).1,b.a] at d1
 exact ⟨hl,nm,b1,q1,by omega,j1,o1⟩
theorem Spec47.support47 {u v w:K[X]} {s:KerD45Syzygy D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {T₀ U V:K[X]} (tn:T₀≠0) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (tp:∀ (x:L₀) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
   TerminalPointRows kind (data.pointNumbers x m) → ordK x T₀≠0 →
   TMove51 0 (2*ordK x T₀) (ordK x T₀) kind (data.pointNumbers x m)) :
  TSupport51 data (p.r y) (T₀^2*U) T₀:=by
 intro α k kind site pr
 change TMove51 (ordK α (p.r y)) (ordK α (T₀^2*U)) (ordK α T₀) _ _
 have un:U*V≠0:=hu ▸ j.hn y g.mem
 have uu:=left_ne_zero_of_mul un
 have vn:=right_ne_zero_of_mul un
 rw[km α (pow_ne_zero _ tn) uu,kpw α tn]
 by_cases e:ordK α (p.r y)=0
 ·have u0:ordK α U=0:=by
   obtain ⟨l,hl⟩:=du
   have nv:U*l≠0:=hl ▸ pow_ne_zero 98000 g.rn
   have ee:=congrArg (ordK α) hl
   rw[kpw α g.rn,km α uu (right_ne_zero_of_mul nv),e,mul_zero] at ee
   have :=kpos47 α U
   have :=kpos47 α l
   omega
  rw[e,u0,add_zero]
  by_cases et:ordK α T₀=0
  ·rw[et]
   exact .inl ⟨rfl,mul_zero 2,rfl⟩
  exact tp α k kind site pr et
 obtain ⟨hl,loc⟩:=a.atMotion b h data g flat c e
 have x:=kout47 site loc.nm
 subst kind
 have raw:=loc.raw data h.qn pr
 rw[hu,km α uu vn,kcop47 g.rn cv e,add_zero] at hl
 rw[kcop47 g.rn cp e,mul_zero,zero_add,←hl]
 exact .inr (.inl ⟨rfl,rfl,raw⟩)
end
end Pencil
end LinearJet
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6407ExteriorNative
namespace Motion47
theorem det_cap (h:NativeInputs A r) (data:A.TerminalData B r) (ix sl:ℕ)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F) :
  spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874):=by
 have en:=inh _ nm47
 have detn:=inh _ (factors_ne data h.qn).1
 have e:nativeDeterminantValue p q r=planeMap (hM p q r)/(planeMap Ndom)^2:=by
  simp only[nativeDeterminantValue,hM,map_add,map_pow,map_mul]
 rw[e,spatialDegree_div detn (pow_ne_zero _ en),spatialDegree_pow en,
  spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
 have deg (a b c:K[X]) (e:c^2=(a*b).derivative) :
   2*c.natDegree≤ a.natDegree+b.natDegree-1:=by
  have d:=natDegree_derivative_le (a*b)
  rw[←e,natDegree_pow] at d
  exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
 have hc:=D.natDegree_gj_le 0
 change (D.gj 0).natDegree≤D.W_F+1-1048575 at hc
 have dp:=deg _ _ _ h.p2
 have dq:=deg _ _ _ h.q2
 have dr:=deg _ _ _ h.r2
 have bh:(hM p q r).natDegree ≤ max (2*p.natDegree) (q.natDegree+r.natDegree):=by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
  rw[natDegree_pow]
 push_cast
 omega
end Motion47
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
theorem move_fit47 {s:KerD45Syzygy D} (h:GInput47 s) :
  ∃ (u v w:K[X]) (R T:RatK) (A:NativeAlphaData s u v R T)
   (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
   NativeInputs A w ∧
   1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ) ∧
   1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ) ∧
   ¬CrossObjective6430 D∧A.secondPhi B=0∧
   StableGuard63 (terminalCoordinates A B w) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
   (FitsBare69 (terminalCoordinates A B w) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧ (((Fits60 (terminalCoordinates A B w) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ T60.FastRoute73 A B w) ∧ ¬T60.Bypass69 A B w) ∨ T60.Bypass69 A B w)) ∧Nonempty (A.TerminalData B w):=by
 obtain ⟨u,v,w,R,T,A,B,input,On,gate,short39,tight42,bad,zero,extra65,fit65⟩:=h
 exact ⟨u,v,w,R,T,A,B,input,short39,tight42,bad,zero,extra65,fit65,
  A.native_terminal_data B input.p0 input.bn w input.p2 input.q2 input.r2
   input.Tn zero input.norm input.width⟩
theorem move_reserve47 {s:KerD45Syzygy D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR z s) (h:GInput47 s) (g:p.Good z) :
  ∃ m:K[X],p.Spec47 z m∧p.wj47 z m≠0∧(p.wj47 z m).natDegree≤40000000:=by
 obtain ⟨_,v,_,_,_,_,_,input,_,_,_,_,_,_,⟨data⟩⟩:=move_fit47 h
 have a:=spec47 b input data g
 exact ⟨v,a,a.wn,a.cap⟩
theorem move_core47 {T₀:K[X]} (f0: T₀^4∣D.gj 2) :
  (denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree:=by
 have f1:T₀^4∣(D.gj 2).derivative:=by
  obtain ⟨q0,eq⟩:=f0
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:Twin.core47 (D.gj 2)≠0:=by
  intro ht
  have d:=core_dvd (D.gj 2)
  rw[ht] at d
  exact D.g2_ne_zero (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (core_factor f0 f1) n
 have e:=Twin.deggcd47 _ D.g2_ne_zero
 rw[natDegree_pow] at d
 omega
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6430Wall1R
open B6407Prefix
open B6407NativePlace.Fourth47.Family47
noncomputable def fitsProjective47 (D:KerD45Data) (P Q T:K[X]):Finset I :=
 Finset.univ.filter fun i=> T.eval (BinaryIRSProfile.domain i)≠0 ∧
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)
structure Projective47 (D:KerD45Data) (V:Finset K) (P S:K→ K[X]) (R T U:K[X]) (ix loss:ℕ):Prop where
 rn:R≠0
 tn:T≠0
 un:U≠0
 ur:U∣R^98000
 rt:IsCoprime R T
 rc:IsCoprime R Ndom
 clear:∀ i:I,2≤ D.k i→ T.eval (BinaryIRSProfile.domain i)≠0
 res:R^20*U^9∣D.ResY
 base:∀y∈V,S y≠0∧(S y).natDegree=R.natDegree ∧
  IsCoprime (S y) Ndom∧IsCoprime (S y) (D.gj 2)∧IsCoprime (S y) T∧IsCoprime (S y) R
 deg:∀y∈V,(P y).natDegree≤1048575+R.natDegree+T.natDegree+ix
 graph:∀y∈V,liftC D (P y) (S y*T)=0∧liftH D (P y) (S y*T)≠0 ∧
  ∃M:K[X],liftH D (P y) (S y*T)=R^4*U*M∧IsCoprime M R
 many:∀y∈V,1479061≤(fitsProjective47 D (P y) (S y*T) T).card+loss
 pair:∀y∈V,∀z∈V,y≠z→
  P y*S z+P z*S y≠0∧R∣P y*S z+P z*S y
noncomputable def HeightSlack47 (D:KerD45Data) (ix:ℕ) :=
 min ix (min (D.W_F-((D.gj 2).natDegree+4*ix+5242874))
  (2097152+D.W_F-((D.gj 1).natDegree+2*ix+2+5242874)))
structure ProjectiveBudget47 (D:KerD45Data) (db dt du ix loss:ℕ):Prop where
 size:db+dt+du+ix+loss≤5000
 ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F
 hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F
 ok:330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+13500000*(B6407H16Total.nativeExceptional D:ℤ)+
  7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(db:ℤ)+10000000000*(dt:ℤ)+8400000000*(ix:ℤ)+1100000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
  8100000000*(loss:ℤ)≤5050000000000
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthCloseCost47
