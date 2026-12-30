import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private def LB73 (x:L)(u:EL)(j:ℤ) : Prop:=u=0 \/ j<=ord x u
private lemma uAUc {x:L} {u v:EL} {j:ℤ}(a:LB73 x u j)(b:LB73 x v j):LB73 x (u+v) j:=by rcases a with rfl|ha;{rwa[zero_add]};rcases b with rfl|hb;{rw[add_zero];exact .inr ha};by_cases c:u=0;{rw[c,zero_add];exact .inr hb};by_cases d:v=0;{rw[d,add_zero];exact .inr ha};by_cases e:u+v=0;{exact .inl e};exact .inr ((le_min ha hb).trans (ulG x c d e))
private lemma uDzB (x:L) {a b c p q r k:EL}(h:a≠0)(g:b≠0)(f:q≠0)(l:k≠0)(c0:LB73 x c 0)(ao:ord x a=0)(bm:0<=ord x b)(w:a*r^2+b*p^2+c*q^2=0)(o:p^2+q*r=k^2)(lo:ord x k<ord x q)(ac:(ord x q-ord x k)%2=1):2<=ord x b:=by
 by_contra! small
 have t:a*r^2+b*q*r+c*q^2=b*k^2:=by
  linear_combination w + b*o - (b*p^2)*CharTwo.two_eq_zero (R:=EL)
 have bk:ord x (b*k^2)=ord x b+2*ord x k:=by rw[ord_mul x g (pow_ne_zero 2 l),ord_pow x l];simp
 have aa:=mul_ne_zero g (pow_ne_zero 2 l)
 have s (j:ℤ) (j0:j<=2*ord x q):LB73 x (c*q^2) j:=by
  by_cases i:c=0
  .left;rw[i,zero_mul]
  right
  rw[ord_mul x i (pow_ne_zero 2 f),ord_pow x f,Nat.cast_ofNat];have:=c0.resolve_left i;omega
 have m (hr:r=0 \/ ord x k<ord x r):False:=by
  have y:LB73 x (a*r^2+b*q*r) (2*ord x k+2):=by
   by_cases d:r=0
   .left;simp[d]
   have:=hr.resolve_left d;apply uAUc
   .right;rw[ord_mul x h (pow_ne_zero 2 d),ord_pow x d,Nat.cast_ofNat];omega
   right;rw[ord_mul x (mul_ne_zero g f) d,ord_mul x g f];omega
  have u:=uAUc y (s _ (by omega))
  rw[t] at u;have:=u.resolve_left aa;omega
 have d:r≠0:=fun e=>m (.inl e)
 have n:q*r=(p+k)^2:=by
  rw[add_pow_char _ _ 2];linear_combination o - (p^2)*CharTwo.two_eq_zero (R:=EL)
 have nn:p+k≠0:=by intro e;apply mul_ne_zero f d;rw[n,e];simp
 have eq:=congrArg (ord x) n;rw[ord_mul x f d,ord_pow x nn,Nat.cast_ofNat] at eq
 have lt:ord x r<ord x k:=by
  have:=not_or.mp (show ¬(r=0\/ord x k<ord x r) from m);omega
 have ab:LB73 x (b*q*r) (2*ord x r+1):=by
  right;rw[ord_mul x (mul_ne_zero g f) d,ord_mul x g f];omega
 have hk:LB73 x (b*k^2) (2*ord x r+1):=.inr (by omega)
 have u:=uAUc (uAUc ab (s _ (by omega))) hk
 have z:b*q*r+c*q^2+b*k^2=a*r^2:=by
  linear_combination -t + (b*q*r+c*q^2)*CharTwo.two_eq_zero (R:=EL)
 rw[z] at u;have v:=u.resolve_left (mul_ne_zero h (pow_ne_zero 2 d));rw[ord_mul x h (pow_ne_zero 2 d),ord_pow x d,Nat.cast_ofNat] at v;omega
lemma uBAY (data:A.TerminalData B r)(b:NativeInputs A r)(x:L)(f:ord x (ext (planeMap Ndom))=0)(g:ord x (ext (planeMap (D.gj 2)))=0)(l:ord x (ext A.terminalK)<ord x (ext (planeMap q)))(k:(ord x (ext (planeMap q))-ord x (ext A.terminalK))%2=1):
  2<=ord x (ext (planeMap (D.gj 1))):=by
 have i:D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[b.r2,b.p2,b.q2,derivative_mul,derivative_mul,derivative_mul];linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have d:=congrArg (fun a=>ext (planeMap a)) i
 simp only[map_add,map_mul,map_pow,map_zero] at d;have c:Ndom≠0:=by intro y;have h:=ucP.udu;rw[y,natDegree_zero] at h;omega
 have det:=data.det;unfold udG at det;have eq:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (plane_ne c))).mp det);rw[<-mul_pow] at eq;simp only[map_add,map_mul,map_pow] at eq;have j:=mul_ne_zero (extend_ne data.root_ne) (extN5 c)
 have e:ord x (ext A.terminalK*ext (planeMap Ndom))=ord x (ext A.terminalK):=by
  rw[ord_mul x (extend_ne data.root_ne) (extN5 c),f,add_zero]
 refine uDzB x (extN5 D.ucc) (extN5 b.bn) (extN5 b.qn) j ?_ g ?_ d eq
    (by rwa[e]) (by rwa[e])
 .right;rw[ucj];exact Int.natCast_nonneg _
 rw[ucj];exact Int.natCast_nonneg _
lemma uAcm (data:A.TerminalData B r)(c:NativeInputs A r)(x:L)
 {b:TerminalSiteKind} {m:ℤ}(f:TerminalSiteAt D x b)(a:TerminalPointRows b (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 n.secondNumerator=8 -> 2*n.terminalDenominator+n.finalSource=6 ->
 n.secondNumerator-n.firstDirection=10 -> n.determinantRoot=5 -> b.lowAllowance=0 ->
 n.leading=0 -> n.finalSource=0 -> 3<=n.middle:=by
 intro n hg hr _ hw hi ha he
 have g:b.isNode=0:=by
  by_contra h
  have h1:b.isNode=1:=by cases b <;> first | rfl | exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=a.originY1 h1;rw[hg,if_pos (by decide)] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=a.second_factor;have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=a.D_eq;have j: -b.lowAllowance<=n.firstCoefficient:=a.uiX;have l:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial:=a.cross_low;have o:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=a.cross_upper_first;have p:0<=n.firstDenominator:=a.first_denominator_nonneg;have k:n.secondNumerator=0\/n.secondDenominator=0:=a.coprime_second;have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=a.wronskian;have i:n.wronskianOrder=6:=by omega
 have om:=f.site_values.1.trans g;have mm:=uBAY data c x om ha
 have s:2<=n.middle:=by
  change ord x (ext (planeMap q))=6 at i;change ord x (ext A.terminalK)=5 at hw;specialize mm (by omega) (by omega)
  change 2<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom));omega
 have e:n.leading+n.middle=2*n.firstCoefficient+n.initialSource:=a.first_factor;have y:n.initialSource=0 \/ n.initialSource=1:=a.first_source_simple;omega
end
