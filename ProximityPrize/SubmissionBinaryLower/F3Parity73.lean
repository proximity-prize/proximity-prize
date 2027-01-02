import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private def b5J(x:L)(u:EL)(j:ℤ):Prop:=u=0\/j<=ord x u
private lemma ege{x:L}{u v:EL}{j:ℤ}(a:b5J x u j)(b:b5J x v j):b5J x (u+v) j:=by
 rcases a with rfl|c
 ·rwa[zero_add]
 rcases b with rfl|d
 ·rw[add_zero];exact .inr c
 by_cases e:u=0
 ·rw[e,zero_add];exact .inr d
 by_cases f:v=0
 ·rw[f,add_zero];exact .inr c
 by_cases g:u+v=0
 ·exact .inl g
 exact .inr ((le_min c d).trans (ulG x e f g))
private lemma m1d(x:L){a b c p q r k:EL}
 (v:a≠0)(o:b≠0)(n:q≠0)(z:k≠0)(G:b5J x c 0)
 (N:ord x a=0)(P:0<=ord x b)
 (f:a*r^2+b*p^2+c*q^2=0)(m:p^2+q*r=k^2)
 (Q:ord x k<ord x q)(M:(ord x q-ord x k)%2=1):2<=ord x b:=by
 by_contra! B
 have D:a*r^2+b*q*r+c*q^2=b*k^2:=by
  linear_combination f+b*m-(b*p^2)*CharTwo.two_eq_zero (R:=EL)
 have O:ord x (b*k^2)=ord x b+2*ord x k:=by rw[sC x o (pow_ne_zero 2 z),tI x z];simp
 have w:=mul_ne_zero o (pow_ne_zero 2 z)
 have C (j:ℤ)(j0:j<=2*ord x q):b5J x (c*q^2) j:=by
  by_cases y:c=0
  ·left;rw[y,zero_mul]
  right
  rw[sC x y (pow_ne_zero 2 n),tI x n,Nat.cast_ofNat]
  have:=G.resolve_left y
  omega
 have h (hr:r=0\/ord x k<ord x r):False:=by
  have s:b5J x (a*r^2+b*q*r) (2*ord x k+2):=by
   by_cases g:r=0
   ·left;simp[g]
   have:=hr.resolve_left g
   apply ege
   ·right;rw[sC x v (pow_ne_zero 2 g),tI x g,Nat.cast_ofNat];omega
   right;rw[sC x (mul_ne_zero o n) g,sC x o n];omega
  have u:=ege s (C _ (by omega))
  rw[D] at u
  have:=u.resolve_left w
  omega
 have g:r≠0:=fun e=>h (.inl e)
 have l:q*r=(p+k)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination m-(p^2)*CharTwo.two_eq_zero (R:=EL)
 have J:p+k≠0:=by intro e;apply mul_ne_zero n g;rw[l,e];simp
 have H:=congrArg (ord x) l
 rw[sC x n g,tI x J,Nat.cast_ofNat] at H
 have S:ord x r<ord x k:=by
  have:=not_or.mp (show ¬(r=0\/ord x k<ord x r) from h)
  omega
 have A:b5J x (b*q*r) (2*ord x r+1):=by
  right;rw[sC x (mul_ne_zero o n) g,sC x o n];omega
 have I:b5J x (b*k^2) (2*ord x r+1):=.inr (by omega)
 have u:=ege (ege A (C _ (by omega))) I
 have t:b*q*r+c*q^2+b*k^2=a*r^2:=by
  linear_combination -D+(b*q*r+c*q^2)*CharTwo.two_eq_zero (R:=EL)
 rw[t] at u
 have d:=u.resolve_left (mul_ne_zero v (pow_ne_zero 2 g))
 rw[sC x v (pow_ne_zero 2 g),tI x g,Nat.cast_ofNat] at d
 omega
lemma hOk(data:A.OR B r)(b:aeF A r)(x:L)
  (c:ord x (ext (ji jF))=0)(d:ord x (ext (ji (D.gj 2)))=0)
  (n:ord x (ext A.adO)<ord x (ext (ji q)))
  (m:(ord x (ext (ji q))-ord x (ext A.adO))%2=1):
  2<=ord x (ext (ji (D.gj 1))):=by
 have k:D.gj 2*r^2+D.gj 1*p^2+D.gj 0*q^2=0:=by
  rw[b.r2,b.p2,b.q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2*D.gj 0*derivative (D.gj 1)+D.gj 1*D.gj 0*derivative (D.gj 2)+D.gj 1*D.gj 2*derivative (D.gj 0))*CharTwo.two_eq_zero (R:=K[X])
 have e:=congrArg (fun a=>ext (ji a)) k
 simp only[map_add,map_mul,map_pow,map_zero] at e
 have g:jF≠0:=by intro y;have h:=Hv.UZ;rw[y,natDegree_zero] at h;omega
 have det:=data.det
 unfold PE at det
 have f:=congrArg ext ((div_eq_iff (pow_ne_zero 2 (adZ g))).mp det)
 rw[<-mul_pow] at f
 simp only[map_add,map_mul,map_pow] at f
 have l:=mul_ne_zero (agx data.root_ne) (agf g)
 have j:ord x (ext A.adO*ext (ji jF))=ord x (ext A.adO):=by
  rw[sC x (agx data.root_ne) (agf g),c,add_zero]
 refine m1d x (agf D.GV) (agf b.bn) (agf b.qn) l ?_ d ?_ e f
   (by rwa[j]) (by rwa[j])
 ·right;rw[LD];exact Int.natCast_nonneg _
 rw[LD];exact Int.natCast_nonneg _
lemma fpH(data:A.OR B r)(c:aeF A r)(x:L)
 {a:oY}{m:ℤ}(f:ax8 D x a)
 (b:aaH a (data.Em x m)):
 let n:=data.Em x m
 n.secondNumerator=8->2*n.terminalDenominator+n.finalSource=6 ->
 n.secondNumerator-n.firstDirection=10->n.determinantRoot=5->a.qW=0 ->
 n.leading=0->n.finalSource=0->3<=n.middle:=by
 intro n o M _ p J l I
 have g:a.isNode=0:=by
  by_contra h
  have k:a.isNode=1:=by cases a<;>first | rfl | exact False.elim (h rfl)
  have u:n.finalSource=if 0<n.secondNumerator then 1 else 0:=b.originY1 k
  rw[o,if_pos (by decide)] at u
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=b.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=b.D_eq
 have v: -a.qW<=n.firstCoefficient:=b.uiX
 have C:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial:=b.cross_low
 have G:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=b.cross_upper_first
 have H:0<=n.firstDenominator:=b.first_denominator_nonneg
 have z:n.secondNumerator=0\/n.secondDenominator=0:=b.coprime_second
 have O:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=b.wronskian
 have j:n.wronskianOrder=6:=by omega
 have w:=f.aiF.1.trans g
 have s:=hOk data c x w l
 have N:2<=n.middle:=by
  change ord x (ext (ji q))=6 at j
  change ord x (ext A.adO)=5 at p
  specialize s (by omega) (by omega)
  change 2<=ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))
  omega
 have e:n.leading+n.middle=2*n.firstCoefficient+n.initialSource:=b.first_factor
 have y:n.initialSource=0\/n.initialSource=1:=b.first_source_simple
 omega
