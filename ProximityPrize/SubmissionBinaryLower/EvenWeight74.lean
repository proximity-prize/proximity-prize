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
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}

local notation "∂" => rationalDerivative
/-- Order of the derivative of the first bmp times its denominator. -/
noncomputable def ur9 (A:CQ s p q R T):EL:=
 ∂ (ext (ji A.G)*ext (ji A.lU.den))

private lemma dij (x:L) {v:EL} (b:v≠0) (a:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact(uq2 x b (by omega)).1 a

private lemma lO9 (A:CQ s p q R T) (x:L):
 0<ord x (ext (ji A.G))->ord x (ext (ji A.lU.den))=0:=by
  intro d
  let b:=algebraMap K L
  have e:IsCoprime A.G A.lU.den:=by
   obtain⟨u,v,h⟩:=A.lU.coprime
   let a:=C A.gamma⁻¹
   have c:a*C A.gamma=1:=by rw[show a=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine⟨u*a,v-u*a*A.nu,?_⟩
   unfold CQ.G aDT
   calc
    _=u*(a*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
    _=_:=by rw[c,mul_one,h]
  rw[LD] at d ⊢
  have j:(A.G.map b).eval x=0:=by
   by_contra k
   rw[rootMultiplicity_eq_zero k,Nat.cast_zero] at d
   exact lt_irrefl _ d
  have f:(A.lU.den.map b).eval x≠0:=by
   intro g
   obtain⟨u,v,h⟩:=e.map (Polynomial.mapRingHom b)
   have H:=congrArg (eval x) h
   change (u*A.G.map b+v*A.lU.den.map b).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,j,g,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero f,Nat.cast_zero]

lemma fwN (data:A.OR B r) (J e:K[X])
 (b:A.tA B=J^(2^5)) (a:B.den=e^(2^5)):
 ∂ (ext (A.arz B)*ext (ji A.lU.den))=ext (ji B.den)*ur9 A:=by
 have d:∂ (ext (ji (A.tA B)))=0:=by
  rw[b,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have c:∂ (ext (ji B.den))=0:=by
  rw[a,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have f:ext (A.arz B)*ext (ji A.lU.den)=
   ext (ji B.den)*(ext (ji A.G)*ext (ji A.lU.den))+
    ext (ji (A.tA B))*(ext (ji A.lU.den))^2:=by
  rw[data.aIC,map_add,map_mul,map_mul];ring
 rw[f,ufR,TA,c,zero_mul,zero_add,
  TA (ext (ji (A.tA B))),d,uhJ,zero_mul,mul_zero,
  zero_add,add_zero]
 rfl

lemma mfv (data:A.OR B r) (J e:K[X])
 (a:A.tA B=J^(2^5)) (b:B.den=e^(2^5)) (g:∂ (rho data)=0):
 ∂ (ext (apk data))=ext (ji (A.tA B))*
    (ext (ji B.den)*ur9 A)/(ext (A.arz B))^2:=by
 have f:∂ (ext (ji (A.tA B)))=0:=by
  rw[a,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have d:=congrArg rationalDerivative (uwA data)
 rw[ufR,g,←map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at d
 have c:∂ (ext (apk data))=∂ (ext (aQ5 A B)):=
   (eq_neg_of_add_eq_zero_left d.symm).trans (CharTwo.neg_eq _)
 rw[c,aQ5,map_div₀,map_mul,uv7 _ _ (agx data.aOH),
    TA,f,zero_mul,zero_add,←fwN data J e a b,TA]
 ring

lemma fys (data:A.OR B r) (qn:q≠0) (J e:K[X])
 (v:A.tA B=J^(2^5)) (k:B.den=e^(2^5)) (dr:∂ (rho data)=0) (x:L)
 {I:oY} {m:ℤ} (y:aaH I (data.Em x m)):
 let n:=data.Em x m
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let t:=2*n.terminalDenominator+n.finalSource
 let b:=n.crossPolynomial
 let g:=n.secondNumerator
 let l:=ord x (ur9 A)
 (ur9 A=0->(a-w-t)%2=0/\(t-n.firstCoefficient)%4=0) ∧
 (ur9 A≠0->0<=l/\l%2=0/\a+g-w-n.firstCoefficient<=l+1/\(0<g->b-b%2<=l)):=by
 intro n a w t b g l
 have i:∂ (ext (ji B.den))=0:=by
  rw[k,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have T:=u39 data
 have D:=agf B.abU
 have C:=agx data.aOH
 have O:=agf data.secondG_ne
 have j:=agf A.lU.abU
 have dz:n.secondDenominator%2=0:=dij x D i
 have U:ord x (ext (apk data))=n.secondDenominator+a+2*g-w-t:=by
  have o:ord x (ext (apk data))=n.secondDenominator+a+2*(g-3*n.terminalDenominator)+
    n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=y.V_eq
  have V:n.resultantDirection=n.determinant+n.firstDirection-g:=y.S_eq
  have S:n.determinant=2*n.determinantRoot:=y.det_eq
  dsimp only[t,w]
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at V
  dsimp only[g] at *
  clear*-o vv V S
  omega
 have d:=fwN data J e v k
 have s:=mfv data J e v k dr
 have W:t=n.firstCoefficient+2*b:=by
  have sf:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=y.second_factor
  have S:n.terminalDenominator=n.secondCoefficient+b:=y.D_eq
  unfold t;omega
 have fd:0<=n.firstDenominator:=y.first_denominator_nonneg
 constructor
 ·intro z
  rw[z,mul_zero] at d
  rw[z,mul_zero,mul_zero,zero_div] at s
  have M:=dij x T s
  have c:=dij x (mul_ne_zero C j) d
  rw[sC x C j] at c
  change (b+n.firstDenominator)%2=0 at c
  have F:n.firstDenominator%2=0:=by
   have ge:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
   have H:ji A.G≠0:=fun p=>adZ qn (by rw[ge,p,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   have f:=dij x (mul_ne_zero (agx H) j) z
   rw[sC x (agx H) j] at f
   change (n.firstNumerator+n.firstDenominator)%2=0 at f
   have fc:0<n.firstNumerator->n.firstDenominator=0:=lO9 A x
   have Q:0<=n.firstNumerator:=y.first_numerator_nonneg
   clear*-fc Q f
   omega
  clear*-F c dz M U W
  omega
 intro p
 have u:l%2=0:=dij x p (uhJ _)
 have Q:0<=l:=by
  unfold l ur9
  rw[←map_mul,←map_mul,uh8,ufU,LD]
  exact Int.natCast_nonneg _
 refine⟨Q,u,?_,?_⟩
 ·have P:∂ (ext (apk data))≠0:=by
   rw[s];exact div_ne_zero (mul_ne_zero O (mul_ne_zero D p)) (pow_ne_zero 2 C)
  have h:=ugV x T P
  rw[s,Xq x (mul_ne_zero O (mul_ne_zero D p)) (pow_ne_zero 2 C),
    sC x O (mul_ne_zero D p),sC x D p,tI x C,U] at h
  change n.secondDenominator+a+2*g-w-t-(n.secondDenominator+a+2*g-w-t)%2≤
    g+(n.secondDenominator+l)-(↑(2:ℕ):ℤ)*b at h
  clear*-W h
  omega
 intro R
 have P:∂ (ext (A.arz B)*ext (ji A.lU.den))≠0:=by
  rw[d];exact mul_ne_zero D p
 have h:=ugV x (mul_ne_zero C j) P
 rw[d,sC x C j,sC x D p] at h
 change b+n.firstDenominator-(b+n.firstDenominator)%2<=n.secondDenominator+l at h
 have N:g=0\/n.secondDenominator=0:=y.coprime_second
 clear*-R N h fd u
 omega
lemma fyt (data:A.OR B r) (a:aeF A r) (J e:K[X])
 (j:A.tA B=J^(2^5)) (h:B.den=e^(2^5))
 (c:Finset L) (g:HQ (ur9 A)⊆c) (o:ur9 A≠0):
 2*(∑x∈c,ord x (ur9 A))≤
   jO A.P-jO B.next+2*(A.lU.den.natDegree:ℤ)-2*B.den.natDegree-2:=by
 rw[Fh _ _ g]
 have f:=fwN data J e j h
 have k:=data.aOH
 have n:=adZ A.lU.abU
 have l:=adZ B.abU
 have m:∂ (ext (A.arz B)*ext (ji A.lU.den))≠0:=by
  rw[f]
  exact mul_ne_zero (agx l) o
 have b:=ujh _ m
 rw[f,EU (agx l) o,uec _ _ l,
   EU (agx k) (agx n),uec _ _ k,
   uec _ _ n,spatialDegree_algebraMap,spatialDegree_algebraMap] at b
 have d:= (utx data a.bn a.qn a.q2 a.width).2.2.2.2
 rw[uec _ _ data.abU,CQ.aeo,EU B.next_ne k] at d
 omega

end
structure aEO (i b v k r e w a c j G f:ℤ):Prop where
 base:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1∧ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0\/(v=1/\a=1/\w+4<=2*k/\1<=r)
 ords:0<=G/\G%32=0/\c=G-32*((G/32)%2)/\(k-r+w)%16=0
 fst: -i<=f/\f<=r/\a-i-1<=2*f/\f%2=e/\(r-f)%2=0
 branches:(G=0/\j=0/\2*w-2*i<=a/\(i=0\/e=0)/\w<=r+i/\(e=0\/w<r)/\(0<=w ∨ -w<=k) ∧
   (v=0\/(e=0/\2<=r/\w<=0/\(0<=w\/1-w<=k)))) ∨
   (32<=G/\j=e/\i+v<=e/\(w<=r+i\/(r+i<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))

