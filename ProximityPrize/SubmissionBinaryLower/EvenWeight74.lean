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
local notation "∂" => xmE
noncomputable def ur9 (A:NativeAlphaData s p q R T):EL:=
 ∂ (ext (planeMap A.G)*ext (planeMap A.layer.den))
private theorem a7 (x:L) {v:EL} (vn:v≠0) (dv:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact (uq2 x vn (by omega)).1 dv
private theorem a8 (A:NativeAlphaData s p q R T) (x:L):
 0<ord x (ext (planeMap A.G))->ord x (ext (planeMap A.layer.den))=0:=by
  intro ha
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G k3u
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]
theorem z6h (data:A.TerminalData B r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)):
 ∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))=ext (planeMap B.den)*ur9 A:=by
 have dg:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have dd:∂ (ext (planeMap B.den))=0:=by
  rw[dPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:ext (A.terminalCross B)*ext (planeMap A.layer.den)=
   ext (planeMap B.den)*(ext (planeMap A.G)*ext (planeMap A.layer.den))+
    ext (planeMap (A.secondG B))*(ext (planeMap A.layer.den))^2:=by
  rw[data.cross_eq,map_add,map_mul,map_mul];ring
 rw[eq,ufR,ugO,dd,zero_mul,zero_add,
  ugO (ext (planeMap (A.secondG B))),dg,uhJ,zero_mul,mul_zero,
  zero_add,add_zero]
 rfl
theorem z6i (data:A.TerminalData B r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) (dr:∂ (rho data)=0):
 ∂ (ext (YKM data))=ext (planeMap (A.secondG B))*
    (ext (planeMap B.den)*ur9 A)/(ext (A.terminalCross B))^2:=by
 have dg:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[gPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:=congrArg xmE (uwA data)
 rw[ufR,dr,←map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at eq
 have val:∂ (ext (YKM data))=∂ (ext (YKQ A B)):=
   (eq_neg_of_add_eq_zero_left eq.symm).trans (CharTwo.neg_eq _)
 rw[val,YKQ,map_div₀,map_mul,uv7 _ _ (extend_ne data.terminalCross_ne),
    ugO,dg,zero_mul,zero_add,←z6h data J e gPow dPow,ugO]
 ring
theorem K4d (data:A.TerminalData B r) (qn:q≠0) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5)) (dr:∂ (rho data)=0) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let t:=2*n.terminalDenominator+n.finalSource
 let C₀:=n.crossPolynomial
 let g:=n.secondNumerator
 let wt:=ord x (ur9 A)
 (ur9 A=0->(a-w-t)%2=0/\(t-n.firstCoefficient)%4=0)/\
 (ur9 A≠0->0<=wt/\wt%2=0/\a+g-w-n.firstCoefficient<=wt+1/\(0<g->C₀-C₀%2<=wt)):=by
 intro n a w t C₀ g wt
 have dd:∂ (ext (planeMap B.den))=0:=by
  rw[dPow,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have hn:=u39 data
 have dn:=kuR B.den_ne
 have cn:=extend_ne data.terminalCross_ne
 have gn:=kuR data.secondG_ne
 have a9:=kuR A.layer.den_ne
 have dz:n.secondDenominator%2=0:=a7 x dn dd
 have oa:ord x (ext (YKM data))=n.secondDenominator+a+2*g-w-t:=by
  have o:ord x (ext (YKM data))=n.secondDenominator+a+2*(g-3*n.terminalDenominator)+
    n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=pr.V_eq
  have ss:n.resultantDirection=n.determinant+n.firstDirection-g:=pr.S_eq
  have de:n.determinant=2*n.determinantRoot:=pr.det_eq
  dsimp only[t,w]
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss
  dsimp only[g] at *
  clear * - o vv ss de
  omega
 have prod:=z6h data J e gPow dPow
 have rel:=z6i data J e gPow dPow dr
 have tf:t=n.firstCoefficient+2*C₀:=by
  have sf:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have de:n.terminalDenominator=n.secondCoefficient+C₀:=pr.D_eq
  unfold t;omega
 have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
 constructor
 ·intro z
  rw[z,mul_zero] at prod
  rw[z,mul_zero,mul_zero,zero_div] at rel
  have lead:=a7 x hn rel
  have c:=a7 x (mul_ne_zero cn a9) prod
  rw[ord_mul x cn a9] at c
  change (C₀+n.firstDenominator)%2=0 at c
  have di:n.firstDenominator%2=0:=by
   have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   have ab:planeMap A.G≠0:=fun nz=>plane_ne qn (by rw[ge,nz,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   have f:=a7 x (mul_ne_zero (extend_ne ab) a9) z
   rw[ord_mul x (extend_ne ab) a9] at f
   change (n.firstNumerator+n.firstDenominator)%2=0 at f
   have fc:0<n.firstNumerator->n.firstDenominator=0:=a8 A x
   have nn:0<=n.firstNumerator:=pr.first_numerator_nonneg
   clear * - fc nn f
   omega
  clear * - di c dz lead oa tf
  omega
 intro nz
 have even:wt%2=0:=a7 x nz (uhJ _)
 have nn:0<=wt:=by
  unfold wt ur9
  rw[←map_mul,←map_mul,uh8,ufU,ucj]
  exact Int.natCast_nonneg _
 refine ⟨nn,even,?_,?_⟩
 ·have nd:∂ (ext (YKM data))≠0:=by
   rw[rel];exact div_ne_zero (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn)
  have h:=ugV x hn nd
  rw[rel,ord_div x (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn),
    ord_mul x gn (mul_ne_zero dn nz),ord_mul x dn nz,ord_pow x cn,oa] at h
  change n.secondDenominator+a+2*g-w-t-(n.secondDenominator+a+2*g-w-t)%2<=
    g+(n.secondDenominator+wt)-(↑(2:ℕ):ℤ)*C₀ at h
  clear * - tf h
  omega
 intro pos
 have nd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[prod];exact mul_ne_zero dn nz
 have h:=ugV x (mul_ne_zero cn a9) nd
 rw[prod,ord_mul x cn a9,ord_mul x dn nz] at h
 change C₀+n.firstDenominator-(C₀+n.firstDenominator)%2<=n.secondDenominator+wt at h
 have cop:g=0\/n.secondDenominator=0:=pr.coprime_second
 clear * - pos cop h fd even
 omega
theorem K4e (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (sites:Finset L) (cover:YKJ (ur9 A)⊆sites) (nz:ur9 A≠0):
 2*(∑x∈sites,ord x (ur9 A))<=
   xdc A.P-xdc B.next+2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2:=by
 rw[ucW _ _ cover]
 have prod:=z6h data J e gPow dPow
 have cn:=data.terminalCross_ne
 have dn:=plane_ne A.layer.den_ne
 have en:=plane_ne B.den_ne
 have nzd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[prod]
  exact mul_ne_zero (extend_ne en) nz
 have b:=ujh _ nzd
 rw[prod,uc8 (extend_ne en) nz,uec _ _ en,
   uc8 (extend_ne cn) (extend_ne dn),uec _ _ cn,
   uec _ _ dn,spatialDegree_algebraMap,spatialDegree_algebraMap] at b
 have d:=(utx data input.bn input.qn input.q2 input.width).2.2.2.2
 rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne cn] at d
 omega
end
structure PointEven74 (i b v k r e w a c j G f:ℤ):Prop where
 base:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0\/(v=1/\a=1/\w+4<=2*k/\1<=r)
 ords:0<=G/\G%32=0/\c=G-32*((G/32)%2)/\(k-r+w)%16=0
 fst: -i<=f/\f<=r/\a-i-1<=2*f/\f%2=e/\(r-f)%2=0
 branches:(G=0/\j=0/\2*w-2*i<=a/\(i=0\/e=0)/\w<=r+i/\(e=0\/w<r)/\(0<=w\/ -w<=k)/\
   (v=0\/(e=0/\2<=r/\w<=0/\(0<=w\/1-w<=k))))\/
   (32<=G/\j=e/\i+v<=e/\(w<=r+i\/(r+i<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))
end ProximityPrize.SubmissionBinaryLower.T60
