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
local notation "∂" => rationalDerivative
noncomputable def ur9 (A:NativeAlphaData s p q R T):EL:=
 ∂ (ext (planeMap A.G)*ext (planeMap A.layer.den))
private lemma uAFA (x:L) {v:EL}(b:v≠0)(a:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact (uq2 x b (by omega)).1 a
private lemma uCDc (A:NativeAlphaData s p q R T)(x:L):
 0<ord x (ext (planeMap A.G)) -> ord x (ext (planeMap A.layer.den))=0:=by
  intro ha
  let a:=algebraMap K L
  have b:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  rw[ucj] at ha ⊢
  have d:(A.G.map a).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have c:(A.layer.den.map a).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=b.map (Polynomial.mapRingHom a)
   have H:=congrArg (eval x) h
   change (u*A.G.map a+v*A.layer.den.map a).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,d,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero c,Nat.cast_zero]
lemma uAnT (data:A.TerminalData B r)(J e:K[X])(b:A.secondG B=J^(2^5))(a:B.den=e^(2^5)):
 ∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))=ext (planeMap B.den)*ur9 A:=by
 have d:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[b,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have c:∂ (ext (planeMap B.den))=0:=by
  rw[a,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have f:ext (A.terminalCross B)*ext (planeMap A.layer.den)=
   ext (planeMap B.den)*(ext (planeMap A.G)*ext (planeMap A.layer.den))+
    ext (planeMap (A.secondG B))*(ext (planeMap A.layer.den))^2:=by
  rw[data.cross_eq,map_add,map_mul,map_mul];ring
 rw[f,ufR,ugO,c,zero_mul,zero_add,
  ugO (ext (planeMap (A.secondG B))),d,uhJ,zero_mul,mul_zero,
  zero_add,add_zero]
 rfl
lemma uD1L (data:A.TerminalData B r)(J e:K[X])(a:A.secondG B=J^(2^5))(c:B.den=e^(2^5))(g:∂ (rho data)=0):
 ∂ (ext (rhoErrorA data))=ext (planeMap (A.secondG B))*
    (ext (planeMap B.den)*ur9 A)/(ext (A.terminalCross B))^2:=by
 have f:∂ (ext (planeMap (A.secondG B)))=0:=by
  rw[a,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have b:=congrArg rationalDerivative (uwA data)
 rw[ufR,g,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at b
 have d:∂ (ext (rhoErrorA data))=∂ (ext (rhoErrorB A B)):=
   (eq_neg_of_add_eq_zero_left b.symm).trans (CharTwo.neg_eq _)
 rw[d,rhoErrorB,map_div₀,map_mul,uv7 _ _ (extend_ne data.terminalCross_ne),
    ugO,f,zero_mul,zero_add,<-uAnT data J e a c,ugO]
 ring
lemma uD1J (data:A.TerminalData B r)(qn:q≠0)(J e:K[X])(aa:A.secondG B=J^(2^5))(s:B.den=e^(2^5))(dr:∂ (rho data)=0)(x:L)
 {ac:TerminalSiteKind} {m:ℤ}(d:TerminalPointRows ac (data.pointNumbers x m)):
 let n:=data.pointNumbers x m;let a:=n.leading;let w:=n.secondNumerator-n.firstDirection;let t:=2*n.terminalDenominator+n.finalSource;let C₀:=n.crossPolynomial;let g:=n.secondNumerator;let b:=ord x (ur9 A)
 (ur9 A=0 -> (a-w-t)%2=0 /\ (t-n.firstCoefficient)%4=0) /\
 (ur9 A≠0 -> 0<=b /\ b%2=0 /\ a+g-w-n.firstCoefficient<=b+1 /\ (0<g->C₀-C₀%2<=b)):=by
 intro n a w t C₀ g b
 have dd:∂ (ext (planeMap B.den))=0:=by
  rw[s,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have hn:=u39 data;have j:=extN5 B.den_ne;have i:=extend_ne data.terminalCross_ne;have v:=extN5 data.secondG_ne;have k:=extN5 A.layer.den_ne;have dz:n.secondDenominator%2=0:=uAFA x j dd
 have oa:ord x (ext (rhoErrorA data))=n.secondDenominator+a+2*g-w-t:=by
  have o:ord x (ext (rhoErrorA data))=n.secondDenominator+a+2*(g-3*n.terminalDenominator)+
    n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1
  have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=d.V_eq;have ss:n.resultantDirection=n.determinant+n.firstDirection-g:=d.S_eq;have de:n.determinant=2*n.determinantRoot:=d.det_eq;dsimp only[t,w];change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss;dsimp only[g] at *;clear*-o vv ss de;omega
 have l:=uAnT data J e aa s;have p:=uD1L data J e aa s dr
 have tf:t=n.firstCoefficient+2*C₀:=by
  have sf:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=d.second_factor;have de:n.terminalDenominator=n.secondCoefficient+C₀:=d.D_eq;unfold t;omega
 have fd:0<=n.firstDenominator:=d.first_denominator_nonneg;constructor
 .intro z
  rw[z,mul_zero] at l;rw[z,mul_zero,mul_zero,zero_div] at p;have lead:=uAFA x hn p;have c:=uAFA x (mul_ne_zero i k) l;rw[ord_mul x i k] at c;change (C₀+n.firstDenominator)%2=0 at c
  have di:n.firstDenominator%2=0:=by
   have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;have ab:planeMap A.G≠0:=fun nz=>plane_ne qn (by rw[ge,nz,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   have f:=uAFA x (mul_ne_zero (extend_ne ab) k) z;rw[ord_mul x (extend_ne ab) k] at f;change (n.firstNumerator+n.firstDenominator)%2=0 at f;have fc:0<n.firstNumerator→n.firstDenominator=0:=uCDc A x;have nn:0<=n.firstNumerator:=d.first_numerator_nonneg;clear*-fc nn f;omega
  clear*-di c dz lead oa tf;omega
 intro nz;have y:b%2=0:=uAFA x nz (uhJ _)
 have nn:0<=b:=by
  unfold b ur9;rw[<-map_mul,<-map_mul,uh8,ufU,ucj];exact Int.natCast_nonneg _
 refine ⟨nn,y,?_,?_⟩
 .have nd:∂ (ext (rhoErrorA data))≠0:=by
   rw[p];exact div_ne_zero (mul_ne_zero v (mul_ne_zero j nz)) (pow_ne_zero 2 i)
  have h:=ugV x hn nd
  rw[p,ord_div x (mul_ne_zero v (mul_ne_zero j nz)) (pow_ne_zero 2 i),
    ord_mul x v (mul_ne_zero j nz),ord_mul x j nz,ord_pow x i,oa] at h
  change n.secondDenominator+a+2*g-w-t-(n.secondDenominator+a+2*g-w-t)%2<=
    g+(n.secondDenominator+b)-(↑(2:ℕ):ℤ)*C₀ at h
  clear*-tf h;omega
 intro ae
 have nd:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[l];exact mul_ne_zero j nz
 have h:=ugV x (mul_ne_zero i k) nd;rw[l,ord_mul x i k,ord_mul x j nz] at h;change C₀+n.firstDenominator-(C₀+n.firstDenominator)%2<=n.secondDenominator+b at h;have ad:g=0\/n.secondDenominator=0:=d.coprime_second;clear*-ae ad h fd y;omega
lemma uD1M (data:A.TerminalData B r)(a:NativeInputs A r)(J e:K[X])(l:A.secondG B=J^(2^5))(k:B.den=e^(2^5))(f:Finset L)(j:terminalSupport (ur9 A)⊆f)(i:ur9 A≠0):
 2*(∑x∈f,ord x (ur9 A))<=
   spatialDegree A.P-spatialDegree B.next+2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2:=by
 rw[ucW _ _ j];have g:=uAnT data J e l k;have c:=data.terminalCross_ne;have h:=plane_ne A.layer.den_ne;have en:=plane_ne B.den_ne
 have m:∂ (ext (A.terminalCross B)*ext (planeMap A.layer.den))≠0:=by
  rw[g];exact mul_ne_zero (extend_ne en) i
 have b:=ujh _ m
 rw[g,uc8 (extend_ne en) i,uec _ _ en,
   uc8 (extend_ne c) (extend_ne h),uec _ _ c,
   uec _ _ h,spatialDegree_algebraMap,spatialDegree_algebraMap] at b
 have d:=(utx data a.bn a.qn a.q2 a.width).2.2.2.2;rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne c] at d;omega
end
structure PointEven74 (i b v k r e w a c j G f:ℤ):Prop where
 base:0<= i/\0<=b/\b<= i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/ (v=1 /\ a=1/\w+4<=2*k/\1<=r)
 ords:0<=G /\ G%32=0 /\ c=G-32*((G/32)%2) /\ (k-r+w)%16=0
 fst: -i<=f /\ f<=r /\ a-i-1<=2*f /\ f%2=e /\ (r-f)%2=0
 branches:(G=0 /\ j=0 /\ 2*w-2*i<=a /\ (i=0 \/ e=0) /\ w<=r+i /\ (e=0 \/ w<r) /\ (0<=w \/ -w<=k) /\
   (v=0 \/ (e=0 /\ 2<=r /\ w<=0 /\ (0<=w \/ 1-w<=k)))) \/
   (32<=G /\ j=e /\ i+v<=e /\ (w<=r+i \/ (r+i<w /\ w=2*G+a-r /\ w<=2*r+i-4*v /\ 5*w<=4*G+4*r-2*e+5*i+2)))
end ProximityPrize.SubmissionBinaryLower.T60
