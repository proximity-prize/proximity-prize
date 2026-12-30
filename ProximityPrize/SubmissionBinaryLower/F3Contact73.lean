import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.FlatRatio72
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
private lemma uBhk {g l y k w z a v u:E}(d:w≠0)(yn:y≠0)(f:v≠0)(b:g*l=w^2*y)(e:E) :
 (e^(2^3)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^4*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have c:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 d)];linear_combination -g*b
 rw[show e^(2^3)*(a^2*g)*z^2*(k^2*u)*y=e^8*a^2*z^2*k^2*u*(g*y) by norm_num;ring,c]
 field_simp
 <;>ring
lemma uBhi (data:A.TerminalData B r)(e:K[X])(b:B.den=e^(2^3)) :
 ∃ C₀:EL,ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y)=
   C₀^2*(ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 have c:planeMap (D.gj 2)*(planeMap (D.gj 1)/planeMap Ndom)=A.layer.next^2*planeMap A.Y:=by
  rw[<-mul_div_assoc,<-map_mul];exact A.layer.factor
 have y:planeMap A.Y≠0:=plane_ne (uic A.layer.coprime).ne_zero
 have a:=uBhk (k:=A.terminalK) (u:=data.direction) (a:=planeMap (C A.gamma))
   (z:=A.terminalZ B) A.layer.next_ne y data.terminalV_ne c (planeMap e)
 have h:rhoErrorA data*A.terminalY B*planeMap A.Y=
   (planeMap e^4*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next))^2*
   (planeMap (D.gj 1)/planeMap Ndom*data.direction):=by
  rw[<-a,rhoErrorA,NativeAlphaData.TerminalData.S,data.det,b,map_pow,mul_one,
     <-div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (planeMap e^4*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next)),?_⟩;simpa only [map_mul,map_pow] using congrArg ext h
private lemma uCT1 {b c:EL}(n:c^2*b≠0) :
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have a:=left_ne_zero_of_mul n;rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ a]
lemma uBhf (data:A.TerminalData B r)(e:K[X])(a:B.den=e^(2^3)) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 obtain ⟨c,h⟩:=uBhi data e a;rw[h];apply uCT1;rw[<-h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (extend_ne (A.ulL B)))
   (extN5 (uic A.layer.coprime).ne_zero)
lemma uAsJ (data:A.TerminalData B r)(e:K[X])(a:B.den=e^(2^3)) :
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=
 (uAsI data).symm.trans (uBhf data e a)
end
end ProximityPrize.SubmissionBinaryLower.T60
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
private lemma uBhQ (x:L) {a b f d:EL}(i:a≠0)(m:b≠0)(q:f≠0)(p:f+1=a+b)(o:d≠0)(t:∂ a/a+d≠0)(r:0<ord x f)(n:0<ord x b) :
 min (min (ord x f-1) (ord x b-1)) (ord x d)<=ord x (∂ a/a+d):=by
 by_cases z:∂ a=0
 .rw[z,zero_div,zero_add];exact min_le_right _ _
 have e:f+b=a+1:=by
   rw[<-add_zero (f+b),<-Z5.add_zero 1,<-add_assoc,add_right_comm f b 1,p,add_assoc a,Z5.add_zero,add_zero]
 have c:∂ (a+1)=∂ a:=by
  rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero]
 have h:a+1≠0:=Z5.nz (by rw[c];exact z)
 have g:=ulG x q m (show f+b≠0 by rw[e];exact h)
 rw[e] at g;have s:0<ord x (a+1):=lt_of_lt_of_le (lt_min r n) g;have l:=(uiJ x (one_ne_zero:(1:EL)≠0) h (by simpa only [ord_one] using s)).2
 rw[add_comm 1,add_assoc,Z5.add_zero,add_zero,ord_one] at l;have j:=ugV x h (by rw[c];exact z)
 rw[c] at j;have k:=ulG x (div_ne_zero z i) o t;rw[ord_div x z i,l] at k;clear*-k j g;omega
lemma uAAO (data:A.TerminalData B r)(x:L)(m:ℤ) :
 ord x (ext data.direction)=(data.pointNumbers x m).firstDirection-(data.pointNumbers x m).secondNumerator:=by
 change _=ord x (ext R)-ord x (ext (planeMap (A.secondG B)));have z:=congrArg (ord x) (congrArg ext data.R_eq);rw[map_mul,ord_mul x (extN5 data.secondG_ne) (extend_ne data.direction_ne)] at z;exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans z.symm))
lemma u38 (data:A.TerminalData B r)(b:NativeInputs A r)(x:L)(m:ℤ) :
 ord x (ext (planeMap (D.gj 1)/planeMap Ndom))=(data.pointNumbers x m).middle:=by
 have d:Ndom≠0:=by intro c;have a:=ucP.udu;rw[c,natDegree_zero] at a;omega
 rw[map_div₀,ord_div x (extN5 b.bn) (extN5 d)]
 rfl
lemma uAsG (data:A.TerminalData B r)(aa:NativeInputs A r)(x:L)(e:K[X])(ab:B.den=e^(2^3)) {f:EL}(hf:rho data=f^((2:ℕ)^0))
 {k:TerminalSiteKind} {m:ℤ}(j:TerminalPointRows k (data.pointNumbers x m))(o:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0) :
 let n:=data.pointNumbers x m;let i:=k.lowAllowance;let g:=n.secondNumerator;let r:=2*n.terminalDenominator+n.finalSource;let w:=g-n.firstDirection;let l:=ext (planeMap (D.gj 1)/planeMap Ndom);let h:=ord x (∂ (l*ext data.direction)/(l*ext data.direction))+ord x l
 ∀ b:ℤ,b<=n.middle ->
   b-(b-w)%2<=h /\
   (0<ord x f -> r+i<2*g ->
    min (min (b+ord x f-1) (b+g-(r+i)/2-1)) (2*r-n.finalSource-n.leading)<=h):=by
 intro n i g t w l h b low;have q:ord x l=n.middle:=u38 data aa x m;have ud:ord x (ext data.direction)= -w:=by rw[uAAO data x m];dsimp only[w,g,n];omega
 have nz:=Z5.nz o;constructor
 .have lo:=ugV x nz o
  have h1:ord x (l*ext data.direction)=n.middle-w:=by
    rw[ord_mul x (left_ne_zero_of_mul nz) (extend_ne data.direction_ne),q,ud];omega
  change ord x (l*ext data.direction)-ord x (l*ext data.direction)%2<=_ at lo;dsimp only[h];rw[ord_div x o nz,q,h1];rw[h1] at lo;clear*-lo low;omega
 intro fp gap;let a:=ext (rhoErrorA data);let c:=ext (rhoErrorB A B);let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y));have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne);have ng:=extN5 (C_ne_zero.mpr A.gamma_ne);have s:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero;have nt:=extend_ne (A.ulL B);have nc:=extend_ne data.terminalCross_ne;have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s);have hm:=j.middle_lower;have z:=j.first_factor;have ss:=j.second_factor;have er:=j.D_eq;have ii:=j.first_source_simple;have fr:=j.first_denominator_nonneg;have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have y:g-(t+i)/2<=ord x c:=by
   rw[co];dsimp only[t,n,i];have nn:=j.leading_nonneg;have ni:0<=k.lowAllowance:=by cases k <;> decide
   clear*-hm z ss er ii fr nn ni;omega
 have bp:0<ord x c:=by clear*-y gap;omega
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj];simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) s,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_;norm_num;ring
 have ac:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc];dsimp only[t,n];clear*-z ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsJ data e ab
 have e1:f+1=a+c:=by
  have p:rho data=f:=by simpa using hf
  rw[<-p];exact uwA data
 have fn:f≠0:=by
  have p:rho data=f:=by simpa using hf
  rw[<-p];exact rho_ne data
 have v:=uBhQ x (u39 data) bn fn e1 nd (by rw[he];exact div_ne_zero o nz) fp bp
 rw[he] at v;dsimp only[h];rw[q]
 clear*-v ac low y;omega
lemma contactFeeE874 (data:A.TerminalData B r)(aa:NativeInputs A r)(x:L)(e:K[X])(ab:B.den=e^(2^3)) {f:EL}(hf:rho data=f^((2:ℕ)^2))
 {ac:TerminalSiteKind} {m:ℤ}(b:TerminalPointRows ac (data.pointNumbers x m))(gd:8∣(data.pointNumbers x m).secondNumerator)(zd:8∣(data.pointNumbers x m).secondDenominator) :
 let n:=data.pointNumbers x m;let g:=n.secondNumerator;let t:=2*n.terminalDenominator+n.finalSource;let w:=g-n.firstDirection;let l:=ext (planeMap (D.gj 1)/planeMap Ndom);let v:=l*ext data.direction;let j:=(t-n.firstCoefficient)/2;let F:=n.middle+w+n.firstCoefficient-n.leading-g+(j-j%2);let h:=ord x (∂ v/v)+ord x l
 (∂ v=0 -> F<=2*t-n.finalSource-n.leading /\ (n.middle-w)%2=0) /\
 (∂ v≠0 -> min F (2*t-n.finalSource-n.leading)<=h /\ n.middle-(n.middle-w)%2<=h):=by
 intro n g t w l v j F h;have lm:ord x l=n.middle:=u38 data aa x m;have ud:ord x (ext data.direction)= -w:=by rw[uAAO data x m];dsimp only[w,g,n];omega
 have mn:Ndom≠0:=by intro hz;have hh:=ucP.udu;rw[hz,natDegree_zero] at hh;omega
 have ln:l≠0:=extend_ne (div_ne_zero (plane_ne aa.bn) (plane_ne mn));have k:v≠0:=mul_ne_zero ln (extend_ne data.direction_ne);have o:ord x v=n.middle-w:=by rw[show v=l*ext data.direction from rfl,ord_mul x ln (extend_ne data.direction_ne),lm,ud];omega
 let a:=ext (rhoErrorA data);let c:=ext (rhoErrorB A B);let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y));have bn:c≠0:=extend_ne (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne);have ng:=extN5 (C_ne_zero.mpr A.gamma_ne);have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero;have nt:=extend_ne (A.ulL B);have i:=extend_ne data.terminalCross_ne;have nd:d≠0:=div_ne_zero (pow_ne_zero _ i) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny);have hm:=b.middle_lower;have ff:=b.first_factor;have ss:=b.second_factor;have er:=b.D_eq;have ii:=b.first_source_simple;have fr:=b.first_denominator_nonneg;have co:ord x c=g+n.firstDenominator-n.crossPolynomial:=(u2r data x).2
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj];simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ i) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),ord_pow x i,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_;norm_num;ring
 have p:ord x d+n.middle=2*t-n.finalSource-n.leading:=by
  rw[dc];dsimp only[t,n];clear*-ff ss er;omega
 have he:∂ a/a+d=∂ (l*ext data.direction)/(l*ext data.direction):=uAsJ data e ab
 have ad:t-n.firstCoefficient=2*n.crossPolynomial:=by
  dsimp only[t,n];clear*-ss er;omega
 have an:a≠0:=u39 data
 have lo (da:∂ a≠0):F<=ord x (∂ a/a)+n.middle:=by
  have de:∂ c=∂ a:=by
   have e1:f^((2:ℕ)^2)+1=a+c:=hf ▸ uwA data;have ae:∂ (1:EL)=0:=by rw[<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
   have hd:=congrArg rationalDerivative e1;rw[ufR,ufR,ae,add_zero,show (2:ℕ)^2=2*2 by decide,pow_mul,Z5.uzS] at hd
   exact (eq_neg_of_add_eq_zero_right hd.symm).trans (CharTwo.neg_eq _)
  have bc:g+n.secondDenominator-n.crossPolynomial-n.crossPolynomial%2<=ord x (∂ a):=by
   by_cases gz:g=0
   .have q:∂ (c+1)=∂ a:=by
     rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero,add_zero,de]
    have pn:c+1≠0:=Z5.nz (by rw[q];exact da)
    have pc:c+1=ext (planeMap A.G)*ext (planeMap B.den)/ext (A.terminalCross B):=by
     dsimp only[c,rhoErrorB];rw[map_div₀,map_mul,div_add_one i,<- map_mul,<-map_add];congr 2;rw[data.cross_eq,add_comm (planeMap A.G*planeMap B.den),<-add_assoc,Z5.add_zero,zero_add,map_mul]
    have pd:ord x (c+1)=n.firstNumerator+n.secondDenominator-n.crossPolynomial:=by
     have pp:=pn;rw[pc] at pp ⊢;have nn:=left_ne_zero_of_mul (div_ne_zero_iff.mp pp).1;rw[ord_div x (div_ne_zero_iff.mp pp).1 i,ord_mul x nn (extN5 B.den_ne)]
     rfl
    have h0:=ugV x pn (by rw[q];exact da)
    rw[q,pd] at h0;have first:0<=n.firstNumerator:=b.first_numerator_nonneg;change 8∣n.secondDenominator at zd;clear*-gz h0 first zd;omega
   have lower:=ugV x bn (by rw[de];exact da)
   rw[de,co] at lower;have zero:g=0\/n.secondDenominator=0:=b.coprime_second;change 8∣g at gd;change 0<=n.firstDenominator at fr;clear*-lower zero gz gd fr;omega
  have oa:ord x a=n.secondDenominator+n.leading+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=(u2r data x).1;have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=b.V_eq;have af:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=b.S_eq;have det:n.determinant=2*n.determinantRoot:=b.det_eq;rw[ord_div x da an];dsimp only[F,j,w,t,g] at *;clear*-bc oa vv af det ad;omega
 change ∂ a/a+d=∂ v/v at he;constructor
 .intro dz
  have eq:∂ a/a=d:=by rw[dz,zero_div] at he;exact (eq_neg_of_add_eq_zero_left he).trans (CharTwo.neg_eq _)
  have da:∂ a≠0:=by intro z;rw[z,zero_div] at eq;exact nd eq.symm
  have low:=lo da;rw[eq,p] at low;refine ⟨low,?_⟩;obtain ⟨y,hy⟩:=(uh9 v).mp dz;have yn:y≠0:=by intro e;apply k;rw[hy,e];simp
  rw[hy,ord_pow x yn,Nat.cast_ofNat] at o;clear*-o;omega
 intro s;constructor
 .unfold h
  rw[lm,<-he]
  by_cases da:∂ a=0
  .rw[da,zero_div,zero_add,p];exact min_le_right _ _
  have low:=lo da;have mm:=ulG x (div_ne_zero da an) nd (by rw[he];exact div_ne_zero s k)
  clear*-low mm p;omega
 have lower:=ugV x k s;rw[o] at lower;unfold h;rw[ord_div x s k,lm,o];clear*-lower;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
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
noncomputable def ux6 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : EL :=
 ext (planeMap A.layer.den/A.terminalCross B)
private lemma uCD2 (data:A.TerminalData B r)(x:L)
 {d:TerminalSiteKind} {m:ℤ}(c:TerminalPointRows d (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.crossPolynomial -> n.crossPolynomial<n.secondNumerator -> n.firstDenominator=0:=by
  intro n xp xl
  have b:0<n.firstNumerator:=by
   have j:=c.cross_upper_first
   have k:=c.coprime_second
   have i:=c.first_denominator_nonneg
   dsimp only[n] at *
   clear*-j k i xp xl
   omega
  let a:=algebraMap K L
  have e:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  change 0<ord x (ext (planeMap A.G)) at b
  change ord x (ext (planeMap A.layer.den))=0
  rw[ucj] at b ⊢
  have g:(A.G.map a).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at b
   exact lt_irrefl _ b
  have f:(A.layer.den.map a).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=e.map (Polynomial.mapRingHom a)
   have H:=congrArg (eval x) h
   change (u*A.G.map a+v*A.layer.den.map a).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,g,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero f,Nat.cast_zero]
private lemma uCD8 (x:L) {b a h:EL}(d:b≠0)(c:a≠0)(e:h≠0)(f:h=a+b) :
  ((ord x h=ord x a /\ ord x h<=ord x b) \/ (ord x b=ord x h /\ ord x h<=ord x a) \/
    (ord x b=ord x a /\ ord x a<=ord x h)):=by
 subst h;rcases lt_trichotomy (ord x a) (ord x b) with l|eq|r
 . left;rw[(uiJ x c d l).2];exact ⟨rfl,l.le⟩
 . right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x c d e⟩
 . right;left;rw[add_comm,(uiJ x d c r).2];exact ⟨rfl,r.le⟩
def u55 (i r e w g a z u D χ xx y₀:ℤ) : Prop :=
 0<=xx /\ 2*xx<=r+i /\ 0<=y₀ /\ y₀<=1 /\
  χ%2=0 /\ -xx-1<=χ /\ (0<xx -> xx<g -> xx%2=1 -> χ= -xx-1) /\
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds /\ D+u<=χ+g) \/ (χ+g=D+u /\ D+u<=ds) \/ (χ+g=ds /\ ds<=D+u))
lemma uAFB (data:A.TerminalData B r)(x:L)(J e:K[X])(ad:A.secondG B=J^(2^3))(ac:B.den=e^(2^3))
 {f:EL}(q:∂ f≠0)(hf:rho data=f^((2:ℕ)^0))
 {y:TerminalSiteKind} {m:ℤ}(c:TerminalPointRows y (data.pointNumbers x m))(dz:∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0) :
 let n:=data.pointNumbers x m;let i:=y.lowAllowance;let g:=n.secondNumerator;let z:=n.secondDenominator;let a:=n.leading;let t:=2*n.terminalDenominator+n.finalSource;let w:=g-n.firstDirection;let u:=ord x f;let l:=ord x (∂ f/f)
 (∂ (ux6 A B)=0 -> z+a+2*g-w-t-n.finalSource-1<=l+u) /\
 (∂ (ux6 A B)≠0 -> u55 i t n.finalSource w g a z u l (ord x (∂ (ux6 A B))) n.crossPolynomial n.initialSource):=by
 intro n i g z a t w u l;let h:=ext (rhoErrorA data);let b:=ux6 A B;let G:=ext (planeMap (A.secondG B));let d:=(ext (A.terminalCross B))^4/((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y));have ng:=extN5 (C_ne_zero.mpr A.gamma_ne);have s:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero;have nt:=extend_ne (A.ulL B);have nc:=extend_ne data.terminalCross_ne;have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s)
 have dc:ord x d=4*n.crossPolynomial-n.finalSource-n.initialSource:=by
  have zg:ord x (ext (planeMap (C A.gamma)))=0:=by
   rw[ucj];simp [A.gamma_ne]
  dsimp only[d]
  rw[ord_div x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) s),ord_pow x nc,
     ord_mul x (mul_ne_zero (pow_ne_zero _ ng) nt) s,ord_mul x (pow_ne_zero _ ng) nt,ord_pow x ng,zg]
  change (↑(4:ℕ):ℤ)*n.crossPolynomial-((↑(4:ℕ):ℤ)*0+n.finalSource+n.initialSource)=_;norm_num;ring
 have hn:h≠0:=u39 data
 have k:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from uAsJ data e ac,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at k;exact nd k.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.crossPolynomial-n.finalSource-n.initialSource:=by
   have oa:ord x h=z+a+2*(g-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource:=
     (u2r data x).1
   have oh:=congrArg (ord x) k;rw[ord_div x dh hn,dc,oa] at oh;have vv:n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator:=c.V_eq;have ss:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=c.S_eq;have det:n.determinant=2*n.determinantRoot:=c.det_eq;dsimp only[w,t,g] at *;clear*-oh vv ss det;omega
 have og:∂ G=0:=by
   dsimp only[G];rw[ad,show (2:ℕ)^3=4*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ab:f+1=h+G*b:=by
   rw[<-hh,uwA];change _=ext (rhoErrorA data)+ext (planeMap (A.secondG B))*ext (planeMap A.layer.den/A.terminalCross B);rw[<-map_mul,<-mul_div_assoc]
   rfl
 have o:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg rationalDerivative ab
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[ord_div x q (Z5.nz q),sub_add_cancel]
 have xn:0<=n.crossPolynomial:=c.cross_polynomial_nonneg;have v:n.initialSource=0\/n.initialSource=1:=c.first_source_simple;constructor
 . intro bz
   change ∂ b=0 at bz;rw[bz,mul_zero,add_zero] at o;rw[lu,o,ds];clear*-xn v;omega
 intro db;change ∂ b≠0 at db;have bn:b≠0:=Z5.nz db
 have j:ord x b=n.firstDenominator-n.crossPolynomial:=by
   dsimp only[b,ux6];rw[map_div₀,ord_div x (extN5 A.layer.den_ne) nc];rfl
 have xx:2*n.crossPolynomial<=t+i:=by
   have lo: -i<=n.firstCoefficient:=c.uiX;have de:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=c.D_eq;have se:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=c.second_factor;dsimp only[t];clear*-lo de se;omega
 refine ⟨xn,xx,by clear*-v;omega,by clear*-v;omega,?_,?_,?_,?_⟩
 . change ord x (∂ b)%2=0
   have rn:rationalOdd b≠0:=by intro h;apply db;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];omega
 . have lo:=ugV x bn db
   rw[j] at lo;have nn:0<=n.firstDenominator:=c.first_denominator_nonneg;change _<=ord x (∂ b);clear*-lo nn;omega
 . intro xp xl odd
   have den:n.firstDenominator=0:=uCD2 data x c xp xl;rw[den] at j;have ae:ord x b%2=1:=by clear*-j odd;omega
   change ord x (∂ b)=_;rw[(uq2 x bn ae).2,j,zero_sub]
 . have gn:G≠0:=extN5 data.secondG_ne
   have aa:=uCD8 x (mul_ne_zero gn db) dh q o;have go:ord x G=g:=rfl;rw[ord_mul x gn db,go,add_comm g,ds,<-lu] at aa;exact aa
end
end ProximityPrize.SubmissionBinaryLower.T60
