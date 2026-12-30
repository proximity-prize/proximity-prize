import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
set_option Elab.async false
set_option linter.all false
section UnitPDCPole48
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 350000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
private lemma nz (p:F[X])(a:p≠0):ι p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr a
lemma u84 (A:E)(j:ℕ):
  (∃ B:E,A=B^(2^j)) \/
   ∃ i< j,∃ B:E,rationalDerivative B≠0/\A=B^(2^i):=by
 induction j generalizing A with
 | zero=> exact Or.inl ⟨A,by simp⟩
 | succ j ih=>
  by_cases h:rationalDerivative A=0
  .obtain ⟨B,e⟩:=(uh9 A).mp h
   rcases ih B with ⟨C,hC⟩|⟨i,hi,C,hC,eC⟩
   .left
    exact ⟨C,by rw[e,hC,<-pow_mul,Nat.pow_succ]⟩
   .right
    exact ⟨i+1,by omega,C,hC,by rw[e,eC,<-pow_mul,Nat.pow_succ]⟩
  .right
   exact ⟨0,Nat.zero_lt_succ _,A,h,by simp⟩
lemma utG {B:E}(d:B≠0)(e:rationalDerivative B≠0):
  spatialDegree (rationalDerivative B/B)<= -1:=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] B;have a:=nonZeroDivisors.ne_zero qn;have b:p≠0:=fun z=> d (by rw[<-repr,z,map_zero,zero_div])
 have c:(p*q).derivative≠0:=fun z=> e
  (by rw[<-repr,uv8 _ _ (nz _ a),z,map_zero,zero_div])
 have f:rationalDerivative B/B=ι ((p*q).derivative)/ι (p*q):=by
  rw[<-repr,uv8 _ _ (nz _ a),map_mul ι p q];field_simp[nz _ b,nz _ a]<;>ring
 have g:=natDegree_derivative_lt (fun z=> c (derivative_of_natDegree_zero z))
 rw[f,ufz (nz _ c) (nz _ (mul_ne_zero b a)),spatialDegree_algebraMap,
  spatialDegree_algebraMap]
 omega
lemma uAPy (x:F) {B:E}(a:B≠0)(b:rationalDerivative B≠0):
  -(ord x B%2)<= ord x (rationalDerivative B/B):=by
 rw[ord_div x b a];have h:=ugV x a b;omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
noncomputable def terminalSupport (v:E):Finset F:=
 (ratModel v).num.roots.toFinset ∪ (ratModel v).denom.roots.toFinset
omit [CharP F 2] [PerfectRing F 2] in
lemma ucW [IsAlgClosed F](v:E)(S:Finset F)(a:terminalSupport v⊆S):
  (∑ x∈S,ord x v)=spatialDegree v:=
 ujp v S (Finset.subset_union_left.trans a) (Finset.subset_union_right.trans a)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 550000
variable {F:Type*} [Field F] [IsAlgClosed F]
local notation "E" => FractionRing F[X]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma extend_ne {u:E}(a:u≠0):ext u≠0:=
 (_root_.map_ne_zero ext).mpr a
lemma plane_ne {f:K[X]}(a:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr a
noncomputable def rhoErrorA (data:A.TerminalData B r):E:=
 planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2))*
  (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)
noncomputable def rhoErrorB (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)
noncomputable def rho (data:A.TerminalData B r):EL:=
 ext (planeMap B.den)*(ext (A.terminalD B)*ext (A.terminalV B))^4 /
  (ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
lemma rho_ne (data:A.TerminalData B r):rho data≠0:=
 div_ne_zero
  (mul_ne_zero (extend_ne (plane_ne B.den_ne))
   (pow_ne_zero _ (mul_ne_zero (extend_ne data.den_ne) (extend_ne data.terminalV_ne))))
  (mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
   (extend_ne (A.ulL B)))
lemma uwA (data:A.TerminalData B r):
  rho data+1=ext (rhoErrorA data)+ext (rhoErrorB A B):=by
 let v:=ext (A.terminalV B)
 let f:=ext data.S
 let y:=ext (A.terminalY B)
 have g:v≠0:=extend_ne data.terminalV_ne
 have e:f≠0:=extend_ne data.S_ne
 have yn:y≠0:=extend_ne (A.ulL B)
 have d:=mul_ne_zero (mul_ne_zero g e) yn
 have a:rhoErrorA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA
  field_simp[data.terminalV_ne,data.S_ne,A.ulL B]
 have b:rhoErrorB A B=data.fourthErrB/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorB NativeAlphaData.TerminalData.fourthErrB NativeAlphaData.terminalD
  field_simp[B.next_ne,data.terminalCross_ne,data.terminalV_ne,data.S_ne,A.ulL B]
 have c:=congrArg ext data.fourth_error_identity
 simp only[map_add,map_mul,map_pow] at c
 calc
  rho data+1 =
    (v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4)/(v*f*y):=by
   unfold rho
   change _/(v*f*y)+1=_
   rw[add_div,div_self d,add_comm]
  _=(ext data.fourthErrA+ext data.fourthErrB)/(v*f*y):=by
   rw[show v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4=_ from c]
  _=_:=by simp only[a,b,map_div₀,map_mul,add_div,v,f,y]
lemma u2r (data:A.TerminalData B r)(z:L):
  let d:=ord z (ext (A.terminalD B));let g:=ord z (ext (planeMap (A.secondG B)));let v:=ord z (ext (A.terminalV B));let i:=ord z (ext data.S);let a:=ord z (ext (planeMap (D.gj 2)));let zd:=ord z (ext (planeMap B.den));let yd:=ord z (ext (planeMap A.layer.den));let y:=ord z (ext (A.terminalY B));let wp:=ord z (ext (A.terminalCross B))
  ord z (ext (rhoErrorA data))=zd+a+2*(g-3*d)+i-2*v-y /\
   ord z (ext (rhoErrorB A B))=g+yd-wp:=by
 have e:=data.terminalV_ne;have c:=data.S_ne;have yn:=A.ulL B;have b (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have h:rhoErrorA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA;field_simp
 constructor
 .have f:=(data.fourth_error_orders z).1
  rw[h,map_div₀,map_mul,map_mul,
   ord_div z (b _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (b _ e) (b _ c)) (b _ yn)),
   ord_mul z (mul_ne_zero (b _ e) (b _ c)) (b _ yn),ord_mul z (b _ e) (b _ c)]
  linarith only[f]
 .unfold rhoErrorB
  rw[map_div₀,map_mul,ord_div z
   (mul_ne_zero (b _ (plane_ne data.secondG_ne)) (b _ (plane_ne A.layer.den_ne)))
   (b _ data.terminalCross_ne),ord_mul z (b _ (plane_ne data.secondG_ne)) (b _ (plane_ne A.layer.den_ne))]
lemma rho_order (data:A.TerminalData B r)(x:L)(m:ℤ)
  {f:TerminalSiteKind}(c:TerminalPointRows f (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  ord x (rho data)=n.secondDenominator+n.determinantRoot -
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=by
 let n:=data.pointNumbers x m
 change ord x (rho data)=n.secondDenominator+n.determinantRoot -
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
 have b:=extend_ne data.den_ne;have a:=extend_ne data.terminalV_ne;have d:=extend_ne data.S_ne;have yn:=extend_ne (A.ulL B);have e:=extend_ne (plane_ne B.den_ne)
 rw[rho,ord_div x (mul_ne_zero e (pow_ne_zero 4 (mul_ne_zero b a))) (mul_ne_zero (mul_ne_zero a d) yn),
  ord_mul x e (pow_ne_zero 4 (mul_ne_zero b a)),ord_pow x (mul_ne_zero b a),
  ord_mul x b a,ord_mul x (mul_ne_zero a d) yn,ord_mul x a d]
 change n.secondDenominator+(4:ℤ)*(n.terminalDenominator+n.terminalVOrder) -
  (n.terminalVOrder+n.resultantDirection+n.finalSource)=_
 linarith only[c.V_eq,c.S_eq,c.det_eq]
lemma uDHu (data:A.TerminalData B r)(j:ℕ)(a:3<=j):
  (j=3/\∃ f:EL,rho data=f^4) \/
  (4<=j/\∃ f:EL,rho data=f^(2^(j-2))) \/
  ∃ l:ℕ,(l+3<=j\/(j=3/\l=1)) /\
   ∃ f:EL,rationalDerivative f≠0/\rho data=f^(2^l):=by
 by_cases h:j=3
 .subst j
  rcases u84 (rho data) 2 with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  .exact Or.inl ⟨rfl,f,he⟩
  .exact Or.inr (Or.inr ⟨l,by omega,f,df,he⟩)
 .rcases u84 (rho data) (j-2) with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  .exact Or.inr (Or.inl ⟨by omega,f,he⟩)
  .exact Or.inr (Or.inr ⟨l,Or.inl (by omega),f,df,he⟩)
lemma uBEy (data:A.TerminalData B r)(j:ℕ)(n:4<=j)(e:K[X])(g:B.den=e^(2^j))(f:EL)(c:rho data=f^(2^(j-2))):
  ∃ C₄:EL,C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B) /\
   (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄=f^(2^(j-4)):=by
 let t:=(ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B));let a:=f^(2^(j-4));let den:=ext (A.terminalV B)*ext data.S*ext (A.terminalY B)
 have i:f≠0:=by
  intro k;exact rho_ne data (by rw[c,k,zero_pow (by positivity)])
 have o:a≠0:=pow_ne_zero _ i
 have b:den≠0:=mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
  (extend_ne (A.ulL B))
 have l:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have h:(2:ℕ)^(j-4)*4=2^(j-2):=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add]
  congr 1;omega
 have d:t^4=rho data*den:=by
  rw[rho];change t^4=(_/den)*den;rw[div_mul_cancel₀ _ b];unfold t;rw[mul_pow,<- pow_mul,l,g,map_pow,map_pow]
 have m:a^4=rho data:=by
  unfold a;rw[<- pow_mul,h,<- c]
 have p:t≠0:=by
  intro z;exact mul_ne_zero (rho_ne data) b (by rw[<- d,z,zero_pow (by decide)])
 refine ⟨t/a,?_,?_⟩
 .rw[div_pow,d,m]
  change rho data*den/rho data=den;field_simp[rho_ne data]
 .change t/(t/a)=a
  field_simp
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma uy8 (data:A.TerminalData B r)(x:L)(m:ℤ)
  {f:TerminalSiteKind}(b:TerminalPointRows f (data.pointNumbers x m)):
  let n:=data.pointNumbers x m;let G:=n.secondNumerator;let w:=G-n.firstDirection;let a:=n.determinantRoot;let u:=2*n.terminalDenominator+n.finalSource
  0< G->a-u+w<0→n.leading+2*G<= a+2*w\/G+n.firstDenominator-n.crossPolynomial<= a-u+w:=by
 intro n G w a u gp h
 have e:n.secondDenominator=0:=by
  rcases b.coprime_second with z|z
  .exact False.elim ((ne_of_gt gp) z)
  exact z
 have d:ord x (rho data)=a-u+w:=by
  have:=rho_order data x m b;change ord x (rho data)=n.secondDenominator+a-u+w at this;simpa [e] using this
 have sp:=uiJ x (rho_ne data) (one_ne_zero:(1:EL)≠0) (by rw[d,ord_one];exact h)
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have i:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[<- uwA data];exact sp.1
 have c:=ulG x ea i es;rw[<- uwA data,sp.2,d] at c;obtain ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=G+n.firstDenominator-n.crossPolynomial at ob
 have g:ord x (ext (rhoErrorA data))=n.leading+2*G-w-u:=by
  unfold w G u;linarith only[oa,e,b.V_eq,b.S_eq,b.det_eq]
 rw[g,ob] at c;rcases min_le_iff.mp c with q|q
 .left;omega
 exact Or.inr q
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitPDCPole48
section UnitBetaKOne42
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
structure BetaExteriorOrders (a H ρ τ yₙ θ γ m:ℤ):Prop where
 leading_nonnegative:0<= a
 middle_nonnegative:0<= H
 numerator_nonnegative:0<=τ
 source_order:0<= yₙ/\yₙ<=1
 source_unit_at_denominator_root:0<τ -> yₙ=0
 determinant_order:γ=a+2*ρ
 wronskian_order:2*θ=a+H-yₙ+8*τ
 pole_nonnegative:0<= m
 determinant_regular:0<=γ
 plane_pole:m<=2*γ
 middle_wronskian_contact:5*m<=2*θ
 minimum_alternative:2*τ-ρ<= m\/8*τ+H-a-yₙ-4*ρ<=2*m\/8*τ<= a+yₙ+4*ρ
 leading_parity:a< m -> (a-m)%2=0
 middle_parity:H< m -> (H-m)%2=0
def BetaExteriorPoleClass (a H ρ yₙ:ℤ):Prop :=
 3*(-ρ)<= a\/(yₙ=0/\20*(-ρ)<=7*a-3*H)\/(yₙ=1/\11*(-ρ)<=4*a)
def BetaExteriorPoleBound (a H ρ yₙ:ℤ):Prop :=
 3*(-ρ)<= a\/20*(-ρ)+3*H-3*yₙ<=7*a
lemma BetaExteriorPoleBound.to_class {a H ρ yₙ:ℤ}(h:BetaExteriorPoleBound a H ρ yₙ)(d:0<= H)(c:ρ<0)(b:0<= yₙ/\yₙ<=1) :
  BetaExteriorPoleClass a H ρ yₙ:=by
 rcases h with h|h
 .exact Or.inl h
 by_cases z:yₙ=0
 .exact Or.inr (Or.inl ⟨z,by omega⟩)
 .exact Or.inr (Or.inr ⟨by omega,uBVF _ _ (by omega) (by omega)⟩)
lemma uCCI (x:F)(A B C P Q R:F[X])(V W j e:E)(ρ τ yₙ:ℤ)(l:A≠0)(o:B≠0)(cn:C≠0)(i:P≠0)(q:Q≠0)(rn:R≠0)(c:V≠0)(wn:W≠0)(y:j≠0)(tn:e≠0)(m0:ord x V<=0)(ah:ord x W=0)(τn:0<=τ)(ag:0<= yₙ/\yₙ<=1)(yu:0<τ -> yₙ=0)(ae:ord x j=(A.rootMultiplicity x:ℤ)+2*ρ)(af:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-yₙ+8*τ)(qV:ι Q*V+ι P=W*j)(rV:ι R=ι Q*V^2)(s:ι C=ι A*V^4+ι B*V^2+e)(ac:ord x e=(A.rootMultiplicity x:ℤ)+yₙ+4*ρ-8*τ)(aa:0<= ord x ((ι P)^2*V))(ab:0<= ord x ((ι R)^2*V))(ai:rationalDerivative (ι A*V)=0\/0<= ord x (rationalDerivative (ι A*V)))(aj:rationalDerivative (ι B*V)=0\/0<= ord x (rationalDerivative (ι B*V))) :
  BetaExteriorOrders (A.rootMultiplicity x) (B.rootMultiplicity x) ρ τ yₙ
   (Q.rootMultiplicity x) (ord x j) (-ord x V):=by
 let a:=(A.rootMultiplicity x:ℤ);let H:=(B.rootMultiplicity x:ℤ);let θ:=(Q.rootMultiplicity x:ℤ);let γ:=ord x j;let m:=-ord x V
 have b (p:F[X]) (n:p≠0):ι p≠0:=fun z=>n
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have hm:0<= m:=by dsimp only[m];omega
 have θr:=congrArg (ord x) rV;rw[ord_algebraMap,ord_mul _ (b _ q) (pow_ne_zero 2 c),ord_pow _ c,ord_algebraMap] at θr;rw[ord_mul _ (pow_ne_zero 2 (b _ i)) c,ord_pow _ (b _ i),ord_algebraMap] at aa;rw[ord_mul _ (pow_ne_zero 2 (b _ rn)) c,ord_pow _ (b _ rn),ord_algebraMap] at ab;have w:5*m<=2*θ:=by dsimp only[m,θ];omega
 have ap:=(u44 x (mul_ne_zero (b _ q) c) (b _ i) (mul_ne_zero wn y) qV).1;rw[ord_mul _ (b _ q) c,ord_mul _ wn y,ah,ord_algebraMap,ord_algebraMap,zero_add] at ap;have f2:m<=2*γ:=by dsimp only[m,γ,θ] at w ⊢;omega
 have ad:0<=γ:=by omega
 let f:=ι A*V^4;let g:=ι B*V^2;have n₁:f≠0:=mul_ne_zero (b _ l) (pow_ne_zero 4 c);have ak:g≠0:=mul_ne_zero (b _ o) (pow_ne_zero 2 c)
 have am:ord x f=a-4*m:=by
  unfold f;rw[ord_mul _ (b _ l) (pow_ne_zero 4 c),ord_pow _ c,ord_algebraMap];dsimp only[a,m];ring
 have ao:ord x g=H-2*m:=by
  unfold g;rw[ord_mul _ (b _ o) (pow_ne_zero 2 c),ord_pow _ c,ord_algebraMap];dsimp only[H,m];ring
 have k:ord x e=a+yₙ+4*ρ-8*τ:=ac
 have f4:2*τ-ρ<= m\/8*τ+H-a-yₙ-4*ρ<=2*m\/8*τ<= a+yₙ+4*ρ:=by
  by_contra! fail
  have t1:ord x e< ord x f:=by rw[am,k];omega
  have t2:ord x e< ord x g:=by rw[ao,k];omega
  have d:ord x (ι C)=ord x e:=by
   change ι C=f+g+e at s;rw[s,show f+g+e=e+f+g by ring,u2Z x tn n₁ ak t1 t2]
  rw[ord_algebraMap,k] at d;omega
 have r (p:F[X]) (i:p≠0)
   (reg:rationalDerivative (ι p*V)=0\/0<= ord x (rationalDerivative (ι p*V))) :
   (p.rootMultiplicity x:ℤ)< m -> ((p.rootMultiplicity x:ℤ)-m)%2=0:=by
  intro aq
  by_contra! bad
  have al:((p.rootMultiplicity x:ℤ)-m)%2=1:=by omega
  have po:=ord_mul x (b _ i) c;rw[ord_algebraMap] at po;have t:ord x (ι p*V)=(p.rootMultiplicity x:ℤ)-m:=by rw[po];unfold m;ring
  have v:=uq2 x (mul_ne_zero (b _ i) c) (by rw[t];exact al)
  rcases reg with h|h
  .exact v.1 h
  .rw[v.2,t] at h
   omega
 exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,τn,ag,yu,ae,af,hm,ad,f2,w,f4,
  r A l ai,r B o aj⟩
omit [PerfectRing F 2] in
lemma uCBe (x:F)(a b c p q r v:E)(k:a≠0)(l:q≠0) :
  ∃ liftY:F[X],liftY.derivative=0/\v+ι liftY≠0/\ord x (v+ι liftY)<=0 /\
   a*(ι liftY)^4+b*(ι liftY)^2+c≠0/\p+q*ι liftY≠0/\r+q*(ι liftY)^2≠0:=by
 have i:∃ y:F,v+ι (C y)≠0/\ord x (v+ι (C y))<=0:=by
  by_cases d:v=0
  .refine ⟨1,?_⟩
   simp[d]
  by_cases f:0< ord x v
  .have ord:ord x (1:E)< ord x v:=by simpa using f
   have h:=uiJ x (one_ne_zero:(1:E)≠0) d ord;refine ⟨1,?_,?_⟩
   .simpa only [map_one,C_1,add_comm] using h.1
   .rw[C_1,map_one,add_comm,h.2,ord_one]
  .refine ⟨0,?_⟩
   exact ⟨by simpa using d,by simpa using le_of_not_gt f⟩
 obtain ⟨y,d,vo⟩:=i;obtain ⟨liftY,dy,jets,vs,co,pp,rr⟩:=uATL x y a b c p q r v k l;refine ⟨liftY,dy,vs,?_,co,pp,rr⟩;have g:v+ι liftY=(v+ι (C y))+ι (liftY-C y):=by rw[map_sub];ring
 by_cases e:liftY-C y=0
 .simpa [g,e] using vo
 have j:ι (liftY-C y)≠0:=fun z=>e ((IsFractionRing.injective F[X] E) (by simpa using z))
 have m:=(le_rootMultiplicity_iff e).mpr jets
 have lt:ord x (v+ι (C y))< ord x (ι (liftY-C y)):=by
  rw[ord_algebraMap];omega
 rw[g,(uiJ x d j lt).2];exact vo
section Native
open ubY ubY.ubN ucP udk
open ucB ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
lemma uAim {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativeFlatBetaData S p q r)(bn:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(aB:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x) :
  ∃ liftY:L[X],liftY.derivative=0 /\
   BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) /\
   (((data.d.map jK).rootMultiplicity x)=0 -> ord x (extend jK data.R)<0 ->
    BetaExteriorPoleBound (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)) /\
   20*(-ord x (extend jK data.R))<=7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)
     +16*((data.d.map jK).rootMultiplicity x:ℤ)+20 /\
   (12*(-ord x (extend jK data.R))<=4*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+9 \/
    20*(-ord x (extend jK data.R))+3*(((D.gj 1).map jK).rootMultiplicity x:ℤ)<=
     7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+16*((data.d.map jK).rootMultiplicity x:ℤ)+10):=by
 let A:=(D.gj 2).map jK;let B:=(D.gj 1).map jK;let m:=(D.gj 0).map jK;let P:=p.map jK;let Q:=q.map jK;let R:=r.map jK;let M:=Ndom.map jK;let d:=data.d.map jK;let e:=data.e.map jK;let c:=data.source.map jK;let δ0:=S.p.comp (X^2);let δ:=δ0.map jK;let v:=extend jK (planeValue S);let k:=extend jK data.R;let l:=extend jK data.rootK
 have a (u:L[X]) (hn:u≠0):J u≠0 :=
  fun z=>hn ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have aa (u:K[X]) (hn:u≠0):u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn;have an:A≠0:=aa _ D.ucc;have ae:B≠0:=aa _ bn;have aw:Q≠0:=aa _ qn;have dn:d≠0:=aa _ data.d_ne;have en:e≠0:=aa _ data.e_ne;have δn:δ≠0:=aa _ (fun z=>S.hp ((uhb _).mp z))
 have δflat:δ.derivative=0:=by
  unfold δ δ0;rw[derivative_map,uif,Polynomial.map_zero]
 have mu:M.eval x≠0:=u0m x aB;have mn:M≠0:=fun z=>mu (by simp[z])
 have ah:ord x (J M)=0:=by rw[ord_algebraMap,rootMultiplicity_eq_zero mu,Nat.cast_zero]
 have w:k≠0:=(_root_.map_ne_zero (extend jK)).mpr data.R_ne;have kn:l≠0:=(_root_.map_ne_zero (extend jK)).mpr data.rootK_ne
 obtain ⟨liftY,flat,vn,vo,cn,pn,rn'⟩:=uCBe x (J A) (J B) (J m) (J P)
  (J Q) (J R) v (a _ an) (a _ aw)
 let V:=v+J liftY;change V≠0 at vn;let U:=S.R.map jK+δ*liftY;let h:=A*liftY^4+B*liftY^2+m;let o:=P+Q*liftY;let s:=R+Q*liftY^2;have hn:h≠0:=fun z=>cn (by simpa only [h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have pN:o≠0:=fun z=>pn (by simpa only [o,map_add,map_mul,map_zero] using congrArg J z)
 have rN:s≠0:=fun z=>rn' (by simpa only [s,map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have Vq:V=J U/J δ:=by
  have:=a _ δn;unfold V v planeValue U;simp only[map_div₀,extend_algebraMap,map_add,map_mul];change J (S.R.map jK)/J δ+J liftY=(J (S.R.map jK)+J δ*J liftY)/J δ;field_simp
 have un:U≠0:=fun z=>vn (by rw[Vq,z,map_zero,zero_div])
 have pd:P^2=(A*m).derivative:=by
  simpa only [P,A,m,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) p2
 have qd:Q^2=(A*B).derivative:=by
  simpa only [Q,A,B,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) q2
 have rd:R^2=(B*m).derivative:=by
  simpa only [R,B,m,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) r2
 obtain ⟨pS,rS⟩:=uDLt A B m P Q R liftY pd qd rd;let gj (j:Fin 3):=(D.gj j).map jK
 have n (j:Fin 3):δ∣(gj j*U).derivative:=by
  have aj:=congrArg (Polynomial.map jK) (uk2 S j);simp only[Polynomial.map_mul,<- derivative_map] at aj;change (gj j*S.R.map jK).derivative=δ*_ at aj;unfold U;rw[mul_add,derivative_add,aj,derivative_mul,derivative_mul,δflat,flat];simp only[zero_mul,mul_zero,add_zero];exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have au:δ∣(h*U).derivative:=by
  have aP:h*U=(A*U)*liftY^4+(B*U)*liftY^2+m*U:=by unfold h;ring
  rw[aP,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
   ufG,uc9,mul_zero,mul_zero,add_zero,add_zero]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (n 2) _) (dvd_mul_of_dvd_left (n 1) _)) (n 0)
 have aN:rationalDerivative (J A*V)=0\/0<= ord x (rationalDerivative (J A*V)):=by
  rw[Vq,<- mul_div_assoc,<- map_mul];exact u8Q x (A*U) δ δn δflat 0 (by simpa using n 2)
 have aO:rationalDerivative (J B*V)=0\/0<= ord x (rationalDerivative (J B*V)):=by
  rw[Vq,<- mul_div_assoc,<- map_mul];exact u8Q x (B*U) δ δn δflat 0 (by simpa using n 1)
 have pc:=uw6 x A h U δ o 0 0 un δn pN pS
  (by simpa using n 2) (by simpa using au)
 have rc:=uw6 x B h U δ s 0 0 un δn rN rS
  (by simpa using n 1) (by simpa using au)
 rw[<- Vq] at pc rc
 have ay:0<= ord x ((J o)^2*V):=by
  rw[ord_mul _ (pow_ne_zero 2 (a _ pN)) vn,ord_pow _ (a _ pN),ord_algebraMap];omega
 have az:0<= ord x ((J s)^2*V):=by
  rw[ord_mul _ (pow_ne_zero 2 (a _ rN)) vn,ord_pow _ (a _ rN),ord_algebraMap];omega
 have centre:J R=J Q*v^2:=by
  simpa only [R,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have rV:J s=J Q*V^2:=by
  simp only[s,V,map_add,map_mul,map_pow,add_pow_char _ _ 2];rw[centre];ring
 have aT:(J P)^2+J Q*J R=(J M)^2*l^2:=by
  simpa only [P,Q,R,M,l,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.determinant
 have ar:(J o)^2+J Q*J s=(J M)^2*l^2:=by
  simp only[o,s,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow];linear_combination aT+CharTwo.two_eq_zero (R:=Lx)*(J Q)^2*(J liftY)^2
 have qV:J Q*V+J o=J M*l:=by
  have h:(J Q*V+J o)^2=(J M*l)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow];rw[rV] at ar;linear_combination ar
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have aq:c=M*e^8+d^8:=by
  simpa only [c,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have ak:c.derivative=C (jK (Ndom.coeff 1))*e^8:=by
  simpa only [c,e,<- derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using
   congrArg (Polynomial.map jK) data.source_derivative
 have ac:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1;have srcD:c.derivative≠0:=by rw[ak];exact mul_ne_zero (C_ne_zero.mpr ac) (pow_ne_zero 8 en)
 have ad:c≠0:=fun z=>srcD (by rw[z,derivative_zero])
 have aS:IsCoprime d e:=data.coprime.map (Polynomial.mapRingHom jK);have av:=uADt M d e c (jK (Ndom.coeff 1)) ac aS aq ak x
 have al:c.rootMultiplicity x<=1:=by
  by_cases root:c.eval x=0
  .have unit:e.eval x≠0:=fun z=>(av.2 z) root
   have deriv:c.derivative.eval x≠0:=by rw[ak,eval_mul,eval_C,eval_pow];exact mul_ne_zero ac (pow_ne_zero 8 unit)
   have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero c x srcD;rw[rootMultiplicity_eq_zero deriv] at lo;omega
  .rw[rootMultiplicity_eq_zero root]
   omega
 have yu (pos:0< d.rootMultiplicity x):c.rootMultiplicity x=0:=by
  have h:=(av.1 ((rootMultiplicity_pos dn).mp pos));apply rootMultiplicity_eq_zero;change c.eval x≠0;rw[h.2.1];exact mul_ne_zero mu (pow_ne_zero 8 h.1)
 obtain ⟨gamma,ge,kform⟩:=data.rootK_form;have aC:gamma≠0:=by intro z;rw[z,zero_pow (by decide)] at ge;exact ue4.2.1 ge.symm
 have ai:J (C (jK gamma))≠0:=a _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr aC))
 have aJ:l=J A*(J (C (jK gamma))*k)^2:=by
  simpa only [l,A,k,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have aD:ord x l=(A.rootMultiplicity x:ℤ)+2*ord x k:=by
  rw[aJ,ord_mul _ (a _ an) (pow_ne_zero 2 (mul_ne_zero ai w)),ord_pow _ (mul_ne_zero ai w),
   ord_mul _ ai w,ord_algebraMap,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 let ab:=extend jK (rationalOdd (udN D)/(planeMap data.e)^4)
 have am:ab≠0:=(_root_.map_ne_zero (extend jK)).mpr (div_ne_zero data.odd_ne
  (pow_ne_zero 4 (fun z=>data.e_ne ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z)))))
 have qf:J Q=ab*(J d)^4:=by
  simpa only [Q,ab,d,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.wronskian_form
 have af:J (C (jK (Ndom.coeff 1)))*(J A*J B/J M)=ab^2*J c:=by
  simpa only [udN,A,B,M,c,ab,map_mul,map_div₀,map_pow,Polynomial.map_C,
   extend_algebraMap,Polynomial.map_mul] using congrArg (extend jK) data.coefficient_form
 have aL:=congrArg (ord x) qf;rw[ord_algebraMap,ord_mul _ am (pow_ne_zero 4 (a _ dn)),ord_pow _ (a _ dn),ord_algebraMap] at aL;have aM:=congrArg (ord x) af
 rw[ord_mul _ (a _ (C_ne_zero.mpr ac)) (div_ne_zero (mul_ne_zero (a _ an) (a _ ae)) (a _ mn)),
  ord_div _ (mul_ne_zero (a _ an) (a _ ae)) (a _ mn),ord_mul _ (a _ an) (a _ ae),ah,
  ord_mul _ (pow_ne_zero 2 am) (a _ ad),ord_pow _ am,ord_algebraMap,rootMultiplicity_C,
  ord_algebraMap,ord_algebraMap,ord_algebraMap] at aM
 have aG:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-
   c.rootMultiplicity x+8*d.rootMultiplicity x:=by omega
 let t:=J A*(J M)^3*J c*k^4/(J d)^8
 have aH:t≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (a _ an)
  (pow_ne_zero 3 (a _ mn))) (a _ ad)) (pow_ne_zero 4 w)) (pow_ne_zero 8 (a _ dn))
 have aI:J m=J A*v^4+J B*v^2+t:=by
  simpa only [m,A,B,v,M,c,k,d,t,map_add,map_mul,map_pow,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.quartic_value
 have ag:J h=J A*V^4+J B*V^2+t:=by
  simp only[h,map_add,map_mul,map_pow,aI]
  rw[show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
   show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
  ring
 have aA:ord x t=(A.rootMultiplicity x:ℤ)+c.rootMultiplicity x+4*ord x k-
   8*d.rootMultiplicity x:=by
  unfold t
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (a _ an) (pow_ne_zero 3 (a _ mn)))
   (a _ ad)) (pow_ne_zero 4 w)) (pow_ne_zero 8 (a _ dn)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (a _ an) (pow_ne_zero 3 (a _ mn))) (a _ ad)) (pow_ne_zero 4 w),
   ord_mul _ (mul_ne_zero (a _ an) (pow_ne_zero 3 (a _ mn))) (a _ ad),ord_mul _ (a _ an) (pow_ne_zero 3 (a _ mn)),
   ord_pow _ (a _ mn),ord_pow _ w,ord_pow _ (a _ dn),ah,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  ring
 have ao:=uCCI x A B h o Q s V (J M) l t (ord x k)
  (d.rootMultiplicity x) (c.rootMultiplicity x) an ae hn pN aw rN vn (a _ mn) kn aH vo ah
  (Int.natCast_nonneg _) ⟨Int.natCast_nonneg _,by exact_mod_cast al⟩
  (fun pos=>by exact_mod_cast yu (by exact_mod_cast pos))
  aD aG qV rV ag aA ay az aN aO
 have ap (pole:ord x k<0) :
   3*(-ord x k)<=(A.rootMultiplicity x:ℤ) \/
   20*(-ord x k)+3*(B.rootMultiplicity x:ℤ)-3*(c.rootMultiplicity x:ℤ)<=
      7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ):=by
  let lam:=J (C (jK (Ndom.coeff 1)));have aK:lam≠0:=a _ (C_ne_zero.mpr ac);have aE:ord x lam=0:=by unfold lam;rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have Md:rationalDerivative (J M)=lam:=by
   unfold M lam;rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
  have aV:=ao.middle_wronskian_contact
  have aU:5*(-ord x V)<= ord x (J A)+ord x (J B)-(c.rootMultiplicity x:ℤ)+8*(d.rootMultiplicity x:ℤ):=by
   rw[ord_algebraMap,ord_algebraMap];omega
  have aF:(ord x (J A)+ord x (J B)-(c.rootMultiplicity x:ℤ))%2=0:=by
   rw[ord_algebraMap,ord_algebraMap];omega
  have ax:J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*k^4/(J d)^8:=by
   unfold t at ag;rw[aq] at ag;simpa only [map_add,map_mul,map_pow] using ag
  have aQ:0<= ord x (J B):=by rw[ord_algebraMap];exact Int.natCast_nonneg _
  have aR:0<= ord x (J h):=by rw[ord_algebraMap];exact Int.natCast_nonneg _
  have n:=uBVB x (J A) (J B) (J h) V (J M) (J d) (J e) k lam
   (c.rootMultiplicity x) (d.rootMultiplicity x) (a _ an) (a _ ae) vn (a _ mn) (a _ dn) w aK ah aE Md aQ aR
   pole ax aU aF ⟨Int.natCast_nonneg _,by exact_mod_cast al⟩
  simpa only [BetaExteriorPoleBound,ord_algebraMap] using n
 refine ⟨liftY,flat,ao,?_,?_⟩
 . intro td h
   have b:=ap h;change d.rootMultiplicity x=0 at td;simpa only[td,Nat.cast_zero,mul_zero,add_zero,BetaExteriorPoleBound] using b
 change 20*(-ord x k)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+20 /\
   (12*(-ord x k)<=4*(A.rootMultiplicity x:ℤ)+9 \/
    20*(-ord x k)+3*(B.rootMultiplicity x:ℤ)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+10)
 by_cases h:ord x k<0
 . have g:=ap h
   have y: (c.rootMultiplicity x:ℤ)<=1:=by exact_mod_cast al
   clear*-g y;omega
 clear*-h;omega
lemma uA9e {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativeFlatBetaData S p q r)(b:D.gj 1≠0)(e:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(a:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x) :
  ∃ liftY:L[X],liftY.derivative=0 /\
   BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) /\
   (((data.d.map jK).rootMultiplicity x)=0 -> ord x (extend jK data.R)<0 ->
    BetaExteriorPoleClass (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)):=by
 obtain ⟨liftY,flat,row,poles,_⟩:=uAim data b e p2 c f x a;exact ⟨liftY,flat,row,fun t p=>(poles t p).to_class row.middle_nonnegative p row.source_order⟩
end Native
end
section
open Polynomial ubY ubY.ubN
open ucP ucB ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] (FractionRing L[X]))
lemma uCZl {D:ubN} {S:ubh D}
  {p q r:K[X]}(data:NativeFlatBetaData S p q r)(c:D.gj 1≠0)(t:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(o:q^2=(D.gj 2*D.gj 1).derivative)(v:r^2=(D.gj 1*D.gj 0).derivative)(aa:∀ i,D.k i<=4)(x:L) :
  let a:=(((D.gj 2).map jK).rootMultiplicity x:ℤ);let H:=ord x (J ((D.gj 1).map jK)/J (Ndom.map jK));let ρ:=ord x (extend jK data.R);let τ:=((data.d.map jK).rootMultiplicity x:ℤ);let f:=((data.source.map jK).rootMultiplicity x:ℤ);let θ:=((q.map jK).rootMultiplicity x:ℤ);let γ:=ord x (extend jK data.rootK)
  (∃ i:I,jK (BinaryIRSProfile.domain i)=x/\∃ m:ℤ,
   (D.k i=0 -> 0<= m)/\BetaNodeOrders (D.k i) a H ρ τ f θ γ m /\
    (0<τ -> BetaNodeRootOrder a H ρ τ m (ufX (D.k i)))) \/
  ((∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\∃ m:ℤ,
   BetaExteriorOrders a H ρ τ f θ γ m/\(τ=0 -> ρ<0 -> BetaExteriorPoleClass a H ρ f)):=by
 dsimp only
 by_cases j:∃ i:I,jK (BinaryIRSProfile.domain i)=x
 .obtain ⟨i,rfl⟩:=j
  refine Or.inl ⟨i,rfl,?_⟩;let k:=BinaryIRSProfile.domain i;have g:Ndom≠0:=fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega
  have n (p:K[X]) (hn:p≠0):planeMap p≠0 :=
   fun z=>hn ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z))
  have y:planeMap (D.gj 1)/planeMap Ndom≠0:=div_ne_zero (n _ c) (n _ g)
  have w:J ((D.gj 1).map jK)/J (Ndom.map jK)=extend jK (planeMap (D.gj 1)/planeMap Ndom):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  rw[w,ord_extend jK k _ y,ord_extend jK k _ data.R_ne,ord_extend jK k _ data.rootK_ne];simp only[<-eq_rootMultiplicity_map (jK).injective];obtain ⟨liftY,flat,jets,ne,row,shape⟩:=uCZm data i (aa i) c t p2 o v;let m:=-ord k (planeValue S+planeMap liftY)
  by_cases zero:D.k i=0
  .have r:BetaNodeOrders 0 ((D.gj 2).rootMultiplicity k) (ord k (planeMap (D.gj 1)/planeMap Ndom))
     (ord k data.R) (data.d.rootMultiplicity k) (data.source.rootMultiplicity k) (q.rootMultiplicity k)
     (ord k data.rootK) m:=by simpa only [zero] using row
   refine ⟨max 0 m,fun _=>le_max_left _ _,?_,?_⟩
   .simpa only [zero] using r.zero_contact_truncate
   .intro b
    have l:ufX 0=0:=by decide
    rw[zero,l];have s:=shape (by exact_mod_cast b)
    exact r.zero_contact_root_shape_truncate b (by simpa only [zero,l] using s)
  .exact ⟨m,fun z=>(zero z).elim,row,fun b=>shape (by exact_mod_cast b)⟩
 have e (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun h=>j ⟨i,h⟩
 refine Or.inr ⟨e,?_⟩;have unit:=u0m x e;have g:Ndom.map jK≠0:=fun z=>unit (by rw[z,eval_zero])
 have ab:=(Polynomial.map_ne_zero_iff (jK).injective).mpr c;rw[uo4 _ ab g,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero];obtain ⟨liftY,flat,row,poles⟩:=uA9e data c t p2 o v x e;exact ⟨-ord x (extend jK (planeValue S)+J liftY),row,fun b=>poles (by exact_mod_cast b)⟩
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:K[X]}
private lemma uDA9 (a b c M s R d e V:E)(i:d≠0)(g:s=M*e^8+d^8)(f:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
 have h:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
  rw[g];field_simp[i]
 rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
  add_pow_char_pow V (M*R*e^2/d^2) 2 2,f,h]
 linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
local notation "I" => BinaryIRSProfile.Index
private lemma uCTs (i:I):
  Ndom≠0/\Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4;have a:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:Ndom≠0:=fun z=> a (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d;have p:=(rootMultiplicity_pos b).mpr (ujw i);exact ⟨b,by omega⟩
private lemma uCcE (x:K)(a b c M R V W:E)(e:a≠0)(k:b≠0)(d:M≠0)(h:R≠0)(i:V≠0)(f:a*W^4=c+b*V^2+a*M^3*R^4)(q:ord x b=ord x a)(v:0<= ord x c)(r:ord x M=1)(t:ord x V%2=1)(s:ord x a+2*ord x V<0\/ord x a+3+4*ord x R<0):False:=by
 let U:=b*V^2;let T:=a*M^3*R^4;have un:U≠0:=mul_ne_zero k (pow_ne_zero _ i);have o:T≠0:=mul_ne_zero (mul_ne_zero e (pow_ne_zero _ d)) (pow_ne_zero _ h)
 have z:ord x U=ord x a+2*ord x V:=by
  unfold U;rw[ord_mul _ k (pow_ne_zero _ i),ord_pow x i,q];ring
 have y:ord x T=ord x a+3+4*ord x R:=by
  unfold T
  rw[ord_mul _ (mul_ne_zero e (pow_ne_zero _ d)) (pow_ne_zero _ h),
     ord_mul _ e (pow_ne_zero _ d),ord_pow _ d,ord_pow _ h,r];ring
 have j:U+T≠0/\ord x (U+T)=min (ord x U) (ord x T):=by
  by_cases l:ord x U< ord x T
  .rw[min_eq_left l.le]
   exact uiJ x un o l
  have m:ord x T< ord x U:=by omega
  rw[add_comm,min_eq_right m.le];exact uiJ x o un m
 have g:U+T+c≠0/\ord x (U+T+c)=ord x (U+T):=by
  by_cases n:c=0
  .rw[n,add_zero]
   exact ⟨j.1,rfl⟩
  exact uiJ x j.1 n (by omega)
 change a*W^4=c+U+T at f;rw[add_assoc,add_comm c] at f;rw[<-f] at g
 have p:W≠0:=by
  intro w;exact g.1 (by rw[w,zero_pow (by decide),mul_zero])
 rw[ord_mul _ e (pow_ne_zero _ p),ord_pow _ p] at g;omega
private lemma uCRi {a H ρ τ y θ γ m:ℤ}(B:BetaNodeOrders 1 a H ρ τ y θ γ m)(D:8*a+20*ρ-8*τ = -8)(l:H<= a):H+1=a/\m%2=1/\0< m/\(a<2*m\/a+3+4*ρ<0):=by
 have c:=B.off_numerator_pole;have ha:=B.leading_nonnegative;have i:=B.numerator_order;have j:=B.wronskian_order;have f:=B.determinant_order;have g:=B.middle_lower;have d:=B.middle_wronskian_contact;have e:=B.plane_pole
 have b:ufX 1<=a+3+y+4*ρ-8*τ \/
   a-4*m<=a+3+y+4*ρ-8*τ\/1+H-2*m<=a+3+y+4*ρ-8*τ:=by
  by_contra! h
  have:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1;omega
 norm_num[uqe,ufX,uhx] at c e b d
 by_cases z:τ=0
 .have:=c z (by omega);omega
 have k:y=1:=B.source_order.trans (ite_eq_left (by omega))
 clear B;have eq:m=2*τ-ρ-1:=by rcases b with h|h|h<;>omega
 omega
lemma NativeFlatBetaData.uCRh (B:NativeFlatBetaData S p q r)(i:I)(b:K[X])(g:D.gj 1≠0)(c:BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
    (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
    (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap b))):
  let x:=BinaryIRSProfile.domain i
  D.k i=1->8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ) = -8 ->
   ((D.gj 2).rootMultiplicity x:ℤ)+1<= ord x (planeMap (D.gj 1)/planeMap Ndom):=by
 intro x one hard;rw[one] at c
 generalize m:BinaryIRSProfile.domain i=x' at c
 rw[<-m] at c;dsimp only[x] at hard ⊢
 by_contra! bad
 obtain ⟨hb,odd,positive,neg⟩:=uCRi c hard (by omega)
 obtain ⟨mn,ms⟩:=uCTs i
 have a (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have j:ord x (planeMap Ndom)=1:=by rw[ord_algebraMap,ms,Nat.cast_one]
 rw[ord_div _ (a _ g) (a _ mn),j] at hb;rw[show BinaryIRSProfile.domain i=x from rfl] at hb odd positive neg
 have f:planeValue S≠0:=by
  intro h;rw[h,zero_add,ord_algebraMap] at positive;omega
 have ve:ord x (planeValue S+planeMap b)=ord x (planeValue S):=by
  by_cases z:planeMap b=0
  .rw[z,add_zero]
  by_cases h:planeValue S+planeMap b=0
  .rw[h] at odd
   simp[ord] at odd;rw[<- C_1,rootMultiplicity_C] at odd;omega
  have y:0<= ord x (planeMap b):=by rw[ord_algebraMap];positivity
  have n:=ulG x f z h;exact (uiJ x f z (by omega)).2
 rw[ve] at odd neg
 have l:=uDA9 (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
  (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
  (a _ B.d_ne) (by simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form)
  B.quartic_value
 apply uCcE x _ _ _ _ _ _ _ (a _ D.ucc) (a _ g) (a _ mn) B.R_ne f l
 .rw[ord_algebraMap x (D.gj 2)];omega
 .rw[ord_algebraMap];positivity
 .exact j
 .omega
 .rw[ord_algebraMap];omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaKOne42
