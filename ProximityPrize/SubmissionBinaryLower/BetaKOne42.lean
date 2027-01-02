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
private lemma nz (p:F[X]) (a:p≠0):ι p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr a
lemma u84 (A:E) (j:ℕ):
  (∃ B:E,A=B^(2^j)) \/
   ∃ i< j,∃ B:E,rationalDerivative B≠0/\A=B^(2^i):=by
 induction j generalizing A with
 | zero=>exact Or.inl ⟨A,by simp⟩
 | succ j ih=>
  by_cases h:rationalDerivative A=0
  ·obtain⟨B,e⟩:=(uh9 A).mp h
   rcases ih B with ⟨C,a⟩|⟨i,c,C,a,b⟩
   ·left
    exact⟨C,by rw[e,a,<-pow_mul,Nat.pow_succ]⟩
   ·right
    exact⟨i+1,by omega,C,a,by rw[e,b,<-pow_mul,Nat.pow_succ]⟩
  ·right
   exact⟨0,Nat.zero_lt_succ _,A,h,by simp⟩
lemma utG {B:E} (d:B≠0) (e:rationalDerivative B≠0):
  jO (rationalDerivative B/B)<=-1:=by
 obtain⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] B
 have a:=nonZeroDivisors.ne_zero qn
 have b:p≠0:=fun z=>d (by rw[<-repr,z,map_zero,zero_div])
 have c:(p*q).derivative≠0:=fun z=>e
  (by rw[<-repr,uv8 _ _ (nz _ a),z,map_zero,zero_div])
 have f:rationalDerivative B/B=ι ((p*q).derivative)/ι (p*q):=by
  rw[<-repr,uv8 _ _ (nz _ a),map_mul ι p q]
  field_simp[nz _ b,nz _ a]<;>ring
 have g:=natDegree_derivative_lt (fun z=>c (derivative_of_natDegree_zero z))
 rw[f,ufz (nz _ c) (nz _ (mul_ne_zero b a)),spatialDegree_algebraMap,
  spatialDegree_algebraMap]
 omega
lemma drC (x:F) {B:E} (a:B≠0) (b:rationalDerivative B≠0):
  -(ord x B%2)<=ord x (rationalDerivative B/B):=by
 rw[Xq x b a]
 have h:=ugV x a b
 omega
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
noncomputable def HQ (v:E):Finset F:=
 (ratModel v).num.roots.toFinset∪(ratModel v).denom.roots.toFinset
omit [CharP F 2] [PerfectRing F 2] in
lemma Fh [IsAlgClosed F] (v:E) (S:Finset F)
  (a:HQ v⊆S):
  (∑ x∈S,ord x v)=jO v:=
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
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma agx {u:E} (a:u≠0):ext u≠0:=
 (_root_.map_ne_zero ext).mpr a
lemma adZ {f:K[X]} (a:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr a
noncomputable def apk (data:A.OR B r):E:=
 ji B.den*((ji (C A.gamma))^2*ji (D.gj 2))*
  (A.bcW B)^2*data.S/((A.apl B)^2*A.Rq B)
noncomputable def aQ5 (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 ji (A.tA B)*ji A.lU.den/(A.arz B)
noncomputable def rho (data:A.OR B r):EL:=
 ext (ji B.den)*(ext (A.aeo B)*ext (A.apl B))^4 /
  (ext (A.apl B)*ext data.S*ext (A.Rq B))
lemma aXd (data:A.OR B r):rho data≠0:=
 div_ne_zero
  (mul_ne_zero (agx (adZ B.abU))
   (pow_ne_zero _ (mul_ne_zero (agx data.abU) (agx data.aMX))))
  (mul_ne_zero (mul_ne_zero (agx data.aMX) (agx data.aL9))
   (agx (A.ulL B)))
lemma uwA (data:A.OR B r):
  rho data+1=ext (apk data)+ext (aQ5 A B):=by
 let v:=ext (A.apl B)
 let f:=ext data.S
 let y:=ext (A.Rq B)
 have g:v≠0:=agx data.aMX
 have e:f≠0:=agx data.aL9
 have h:y≠0:=agx (A.ulL B)
 have d:=mul_ne_zero (mul_ne_zero g e) h
 have a:apk data=data.bcM/(A.apl B*data.S*A.Rq B):=by
  unfold apk CQ.OR.bcM
  field_simp[data.aMX,data.aL9,A.ulL B]
 have b:aQ5 A B=data.bF2/(A.apl B*data.S*A.Rq B):=by
  unfold aQ5 CQ.OR.bF2 CQ.aeo
  field_simp[B.next_ne,data.aOH,data.aMX,data.aL9,A.ulL B]
 have c:=congrArg ext data.fz9
 simp only[map_add,map_mul,map_pow] at c
 calc
  rho data+1 =
    (v*f*y+ext (ji B.den)*(ext (A.aeo B)*v)^4)/(v*f*y):=by
   unfold rho
   change _/(v*f*y)+1=_
   rw[add_div,div_self d,add_comm]
  _=(ext data.bcM+ext data.bF2)/(v*f*y):=by
   rw[show v*f*y+ext (ji B.den)*(ext (A.aeo B)*v)^4=_ from c]
  _=_:=by simp only[a,b,map_div₀,map_mul,add_div,v,f,y]
lemma u2r (data:A.OR B r) (z:L):
  let d:=ord z (ext (A.aeo B))
  let g:=ord z (ext (ji (A.tA B)))
  let v:=ord z (ext (A.apl B))
  let k:=ord z (ext data.S)
  let a:=ord z (ext (ji (D.gj 2)))
  let n:=ord z (ext (ji B.den))
  let m:=ord z (ext (ji A.lU.den))
  let y:=ord z (ext (A.Rq B))
  let l:=ord z (ext (A.arz B))
  ord z (ext (apk data))=n+a+2*(g-3*d)+k-2*v-y /\
   ord z (ext (aQ5 A B))=g+m-l:=by
 have f:=data.aMX
 have e:=data.aL9
 have h:=A.ulL B
 have b (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have j:apk data=data.bcM/(A.apl B*data.S*A.Rq B):=by
  unfold apk CQ.OR.bcM
  field_simp
 constructor
 ·have c:=(data.fAh z).1
  rw[j,map_div₀,map_mul,map_mul,
   Xq z (b _ data.fGe) (mul_ne_zero (mul_ne_zero (b _ f) (b _ e)) (b _ h)),
   sC z (mul_ne_zero (b _ f) (b _ e)) (b _ h),sC z (b _ f) (b _ e)]
  linarith only[c]
 ·unfold aQ5
  rw[map_div₀,map_mul,Xq z
   (mul_ne_zero (b _ (adZ data.secondG_ne)) (b _ (adZ A.lU.abU)))
   (b _ data.aOH),sC z (b _ (adZ data.secondG_ne)) (b _ (adZ A.lU.abU))]
lemma b0a (data:A.OR B r) (x:L) (m:ℤ)
  {b:oY} (d:aaH b (data.Em x m)):
  let n:=data.Em x m
  ord x (rho data)=n.secondDenominator+n.determinantRoot -
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=by
 let n:=data.Em x m
 change ord x (rho data)=n.secondDenominator+n.determinantRoot -
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
 have c:=agx data.abU
 have a:=agx data.aMX
 have e:=agx data.aL9
 have g:=agx (A.ulL B)
 have f:=agx (adZ B.abU)
 rw[rho,Xq x (mul_ne_zero f (pow_ne_zero 4 (mul_ne_zero c a))) (mul_ne_zero (mul_ne_zero a e) g),
  sC x f (pow_ne_zero 4 (mul_ne_zero c a)),tI x (mul_ne_zero c a),
  sC x c a,sC x (mul_ne_zero a e) g,sC x a e]
 change n.secondDenominator+(4:ℤ)*(n.terminalDenominator+n.terminalVOrder) -
  (n.terminalVOrder+n.resultantDirection+n.finalSource)=_
 linarith only[d.V_eq,d.S_eq,d.det_eq]
lemma mkS (data:A.OR B r) (j:ℕ) (d:3<=j):
  (j=3/\∃ f:EL,rho data=f^4) \/
  (4<=j/\∃ f:EL,rho data=f^(2^(j-2))) \/
  ∃ l:ℕ,(l+3<=j\/(j=3/\l=1)) /\
   ∃ f:EL,rationalDerivative f≠0/\rho data=f^(2^l):=by
 by_cases h:j=3
 ·subst j
  rcases u84 (rho data) 2 with ⟨f,a⟩ | ⟨l,c,f,b,a⟩
  ·exact Or.inl ⟨rfl,f,a⟩
  ·exact Or.inr (Or.inr ⟨l,by omega,f,b,a⟩)
 ·rcases u84 (rho data) (j-2) with ⟨f,a⟩ | ⟨l,c,f,b,a⟩
  ·exact Or.inr (Or.inl ⟨by omega,f,a⟩)
  ·exact Or.inr (Or.inr ⟨l,Or.inl (by omega),f,b,a⟩)
lemma hRp (data:A.OR B r) (j:ℕ) (o:4<=j)
  (e:K[X]) (b:B.den=e^(2^j)) (f:EL) (g:rho data=f^(2^(j-2))):
  ∃ C₄:EL,C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B) /\
   (ext (ji e))^(2^(j-2))*(ext (A.aeo B)*ext (A.apl B))/C₄=f^(2^(j-4)):=by
 let t:=(ext (ji e))^(2^(j-2))*(ext (A.aeo B)*ext (A.apl B))
 let a:=f^(2^(j-4))
 let den:=ext (A.apl B)*ext data.S*ext (A.Rq B)
 have k:f≠0:=by
  intro l
  exact aXd data (by rw[g,l,zero_pow (by positivity)])
 have p:a≠0:=pow_ne_zero _ k
 have d:den≠0:=mul_ne_zero (mul_ne_zero (agx data.aMX) (agx data.aL9))
  (agx (A.ulL B))
 have m:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add,Nat.sub_add_cancel (by omega)]
 have c:(2:ℕ)^(j-4)*4=2^(j-2):=by
  rw[<- show (2:ℕ)^2=4 by decide,<- pow_add]
  congr 1
  omega
 have h:t^4=rho data*den:=by
  rw[rho]
  change t^4=(_/den)*den
  rw[div_mul_cancel₀ _ d]
  unfold t
  rw[mul_pow,<- pow_mul,m,b,map_pow,map_pow]
 have n:a^4=rho data:=by
  unfold a
  rw[<- pow_mul,c,<- g]
 have q:t≠0:=by
  intro z
  exact mul_ne_zero (aXd data) d (by rw[<- h,z,zero_pow (by decide)])
 refine⟨t/a, ?_, ?_⟩
 ·rw[div_pow,h,n]
  change rho data*den/rho data=den
  field_simp[aXd data]
 ·change t/(t/a)=a
  field_simp
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma uy8 (data:A.OR B r) (x:L) (m:ℤ)
  {c:oY} (d:aaH c (data.Em x m)):
  let n:=data.Em x m
  let G:=n.secondNumerator
  let w:=G-n.firstDirection
  let a:=n.determinantRoot
  let u:=2*n.terminalDenominator+n.finalSource
  0< G->a-u+w<0->n.leading+2*G<=a+2*w\/G+n.firstDenominator-n.crossPolynomial<=a-u+w:=by
 intro n G w a u p h
 have g:n.secondDenominator=0:=by
  rcases d.coprime_second with z|z
  ·exact False.elim ((ne_of_gt p) z)
  exact z
 have b:ord x (rho data)=a-u+w:=by
  have:=b0a data x m d
  change ord x (rho data)=n.secondDenominator+a-u+w at this
  simpa [g] using this
 have j:=uiJ x (aXd data) (one_ne_zero:(1:EL)≠0) (by rw[b,ord_one];exact h)
 have k:ext (apk data)≠0:=agx
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (adZ B.abU)
   (mul_ne_zero (pow_ne_zero _ (adZ (C_ne_zero.mpr A.gamma_ne))) (adZ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B)))
 have l:ext (aQ5 A B)≠0:=agx
  (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have o:ext (apk data)+ext (aQ5 A B)≠0:=by
  rw[<- uwA data]
  exact j.1
 have e:=ulG x k l o
 rw[<- uwA data,j.2,b] at e
 obtain⟨oa,ob⟩:=u2r data x
 change ord x (ext (apk data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (aQ5 A B))=G+n.firstDenominator-n.crossPolynomial at ob
 have f:ord x (ext (apk data))=n.leading+2*G-w-u:=by
  unfold w G u
  linarith only[oa,g,d.V_eq,d.S_eq,d.det_eq]
 rw[f,ob] at e
 rcases min_le_iff.mp e with q|q
 ·left;omega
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
structure bg4 (a H ρ τ yₙ θ γ m:ℤ):Prop where
 leading_nonnegative:0<=a
 middle_nonnegative:0<=H
 numerator_nonnegative:0<=τ
 source_order:0<=yₙ/\yₙ<=1
 source_unit_at_denominator_root:0<τ->yₙ=0
 determinant_order:γ=a+2*ρ
 wronskian_order:2*θ=a+H-yₙ+8*τ
 pole_nonnegative:0<=m
 determinant_regular:0<=γ
 plane_pole:m<=2*γ
 middle_wronskian_contact:5*m<=2*θ
 minimum_alternative:2*τ-ρ<=m\/8*τ+H-a-yₙ-4*ρ<=2*m\/8*τ<=a+yₙ+4*ρ
 leading_parity:a< m->(a-m)%2=0
 middle_parity:H< m->(H-m)%2=0
def bNJ (a H ρ b:ℤ):Prop:=
 3*(-ρ)<=a\/(b=0/\20*(-ρ)<=7*a-3*H)\/(b=1/\11*(-ρ)<=4*a)
def cN8 (a H ρ b:ℤ):Prop:=
 3*(-ρ)<=a\/20*(-ρ)+3*H-3*b<=7*a
lemma cN8.iPt {a H ρ b:ℤ}
  (h:cN8 a H ρ b) (e:0<=H) (d:ρ<0) (c:0<=b/\b<=1):
  bNJ a H ρ b:=by
 rcases h with h|h
 ·exact Or.inl h
 by_cases z:b=0
 ·exact Or.inr (Or.inl ⟨z,by omega⟩)
 ·exact Or.inr (Or.inr ⟨by omega,liX _ _ (by omega) (by omega)⟩)
lemma lNX (x:F) (A B C P Q R:F[X])
  (V W f b:E) (ρ τ yₙ:ℤ)
  (T:A≠0) (U:B≠0) (cn:C≠0) (D:P≠0) (qn:Q≠0) (rn:R≠0)
  (k:V≠0) (wn:W≠0) (kn:f≠0) (tn:b≠0)
  (m0:ord x V<=0) (y:ord x W=0)
  (τn:0<=τ) (w:0<=yₙ/\yₙ<=1) (yu:0<τ->yₙ=0)
  (t:ord x f=(A.rootMultiplicity x:ℤ)+2*ρ)
  (u:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-yₙ+8*τ)
  (qV:ι Q*V+ι P=W*f) (rV:ι R=ι Q*V^2)
  (r:ι C=ι A*V^4+ι B*V^2+b)
  (q:ord x b=(A.rootMultiplicity x:ℤ)+yₙ+4*ρ-8*τ)
  (l:0<=ord x ((ι P)^2*V)) (o:0<=ord x ((ι R)^2*V))
  (M:rationalDerivative (ι A*V)=0\/0<=ord x (rationalDerivative (ι A*V)))
  (N:rationalDerivative (ι B*V)=0\/0<=ord x (rationalDerivative (ι B*V))):
  bg4 (A.rootMultiplicity x) (B.rootMultiplicity x) ρ τ yₙ
   (Q.rootMultiplicity x) (ord x f) (-ord x V):=by
 let a:=(A.rootMultiplicity x:ℤ)
 let H:=(B.rootMultiplicity x:ℤ)
 let θ:=(Q.rootMultiplicity x:ℤ)
 let γ:=ord x f
 let m:= -ord x V
 have g (p:F[X]) (n:p≠0):ι p≠0:=(_root_.map_ne_zero_iff ι (IsFractionRing.injective F[X] E)).mpr n
 have hm:0<=m:=by dsimp only[m];omega
 have θr:=congrArg (ord x) rV
 rw[ord_algebraMap,sC _ (g _ qn) (pow_ne_zero 2 k),tI _ k,ord_algebraMap] at θr
 rw[sC _ (pow_ne_zero 2 (g _ D)) k,tI _ (g _ D),ord_algebraMap] at l
 rw[sC _ (pow_ne_zero 2 (g _ rn)) k,tI _ (g _ rn),ord_algebraMap] at o
 have f3:5*m<=2*θ:=by dsimp only[m,θ];omega
 have wc:=(u44 x (mul_ne_zero (g _ qn) k) (g _ D) (mul_ne_zero wn kn) qV).1
 rw[sC _ (g _ qn) k,sC _ wn kn,y,ord_algebraMap,ord_algebraMap,zero_add] at wc
 have f2:m<=2*γ:=by dsimp only[m,γ,θ] at f3 ⊢;omega
 have s:0<=γ:=by omega
 let c:=ι A*V^4
 let e:=ι B*V^2
 have O:c≠0:=mul_ne_zero (g _ T) (pow_ne_zero 4 k)
 have S:e≠0:=mul_ne_zero (g _ U) (pow_ne_zero 2 k)
 have wa:ord x c=a-4*m:=by
  unfold c
  rw[sC _ (g _ T) (pow_ne_zero 4 k),tI _ k,ord_algebraMap]
  dsimp only[a,m]
  ring
 have wb:ord x e=H-2*m:=by
  unfold e
  rw[sC _ (g _ U) (pow_ne_zero 2 k),tI _ k,ord_algebraMap]
  dsimp only[H,m]
  ring
 have z:ord x b=a+yₙ+4*ρ-8*τ:=q
 have f4:2*τ-ρ<=m\/8*τ+H-a-yₙ-4*ρ<=2*m\/8*τ<=a+yₙ+4*ρ:=by
  by_contra! wd
  have t1:ord x b< ord x c:=by rw[wa,z];omega
  have t2:ord x b< ord x e:=by rw[wb,z];omega
  have d:ord x (ι C)=ord x b:=by
   change ι C=c+e+b at r
   rw[r,show c+e+b=b+c+e by ring,u2Z x tn O S t1 t2]
  rw[ord_algebraMap,z] at d
  omega
 have j (p:F[X]) (D:p≠0)
   (reg:rationalDerivative (ι p*V)=0\/0<=ord x (rationalDerivative (ι p*V))):
   (p.rootMultiplicity x:ℤ)< m->((p.rootMultiplicity x:ℤ)-m)%2=0:=by
  intro wf
  by_contra! we
  have i:((p.rootMultiplicity x:ℤ)-m)%2=1:=by omega
  have po:=sC x (g _ D) k
  rw[ord_algebraMap] at po
  have eq:ord x (ι p*V)=(p.rootMultiplicity x:ℤ)-m:=by rw[po];unfold m;ring
  have v:=uq2 x (mul_ne_zero (g _ D) k) (by rw[eq];exact i)
  rcases reg with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   omega
 exact⟨Int.natCast_nonneg _,Int.natCast_nonneg _,τn,w,yu,t,u,hm,s,f2,f3,f4,
  j A T M,j B U N⟩
omit [PerfectRing F 2] in
lemma lNo (x:F) (a b c p q r v:E) (l:a≠0) (o:q≠0):
  ∃ liftY:F[X],liftY.derivative=0/\v+ι liftY≠0/\ord x (v+ι liftY)<=0 /\
   a*(ι liftY)^4+b*(ι liftY)^2+c≠0/\p+q*ι liftY≠0/\r+q*(ι liftY)^2≠0:=by
 have d:∃ y:F,v+ι (C y)≠0/\ord x (v+ι (C y))<=0:=by
  by_cases f:v=0
  ·refine⟨1,?_⟩
   simp[f]
  by_cases e:0< ord x v
  ·have ord:ord x (1:E)< ord x v:=by simpa using e
   have h:=uiJ x (one_ne_zero:(1:E)≠0) f ord
   refine⟨1,?_,?_⟩
   ·simpa only[map_one,C_1,add_comm] using h.1
   ·rw[C_1,map_one,add_comm,h.2,ord_one]
  ·refine⟨0,?_⟩
   exact⟨by simpa using f,by simpa using le_of_not_gt e⟩
 obtain⟨y,f,vo⟩:=d
 obtain⟨liftY,dy,jets,vs,co,pp,rr⟩:=eeH x y a b c p q r v l o
 refine⟨liftY,dy,vs,?_,co,pp,rr⟩
 have k:v+ι liftY=(v+ι (C y))+ι (liftY-C y):=by rw[map_sub];ring
 by_cases g:liftY-C y=0
 ·simpa [k,g] using vo
 have j:ι (liftY-C y)≠0:=fun z=>g ((IsFractionRing.injective F[X] E) (by rw[map_zero];exact z))
 have n:=(le_rootMultiplicity_iff g).mpr jets
 have m:ord x (v+ι (C y))< ord x (ι (liftY-C y)):=by
  rw[ord_algebraMap]
  omega
 rw[k,(uiJ x f j m).2]
 exact vo
section Ra
open lY lY.kA Hv VE
open Fl ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
lemma dsv {D:kA} {S:pX D} {p q r:K[X]}
  (data:alJ S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (wi:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x):
  ∃ liftY:L[X],liftY.derivative=0 /\
   bg4 (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (Ec S)+J liftY)) /\
   (((data.d.map jK).rootMultiplicity x)=0->ord x (extend jK data.R)<0 ->
    cN8 (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)) /\
   20*(-ord x (extend jK data.R))<=7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)
     +16*((data.d.map jK).rootMultiplicity x:ℤ)+20 /\
   (12*(-ord x (extend jK data.R))<=4*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+9 \/
    20*(-ord x (extend jK data.R))+3*(((D.gj 1).map jK).rootMultiplicity x:ℤ)<=
     7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)+16*((data.d.map jK).rootMultiplicity x:ℤ)+10):=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let C0:=(D.gj 0).map jK
 let P:=p.map jK
 let Q:=q.map jK
 let R:=r.map jK
 let M:=jF.map jK
 let d:=data.d.map jK
 let e:=data.e.map jK
 let a:=data.source.map jK
 let δ0:=S.p.comp (X^2)
 let δ:=δ0.map jK
 let v:=extend jK (Ec S)
 let l:=extend jK data.R
 let k:=extend jK data.rootK
 have c (u:L[X]) (hn:u≠0):J u≠0:=
  fun z=>hn ((IsFractionRing.injective L[X] Lx) (by rw[map_zero];exact z))
 have wd (u:K[X]) (hn:u≠0):u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:A≠0:=wd _ D.GV
 have wh:B≠0:=wd _ bn
 have wI:Q≠0:=wd _ qn
 have dn:d≠0:=wd _ data.d_ne
 have en:e≠0:=wd _ data.e_ne
 have δn:δ≠0:=wd _ (fun z=>S.hp ((uhb _).mp z))
 have δflat:δ.derivative=0:=by
  unfold δ δ0
  rw[derivative_map,uif,Polynomial.map_zero]
 have mu:M.eval x≠0:=u0m x wi
 have mn:M≠0:=fun z=>mu (by simp[z])
 have wa:ord x (J M)=0:=by rw[ord_algebraMap,rootMultiplicity_eq_zero mu,Nat.cast_zero]
 have rn:l≠0:=(_root_.map_ne_zero (extend jK)).mpr data.am0
 have kn:k≠0:=(_root_.map_ne_zero (extend jK)).mpr data.rootK_ne
 obtain⟨liftY,flat,vn,vo,cn,pn,rn'⟩:=lNo x (J A) (J B) (J C0) (J P)
  (J Q) (J R) v (c _ an) (c _ wI)
 let V:=v+J liftY
 change V≠0 at vn
 let U:=S.R.map jK+δ*liftY
 let h:=A*liftY^4+B*liftY^2+C0
 let p':=P+Q*liftY
 let r':=R+Q*liftY^2
 have hn:h≠0:=fun z=>cn (by simpa only[h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have pN:p'≠0:=fun z=>pn (by simpa only[p',map_add,map_mul,map_zero] using congrArg J z)
 have rN:r'≠0:=fun z=>rn' (by simpa only[r',map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have Vq:V=J U/J δ:=by
  have:=c _ δn
  unfold V v Ec U
  simp only[map_div₀,extend_algebraMap,map_add,map_mul]
  change J (S.R.map jK)/J δ+J liftY=(J (S.R.map jK)+J δ*J liftY)/J δ
  field_simp
 have un:U≠0:=fun z=>vn (by rw[Vq,z,map_zero,zero_div])
 have pd:P^2=(A*C0).derivative:=by
  simpa only[P,A,C0,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) p2
 have qd:Q^2=(A*B).derivative:=by
  simpa only[Q,A,B,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) q2
 have rd:R^2=(B*C0).derivative:=by
  simpa only[R,B,C0,Polynomial.map_pow,Polynomial.map_mul,<- derivative_map] using congrArg (Polynomial.map jK) r2
 obtain⟨pS,rS⟩:=mnd A B C0 P Q R liftY pd qd rd
 let gj (j:Fin 3):=(D.gj j).map jK
 have t (j:Fin 3):δ∣(gj j*U).derivative:=by
  have s:=congrArg (Polynomial.map jK) (uk2 S j)
  simp only[Polynomial.map_mul,<- derivative_map] at s
  change (gj j*S.R.map jK).derivative=δ*_ at s
  unfold U
  rw[mul_add,derivative_add,s,derivative_mul,derivative_mul,δflat,flat]
  simp only[zero_mul,mul_zero,add_zero]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have ws:δ∣(h*U).derivative:=by
  have wF:h*U=(A*U)*liftY^4+(B*U)*liftY^2+C0*U:=by unfold h;ring
  rw[wF,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
   ufG,RA,mul_zero,mul_zero,add_zero,add_zero]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (t 2) _) (dvd_mul_of_dvd_left (t 1) _)) (t 0)
 have wD:rationalDerivative (J A*V)=0\/0<=ord x (rationalDerivative (J A*V)):=by
  rw[Vq,<- mul_div_assoc,<- map_mul]
  exact u8Q x (A*U) δ δn δflat 0 (by simpa using t 2)
 have wE:rationalDerivative (J B*V)=0\/0<=ord x (rationalDerivative (J B*V)):=by
  rw[Vq,<- mul_div_assoc,<- map_mul]
  exact u8Q x (B*U) δ δn δflat 0 (by simpa using t 1)
 have pc:=uw6 x A h U δ p' 0 0 un δn pN pS
  (by simpa using t 2) (by simpa using ws)
 have rc:=uw6 x B h U δ r' 0 0 un δn rN rS
  (by simpa using t 1) (by simpa using ws)
 rw[<- Vq] at pc rc
 have we:0<=ord x ((J p')^2*V):=by
  rw[sC _ (pow_ne_zero 2 (c _ pN)) vn,tI _ (c _ pN),ord_algebraMap]
  omega
 have wf:0<=ord x ((J r')^2*V):=by
  rw[sC _ (pow_ne_zero 2 (c _ rN)) vn,tI _ (c _ rN),ord_algebraMap]
  omega
 have centre:J R=J Q*v^2:=by
  simpa only[R,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have rV:J r'=J Q*V^2:=by
  simp only[r',V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[centre]
  ring
 have wL:(J P)^2+J Q*J R=(J M)^2*k^2:=by
  simpa only[P,Q,R,M,k,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.determinant
 have wr:(J p')^2+J Q*J r'=(J M)^2*k^2:=by
  simp only[p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  rw[mul_add,<- mul_assoc,<- sq,<- add_assoc,add_comm ((J P)^2) _,add_assoc,add_assoc,
   add_comm ((J Q)^2*(J liftY)^2) _,<- add_assoc,wL]
  have hz:(J Q)^2*(J liftY)^2+(J Q)^2*(J liftY)^2=0:=CharTwo.add_self_eq_zero _
  rw[add_assoc,hz,add_zero]
 have qV:J Q*V+J p'=J M*k:=by
  have h:(J Q*V+J p')^2=(J M*k)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[rV] at wr
   linear_combination wr
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have wk:a=M*e^8+d^8:=by
  simpa only[a,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have w:a.derivative=C (jK (jF.coeff 1))*e^8:=by
  simpa only[a,e,<- derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using
   congrArg (Polynomial.map jK) data.source_derivative
 have O:jK (jF.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have wu:a.derivative≠0:=by rw[w];exact mul_ne_zero (C_ne_zero.mpr O) (pow_ne_zero 8 en)
 have T:a≠0:=fun z=>wu (by rw[z,derivative_zero])
 have wK:IsCoprime d e:=data.coprime.map (Polynomial.mapRingHom jK)
 have wv:=dhA M d e a (jK (jF.coeff 1)) O wK wk w x
 have H:a.rootMultiplicity x<=1:=by
  by_cases wt:a.eval x=0
  ·have wJ:e.eval x≠0:=fun z=>(wv.2 z) wt
   have wx:a.derivative.eval x≠0:=by rw[w,eval_mul,eval_C,eval_pow];exact mul_ne_zero O (pow_ne_zero 8 wJ)
   have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero a x wu
   rw[rootMultiplicity_eq_zero wx] at lo
   omega
  ·rw[rootMultiplicity_eq_zero wt]
   omega
 have yu (wC:0< d.rootMultiplicity x):a.rootMultiplicity x=0:=by
  have h:=(wv.1 ((rootMultiplicity_pos dn).mp wC))
  apply rootMultiplicity_eq_zero
  change a.eval x≠0
  rw[h.2.1]
  exact mul_ne_zero mu (pow_ne_zero 8 h.1)
 obtain⟨gamma,ge,kform⟩:=data.rootK_form
 have wl:gamma≠0:=by intro z;rw[z,zero_pow (by decide)] at ge;exact ue4.2.1 ge.symm
 have o:J (C (jK gamma))≠0:=c _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr wl))
 have wy:k=J A*(J (C (jK gamma))*l)^2:=by
  simpa only[k,A,l,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have wm:ord x k=(A.rootMultiplicity x:ℤ)+2*ord x l:=by
  rw[wy,sC _ (c _ an) (pow_ne_zero 2 (mul_ne_zero o rn)),tI _ (mul_ne_zero o rn),
   sC _ o rn,ord_algebraMap,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 let N:=extend jK (Hj (St D)/(ji data.e)^4)
 have W:N≠0:=(_root_.map_ne_zero (extend jK)).mpr (div_ne_zero data.odd_ne
  (pow_ne_zero 4 ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] (FractionRing K[X]))).mpr data.e_ne)))
 have qf:J Q=N*(J d)^4:=by
  simpa only[Q,N,d,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.wronskian_form
 have af:J (C (jK (jF.coeff 1)))*(J A*J B/J M)=N^2*J a:=by
  simpa only[St,A,B,M,a,N,map_mul,map_div₀,map_pow,Polynomial.map_C,
   extend_algebraMap,Polynomial.map_mul] using congrArg (extend jK) data.coefficient_form
 have wA:=congrArg (ord x) qf
 rw[ord_algebraMap,sC _ W (pow_ne_zero 4 (c _ dn)),tI _ (c _ dn),ord_algebraMap] at wA
 have wB:=congrArg (ord x) af
 rw[sC _ (c _ (C_ne_zero.mpr O)) (div_ne_zero (mul_ne_zero (c _ an) (c _ wh)) (c _ mn)),
  Xq _ (mul_ne_zero (c _ an) (c _ wh)) (c _ mn),sC _ (c _ an) (c _ wh),wa,
  sC _ (pow_ne_zero 2 W) (c _ T),tI _ W,ord_algebraMap,rootMultiplicity_C,
  ord_algebraMap,ord_algebraMap,ord_algebraMap] at wB
 have wp:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-
   a.rootMultiplicity x+8*d.rootMultiplicity x:=by omega
 let m:=J A*(J M)^3*J a*l^4/(J d)^8
 have wq:m≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (c _ an)
  (pow_ne_zero 3 (c _ mn))) (c _ T)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (c _ dn))
 have ww:J C0=J A*v^4+J B*v^2+m:=by
  simpa only[C0,A,B,v,M,a,l,d,m,map_add,map_mul,map_pow,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.quartic_value
 have n:J h=J A*V^4+J B*V^2+m:=by
  simp only[h,map_add,map_mul,map_pow,ww]
  rw[show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
   show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
  ring
 have wg:ord x m=(A.rootMultiplicity x:ℤ)+a.rootMultiplicity x+4*ord x l-
   8*d.rootMultiplicity x:=by
  unfold m
  rw[Xq _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (c _ an) (pow_ne_zero 3 (c _ mn)))
   (c _ T)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (c _ dn)),
   sC _ (mul_ne_zero (mul_ne_zero (c _ an) (pow_ne_zero 3 (c _ mn))) (c _ T)) (pow_ne_zero 4 rn),
   sC _ (mul_ne_zero (c _ an) (pow_ne_zero 3 (c _ mn))) (c _ T),sC _ (c _ an) (pow_ne_zero 3 (c _ mn)),
   tI _ (c _ mn),tI _ rn,tI _ (c _ dn),wa,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  ring
 have F:=lNX x A B h p' Q r' V (J M) k m (ord x l)
  (d.rootMultiplicity x) (a.rootMultiplicity x) an wh hn pN wI rN vn (c _ mn) kn wq vo wa
  (Int.natCast_nonneg _) ⟨Int.natCast_nonneg _,by exact_mod_cast H⟩
  (fun wC=>by exact_mod_cast yu (by exact_mod_cast wC))
  wm wp qV rV n wg we wf wD wE
 have wj (OY:ord x l<0):
   3*(-ord x l)<=(A.rootMultiplicity x:ℤ) \/
   20*(-ord x l)+3*(B.rootMultiplicity x:ℤ)-3*(a.rootMultiplicity x:ℤ)<=
      7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ):=by
  let wc:=J (C (jK (jF.coeff 1)))
  have wz:wc≠0:=c _ (C_ne_zero.mpr O)
  have wn:ord x wc=0:=by unfold wc;rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have Md:rationalDerivative (J M)=wc:=by
   unfold M wc
   rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
  have wN:=F.middle_wronskian_contact
  have wM:5*(-ord x V)<=ord x (J A)+ord x (J B)-(a.rootMultiplicity x:ℤ)+8*(d.rootMultiplicity x:ℤ):=by
   rw[ord_algebraMap,ord_algebraMap]
   omega
  have wo:(ord x (J A)+ord x (J B)-(a.rootMultiplicity x:ℤ))%2=0:=by
   rw[ord_algebraMap,ord_algebraMap]
   omega
  have wb:J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*l^4/(J d)^8:=by
   unfold m at n
   rw[wk] at n
   simpa only[map_add,map_mul,map_pow] using n
  have wG:0<=ord x (J B):=by rw[ord_algebraMap];exact Int.natCast_nonneg _
  have wH:0<=ord x (J h):=by rw[ord_algebraMap];exact Int.natCast_nonneg _
  have t:=liT x (J A) (J B) (J h) V (J M) (J d) (J e) l wc
   (a.rootMultiplicity x) (d.rootMultiplicity x) (c _ an) (c _ wh) vn (c _ mn) (c _ dn) rn wz wa wn Md wG wH
   OY wb wM wo ⟨Int.natCast_nonneg _,by exact_mod_cast H⟩
  simpa only[cN8,ord_algebraMap] using t
 refine⟨liftY,flat,F,?_,?_⟩
 · intro td h
   have b:=wj h
   change d.rootMultiplicity x=0 at td
   simpa only[td,Nat.cast_zero,mul_zero,add_zero,cN8] using b
 change 20*(-ord x l)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+20 /\
   (12*(-ord x l)<=4*(A.rootMultiplicity x:ℤ)+9 \/
    20*(-ord x l)+3*(B.rootMultiplicity x:ℤ)<=7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+10)
 by_cases h:ord x l<0
 · have g:=wj h
   have y:(a.rootMultiplicity x:ℤ)<=1:=by exact_mod_cast H
   clear*-g y;omega
 clear*-h;omega
lemma flh {D:kA} {S:pX D} {p q r:K[X]}
  (data:alJ S p q r) (b:D.gj 1≠0) (e:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (c:q^2=(D.gj 2*D.gj 1).derivative)
  (f:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (a:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x):
  ∃ liftY:L[X],liftY.derivative=0 /\
   bg4 (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (Ec S)+J liftY)) /\
   (((data.d.map jK).rootMultiplicity x)=0->ord x (extend jK data.R)<0 ->
    bNJ (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)):=by
 obtain⟨liftY,flat,row,poles,_⟩:=dsv data b e p2 c f x a
 exact⟨liftY,flat,row,fun t p=>(poles t p).iPt row.middle_nonnegative p row.source_order⟩
end Ra
end
section
open Polynomial lY lY.kA
open Hv Fl ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] (FractionRing L[X]))
lemma hWa {D:kA} {S:pX D}
  {p q r:K[X]} (data:alJ S p q r) (o:D.gj 1≠0) (A:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (y:q^2=(D.gj 2*D.gj 1).derivative)
  (B:r^2=(D.gj 1*D.gj 0).derivative) (l:∀ i,D.k i<=4) (x:L):
  let a:=(((D.gj 2).map jK).rootMultiplicity x:ℤ)
  let H:=ord x (J ((D.gj 1).map jK)/J (jF.map jK))
  let ρ:=ord x (extend jK data.R)
  let τ:=((data.d.map jK).rootMultiplicity x:ℤ)
  let g:=((data.source.map jK).rootMultiplicity x:ℤ)
  let θ:=((q.map jK).rootMultiplicity x:ℤ)
  let γ:=ord x (extend jK data.rootK)
  (∃ i:I,jK (BinaryIRSProfile.domain i)=x/\∃ m:ℤ,
   (D.k i=0->0<=m)/\aOI (D.k i) a H ρ τ g θ γ m /\
    (0<τ->cqV a H ρ τ m (ufX (D.k i)))) \/
  ((∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\∃ m:ℤ,
   bg4 a H ρ τ g θ γ m/\(τ=0->ρ<0->bNJ a H ρ g)):=by
 dsimp only
 by_cases e:∃ i:I,jK (BinaryIRSProfile.domain i)=x
 ·obtain⟨i,rfl⟩:=e
  refine Or.inl ⟨i,rfl,?_⟩
  let k:=BinaryIRSProfile.domain i
  have t:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
  have w (p:K[X]) (hn:p≠0):ji p≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] (FractionRing K[X]))).mpr hn
  have f:ji (D.gj 1)/ji jF≠0:=div_ne_zero (w _ o) (w _ t)
  have c:J ((D.gj 1).map jK)/J (jF.map jK)=extend jK (ji (D.gj 1)/ji jF):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  rw[c,aWQ jK k _ f,aWQ jK k _ data.am0,aWQ jK k _ data.rootK_ne]
  simp only[<-eq_rootMultiplicity_map (jK).injective]
  obtain⟨liftY,flat,jets,ne,row,shape⟩:=l5g data i (l i) o A p2 y B
  let m:= -ord k (Ec S+ji liftY)
  by_cases zero:D.k i=0
  ·have r:aOI 0 ((D.gj 2).rootMultiplicity k) (ord k (ji (D.gj 1)/ji jF))
     (ord k data.R) (data.d.rootMultiplicity k) (data.source.rootMultiplicity k) (q.rootMultiplicity k)
     (ord k data.rootK) m:=by simpa only[zero] using row
   refine⟨max 0 m,fun _=>le_max_left _ _,?_,?_⟩
   ·simpa only[zero] using r.ibb
   ·intro n
    have v:ufX 0=0:=by decide
    rw[zero,v]
    have s:=shape (by exact_mod_cast n)
    exact r.iaR n (by simpa only[zero,v] using s)
  ·exact⟨m,fun z=>(zero z).elim,row,fun n=>shape (by exact_mod_cast n)⟩
 have b (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun h=>e ⟨i,h⟩
 refine Or.inr ⟨b,?_⟩
 have j:=u0m x b
 have t:jF.map jK≠0:=fun z=>j (by rw[z,eval_zero])
 have u:=(Polynomial.map_ne_zero_iff (jK).injective).mpr o
 rw[uo4 _ u t,rootMultiplicity_eq_zero j,Nat.cast_zero,sub_zero]
 obtain⟨liftY,flat,row,poles⟩:=flh data o A p2 y B x b
 exact⟨-ord x (extend jK (Ec S)+J liftY),row,fun n=>poles (by exact_mod_cast n)⟩
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
variable {D:kA} {S:pX D} {p q r:K[X]}
private lemma mgw (a b c M s R d e V:E) (j:d≠0)
  (g:s=M*e^8+d^8)
  (f:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
 have h:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
  rw[g]
  field_simp[j]
 rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
  add_pow_char_pow V (M*R*e^2/d^2) 2 2,f,h]
 linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
local notation "I" => BinaryIRSProfile.Index
private lemma l1n (i:I):
  jF≠0/\jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨line,mu,_⟩:=ue4
 have a:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have b:jF≠0:=fun z=>a (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF
  (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos b).mpr (ujw i)
 exact⟨b,by omega⟩
private lemma l7i (x:K) (a b c M R V W:E)
  (h:a≠0) (l:b≠0) (g:M≠0) (j:R≠0) (k:V≠0)
  (d:a*W^4=c+b*V^2+a*M^3*R^4)
  (s:ord x b=ord x a) (y:0<=ord x c) (t:ord x M=1)
  (v:ord x V%2=1) (u:ord x a+2*ord x V<0\/ord x a+3+4*ord x R<0):False:=by
 let U:=b*V^2
 let T:=a*M^3*R^4
 have q:U≠0:=mul_ne_zero l (pow_ne_zero _ k)
 have p:T≠0:=mul_ne_zero (mul_ne_zero h (pow_ne_zero _ g)) (pow_ne_zero _ j)
 have A:ord x U=ord x a+2*ord x V:=by
  unfold U;rw[sC _ l (pow_ne_zero _ k),tI x k,s];ring
 have z:ord x T=ord x a+3+4*ord x R:=by
  unfold T
  rw[sC _ (mul_ne_zero h (pow_ne_zero _ g)) (pow_ne_zero _ j),
     sC _ h (pow_ne_zero _ g),tI _ g,tI _ j,t];ring
 have f:U+T≠0/\ord x (U+T)=min (ord x U) (ord x T):=by
  by_cases m:ord x U< ord x T
  ·rw[min_eq_left m.le]
   exact uiJ x q p m
  have n:ord x T< ord x U:=by omega
  rw[add_comm,min_eq_right n.le]
  exact uiJ x p q n
 have e:U+T+c≠0/\ord x (U+T+c)=ord x (U+T):=by
  by_cases o:c=0
  ·rw[o,add_zero]
   exact⟨f.1,rfl⟩
  exact uiJ x f.1 o (by omega)
 change a*W^4=c+U+T at d
 rw[add_assoc,add_comm c] at d
 rw[<-d] at e
 have r:W≠0:=by
  intro w
  exact e.1 (by rw[w,zero_pow (by decide),mul_zero])
 rw[sC _ h (pow_ne_zero _ r),tI _ r] at e
 omega
private lemma lZA {a H ρ τ y θ γ m:ℤ}
  (B:aOI 1 a H ρ τ y θ γ m)
  (D:8*a+20*ρ-8*τ = -8) (p:H<=a):H+1=a/\m%2=1/\0< m/\(a<2*m\/a+3+4*ρ<0):=by
 have c:=B.off_numerator_pole
 have g:=B.leading_nonnegative
 have l:=B.numerator_order
 have n:=B.wronskian_order
 have j:=B.determinant_order
 have k:=B.middle_lower
 have d:=B.middle_wronskian_contact
 have e:=B.plane_pole
 have b:ufX 1<=a+3+y+4*ρ-8*τ \/
   a-4*m<=a+3+y+4*ρ-8*τ\/1+H-2*m<=a+3+y+4*ρ-8*τ:=by
  by_contra! h
  have:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
  omega
 norm_num[uqe,ufX,uhx] at c e b d
 by_cases z:τ=0
 ·have:=c z (by omega);omega
 have o:y=1:=B.source_order.trans (ite_eq_left (by omega))
 clear B
 have f:m=2*τ-ρ-1:=by rcases b with h|h|h<;>omega
 omega
lemma alJ.lZz (B:alJ S p q r) (i:I)
  (a:K[X]) (l:D.gj 1≠0)
  (b:aOI (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) (ji (D.gj 1)/ji jF))
    (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
    (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (Ec S+ji a))):
  let x:=BinaryIRSProfile.domain i
  D.k i=1->8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ)=-8 ->
   ((D.gj 2).rootMultiplicity x:ℤ)+1<=ord x (ji (D.gj 1)/ji jF):=by
 intro x g c
 rw[g] at b
 generalize hx:BinaryIRSProfile.domain i=x' at b
 rw[<-hx] at b
 dsimp only[x] at c ⊢
 by_contra! n
 obtain⟨hb,odd,positive,neg⟩:=lZA b c (by omega)
 obtain⟨mn,ms⟩:=l1n i
 have f (P:K[X]) (hn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr hn
 have m:ord x (ji jF)=1:=by rw[ord_algebraMap,ms,Nat.cast_one]
 rw[Xq _ (f _ l) (f _ mn),m] at hb
 rw[show BinaryIRSProfile.domain i=x from rfl] at hb odd positive neg
 have j:Ec S≠0:=by
  intro h
  rw[h,zero_add,ord_algebraMap] at positive
  omega
 have s:ord x (Ec S+ji a)=ord x (Ec S):=by
  by_cases z:ji a=0
  ·rw[z,add_zero]
  by_cases h:Ec S+ji a=0
  ·rw[h] at odd
   simp[ord] at odd
   rw[<- C_1,rootMultiplicity_C] at odd
   omega
  have y:0<=ord x (ji a):=by rw[ord_algebraMap];positivity
  have t:=ulG x j z h
  exact(uiJ x j z (by omega)).2
 rw[s] at odd neg
 have o:=mgw (ji (D.gj 2)) (ji (D.gj 1)) (ji (D.gj 0))
  (ji jF) (ji B.source) B.R (ji B.d) (ji B.e) (Ec S)
  (f _ B.d_ne) (by simpa only[map_add,map_mul,map_pow] using congrArg ji B.source_form)
  B.quartic_value
 apply l7i x _ _ _ _ _ _ _ (f _ D.GV) (f _ l) (f _ mn) B.am0 j o
 ·rw[ord_algebraMap x (D.gj 2)];omega
 ·rw[ord_algebraMap];positivity
 ·exact m
 ·omega
 ·rw[ord_algebraMap];omega
