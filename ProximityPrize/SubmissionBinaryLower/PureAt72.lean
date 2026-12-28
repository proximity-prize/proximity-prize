import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.BinPack29
import ProximityPrize.SubmissionBinaryLower.BinPack25
import ProximityPrize.SubmissionBinaryLower.BinPack22
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uCc8 (x:L) {a b c P Q Z₀ J₀:EL}
 (an:a≠0) (qn:Q≠0) (jn:J₀≠0) (ha:ord x a=3) (hb:1≤ord x b)
 (hc:c=0 ∨ 3≤ord x c) (hq:ord x Q=7) (hj:ord x J₀=8)
 (rel:a*Z₀^2=b*P^2+c*Q^2) (det:P^2+J₀^2=Q*Z₀):
 P=0 ∨ 6≤ord x P:=by
 by_cases pn:P=0
 ·exact .inl pn
 right
 by_contra! hh
 obtain ⟨nz,od⟩:=uiJ x (pow_ne_zero 2 pn) (pow_ne_zero 2 jn)
  (by rw[ord_pow x pn,ord_pow x jn,hj];norm_num;omega)
 rw[det] at nz od
 have zn:=right_ne_zero_of_mul nz
 rw[ord_mul x qn zn,ord_pow x pn,hq] at od
 have ne:b*P^2+c*Q^2≠0:=rel ▸ mul_ne_zero an (pow_ne_zero 2 zn)
 have lo:=uhn x ne (u:=1+2*ord x P) (v:=17)
  (by
   by_cases bn:b=0
   ·left;rw[bn,zero_mul]
   right;rw[ord_mul x bn (pow_ne_zero 2 pn),ord_pow x pn];norm_num;omega)
  (by
   by_cases cn:c=0
   ·left;rw[cn,zero_mul]
   have cl:=hc.resolve_left cn
   right;rw[ord_mul x cn (pow_ne_zero 2 qn),ord_pow x qn,hq];norm_num;omega)
 rw[←rel,ord_mul x an (pow_ne_zero 2 zn),ord_pow x zn,ha] at lo
 norm_num at lo od
 omega
theorem uDLP (data:A.TerminalData B r) (input:NativeInputs A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (planeMap (D.gj 2)))=3)
 (hb:1≤ord x (ext (planeMap (D.gj 1))))
 (hq:ord x (ext (planeMap q))=7)
 (hk:ord x (ext A.terminalK)=7) :
 let M:=ext (planeMap Ndom)
 let V:=ext (planeValue s+planeMap (C (D.y i)))
 let a:=ext (planeMap (D.gj 2))
 let Q:=ext (planeMap q)
 let R0:=ext R
 let c:=ext (planeMap (C A.gamma))
 let rem:= a*V + (M/Q)*(c*a*R0)^2
 rem=0 ∨ 2≤ord x rem:=by
 intro M V a Q R0 c rem
 let y:=C (D.y i)
 let P:=ext (planeMap (p+q*y))
 let Z₀:=ext (planeMap (r+q*y^2))
 let d:=D.f1.eval y
 let J₀:=M*(ext A.terminalK)
 have nz (f:K[X]) (fn:f≠0):ext (planeMap f)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
 have an:=nz _ D.ucc
 have qn:Q≠0:=nz _ input.qn
 have mn:M≠0:=nz _ (fun h=> by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega)
 have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
 have jn:J₀≠0:=mul_ne_zero mn kn
 have hj:ord x J₀=8:=by
  rw[ord_mul x mn kn,hk,ulo x ⟨i,atNode⟩];decide
 have dc:ext (planeMap d)=0 ∨ 3≤ord x (ext (planeMap d)):=by
  by_cases dn:d=0
  ·left;rw[dn,map_zero,map_zero]
  right
  have low:2*D.k i-1≤d.rootMultiplicity (BinaryIRSProfile.domain i):=
   (le_rootMultiplicity_iff dn).mpr (uqS i)
  rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective]
  omega
 obtain ⟨ps,rs⟩:=urZ p q r y input.p2 input.q2 input.r2
 have eq:=uAWM (D.gj 2) (D.gj 1) d (p+q*y) q (r+q*y^2) ps input.q2 rs
 rw[add_assoc,CharTwo.add_eq_zero] at eq
 have rel:=congrArg (fun v:K[X]=>ext (planeMap v)) eq
 simp only[map_add,map_mul,map_pow] at rel
 have det:P^2+J₀^2=Q*Z₀:=by
  have dd:=congrArg (fun v:E=>ext v) data.det
  simp only[udG,map_div₀,map_add,map_pow,map_mul] at dd
  rw[div_eq_iff (pow_ne_zero 2 mn)] at dd
  unfold P J₀ Z₀ Q M
  rw[mul_pow,mul_comm _ ((ext A.terminalK)^2),←dd]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  linear_combination (ext (planeMap p))^2*CharTwo.two_eq_zero (R:=EL)
 have pay:=uCc8 x (P:=P) (Z₀:=Z₀) an qn jn ha hb dc hq hj (by simpa only[P,Z₀,Q,map_add,map_mul,map_pow] using rel) det
 have remeq:rem=a*P/Q:=by
  unfold rem V P
  rw[A.line]
  simp only[map_add,map_mul,map_div₀,map_pow]
  change a * (ext (planeMap p)/Q+c^2*M*a*R0^2/Q+ext (planeMap y))+
   M/Q*(c*a*R0)^2=a*(ext (planeMap p)+Q*ext (planeMap y))/Q
  field_simp[qn]
  linear_combination M*(c*a*R0)^2*CharTwo.two_eq_zero (R:=EL)
 rw[remeq]
 by_cases pn:P=0
 ·left;rw[pn,mul_zero,zero_div]
 right
 rw[ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn,ha,hq]
 have:=pay.resolve_left pn
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsPureAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucn in
private theorem odd72 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uB7a (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def uABf (D:ubN):Finset L:=
 (uo7 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def pure72 (D:ubN) (x:L):ℤ:=
 if x∈uABf D then 1 else 0
theorem uDAh (S:Finset L):
  ((∑ x∈S,pure72 D x:ℤ):ℚ)≤terminalCoordinates A B r 24:=by
 unfold pure72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uABf D)⊆uABf D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uABf D).card=(uo7 D).card:=by
  rw[uABf,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((uo7 D).card:ℚ)
 exact_mod_cast le

private theorem uBlz {m q d g h f t c : EL}
 (loc:m*d^4=c^4*t+g^4) (fact:q=f^2*t*h^2)
 (qn:q≠0) (dn:d≠0) :
 m/q=(c^2/(d^2*f*h))^2+g^4/(d^4*q):=by
 have fh:=qn
 rw[fact] at fh
 have hn:h≠0:=fun z=>fh (by rw[z,zero_pow (by decide),mul_zero])
 have fn:f≠0:=fun z=>fh (by rw[z,zero_pow (by decide),zero_mul,zero_mul])
 field_simp
 linear_combination f^2*h^2*loc - c^4*fact

private theorem uDdi (x:L) {F c h :EL}
 (r:F+c^2+h=0∨2≤ord x (F+c^2+h)) (hn:h≠0) (ho:2≤ord x h):
 rationalDerivative F=0 ∨ 2≤ord x (rationalDerivative F):=by
 have u:F+c^2=0∨2≤ord x (F+c^2):=by
  by_cases ne:F+c^2=0
  ·exact .inl ne
  right
  have eq:F+c^2+h+h=F+c^2:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z:=uhn x (eq.symm ▸ ne : F+c^2+h+h≠0) r (.inr ho)
  rwa[eq,min_self] at z
 have ds:rationalDerivative (F+c^2)=rationalDerivative F:=by
  rw[ufR,uhJ,add_zero]
 rw[←ds]
 by_cases dn:rationalDerivative (F+c^2)=0
 ·exact .inl dn
 have fn:F+c^2≠0:=fun z=>dn (by rw[z,umm])
 exact .inr (usS x fn dn 2 (u.resolve_left fn))

private theorem uDz5 (data:A.TerminalData B r) (input:NativeInputs A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (planeMap (D.gj 2)))=3)
 (hb:1≤ord x (ext (planeMap (D.gj 1))))
 (hq:ord x (ext (planeMap q))=7)
 (hk:ord x (ext A.terminalK)=7)
 (hg:ord x (ext (planeMap (A.secondG B)))=8)
 (hd:ord x (ext (planeMap B.den))=0)
 (hr:ord x (ext R)= -4) :
 let a:=ext (planeMap (D.gj 2))
 let V:=ext (planeValue s+planeMap (C (D.y i)))
 rationalDerivative (a*V)=0 ∨ 2≤ord x (rationalDerivative (a*V)):=by
 intro a V
 let M:=ext (planeMap Ndom)
 let d:=ext (planeMap B.den)
 let Q:=ext (planeMap q)
 let g:=ext (planeMap (A.secondG B))
 let h:=ext (planeMap A.G)
 let f:=ext B.next
 let t:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let c:=ext (planeMap (C A.gamma))
 let R0:=ext R
 have nz (v:K[X]) (vn:v≠0):ext (planeMap v)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
 have qn:Q≠0:=nz _ input.qn
 have dn:d≠0:=nz _ B.den_ne
 have gn:g≠0:=nz _ data.secondG_ne
 have an:a≠0:=nz _ D.ucc
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have rn:R0≠0:=by intro he;change ord x R0= -4 at hr;rw[he,uli] at hr;omega
 have fact:Q=f^2*t*h^2:=by
  have wf:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw[B.factor] at wf
  simpa only [Q,f,t,h,map_mul,map_pow] using congrArg ext wf
 have loc:M*d^4=c^4*t+g^4:=by
  have lo:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  simpa only [M,d,c,t,g,map_mul,map_pow,map_add] using congrArg (fun v:K[X]=>ext (planeMap v)) lo
 have rem:=uDLP data input i two x atNode ha hb hq hk
 change a*V+M/Q*(c*a*R0)^2=0 ∨ 2≤ord x (a*V+M/Q*(c*a*R0)^2) at rem
 rw[uBlz loc fact qn dn,add_mul,←mul_pow,←add_assoc] at rem
 have n1:=pow_ne_zero 4 gn
 have n2:=mul_ne_zero (pow_ne_zero 4 dn) qn
 have n3:=mul_ne_zero cn an
 have n4:=mul_ne_zero n3 rn
 have co:ord x c=0:=uiZ x _
 apply uDdi x rem (mul_ne_zero (div_ne_zero n1 n2) (pow_ne_zero 2 n4))
 rw[ord_mul x (div_ne_zero n1 n2) (pow_ne_zero 2 n4),ord_div x n1 n2,ord_pow x gn,
  ord_mul x (pow_ne_zero 4 dn) qn,ord_pow x dn,ord_pow x n4,ord_mul x n3 rn,ord_mul x cn an,co]
 change ord x a=3 at ha
 change ord x d=0 at hd
 change ord x Q=7 at hq
 change ord x g=8 at hg
 change ord x R0= -4 at hr
 rw[ha,hd,hq,hg,hr]
 norm_num
open ucn ubi ucP ujA
local notation (priority:=high) "X" => Polynomial.X
private theorem u1D {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:ubN) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[ulj,ubN.A0sh,ubN.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem uDjb (s:ubh D) (x:L) (i:BinaryIRSProfile.Index)
 (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (d:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=0 ∨
  2≤ord x (rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i)))))):
 (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0:=by
 let u:=(taylor (C (D.y i)) D.f0).coeff 4
 have eq:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=ext (planeMap u):=by
  rw[←map_mul,uh8,mul_add,ufR,us8,
   ←map_mul,ufU,derivative_mul,derivative_C,mul_zero,add_zero,←map_add]
  unfold u;rw[(u5W D (D.y i)).2]
 rw[eq] at d
 have mapEq:(taylor (C (D.y i)) D.f0).map (evalRingHom (BinaryIRSProfile.domain i))=
   taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))):=by rw[map_taylor];simp
 rw[←mapEq,coeff_map]
 change u.eval (BinaryIRSProfile.domain i)=0
 by_cases un:u=0
 ·rw[un,eval_zero]
 have up:ext (planeMap u)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>un ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
 have od:=d.resolve_left up
 rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at od
 exact (rootMultiplicity_pos un).mp (by omega)
private theorem p72 {n:TerminalPointNumbers} (p:TerminalPointRows .exception n)
 (hr:2*n.terminalDenominator+n.finalSource=7) (he:n.finalSource=1)
 (hg:n.secondNumerator=8):n.secondDenominator=0∧n.wronskianOrder=7∧0≤n.middle:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 have m:0≤n.middle:=by simpa [TerminalSiteKind.lowAllowance] using p.middle_lower
 omega
theorem uAHU (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (he:ord x (ext (A.terminalY B))=1)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=12)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=3)
  (hi:ucY D x=0) (hv:udQ D x=0):1≤pure72 D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl (by change 0<ord x (ext (planeMap (A.secondG B)));omega)
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  omega
 | exception i atNode ex =>
  obtain ⟨hd,hq,hb⟩:=p72 pr hr he hg
  change ord x (ext (planeMap Ndom))=1 at me
  change 0≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at hb
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
  have d:=uDz5 data input i two x atNode ha (by omega) hq hk hg hd (by omega)
  have z:=uDjb s x i atNode d
  have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at ha
   omega
  have cond:i∈uo7 D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,
    Or.inr ((odd72 D _).2.trans (uB7a _ _ D.ucc lead).2),z⟩
  have mem:x∈uABf D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[pure72,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsPureAt72

section ProofsLightExact72
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y : ℤ}
theorem uCST (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (zr:(e+u)%2=0 ∨ (e+u-1)%8=0)
 (yl: -((e+u)%8) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D+e-4 ≤ y ∧ (g-e ≤ y ∨ 2*D-g+3*e ≤ y))
 (no:0<g → i≤e)
 (mid:Middle69 i v k r e w g a) :
 0 ≤ 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have small:=mid.small
 have yl1:-4≤y:=by clear * - tw zr yl;omega
 have dl:-1≤D:=by clear * - lo;omega
 have bad' : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y < 0 → False:=by
  intro hx
  have bad : 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y≤-1:=by clear * - hx;omega
  rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : 0≤w ∨ -w≤k := by clear * - zero;omega
   have p17 : v=0 ∨ (2≤r ∧ w≤0) := by clear * - vn iv ii z3;omega
   have p19 : v=0 ∨ k=1-2*w ∨ 2+r-2*w≤2*k := by clear * - vn iv ii g0 three;omega
   have p20 : r≤0 ∨ 2≤r ∨ w≤0 ∨ 2≤w := by by_contra! h;exact small g0 (by omega) (by omega)
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   rcases p24 with ⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩
   ·rcases zl with u1p0|u1p0
    ·rcases p17 with u2p0|⟨u2p0,u2p1⟩
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0|u5p0|u5p0:=p20
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·obtain u2p0|u2p0:=p16
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·rcases p17 with u4p0|⟨u4p0,u4p1⟩
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·obtain u6p0|u6p0|u6p0|u6p0:=p20
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0,u7p0]
         ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u6p0]
        ·linarith only[eu,rn,ki,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0,u5p0]
       ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0|u5p0|u5p0:=p20
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
         ·linarith only[eu,u3p0,u5p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·have u3p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·obtain u4p0|u4p0:=p16
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
      ·obtain u4p0|u4p0|u4p0|u4p0:=p20
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,p5,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u3p0,u4p0]
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,en,p5,bad,g0,p23,u0p0,u0p1,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,vn,p8,bad,g0,wi,p23,u0p0,u0p1,u3p0,u4p0]
     ·linarith only[rn,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·obtain u2p0|u2p0:=p16
     ·linarith only[ii,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
     ·linarith only[ii,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·obtain u3p0|u3p0:=p16
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
     ·have u3p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[eu,p5,rn,p22,u0p0,u3p0]
      ·linarith only[ii,eu,p5,bad,g0,wi,p23,u0p0,u0p1,u1p0,u2p0,u3p0]
    ·obtain u2p0|u2p0|u2p0:=p19
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0:=p16
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
       ·linarith only[ii,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u2p0,u4p0]
      ·linarith only[eu,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0,u5p0]
        ·have u6p : ((r-e)/2)≤0 ∨ 1≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
         ·linarith only[ii,eu,p5,dl,yl1,bad,g0,p22,u0p0,u1p1,u2p0,u4p0,u5p0,u6p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p8,p22,u0p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,rn,dl,bad,g0,p23,u0p0,u1p0,u2p0,u4p0,u6p0]
        ·linarith only[ii,iv,p5,p8,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0]
       ·have u5p : ((r-e)/2)≤1 ∨ 2≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p22,u0p0,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u4p0,u6p0]
        ·linarith only[ii,iv,en,p5,yl1,bad,g0,p22,u0p0,u0p1,u1p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
  have gp:32≤g:=by clear * - gd ge;omega
  specialize no (by omega)
  rcases cs with ⟨gr,g1,g2,g3,g4⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  ·have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p18 : 2*g≤w+r ∨ 2*g-i≤r := by clear * - g1;omega
   obtain u0p0|u0p0:=p16
   ·obtain u1p0|u1p0:=p18
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u1p0]
    ·linarith only[ii,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
   ·obtain u1p0|u1p0:=p18
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u0p0,u1p0]
    ·linarith only[ii,iv,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
  ·obtain ⟨nd,ne,ng⟩:=ny hu hn (by omega)
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p19 : v=0 ∨ 2≤r := by clear * - vr vn iv ii;omega
   have p21 : a+2*g-w-r≤n ∨ 2*g-r-i≤2*n := by clear * - alt;omega
   have p23 : n-2*(n/2)≤1 := by clear * - hn;omega
   have p24 : 2*(n/2)≤D := by clear * - nd;omega
   have p27 : -e≤y := by clear * - yl hu en eu;omega
   obtain u0p0|u0p0:=p16
   ·obtain u1p0|u1p0:=p21
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u1p0]
    ·rcases ng with u2p0|u2p0
     ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u2p0]
     ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u1p0,u2p0]
   ·obtain u1p0|u1p0:=p21
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u0p0,u1p0]
    ·obtain u2p0|u2p0:=p19
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,ki,p8,bad,gp,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,p8,bad,no,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
  ·have p5 : r-e=2*((r-e)/2) := by clear * - er;omega
   have p8 : 4*v-3*i≤2*k-w := by clear * - so bn;omega
   have p10 : g=32*(g/32) := by clear * - gd;omega
   have p16 : v=0 ∨ e=1 := by clear * - ve vn iv ii;omega
   have p20 : v=0 ∨ a=1 := by clear * - va vn iv ii;omega
   have p22 : (k-r+w+e-8*((k-r+w+e)/8))≤4 := by clear * - tw zr yl ord zd en eu lo;omega
   have p23 : -(k-r+w+e-8*((k-r+w+e)/8))≤y := by clear * - tw zr yl ord zd en eu lo;omega
   have p24 : ((k-r+w+e-8*((k-r+w+e)/8))=0 ∧ -e≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=1 ∧ e-1≤D) ∨ ((k-r+w+e-8*((k-r+w+e)/8))=4 ∧ -e≤D) := by clear * - tw zr yl ord zd en eu lo;omega
   have u0p : ((r-e)/2)≤11 ∨ 12≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
   rcases u0p with u0p0|u0p0
   ·have u1p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
    rcases u1p with u1p0|u1p0
    ·rcases p24 with ⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩
     ·linarith only[ii,vn,eu,p8,an,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·linarith only[ii,vn,p8,an,dl,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·obtain u3p0|u3p0:=p16
      ·have u4p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·have u6p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,p5,p10,yl1,bad,gp,ww,p22,u0p0,u2p0,u2p1,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[vn,p5,an,p10,wr,wl,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
      ·obtain u4p0|u4p0:=p20
       ·have u5p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u3p0,u5p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u3p0,u5p0,u6p0,u7p0]
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,gp,wr,ww,p22,u1p0,u2p0,u3p0,u4p0,u6p0]
         ·have u7p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·linarith only[vn,eu,p5,p8,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u8p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[eu,p5,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u7p0]
        ·have u6p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,eu,p5,p8,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p5,dl,yl1,bad,wr,wl,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
    ·have u2p : ((k-r+w+e)/8)≤4 ∨ 5≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·linarith only[vn,eu,p5,p8,an,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0]
     ·have u3p : ((r-e)/2)≤10 ∨ 11≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[vn,iv,eu,p5,p8,an,dl,bad,gp,wr,wl,p23,u1p0,u2p0,u3p0]
      ·have u4p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[p5,p8,p10,dl,yl1,bad,no,gp,wl,ww,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
       ·linarith only[vn,iv,eu,p5,an,p10,wr,wl,u0p0,u1p0,u3p0,u4p0]
   ·rcases p24 with ⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩
    ·linarith only[ii,vn,eu,p5,p8,an,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·linarith only[ii,vn,p5,p8,an,dl,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·obtain u2p0|u2p0:=p16
     ·have u3p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,vn,p5,p8,an,p10,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u3p0,u4p0]
       ·have u5p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u4p0,u5p0]
        ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u3p0,u4p0,u5p0]
      ·have u4p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u3p0,u4p0]
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p5,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u6p0,u7p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u3p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p8,an,p10,yl1,bad,wr,wl,p22,u1p0,u1p1,u7p0]
        ·linarith only[vn,eu,p5,p8,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u5p0]
     ·obtain u3p0|u3p0:=p20
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : ((k-r+w+e)/8)≤3 ∨ 4≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u2p0,u6p0]
         ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
        ·have u6p : ((r-e)/2)≤20 ∨ 21≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·have u7p : (g/32)≤2 ∨ 3≤(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p : ((k-r+w+e)/8)≤10 ∨ 11≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·have u9p : ((r-e)/2)≤21 ∨ 22≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
            rcases u9p with u9p0|u9p0
            ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u2p0,u4p0,u5p0,u6p0,u8p0,u9p0]
            ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u2p0,u5p0,u7p0,u9p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,ww,p22,u1p0,u2p0,u3p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[ii,vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u7p0]
       ·have u5p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·linarith only[vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u4p0,u5p0]
      ·have u4p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p : v≤0 ∨ 1≤v := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·linarith only[ii,vn,eu,p8,p10,dl,yl1,bad,wr,ww,p22,u1p0,u2p0,u3p0,u6p0]
        ·have u6p : (g/32)≤1 ∨ 2≤(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p8,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·linarith only[vn,eu,p5,p8,dl,yl1,bad,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0]
 exact le_of_not_gt bad'
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLightExact72

section ProofsTLocalLong64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
theorem uCG3 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:l=1) :
  0≤7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;subst l;norm_num at ord cs ⊢;clear hj hl lj gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h4: 0≤ 1-i-v := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h17: 0≤ D+1 := by omega
 have h18: 0≤ g ∧ 0≤ -(g) := by omega
 have h19: 0≤ r+i-w := by omega
 have h20: 0≤ w ∨ 0≤ w+k := by omega
 have h21: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
 have h22: 0≤ -v ∨ 0≤ w ∨ 0≤ k+w-1 := by omega
 have h23: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w := by omega
 have h24: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ D := by omega
 have h25: 0≤ k-r+w-2 ∨ 0≤ -2-k+r-w ∨ 0≤ D := by omega
 by_contra! bad64
 have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
 obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0;linarith only[h11,h6,h7,hh1];obtain h23|h23:=h23;obtain h21|h21:=h21;linarith only[bad,h0,h1,h11,h18,h19,h21,h23,h7,hh1];linarith only[bad,h0,h1,h18,h21,h23,h4,h6];obtain hh3|hh3:=lt_or_ge i 1;obtain h20|h20:=h20;obtain hh6|hh6:=lt_or_ge e 1;linarith only[bad,h0,h18,h19,h2,h20,h23,h8,h9,hh6];obtain h24|h24|h24:=h24;linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6];obtain hh8|hh8:=lt_or_ge r 3;obtain h25|h25|h25:=h25;linarith only[h24,h25];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 1;linarith only[h11,h20,h25,h6,h8,hh10,hh3];linarith only[h11,hh10,hh6,hh8];linarith only[bad,h0,h11,h18,h2,h20,h24,h25,h8,h9,hh1];linarith only[bad,h0,h17,h18,h2,h20,h23,h6,h9,hh8];linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6];obtain h25|h25|h25:=h25;linarith only[bad,h0,h11,h18,h2,h23,h25,h4,h7,h9,hh1];obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;linarith only[h11,h20,h25,h6,hh7];obtain h22|h22|h22:=h22;linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7];linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7];linarith only[bad,h0,h18,h2,h22,h23,h25,h4,h6,h9];obtain h21|h21:=h21;linarith only[bad,h0,h11,h18,h2,h20,h21,h23,h25,h9,hh1];linarith only[bad,h0,h18,h2,h20,h21,h25,h4,h6,h9];linarith only[bad,h1,h11,h17,h18,h23,h4,h7,h8,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0: 0≤ i := by omega
 have h2: 0≤ b := by omega
 have h4: 0≤ 1-i-v := by omega
 have h6: 0≤ 1-e := by omega
 have h8: 0≤ k+i := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h19: 0≤ D+1 := by omega
 have h20: 0≤ g-16 := by omega
 have h23: 0≤ r-g := by omega
 have h24: 0≤ w+r-2*g ∨ 0≤ r+i-2*g := by omega
 by_contra! bad64
 have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
 obtain h24|h24:=h24;linarith only[bad,h0,h19,h2,h20,h23,h24,h4,h6,h9];linarith only[bad,h0,h19,h2,h20,h24,h4,h6,h8,h9]
 have h0: 0≤ i := by omega
 have h2: 0≤ b := by omega
 have h4: 0≤ 1-i-v := by omega
 have h6: 0≤ 1-e := by omega
 have h7: 0≤ r := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h22: 0≤ -v ∨ 0≤ e-1 := by omega
 have h26: 0≤ -v ∨ 0≤ r-2 := by omega
 have h28: 0≤ r+i-g+2*D := by omega
 have h30: 0≤ i-e ∨ 0≤ r+i-g+2*D-1 := by omega
 have h31: 0≤ 3*k-r+3*i-b-4*v := by omega
 by_contra! bad64
 have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh0];obtain h30|h30:=h30;obtain h22|h22:=h22;linarith only[bad,h2,h22,h28,h30,h31,h7,h9];linarith only[bad,h12,h2,h22,h28,h30,h31,h4,h9,hh0];obtain h26|h26:=h26;linarith only[bad,h0,h12,h2,h26,h30,h31,h6,h9,hh0];linarith only[bad,h0,h2,h26,h30,h31,h4,h6,h9]
 have h0: 0≤ i := by omega
 have h1: 0≤ i-b := by omega
 have h2: 0≤ b := by omega
 have h3: 0≤ v := by omega
 have h4: 0≤ 1-i-v := by omega
 have h5: 0≤ e := by omega
 have h6: 0≤ 1-e := by omega
 have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
 have h10: 0≤ a := by omega
 have h11: 0≤ z := by omega
 have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
 have h13: 0≤ g-16*(g/16) ∧ 0≤ -(g-16*(g/16)) := by omega
 have h14: 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
 have h16: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w) := by omega
 have h17: 0≤ D+u-2*(u/2) := by omega
 have h18: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
 have h19: 0≤ D+1 := by omega
 have h20: 0≤ g-16 := by omega
 have h21: 0≤ z ∧ 0≤ -(z) := by omega
 have h22: 0≤ -v ∨ 0≤ e-1 := by omega
 have h23: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
 have h24: 0≤ 2*r+i-4*v-w := by omega
 have h25: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h26: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
 by_contra! bad64
 have bad: 0≤ -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)) := by omega
 obtain hh0|hh0:=lt_or_ge r 11;linarith only[h10,h20,h23,h24,h3,h4,hh0];obtain hh1|hh1:=lt_or_ge ((r-e)/2) 6;obtain hh2|hh2:=lt_or_ge (u/2) 5;linarith only[bad,h10,h11,h12,h16,h18,h19,h2,h20,h23,h3,h6,h9,hh1,hh2];obtain hh3|hh3:=lt_or_ge (g/16) 2;obtain hh4|hh4:=lt_or_ge (a/2) 1;obtain hh5|hh5:=lt_or_ge k 12;obtain hh6|hh6:=lt_or_ge D 0;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h12,h13,h16,h17,h21,h25,hh0,hh1,hh2,hh3,hh5,hh6,hh7];linarith only[bad,h13,h14,h16,h17,h19,h21,h23,h4,h6,h9,hh0,hh2,hh3,hh4,hh7];linarith only[bad,h0,h10,h2,h23,h24,h25,h6,h9,hh0,hh6];obtain h26|h26:=h26;obtain hh7|hh7:=lt_or_ge w 22;linarith only[bad,h0,h1,h10,h19,h23,h26,h6,hh0,hh5,hh7];linarith only[bad,h1,h12,h13,h19,h25,h26,h6,hh1,hh3,hh5,hh7];linarith only[bad,h1,h12,h19,h20,h23,h24,h25,h26,h6,hh1,hh5];linarith only[bad,h12,h14,h16,h17,h19,h20,h21,h23,h24,h25,h6,h9,hh1,hh2,hh4];linarith only[h10,h12,h13,h23,h25,h3,h4,h6,hh1,hh3];obtain hh2|hh2:=lt_or_ge k 11;linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h5,h9,hh1,hh2];obtain hh3|hh3:=lt_or_ge w 22;obtain h22|h22:=h22;linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h5,hh1,hh2,hh3];obtain h26|h26:=h26;linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h26,hh1,hh2,hh3];obtain hh6|hh6:=lt_or_ge (u/2) 5;linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h20,h23,h26,h6,h9,hh1,hh6]
 linarith only[bad,h0,h1,h12,h16,h17,h21,h22,h23,h26,h4,hh1,hh3,hh6];obtain hh4|hh4:=lt_or_ge (g/16) 2;linarith only[bad,h0,h12,h13,h19,h2,h24,h5,h9,hh1,hh3,hh4];obtain hh5|hh5:=lt_or_ge k 21;linarith only[bad,h10,h13,h19,h2,h23,h24,h3,h6,h9,hh4,hh5];obtain hh6|hh6:=lt_or_ge i 1;obtain hh7|hh7:=lt_or_ge r 22;linarith only[h10,h13,h23,h24,h3,hh4,hh6,hh7];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 11;linarith only[h12,h6,hh7,hh8];obtain hh9|hh9:=lt_or_ge k 22;linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h9,hh7,hh8,hh9];obtain hh10|hh10:=lt_or_ge (u/2) 11;obtain h26|h26:=h26;linarith only[bad,h0,h10,h11,h16,h18,h19,h23,h26,h6,h9,hh10,hh9];linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h23,h24,h26,h6,h9,hh10,hh8];obtain hh12|hh12:=lt_or_ge w 46;linarith only[bad,h0,h1,h10,h12,h16,h17,h21,h23,h24,h6,hh10,hh12,hh8];obtain hh13|hh13:=lt_or_ge g 35;linarith only[bad,h0,h19,h2,h24,h25,h6,h9,hh12,hh13];obtain hh14|hh14:=lt_or_ge (g/16) 3;linarith only[h13,hh13,hh14];obtain hh15|hh15:=lt_or_ge ((r-e)/2) 16;linarith only[h10,h12,h13,h23,h25,h6,hh14,hh15,hh6];obtain hh16|hh16:=lt_or_ge w 66;linarith only[bad,h0,h10,h12,h19,h2,h23,h24,h6,h9,hh15,hh16];obtain hh17|hh17:=lt_or_ge (g/16) 4;linarith only[bad,h0,h13,h19,h2,h24,h25,h6,h9,hh16,hh17];linarith only[bad,h0,h10,h13,h19,h2,h23,h24,h25,h6,h9,hh17]
 linarith only[bad,h10,h19,h2,h23,h24,h3,h6,h9,hh5,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalLong64
end
