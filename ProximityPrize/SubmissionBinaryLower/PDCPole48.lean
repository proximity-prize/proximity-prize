import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.sub (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.v 2)) (.mul 2 (.v 1))) (.v 3)) (.sub (.v 0) (.add (.add (.v 1) (.v 2)) (.v 3)))
private noncomputable def fr1:FQ.R:=.eq (.v 0) (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.mul 2 (.v 2))) (.v 1))
private noncomputable def fr2:FQ.R:=.lt (.sub (.v 0) (.add (.add (.v 1) (.v 2)) (.v 3))) (.sub (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.v 2)) (.mul 2 (.v 1))) (.v 3))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr2,fr1],[1,(-1)]⟩]
private theorem frk0:FQ.allOk 8 frc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
set_option maxHeartbeats 350000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
private theorem nz (p:F[X]) (pn:p≠0):ι p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr pn
theorem terminal_power_or_derivative (A:E) (j:ℕ):
  (∃ B:E,A=B^(2^j)) ∨
   ∃ i< j,∃ B:E,rationalDerivative B≠0∧A=B^(2^i):=by
 induction j generalizing A with
 | zero=> exact Or.inl ⟨A,by simp⟩
 | succ j ih=>
  by_cases h:rationalDerivative A=0
  ·obtain ⟨B,e⟩:=(rational_derivative_eq_zero_iff_square A).mp h
   rcases ih B with ⟨C,hC⟩|⟨i,hi,C,hC,eC⟩
   ·left
    exact ⟨C,by rw[e,hC,←pow_mul,Nat.pow_succ]⟩
   ·right
    exact ⟨i+1,by omega,C,hC,by rw[e,eC,←pow_mul,Nat.pow_succ]⟩
  ·right
   exact ⟨0,Nat.zero_lt_succ _,A,h,by simp⟩
theorem terminal_log_degree {B:E} (Bn:B≠0) (dB:rationalDerivative B≠0):
  spatialDegree (rationalDerivative B/B)≤ -1:=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] B
 have qne:=nonZeroDivisors.ne_zero qn
 have pne:p≠0:=fun z=> Bn (by rw[←repr,z,map_zero,zero_div])
 have pd:(p*q).derivative≠0:=fun z=> dB
  (by rw[←repr,rationalDerivative_fraction _ _ (nz _ qne),z,map_zero,zero_div])
 have eq:rationalDerivative B/B=ι ((p*q).derivative)/ι (p*q):=by
  rw[←repr,rationalDerivative_fraction _ _ (nz _ qne),map_mul ι p q]
  field_simp[nz _ pne,nz _ qne]<;>ring
 have hl:=natDegree_derivative_lt (fun z=> pd (derivative_of_natDegree_zero z))
 rw[eq,spatialDegree_div (nz _ pd) (nz _ (mul_ne_zero pne qne)),spatialDegree_algebraMap,
  spatialDegree_algebraMap]
 omega
theorem terminal_log_lower (x:F) {B:E} (Bn:B≠0) (dB:rationalDerivative B≠0):
  -(ord x B%2)≤ ord x (rationalDerivative B/B):=by
 rw[ord_div x dB Bn]
 have h:=rational_derivative_lower_order x Bn dB
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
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
theorem terminal_sum_degree [IsAlgClosed F] (v:E) (S:Finset F)
  (cover:terminalSupport v⊆S):
  (∑ x∈S,ord x v)=spatialDegree v:=
 sum_ord_eq_intDegree v S (Finset.subset_union_left.trans cover) (Finset.subset_union_right.trans cover)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 550000
variable {F:Type*} [Field F] [IsAlgClosed F]
local notation "E" => FractionRing F[X]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem extend_ne {u:E} (hn:u≠0):ext u≠0:=
 (_root_.map_ne_zero ext).mpr hn
theorem plane_ne {f:K[X]} (hn:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr hn
noncomputable def rhoErrorA (data:A.TerminalData B r):E:=
 planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2))*
  (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)
noncomputable def rhoErrorB (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)
noncomputable def rho (data:A.TerminalData B r):EL:=
 ext (planeMap B.den)*(ext (A.terminalD B)*ext (A.terminalV B))^4 /
  (ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
theorem rho_ne (data:A.TerminalData B r):rho data≠0:=
 div_ne_zero
  (mul_ne_zero (extend_ne (plane_ne B.den_ne))
   (pow_ne_zero _ (mul_ne_zero (extend_ne data.den_ne) (extend_ne data.terminalV_ne))))
  (mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
   (extend_ne (A.terminalY_ne B)))
theorem rho_add_one (data:A.TerminalData B r):
  rho data+1=ext (rhoErrorA data)+ext (rhoErrorB A B):=by
 let v:=ext (A.terminalV B)
 let f:=ext data.S
 let y:=ext (A.terminalY B)
 have vn:v≠0:=extend_ne data.terminalV_ne
 have sn:f≠0:=extend_ne data.S_ne
 have yn:y≠0:=extend_ne (A.terminalY_ne B)
 have nn:=mul_ne_zero (mul_ne_zero vn sn) yn
 have a:rhoErrorA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA
  field_simp[data.terminalV_ne,data.S_ne,A.terminalY_ne B]
 have b:rhoErrorB A B=data.fourthErrB/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorB NativeAlphaData.TerminalData.fourthErrB NativeAlphaData.terminalD
  field_simp[B.next_ne,data.terminalCross_ne,data.terminalV_ne,data.S_ne,A.terminalY_ne B]
 have core:=congrArg ext data.fourth_error_identity
 simp only[map_add,map_mul,map_pow] at core
 calc
  rho data+1 =
    (v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4)/(v*f*y):=by
   unfold rho
   change _/(v*f*y)+1=_
   rw[add_div,div_self nn,add_comm]
  _=(ext data.fourthErrA+ext data.fourthErrB)/(v*f*y):=by
   rw[show v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4=_ from core]
  _=_:=by simp only[a,b,map_div₀,map_mul,add_div,v,f,y]
theorem rho_error_orders (data:A.TerminalData B r) (z:L):
  let d:=ord z (ext (A.terminalD B))
  let g:=ord z (ext (planeMap (A.secondG B)))
  let v:=ord z (ext (A.terminalV B))
  let sc:=ord z (ext data.S)
  let a:=ord z (ext (planeMap (D.gj 2)))
  let zd:=ord z (ext (planeMap B.den))
  let yd:=ord z (ext (planeMap A.layer.den))
  let y:=ord z (ext (A.terminalY B))
  let wp:=ord z (ext (A.terminalCross B))
  ord z (ext (rhoErrorA data))=zd+a+2*(g-3*d)+sc-2*v-y ∧
   ord z (ext (rhoErrorB A B))=g+yd-wp:=by
 have vn:=data.terminalV_ne
 have sn:=data.S_ne
 have yn:=A.terminalY_ne B
 have lift (u:E) (un:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr un
 have eq:rhoErrorA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B):=by
  unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA
  field_simp
 constructor
 ·have row:=(data.fourth_error_orders z).1
  rw[eq,map_div₀,map_mul,map_mul,
   ord_div z (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn)),
   ord_mul z (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn),ord_mul z (lift _ vn) (lift _ sn)]
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQ.f8 frk0 0 ⟨ζ,row,trivial⟩) (Int.not_lt.mp fun ζ=>FQ.f8 frk0 1 ⟨ζ,row,trivial⟩)
 ·unfold rhoErrorB
  rw[map_div₀,map_mul,ord_div z
   (mul_ne_zero (lift _ (plane_ne data.secondG_ne)) (lift _ (plane_ne A.layer.den_ne)))
   (lift _ data.terminalCross_ne),ord_mul z (lift _ (plane_ne data.secondG_ne)) (lift _ (plane_ne A.layer.den_ne))]
theorem rho_order (data:A.TerminalData B r) (x:L) (m:ℤ)
  {kind:TerminalSiteKind} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  ord x (rho data)=n.secondDenominator+n.determinantRoot -
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection):=by
 let n:=data.pointNumbers x m
 change ord x (rho data)=n.secondDenominator+n.determinantRoot -
  (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
 have dn:=extend_ne data.den_ne
 have vn:=extend_ne data.terminalV_ne
 have sn:=extend_ne data.S_ne
 have yn:=extend_ne (A.terminalY_ne B)
 have bn:=extend_ne (plane_ne B.den_ne)
 rw[rho,ord_div x (mul_ne_zero bn (pow_ne_zero 4 (mul_ne_zero dn vn))) (mul_ne_zero (mul_ne_zero vn sn) yn),
  ord_mul x bn (pow_ne_zero 4 (mul_ne_zero dn vn)),ord_pow x (mul_ne_zero dn vn),
  ord_mul x dn vn,ord_mul x (mul_ne_zero vn sn) yn,ord_mul x vn sn]
 change n.secondDenominator+(4:ℤ)*(n.terminalDenominator+n.terminalVOrder) -
  (n.terminalVOrder+n.resultantDirection+n.finalSource)=_
 linarith only[pr.V_eq,pr.S_eq,pr.det_eq]
theorem rho_power_split (data:A.TerminalData B r) (j:ℕ) (j3:3≤j):
  (j=3∧∃ f:EL,rho data=f^4) ∨
  (4≤j∧∃ f:EL,rho data=f^(2^(j-2))) ∨
  ∃ l:ℕ,(l+3≤j∨(j=3∧l=1)) ∧
   ∃ f:EL,rationalDerivative f≠0∧rho data=f^(2^l):=by
 by_cases h:j=3
 ·subst j
  rcases terminal_power_or_derivative (rho data) 2 with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  ·exact Or.inl ⟨rfl,f,he⟩
  ·exact Or.inr (Or.inr ⟨l,by omega,f,df,he⟩)
 ·rcases terminal_power_or_derivative (rho data) (j-2) with ⟨f,he⟩ | ⟨l,hl,f,df,he⟩
  ·exact Or.inr (Or.inl ⟨by omega,f,he⟩)
  ·exact Or.inr (Or.inr ⟨l,Or.inl (by omega),f,df,he⟩)
theorem rho_power_normalized (data:A.TerminalData B r) (j:ℕ) (j4:4≤j)
  (e:K[X]) (dPow:B.den=e^(2^j)) (f:EL) (he:rho data=f^(2^(j-2))):
  ∃ C₄:EL,C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B) ∧
   (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄=f^(2^(j-4)):=by
 let t:=(ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))
 let root:=f^(2^(j-4))
 let den:=ext (A.terminalV B)*ext data.S*ext (A.terminalY B)
 have fn:f≠0:=by
  intro hf
  exact rho_ne data (by rw[he,hf,zero_pow (by positivity)])
 have rn:root≠0:=pow_ne_zero _ fn
 have dn:den≠0:=mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
  (extend_ne (A.terminalY_ne B))
 have pw:(2:ℕ)^(j-2)*4=2^j:=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
 have pw':(2:ℕ)^(j-4)*4=2^(j-2):=by
  rw[← show (2:ℕ)^2=4 by decide,← pow_add]
  congr 1
  omega
 have t4:t^4=rho data*den:=by
  rw[rho]
  change t^4=(_/den)*den
  rw[div_mul_cancel₀ _ dn]
  unfold t
  rw[mul_pow,← pow_mul,pw,dPow,map_pow,map_pow]
 have r4:root^4=rho data:=by
  unfold root
  rw[← pow_mul,pw',← he]
 have tn:t≠0:=by
  intro z
  exact mul_ne_zero (rho_ne data) dn (by rw[← t4,z,zero_pow (by decide)])
 refine ⟨t/root, ?_, ?_⟩
 ·rw[div_pow,t4,r4]
  change rho data*den/rho data=den
  field_simp[rho_ne data]
 ·change t/(t/root)=root
  field_simp
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem negative_pole48 (data:A.TerminalData B r) (x:L) (m:ℤ)
  {kind:TerminalSiteKind} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  let G:=n.secondNumerator
  let w:=G-n.firstDirection
  let Kx:=n.determinantRoot
  let u:=2*n.terminalDenominator+n.finalSource
  0< G→Kx-u+w<0→n.leading+2*G≤ Kx+2*w∨G+n.firstDenominator-n.crossPolynomial≤ Kx-u+w:=by
 intro n G w Kx u gp h
 have hz:n.secondDenominator=0:=by
  rcases pr.coprime_second with z|z
  ·exact False.elim ((ne_of_gt gp) z)
  exact z
 have hor:ord x (rho data)=Kx-u+w:=by
  have:=rho_order data x m pr
  change ord x (rho data)=n.secondDenominator+Kx-u+w at this
  simpa [hz] using this
 have sp:=ord_add_of_lt x (rho_ne data) (one_ne_zero:(1:EL)≠0) (by rw[hor,ord_one];exact h)
 have ea:ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
 have eb:ext (rhoErrorB A B)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B)≠0:=by
  rw[← rho_add_one data]
  exact sp.1
 have hm:=min_le_ord_add x ea eb es
 rw[← rho_add_one data,sp.2,hor] at hm
 obtain ⟨oa,ob⟩:=rho_error_orders data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=G+n.firstDenominator-n.crossPolynomial at ob
 have oa':ord x (ext (rhoErrorA data))=n.leading+2*G-w-u:=by
  unfold w G u
  linarith only[oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw[oa',ob] at hm
 rcases min_le_iff.mp hm with q|q
 ·left;omega
 exact Or.inr q
