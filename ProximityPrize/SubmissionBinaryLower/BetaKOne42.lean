import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.sub (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.v 2)) (.mul 2 (.v 1))) (.v 3)) (.sub (.v 0) (.add (.add (.v 1) (.v 2)) (.v 3)))
private noncomputable def fz1:FQC.R:=.eq (.v 0) (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.mul 2 (.v 2))) (.v 1))
private noncomputable def fz2:FQC.R:=.lt (.sub (.v 0) (.add (.add (.v 1) (.v 2)) (.v 3))) (.sub (.sub (.add (.add (.add (.v 4) (.v 5)) (.mul 2 (.sub (.v 6) (.mul 3 (.v 7))))) (.v 2)) (.mul 2 (.v 1))) (.v 3))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1],[1,1]⟩,⟨[fz2,fz1],[1,(-1)]⟩]
private theorem fzk0:FQC.allOk 8 fzc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

section UnitPDCPole48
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
  exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f8 fzk0 0 ⟨ζ,row,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f8 fzk0 1 ⟨ζ,row,trivial⟩)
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
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitPDCPole48

section UnitBetaKOne42
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
structure BetaExteriorOrders (a H ρ τ yₙ θ γ m:ℤ):Prop where
 leading_nonnegative:0≤ a
 middle_nonnegative:0≤ H
 numerator_nonnegative:0≤τ
 source_order:0≤ yₙ∧yₙ≤1
 source_unit_at_denominator_root:0<τ → yₙ=0
 determinant_order:γ=a+2*ρ
 wronskian_order:2*θ=a+H-yₙ+8*τ
 pole_nonnegative:0≤ m
 determinant_regular:0≤γ
 plane_pole:m≤2*γ
 middle_wronskian_contact:5*m≤2*θ
 minimum_alternative:2*τ-ρ≤ m∨8*τ+H-a-yₙ-4*ρ≤2*m∨8*τ≤ a+yₙ+4*ρ
 leading_parity:a< m → (a-m)%2=0
 middle_parity:H< m → (H-m)%2=0
def BetaExteriorPoleClass (a H ρ yₙ:ℤ):Prop :=
 3*(-ρ)≤ a∨(yₙ=0∧20*(-ρ)≤7*a-3*H)∨(yₙ=1∧11*(-ρ)≤4*a)
def BetaExteriorPoleBound (a H ρ yₙ:ℤ):Prop :=
 3*(-ρ)≤ a∨20*(-ρ)+3*H-3*yₙ≤7*a
theorem BetaExteriorPoleBound.to_class {a H ρ yₙ:ℤ}
  (h:BetaExteriorPoleBound a H ρ yₙ) (hn:0≤ H) (pole:ρ<0) (yBound:0≤ yₙ∧yₙ≤1) :
  BetaExteriorPoleClass a H ρ yₙ:=by
 rcases h with h|h
 ·exact Or.inl h
 by_cases z:yₙ=0
 ·exact Or.inr (Or.inl ⟨z,by omega⟩)
 ·exact Or.inr (Or.inr ⟨by omega,beta_pole_source_one_bound _ _ (by omega) (by omega)⟩)
theorem exterior_beta_orders_of_regular_rows (x:F) (A B C P Q R:F[X])
  (V W rootK third:E) (ρ τ yₙ:ℤ)
  (an:A≠0) (bn:B≠0) (cn:C≠0) (pn:P≠0) (qn:Q≠0) (rn:R≠0)
  (vn:V≠0) (wn:W≠0) (kn:rootK≠0) (tn:third≠0)
  (m0:ord x V≤0) (Wunit:ord x W=0)
  (τn:0≤τ) (yBound:0≤ yₙ∧yₙ≤1) (yu:0<τ → yₙ=0)
  (kShape:ord x rootK=(A.rootMultiplicity x:ℤ)+2*ρ)
  (qShape:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-yₙ+8*τ)
  (qV:ι Q*V+ι P=W*rootK) (rV:ι R=ι Q*V^2)
  (cForm:ι C=ι A*V^4+ι B*V^2+third)
  (thirdOrd:ord x third=(A.rootMultiplicity x:ℤ)+yₙ+4*ρ-8*τ)
  (pContact:0≤ ord x ((ι P)^2*V)) (rContact:0≤ ord x ((ι R)^2*V))
  (Areg:rationalDerivative (ι A*V)=0∨0≤ ord x (rationalDerivative (ι A*V)))
  (Breg:rationalDerivative (ι B*V)=0∨0≤ ord x (rationalDerivative (ι B*V))) :
  BetaExteriorOrders (A.rootMultiplicity x) (B.rootMultiplicity x) ρ τ yₙ
   (Q.rootMultiplicity x) (ord x rootK) (-ord x V):=by
 let a:=(A.rootMultiplicity x:ℤ)
 let H:=(B.rootMultiplicity x:ℤ)
 let θ:=(Q.rootMultiplicity x:ℤ)
 let γ:=ord x rootK
 let m := -ord x V
 have nz (p:F[X]) (n:p≠0):ι p≠0:=fun z => n
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have hm:0≤ m:=by dsimp only[m]; omega
 have θr:=congrArg (ord x) rV
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap] at θr
 rw[ord_mul _ (pow_ne_zero 2 (nz _ pn)) vn,ord_pow _ (nz _ pn),ord_algebraMap] at pContact
 rw[ord_mul _ (pow_ne_zero 2 (nz _ rn)) vn,ord_pow _ (nz _ rn),ord_algebraMap] at rContact
 have f3:5*m≤2*θ:=by dsimp only[m,θ]; omega
 have tri:=(ord_triangle_of_add x (mul_ne_zero (nz _ qn) vn) (nz _ pn) (mul_ne_zero wn kn) qV).1
 rw[ord_mul _ (nz _ qn) vn,ord_mul _ wn kn,Wunit,ord_algebraMap,ord_algebraMap,zero_add] at tri
 have f2:m≤2*γ:=by dsimp only[m,γ,θ] at f3 ⊢; omega
 have gamma0:0≤γ:=by omega
 let T₁:=ι A*V^4
 let T₂:=ι B*V^2
 have n₁:T₁≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 vn)
 have n₂:T₂≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 vn)
 have or1:ord x T₁=a-4*m:=by
  unfold T₁
  rw[ord_mul _ (nz _ an) (pow_ne_zero 4 vn),ord_pow _ vn,ord_algebraMap]
  dsimp only[a,m]
  ring
 have or2:ord x T₂=H-2*m:=by
  unfold T₂
  rw[ord_mul _ (nz _ bn) (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap]
  dsimp only[H,m]
  ring
 have or3:ord x third=a+yₙ+4*ρ-8*τ:=thirdOrd
 have f4:2*τ-ρ≤ m∨8*τ+H-a-yₙ-4*ρ≤2*m∨8*τ≤ a+yₙ+4*ρ:=by
  by_contra! fail
  have t1:ord x third< ord x T₁:=by rw[or1,or3]; omega
  have t2:ord x third< ord x T₂:=by rw[or2,or3]; omega
  have d:ord x (ι C)=ord x third:=by
   change ι C=T₁+T₂+third at cForm
   rw[cForm,show T₁+T₂+third=third+T₁+T₂ by ring,ord_sum_three_unique_least x tn n₁ n₂ t1 t2]
  rw[ord_algebraMap,or3] at d
  omega
 have parity (p:F[X]) (pn:p≠0)
   (reg:rationalDerivative (ι p*V)=0∨0≤ ord x (rationalDerivative (ι p*V))) :
   (p.rootMultiplicity x:ℤ)< m → ((p.rootMultiplicity x:ℤ)-m)%2=0:=by
  intro low
  by_contra! bad
  have odd:((p.rootMultiplicity x:ℤ)-m)%2=1:=by omega
  have po:=ord_mul x (nz _ pn) vn
  rw[ord_algebraMap] at po
  have eq:ord x (ι p*V)=(p.rootMultiplicity x:ℤ)-m:=by rw[po]; unfold m; ring
  have v:=rational_derivative_odd_order x (mul_ne_zero (nz _ pn) vn) (by rw[eq]; exact odd)
  rcases reg with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   omega
 exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,τn,yBound,yu,kShape,qShape,hm,gamma0,f2,f3,f4,
  parity A an Areg,parity B bn Breg⟩
omit [PerfectRing F 2] in
theorem exists_exterior_flat_lift (x:F) (a b c p q r v:E) (an:a≠0) (qn:q≠0) :
  ∃ liftY:F[X],liftY.derivative=0∧v+ι liftY≠0∧ord x (v+ι liftY)≤0 ∧
   a*(ι liftY)^4+b*(ι liftY)^2+c≠0∧p+q*ι liftY≠0∧r+q*(ι liftY)^2≠0:=by
 have existsBase:∃ y:F,v+ι (C y)≠0∧ord x (v+ι (C y))≤0:=by
  by_cases vn:v=0
  ·refine ⟨1,?_⟩
   simp[vn]
  by_cases pos:0< ord x v
  ·have ord:ord x (1:E)< ord x v:=by simpa using pos
   have h:=ord_add_of_lt x (one_ne_zero:(1:E)≠0) vn ord
   refine ⟨1,?_,?_⟩
   ·simpa only [map_one,C_1,add_comm] using h.1
   ·rw[C_1,map_one,add_comm,h.2,ord_one]
  ·refine ⟨0,?_⟩
   exact ⟨by simpa using vn,by simpa using le_of_not_gt pos⟩
 obtain ⟨y,vn,vo⟩:=existsBase
 obtain ⟨liftY,dy,jets,vs,co,pp,rr⟩:=exists_flat_quartic_lift x y a b c p q r v an qn
 refine ⟨liftY,dy,vs,?_,co,pp,rr⟩
 have eq:v+ι liftY=(v+ι (C y))+ι (liftY-C y):=by rw[map_sub]; ring
 by_cases dn:liftY-C y=0
 ·simpa [eq,dn] using vo
 have dn':ι (liftY-C y)≠0:=fun z => dn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have mul:=(le_rootMultiplicity_iff dn).mpr jets
 have lt:ord x (v+ι (C y))< ord x (ι (liftY-C y)):=by
  rw[ord_algebraMap]
  omega
 rw[eq,(ord_add_of_lt x vn dn' lt).2]
 exact vo
section Native
open B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407ExteriorHasse
open B6407TerminalResultant B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)
theorem native_beta_exterior_orders_and_pole_bounds {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (outside:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x) :
  ∃ liftY:L[X],liftY.derivative=0 ∧
   BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) ∧
   (((data.d.map jK).rootMultiplicity x)=0 → ord x (extend jK data.R)<0 →
    BetaExteriorPoleBound (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)) ∧
   20*(-ord x (extend jK data.R))≤7*(((D.gj 2).map jK).rootMultiplicity x:ℤ)
     +16*((data.d.map jK).rootMultiplicity x:ℤ)+20:=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let C0:=(D.gj 0).map jK
 let P:=p.map jK
 let Q:=q.map jK
 let R:=r.map jK
 let M:=Ndom.map jK
 let d:=data.d.map jK
 let e:=data.e.map jK
 let src:=data.source.map jK
 let δ0:=S.p.comp (X^2)
 let δ:=δ0.map jK
 let v:=extend jK (planeValue S)
 let rho:=extend jK data.R
 let kRoot:=extend jK data.rootK
 have jn (u:L[X]) (hn:u≠0):J u≠0 :=
  fun z => hn ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have mne (u:K[X]) (hn:u≠0):u.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:A≠0:=mne _ D.g2_ne_zero
 have bn':B≠0:=mne _ bn
 have qn':Q≠0:=mne _ qn
 have dn:d≠0:=mne _ data.d_ne
 have en:e≠0:=mne _ data.e_ne
 have δn:δ≠0:=mne _ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
 have δflat:δ.derivative=0:=by
  unfold δ δ0
  rw[derivative_map,derivative_comp_square,Polynomial.map_zero]
 have mu:M.eval x≠0:=map_locator_at x outside
 have mn:M≠0:=fun z => mu (by simp[z])
 have mord:ord x (J M)=0:=by rw[ord_algebraMap,rootMultiplicity_eq_zero mu,Nat.cast_zero]
 have rn:rho≠0:=(_root_.map_ne_zero (extend jK)).mpr data.R_ne
 have kn:kRoot≠0:=(_root_.map_ne_zero (extend jK)).mpr data.rootK_ne
 obtain ⟨liftY,flat,vn,vo,cn,pn,rn'⟩:=exists_exterior_flat_lift x (J A) (J B) (J C0) (J P)
  (J Q) (J R) v (jn _ an) (jn _ qn')
 let V:=v+J liftY
 change V≠0 at vn
 let U:=S.R.map jK+δ*liftY
 let h:=A*liftY^4+B*liftY^2+C0
 let p':=P+Q*liftY
 let r':=R+Q*liftY^2
 have hn:h≠0:=fun z => cn (by simpa only [h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have pN:p'≠0:=fun z => pn (by simpa only [p',map_add,map_mul,map_zero] using congrArg J z)
 have rN:r'≠0:=fun z => rn' (by simpa only [r',map_add,map_mul,map_pow,map_zero] using congrArg J z)
 have Vq:V=J U/J δ:=by
  have:=jn _ δn
  unfold V v planeValue U
  simp only[map_div₀,extend_algebraMap,map_add,map_mul]
  change J (S.R.map jK)/J δ+J liftY=(J (S.R.map jK)+J δ*J liftY)/J δ
  field_simp
 have un:U≠0:=fun z => vn (by rw[Vq,z,map_zero,zero_div])
 have pd:P^2=(A*C0).derivative:=by
  simpa only [P,A,C0,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) p2
 have qd:Q^2=(A*B).derivative:=by
  simpa only [Q,A,B,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) q2
 have rd:R^2=(B*C0).derivative:=by
  simpa only [R,B,C0,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) r2
 obtain ⟨pS,rS⟩:=shifted_wronskian_squares A B C0 P Q R liftY pd qd rd
 let gj (j:Fin 3):=(D.gj j).map jK
 have row (j:Fin 3):δ∣(gj j*U).derivative:=by
  have native:=congrArg (Polynomial.map jK) (syzygy_derivative S j)
  simp only[Polynomial.map_mul,← derivative_map] at native
  change (gj j*S.R.map jK).derivative=δ*_ at native
  unfold U
  rw[mul_add,derivative_add,native,derivative_mul,derivative_mul,δflat,flat]
  simp only[zero_mul,mul_zero,add_zero]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have hrow:δ∣(h*U).derivative:=by
  have expr:h*U=(A*U)*liftY^4+(B*U)*liftY^2+C0*U:=by unfold h; ring
  rw[expr,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
   derivative_fourth,derivative_square,mul_zero,mul_zero,add_zero,add_zero]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (row 2) _) (dvd_mul_of_dvd_left (row 1) _)) (row 0)
 have aReg:rationalDerivative (J A*V)=0∨0≤ ord x (rationalDerivative (J A*V)):=by
  rw[Vq,← mul_div_assoc,← map_mul]
  exact rational_derivative_contact_of_dvd x (A*U) δ δn δflat 0 (by simpa using row 2)
 have bReg:rationalDerivative (J B*V)=0∨0≤ ord x (rationalDerivative (J B*V)):=by
  rw[Vq,← mul_div_assoc,← map_mul]
  exact rational_derivative_contact_of_dvd x (B*U) δ δn δflat 0 (by simpa using row 1)
 have pc:=mixed_wronskian_contact x A h U δ p' 0 0 un δn pN pS
  (by simpa using row 2) (by simpa using hrow)
 have rc:=mixed_wronskian_contact x B h U δ r' 0 0 un δn rN rS
  (by simpa using row 1) (by simpa using hrow)
 rw[← Vq] at pc rc
 have pContact:0≤ ord x ((J p')^2*V):=by
  rw[ord_mul _ (pow_ne_zero 2 (jn _ pN)) vn,ord_pow _ (jn _ pN),ord_algebraMap]
  omega
 have rContact:0≤ ord x ((J r')^2*V):=by
  rw[ord_mul _ (pow_ne_zero 2 (jn _ rN)) vn,ord_pow _ (jn _ rN),ord_algebraMap]
  omega
 have centre:J R=J Q*v^2:=by
  simpa only [R,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have rV:J r'=J Q*V^2:=by
  simp only[r',V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[centre]
  ring
 have det:(J P)^2+J Q*J R=(J M)^2*kRoot^2:=by
  simpa only [P,Q,R,M,kRoot,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.determinant
 have det':(J p')^2+J Q*J r'=(J M)^2*kRoot^2:=by
  simp only[p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination det+CharTwo.two_eq_zero (R:=Lx)*(J Q)^2*(J liftY)^2
 have qV:J Q*V+J p'=J M*kRoot:=by
  have h:(J Q*V+J p')^2=(J M*kRoot)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[rV] at det'
   linear_combination det'
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun h => h.trans (CharTwo.neg_eq _))
 have srcEq:src=M*e^8+d^8:=by
  simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
   congrArg (Polynomial.map jK) data.source_form
 have srcDer:src.derivative=C (jK (Ndom.coeff 1))*e^8:=by
  simpa only [src,e,← derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using
   congrArg (Polynomial.map jK) data.source_derivative
 have lamN:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr locator_structure.2.1
 have srcD:src.derivative≠0:=by rw[srcDer]; exact mul_ne_zero (C_ne_zero.mpr lamN) (pow_ne_zero 8 en)
 have srcN:src≠0:=fun z => srcD (by rw[z,derivative_zero])
 have cop:IsCoprime d e:=data.coprime.map (Polynomial.mapRingHom jK)
 have srcV:=beta_source_root_classification M d e src (jK (Ndom.coeff 1)) lamN cop srcEq srcDer x
 have yBound:src.rootMultiplicity x≤1:=by
  by_cases root:src.eval x=0
  ·have unit:e.eval x≠0:=fun z => (srcV.2 z) root
   have deriv:src.derivative.eval x≠0:=by rw[srcDer,eval_mul,eval_C,eval_pow]; exact mul_ne_zero lamN (pow_ne_zero 8 unit)
   have lo:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero src x srcD
   rw[rootMultiplicity_eq_zero deriv] at lo
   omega
  ·rw[rootMultiplicity_eq_zero root]
   omega
 have yu (pos:0< d.rootMultiplicity x):src.rootMultiplicity x=0:=by
  have h:=(srcV.1 ((rootMultiplicity_pos dn).mp pos))
  apply rootMultiplicity_eq_zero
  change src.eval x≠0
  rw[h.2.1]
  exact mul_ne_zero mu (pow_ne_zero 8 h.1)
 obtain ⟨gamma,ge,kform⟩:=data.rootK_form
 have gammaN:gamma≠0:=by intro z; rw[z,zero_pow (by decide)] at ge; exact locator_structure.2.1 ge.symm
 have castGN:J (C (jK gamma))≠0:=jn _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gammaN))
 have kForm:kRoot=J A*(J (C (jK gamma))*rho)^2:=by
  simpa only [kRoot,A,rho,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have kShape:ord x kRoot=(A.rootMultiplicity x:ℤ)+2*ord x rho:=by
  rw[kForm,ord_mul _ (jn _ an) (pow_ne_zero 2 (mul_ne_zero castGN rn)),ord_pow _ (mul_ne_zero castGN rn),
   ord_mul _ castGN rn,ord_algebraMap,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 let f₁:=extend jK (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)
 have f₁n:f₁≠0:=(_root_.map_ne_zero (extend jK)).mpr (div_ne_zero data.odd_ne
  (pow_ne_zero 4 (fun z => data.e_ne ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z)))))
 have qf:J Q=f₁*(J d)^4:=by
  simpa only [Q,f₁,d,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.wronskian_form
 have af:J (C (jK (Ndom.coeff 1)))*(J A*J B/J M)=f₁^2*J src:=by
  simpa only [nativeBetaCoefficient,A,B,M,src,f₁,map_mul,map_div₀,map_pow,Polynomial.map_C,
   extend_algebraMap,Polynomial.map_mul] using congrArg (extend jK) data.coefficient_form
 have of₁:=congrArg (ord x) qf
 rw[ord_algebraMap,ord_mul _ f₁n (pow_ne_zero 4 (jn _ dn)),ord_pow _ (jn _ dn),ord_algebraMap] at of₁
 have of₂:=congrArg (ord x) af
 rw[ord_mul _ (jn _ (C_ne_zero.mpr lamN)) (div_ne_zero (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn)),
  ord_div _ (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn),ord_mul _ (jn _ an) (jn _ bn'),mord,
  ord_mul _ (pow_ne_zero 2 f₁n) (jn _ srcN),ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,
  ord_algebraMap,ord_algebraMap,ord_algebraMap] at of₂
 have qShape:2*(Q.rootMultiplicity x:ℤ)=(A.rootMultiplicity x:ℤ)+B.rootMultiplicity x-
   src.rootMultiplicity x+8*d.rootMultiplicity x:=by omega
 let third:=J A*(J M)^3*J src*rho^4/(J d)^8
 have thirdN:third≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an)
  (pow_ne_zero 3 (jn _ mn))) (jn _ srcN)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn))
 have cExpr:J C0=J A*v^4+J B*v^2+third:=by
  simpa only [C0,A,B,v,M,src,rho,d,third,map_add,map_mul,map_pow,map_div₀,extend_algebraMap] using
   congrArg (extend jK) data.quartic_value
 have cForm:J h=J A*V^4+J B*V^2+third:=by
  simp only[h,map_add,map_mul,map_pow,cExpr]
  rw[show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
   show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
  ring
 have thirdOrd:ord x third=(A.rootMultiplicity x:ℤ)+src.rootMultiplicity x+4*ord x rho-
   8*d.rootMultiplicity x:=by
  unfold third
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn)))
   (jn _ srcN)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ srcN)) (pow_ne_zero 4 rn),
   ord_mul _ (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ srcN),ord_mul _ (jn _ an) (pow_ne_zero 3 (jn _ mn)),
   ord_pow _ (jn _ mn),ord_pow _ rn,ord_pow _ (jn _ dn),mord,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  ring
 have actual:=exterior_beta_orders_of_regular_rows x A B h p' Q r' V (J M) kRoot third (ord x rho)
  (d.rootMultiplicity x) (src.rootMultiplicity x) an bn' hn pN qn' rN vn (jn _ mn) kn thirdN vo mord
  (Int.natCast_nonneg _) ⟨Int.natCast_nonneg _,by exact_mod_cast yBound⟩
  (fun pos => by exact_mod_cast yu (by exact_mod_cast pos))
  kShape qShape qV rV cForm thirdOrd pContact rContact aReg bReg
 have poles (pole:ord x rho<0) :
   3*(-ord x rho)≤(A.rootMultiplicity x:ℤ) ∨
   20*(-ord x rho)+3*(B.rootMultiplicity x:ℤ)-3*(src.rootMultiplicity x:ℤ)≤
      7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ):=by
  let lam:=J (C (jK (Ndom.coeff 1)))
  have lamNe:lam≠0:=jn _ (C_ne_zero.mpr lamN)
  have lamOrd:ord x lam=0:=by unfold lam; rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have Md:rationalDerivative (J M)=lam:=by
   unfold M lam
   rw[rationalDerivative_algebraMap,derivative_map,locator_structure.1,Polynomial.map_C]
  have pwr:=actual.middle_wronskian_contact
  have swr:5*(-ord x V)≤ ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ)+8*(d.rootMultiplicity x:ℤ):=by
   rw[ord_algebraMap,ord_algebraMap]
   omega
  have parity:(ord x (J A)+ord x (J B)-(src.rootMultiplicity x:ℤ))%2=0:=by
   rw[ord_algebraMap,ord_algebraMap]
   omega
  have expanded:J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*rho^4/(J d)^8:=by
   unfold third at cForm
   rw[srcEq] at cForm
   simpa only [map_add,map_mul,map_pow] using cForm
  have ordB:0≤ ord x (J B):=by rw[ord_algebraMap]; exact Int.natCast_nonneg _
  have ordh:0≤ ord x (J h):=by rw[ord_algebraMap]; exact Int.natCast_nonneg _
  have row:=beta_exterior_off_numerator_pole_strong x (J A) (J B) (J h) V (J M) (J d) (J e) rho lam
   (src.rootMultiplicity x) (d.rootMultiplicity x) (jn _ an) (jn _ bn') vn (jn _ mn) (jn _ dn) rn lamNe mord lamOrd Md ordB ordh
   pole expanded swr parity ⟨Int.natCast_nonneg _,by exact_mod_cast yBound⟩
  simpa only [BetaExteriorPoleBound,ord_algebraMap] using row
 refine ⟨liftY,flat,actual,?_,?_⟩
 · intro td h
   have b:=poles h
   change d.rootMultiplicity x=0 at td
   simpa only[td,Nat.cast_zero,mul_zero,add_zero,BetaExteriorPoleBound] using b
 change 20*(-ord x rho)≤7*(A.rootMultiplicity x:ℤ)+16*(d.rootMultiplicity x:ℤ)+20
 by_cases h:ord x rho<0
 · have g:=poles h
   have y: (src.rootMultiplicity x:ℤ)≤1:=by exact_mod_cast yBound
   clear * - g y;omega
 clear * - h;omega
theorem native_beta_exterior_orders_and_poles {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
  (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (outside:∀ i:BinaryIRSProfile.Index,jK (BinaryIRSProfile.domain i)≠x) :
  ∃ liftY:L[X],liftY.derivative=0 ∧
   BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
    (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
    ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
    (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) ∧
   (((data.d.map jK).rootMultiplicity x)=0 → ord x (extend jK data.R)<0 →
    BetaExteriorPoleClass (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
     (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)):=by
 obtain ⟨liftY,flat,row,poles,_⟩:=native_beta_exterior_orders_and_pole_bounds data bn qn p2 q2 r2 x outside
 exact ⟨liftY,flat,row,fun t p => (poles t p).to_class row.middle_nonnegative p row.source_order⟩
end Native
end
section
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6401Params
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
theorem native_beta_geometric_rows {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i≤4) (x:L) :
  let a:=(((D.gj 2).map jK).rootMultiplicity x:ℤ)
  let H:=ord x (J ((D.gj 1).map jK)/J (Ndom.map jK))
  let ρ:=ord x (extend jK data.R)
  let τ:=((data.d.map jK).rootMultiplicity x:ℤ)
  let yₙ:=((data.source.map jK).rootMultiplicity x:ℤ)
  let θ:=((q.map jK).rootMultiplicity x:ℤ)
  let γ:=ord x (extend jK data.rootK)
  (∃ i:I,jK (BinaryIRSProfile.domain i)=x∧∃ m:ℤ,
   (D.k i=0 → 0≤ m)∧BetaNodeOrders (D.k i) a H ρ τ yₙ θ γ m ∧
    (0<τ → BetaNodeRootOrder a H ρ τ m (betaContactConstant (D.k i)))) ∨
  ((∀ i:I,jK (BinaryIRSProfile.domain i)≠x)∧∃ m:ℤ,
   BetaExteriorOrders a H ρ τ yₙ θ γ m∧(τ=0 → ρ<0 → BetaExteriorPoleClass a H ρ yₙ)):=by
 dsimp only
 by_cases image:∃ i:I,jK (BinaryIRSProfile.domain i)=x
 ·obtain ⟨i,rfl⟩:=image
  refine Or.inl ⟨i,rfl,?_⟩
  let k:=BinaryIRSProfile.domain i
  have Mn:Ndom≠0:=fun z => by have h:=locator_degree; rw[z,natDegree_zero] at h; omega
  have pn (p:K[X]) (hn:p≠0):planeMap p≠0 :=
   fun z => hn ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z))
  have ratioNe:planeMap (D.gj 1)/planeMap Ndom≠0:=div_ne_zero (pn _ bn) (pn _ Mn)
  have ratioMap:J ((D.gj 1).map jK)/J (Ndom.map jK)=extend jK (planeMap (D.gj 1)/planeMap Ndom):=by
   rw[map_div₀,extend_algebraMap,extend_algebraMap]
  rw[ratioMap,ord_extend jK k _ ratioNe,ord_extend jK k _ data.R_ne,ord_extend jK k _ data.rootK_ne]
  simp only[←eq_rootMultiplicity_map (jK).injective]
  obtain ⟨liftY,flat,jets,ne,row,shape⟩:=native_beta_node_orders_and_root_shape data i (small i) bn qn p2 q2 r2
  let m := -ord k (planeValue S+planeMap liftY)
  by_cases zero:D.k i=0
  ·have r:BetaNodeOrders 0 ((D.gj 2).rootMultiplicity k) (ord k (planeMap (D.gj 1)/planeMap Ndom))
     (ord k data.R) (data.d.rootMultiplicity k) (data.source.rootMultiplicity k) (q.rootMultiplicity k)
     (ord k data.rootK) m:=by simpa only [zero] using row
   refine ⟨max 0 m,fun _ => le_max_left _ _,?_,?_⟩
   ·simpa only [zero] using r.zero_contact_truncate
   ·intro ht
    have c0:betaContactConstant 0=0:=by decide
    rw[zero,c0]
    have s:=shape (by exact_mod_cast ht)
    exact r.zero_contact_root_shape_truncate ht (by simpa only [zero,c0] using s)
  ·exact ⟨m,fun z => (zero z).elim,row,fun ht => shape (by exact_mod_cast ht)⟩
 have outside (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun h => image ⟨i,h⟩
 refine Or.inr ⟨outside,?_⟩
 have unit:=map_locator_at x outside
 have Mn:Ndom.map jK≠0:=fun z => unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 rw[ord_fraction _ bn' Mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
 obtain ⟨liftY,flat,row,poles⟩:=native_beta_exterior_orders_and_poles data bn qn p2 q2 r2 x outside
 exact ⟨-ord x (extend jK (planeValue S)+J liftY),row,fun ht => poles (by exact_mod_cast ht)⟩
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
private theorem quartic_clean42 (a b c M s R d e V:E) (dn:d≠0)
  (form:s=M*e^8+d^8)
  (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
 have frac:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
  rw[form]
  field_simp[dn]
 rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
  add_pow_char_pow V (M*R*e^2/d^2) 2 2,quartic,frac]
 linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
local notation "I" => BinaryIRSProfile.Index
private theorem locator_simple42 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩
private theorem odd_plane42 (x:K) (a b c M R V W:E)
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (vn:V≠0)
  (corr:a*W^4=c+b*V^2+a*M^3*R^4)
  (hb:ord x b=ord x a) (hc:0≤ ord x c) (hm:ord x M=1)
  (odd:ord x V%2=1) (neg:ord x a+2*ord x V<0∨ord x a+3+4*ord x R<0):False:=by
 let U:=b*V^2
 let T:=a*M^3*R^4
 have un:U≠0:=mul_ne_zero bn (pow_ne_zero _ vn)
 have tn:T≠0:=mul_ne_zero (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn)
 have hu:ord x U=ord x a+2*ord x V:=by
  unfold U;rw[ord_mul _ bn (pow_ne_zero _ vn),ord_pow x vn,hb];ring
 have ht:ord x T=ord x a+3+4*ord x R:=by
  unfold T
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn),
     ord_mul _ an (pow_ne_zero _ Mn),ord_pow _ Mn,ord_pow _ Rn,hm];ring
 have low:U+T≠0∧ord x (U+T)=min (ord x U) (ord x T):=by
  by_cases hl:ord x U< ord x T
  ·rw[min_eq_left hl.le]
   exact ord_add_of_lt x un tn hl
  have hr:ord x T< ord x U:=by omega
  rw[add_comm,min_eq_right hr.le]
  exact ord_add_of_lt x tn un hr
 have sum:U+T+c≠0∧ord x (U+T+c)=ord x (U+T):=by
  by_cases hz:c=0
  ·rw[hz,add_zero]
   exact ⟨low.1,rfl⟩
  exact ord_add_of_lt x low.1 hz (by omega)
 change a*W^4=c+U+T at corr
 rw[add_assoc,add_comm c] at corr
 rw[←corr] at sum
 have wn:W≠0:=by
  intro w
  exact sum.1 (by rw[w,zero_pow (by decide),mul_zero])
 rw[ord_mul _ an (pow_ne_zero _ wn),ord_pow _ wn] at sum
 omega
private theorem k1_shape42 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m)
  (D:8*a+20*ρ-8*τ = -8) (lo:H≤ a):H+1=a∧m%2=1∧0< m∧(a<2*m∨a+3+4*ρ<0):=by
 have hp:=B.off_numerator_pole
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hl:=B.middle_lower
 have hc:=B.middle_wronskian_contact
 have hm:=B.plane_pole
 have hmin:betaContactConstant 1≤a+3+y+4*ρ-8*τ ∨
   a-4*m≤a+3+y+4*ρ-8*τ∨1+H-2*m≤a+3+y+4*ρ-8*τ:=by
  by_contra! h
  have:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
  omega
 norm_num[betaNodePoleAllowance,betaContactConstant,betaWronskianConstant] at hp hm hmin hc
 by_cases z:τ=0
 ·have:=hp z (by omega);omega
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 clear B
 have eq:m=2*τ-ρ-1:=by rcases hmin with h|h|h<;>omega
 omega
theorem NativeFlatBetaData.k1_lower42 (B:NativeFlatBetaData S p q r) (i:I)
  (liftY:K[X]) (bn:D.gj 1≠0)
  (row:BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
    (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
    (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
    (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))):
  let x:=BinaryIRSProfile.domain i
  D.k i=1→8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ) = -8 →
   ((D.gj 2).rootMultiplicity x:ℤ)+1≤ ord x (planeMap (D.gj 1)/planeMap Ndom):=by
 intro x one hard
 rw[one] at row
 generalize hx:BinaryIRSProfile.domain i=x' at row
 rw[←hx] at row
 dsimp only[x] at hard ⊢
 by_contra! bad
 obtain ⟨hb,odd,positive,neg⟩:=k1_shape42 row hard (by omega)
 obtain ⟨mn,ms⟩:=locator_simple42 i
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun y=> hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have vm:ord x (planeMap Ndom)=1:=by rw[ord_algebraMap,ms,Nat.cast_one]
 rw[ord_div _ (nz _ bn) (nz _ mn),vm] at hb
 rw[show BinaryIRSProfile.domain i=x from rfl] at hb odd positive neg
 have vn:planeValue S≠0:=by
  intro h
  rw[h,zero_add,ord_algebraMap] at positive
  omega
 have ve:ord x (planeValue S+planeMap liftY)=ord x (planeValue S):=by
  by_cases z:planeMap liftY=0
  ·rw[z,add_zero]
  by_cases h:planeValue S+planeMap liftY=0
  ·rw[h] at odd
   simp[ord] at odd
   rw[← C_1,rootMultiplicity_C] at odd
   omega
  have y:0≤ ord x (planeMap liftY):=by rw[ord_algebraMap];positivity
  have h':=min_le_ord_add x vn z h
  exact (ord_add_of_lt x vn z (by omega)).2
 rw[ve] at odd neg
 have eq:=quartic_clean42 (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
  (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
  (nz _ B.d_ne) (by simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form)
  B.quartic_value
 apply odd_plane42 x _ _ _ _ _ _ _ (nz _ D.g2_ne_zero) (nz _ bn) (nz _ mn) B.R_ne vn eq
 ·rw[ord_algebraMap x (D.gj 2)];omega
 ·rw[ord_algebraMap];positivity
 ·exact vm
 ·omega
 ·rw[ord_algebraMap];omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaKOne42
