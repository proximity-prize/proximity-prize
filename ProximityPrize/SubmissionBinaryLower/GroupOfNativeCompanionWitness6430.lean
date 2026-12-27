import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
set_option Elab.async false

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407TerminalCompanion
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 180000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:Ndom≠0:=fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega
private theorem slope_eval_shifted {D:KerD45Data} (s:KerD45Syzygy D) (y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(mapped_native_contact_forms s).1,native_quartic_at_scalar]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (quartic_translate_unchanged _ _ _ _ _).symm
private theorem terminal_ordinary_payer (a e i p:ℤ) (a0:0≤ a)
  (site:(e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1))
  (bound:(a+3*(e-i))/2≤ p):a/2+2*(e-i)≤2*p:=by
 rcases site with s|s|s<;>omega
private theorem terminal_ordinary_pole (m i c k:ℤ) (c0:0≤ c)
  (bound:2*((m+1)/2)-2*i+4*c≤ k):m≤ k+2*i:=by omega
theorem NativeAlphaData.TerminalData.ordinary_S_order {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]} (data:A.TerminalData B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  -3*squarePolarAllowance D x≤ ord x (ext data.S):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let Q₀:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let g:=ext (planeMap A.G)
 let G₁:=ext (planeMap (A.secondG B))
 let yf:=ext (planeMap A.Y)
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let f₁:=ext A.layer.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=squarePolarAllowance D x
 let c:=alphaThreeCredit D x
 let γ:=ext (planeMap (C A.gamma))
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+M*T₀^4
 let zd:=ext (planeMap B.den)
 let U:=ext data.direction
 let det:=ext (nativeDeterminantValue p q r)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have Q₀n:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=extended_constant_order x _
 have Tne:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have dn:det≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
 have y1p:(alphaY (C A.eta) B.num B.den).Separable:=alphaY_separable B.coprime
 have y1n:Y₁≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have z1:ord x Y₁≤1:=by
  change ord x (ext (planeMap (alphaY _ _ _)))≤1
  rw[extended_polynomial_order]
  exact_mod_cast rootMultiplicity_le_one_of_separable (y1p.map (f:=jK)) x
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have Md0:ord x (rationalDerivative M)=0:=by rw[md,extended_constant_order]
 have Hnorm:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have slope:H=γ^4*a*M^3*Y₁*U^4:=by
  simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have weq:W=γ^4*Y₁*U^4:=by
  apply mul_left_cancel₀ (mul_ne_zero aN (pow_ne_zero 3 MN))
  have hv:=(div_eq_iff aN).mp Hnorm
  unfold W
  linear_combination -hv+slope
 have wOrd:ord x W=ord x Y₁+4*ord x U:=by
  rw[weq,ord_mul x (mul_ne_zero (pow_ne_zero 4 γN) y1n) (pow_ne_zero 4 Un),
   ord_mul x (pow_ne_zero 4 γN) y1n,ord_pow x γN,ord_pow x Un,γ0]
  ring
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  native_alpha_shifted_plane_geometry s p0 bn p q r qn p2 q2 r2 cap primitive x
 let V:=ext (planeValue s+planeMap (C y))
 let P:=ext (planeMap (p+q*C y))
 let J:=ext (planeMap (r+q*(C y)^2))
 let cY:=ext (planeMap (D.f1.eval (C y)))
 let h:=ord x b-e
 have Hform:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (slope_eval_shifted s y)
 obtain ⟨_,Wl,_⟩:=alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
 change (e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1) at site
 have e0:0≤ e:=by rcases site with s|s|s<;>rw[s.1]<;>decide
 have i0:i=0∨i=1:=by
  rcases site with s|s|s
  ·exact Or.inl s.2
  ·exact Or.inl s.2
  ·exact Or.inr s.2
 have ie:i≤ e:=by rcases site with s|s|s<;>rw[s.1,s.2]<;>decide
 have c0:0≤ c:=by unfold c alphaThreeCredit;split<;>decide
 have α0:0≤α:=by unfold α a;rw[extended_polynomial_order];positivity
 have ⟨pd,qd,rd⟩:=shifted_square_derivatives p q r (C y) p2 q2 r2
 change rationalDerivative (a*cY)=P^2 at pd
 change rationalDerivative (a*b)=Q₀^2 at qd
 change rationalDerivative (b*cY)=J^2 at rd
 have pC:P=0∨(α+3*(e-i))/2≤ ord x P:=by
  apply terminal_wronskian_order_bound x pd
  by_cases z:cY=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x aN z]
  have cz:=cO.resolve_left z
  exact Or.inr (by change _≤α+_;linarith only[cz])
 have qC:(α+e-i)/2≤ ord x Q₀:=
  (terminal_wronskian_order_bound x qd (α+e-i)
   (Or.inr (by rw[ord_mul x aN bN];change _≤α+_;linarith only[bh]))).resolve_left Q₀n
 have rC:J=0∨2*(e-i)≤ ord x J:=by
  have aux:=terminal_wronskian_order_bound x rd (4*(e-i)) (by
   by_cases z:cY=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x bN z]
   have cz:=cO.resolve_left z
   exact Or.inr (by linarith only[cz,bh]))
  simpa only [show (4*(e-i))/2=2*(e-i) by omega] using aux
 have dEq:M^2*det=P^2+Q₀*J:=native_terminal_shifted_determinant p q r (C y)
 have kL:=terminal_determinant_order_lower x Q₀n MN dn dEq (α/2+2*(e-i))
  (pC.imp_right (terminal_ordinary_payer α e i _ α0 site))
  (rC.imp_right (fun rO=> by
   have le:α≤α+e-i:=by linarith only[ie]
   have qb:α/2≤ ord x Q₀:=(Int.ediv_le_ediv (by decide:(0:ℤ)<2) le).trans qC
   linarith only[qb,rO]))
 rw[me] at kL
 change 2*((m+1)/2)-2*i+4*c≤ ord x det at kC
 rw[wOrd] at Wl
 have lower:=terminal_S_ordinary_budget α h m (ord x det) (ord x U) (ord x Y₁) e i
  i0 e0 m0 bh (terminal_ordinary_pole m i c (ord x det) c0 kC) (by linarith only[kL]) z1 Wl
 change -3*i≤ ord x (ext ((nativeDeterminantValue p q r)*data.direction))
 rw[map_mul,ord_mul x dn Un]
 exact lower
end
section
open Polynomial
set_option maxHeartbeats 2900000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem half_lower (offset value:ℤ):
  offset-(max 0 (-value)+1)/2≤(2*offset+value)/2:=by
 rcases le_total 0 (-value) with h|h
 ·rw[max_eq_right h]
  omega
 ·rw[max_eq_left h]
  omega
private theorem odd_scaled_quotient (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0∨v≤ ord x p):
  rationalOdd (a*p/q)=0∨(ord x a+v-ord x q)/2≤ ord x (rationalOdd (a*p/q)):=by
 apply alpha_odd_order_regular
 by_cases pz:p=0
 ·exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz;omega)
private theorem odd_contact (x:F) (u:E) (h:ℤ)
  (reg:rationalDerivative u=0∨2*h≤ ord x (rationalDerivative u)):
  rationalOdd u=0∨h≤ ord x (rationalOdd u):=by
 by_cases z:rationalOdd u=0
 ·exact Or.inl z
 have dn:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h≤ ord x ((rationalOdd u)^2) at e
 rw[ord_pow x z] at e
 change 2*h≤2*ord x (rationalOdd u) at e
 exact Or.inr (by omega)
theorem alpha_middle_payer_order (x:F) {b p q v M g R gamma P:E}
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (e i m:ℤ) (me:ord x M=e)
  (pOrd:p=0∨(m+1)/2+(e-i)≤ ord x p)
  (bD:rationalDerivative (b*v)=0∨2*(e-i)≤ ord x (rationalDerivative (b*v))):
  ord x g-i-ord x R-(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2≤ ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 let d:=(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2
 have d0:0≤ d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-(ord x b-e)-i);omega
 have left:=odd_contact x (b*v) (e-i) bD
 have right:=odd_scaled_quotient x bn qn pOrd
 have row:(e-i)-d≤(ord x b+((m+1)/2+(e-i))-ord x q)/2:=by
  have h:=half_lower (e-i) (ord x b-e+i+(m+1)/2-ord x q)
  rw[show -(ord x b-e+i+(m+1)/2-ord x q)=ord x q-(m+1)/2-(ord x b-e)-i by ring,
   show 2*(e-i)+(ord x b-e+i+(m+1)/2-ord x q)=ord x b+((m+1)/2+(e-i))-ord x q by ring] at h
  exact h
 have b₁:rationalOdd (b*v)=0∨(e-i)-d≤ ord x (rationalOdd (b*v)):=
  left.imp_right (by omega)
 have b₂:=right.imp_right (row.trans ·)
 have sum:term=rationalOdd (b*v)+rationalOdd (b*p/q):=by
  have bb:rationalOdd (b*v)=rationalOdd (b*p/q)+term:=bEq
  rw[bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=general_ord_add_lower x (sum ▸ termN) b₁ b₂
 rw[min_self,←sum] at L
 unfold term at L
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add,me] at L
 change ord x g-i-ord x R-d≤ ord x P
 omega
theorem alpha_leading_payer_order (x:F) {a p q v g R gamma f Q:E}
  (an:a≠0) (qn:q≠0) (gn:g≠0) (γn:gamma≠0) (fn:f≠0)
  (Rn:R≠0) (Qn:Q≠0) (γ0:ord x gamma=0)
  (aEq:rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ) (shift:i≤ e)
  (pOrd:p=0∨(m+1)/2+(e-i)≤ ord x p)
  (aD:rationalDerivative (a*v)=0∨0≤ ord x (rationalDerivative (a*v))):
  ord x f+ord x g-ord x a-ord x R-(max 0 (ord x q-(m+1)/2-ord x a)+1)/2≤ ord x Q:=by
 let term:=gamma*a*R/(f*g)*Q
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn
 let d:=(max 0 (ord x q-(m+1)/2-ord x a)+1)/2
 have d0:0≤ d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-ord x a);omega
 have left:rationalOdd (a*v)=0 ∨ -d≤ ord x (rationalOdd (a*v)):=by
  have reg:rationalDerivative (a*v)=0∨2*(0:ℤ)≤ ord x (rationalDerivative (a*v)):=by simpa using aD
  exact (odd_contact x (a*v) 0 reg).imp_right (by omega)
 have pi:p=0∨(m+1)/2≤ ord x p:=pOrd.imp_right (by omega)
 have right:=odd_scaled_quotient x an qn pi
 have row: -d≤(ord x a+(m+1)/2-ord x q)/2:=by
  have h:=half_lower 0 (ord x a+(m+1)/2-ord x q)
  rw[show -(ord x a+(m+1)/2-ord x q)=ord x q-(m+1)/2-ord x a by ring,
   mul_zero,zero_add,zero_sub] at h
  exact h
 have sum:term=rationalOdd (a*v)+rationalOdd (a*p/q):=by
  have aa:rationalOdd (a*v)=rationalOdd (a*p/q)+term:=aEq
  rw[aa,add_comm (rationalOdd (a*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=general_ord_add_lower x (sum ▸ termN) left (right.imp_right (row.trans ·))
 rw[min_self,←sum] at L
 unfold term at L
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn,
  ord_div x (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn),
  ord_mul x (mul_ne_zero γn an) Rn,ord_mul x γn an,ord_mul x fn gn,γ0,zero_add] at L
 change ord x f+ord x g-ord x a-ord x R-d≤ ord x Q
 omega
theorem alpha_deep_payer_orders (x:F) {a b p q v M g R gamma f P Q:E}
  (an:a≠0) (bn:b≠0) (qn:q≠0) (vn:v≠0)
  (mn:M≠0) (gn:g≠0) (γn:gamma≠0) (fn:f≠0) (pn:P≠0) (Qn:Q≠0)
  (γ0:ord x gamma=0)
  (line:q*v+p=M*a*(gamma*R)^2)
  (bEq:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (aEq:rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ) (me:ord x M=e) (shift:i≤ e) (m0:0≤ m)
  (vOrd:ord x v=e-i-m) (deep:ord x q< m)
  (pOrd:p=0∨(m+1)/2+(e-i)≤ ord x p)
  (bD:rationalDerivative (b*v)=0∨2*(e-i)≤ ord x (rationalDerivative (b*v)))
  (aD:rationalDerivative (a*v)=0∨0≤ ord x (rationalDerivative (a*v))):
  2*ord x R=ord x q-m-i-ord x a ∧
   ord x g-i-ord x R-
    (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2≤ ord x P ∧
   ord x f+ord x g-ord x a-ord x R-
    (max 0 (ord x q-(m+1)/2-ord x a)+1)/2≤ ord x Q:=by
 have dominates:p=0∨ord x q+ord x v< ord x p:=pOrd.imp_right (by rw[vOrd];omega)
 obtain ⟨Rn,rO⟩:=general_ord_polar x qn vn mn an γn γ0 line dominates
 rw[me,vOrd] at rO
 refine ⟨by omega,?_,?_⟩
 ·exact alpha_middle_payer_order x bn qn mn gn γn Rn pn γ0 bEq e i m me pOrd bD
 ·exact alpha_leading_payer_order x an qn gn γn fn Rn Qn γ0 aEq e i m shift pOrd aD
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem sum_three_credit (D:KerD45Data) (cap: ∀ i,D.k i≤3)
  (s:Finset L) (h:alphaThreeSites D⊆s):
  (∑ x∈s,alphaThreeCredit D x)=(D.n3:ℤ):=by
 unfold alphaThreeCredit
 rw[←Finset.sum_filter]
 have eq:s.filter (·∈alphaThreeSites D)=alphaThreeSites D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one,alphaThreeSites_card D cap]
end
section
open scoped Classical
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407TerminalCompanion
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
noncomputable def orderOneSites (D:KerD45Data):Finset L:=
 (Finset.univ.filter fun i:I=> D.k i=1).map
  (⟨fun i=> jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
noncomputable def orderOneCredit (D:KerD45Data) (x:L):ℤ:=
 if x∈orderOneSites D then 1 else 0
theorem sum_one_credit (D:KerD45Data) (s:Finset L) (h:orderOneSites D⊆s):
  (∑ x∈s,orderOneCredit D x)=(D.n1:ℤ):=by
 unfold orderOneCredit
 rw[←Finset.sum_filter]
 have eq:s.filter (·∈orderOneSites D)=orderOneSites D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold orderOneSites KerD45Data.n1
 rw[Finset.card_map]
private theorem credit_at_node (D:KerD45Data) (j:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain j)):
  orderOneCredit D x=(if D.k j=1 then 1 else 0):=by
 unfold orderOneCredit orderOneSites
 have iff:x∈Finset.map (⟨fun i:I=> jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
   (Finset.univ.filter fun i:I=> D.k i=1)↔D.k j=1:=by
  rw[Finset.mem_map]
  constructor
  ·rintro ⟨a,ha,hx⟩
   change jK (BinaryIRSProfile.domain a)=x at hx
   rw[ix] at hx
   have eq:=BinaryIRSProfile.domain.injective ((jK).injective hx)
   subst a
   exact (Finset.mem_filter.mp ha).2
  ·intro k
   exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,ix.symm⟩
 simp only[iff]
theorem NativeAlphaData.TerminalData.S_order_lower {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]} (data:A.TerminalData B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  4*alphaThreeCredit D x-3*squarePolarAllowance D x+orderOneCredit D x≤ ord x (ext data.S):=by
 have lower:=data.ordinary_S_order A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
 by_cases node: ∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=node
  rw[alphaThreeCredit_at D j x ix,credit_at_node D j x ix]
  by_cases three:D.k j=3
  ·have lower:=data.order_three_S_order A B p2 q2 r2 j three (primitive j) x ix
   have nonneg:0≤ squarePolarAllowance D x:=by unfold squarePolarAllowance;split<;>omega
   simp only[three,show (3:ℕ)≠1 by decide,ite_true,ite_false]
   omega
  by_cases one:D.k j=1
  ·have lower:=data.order_one_S_order A B bn qn p2 q2 r2 j one x ix
   have al:squarePolarAllowance D x=1:=by
    unfold squarePolarAllowance
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   simp only[one,show (1:ℕ)≠3 by decide,ite_true,ite_false,al]
   omega
  simp only[three,one,ite_false]
  omega
 ·rw[alphaThreeCredit_exterior D x node]
  have zero:orderOneCredit D x=0:=by
   unfold orderOneCredit orderOneSites
   apply if_neg
   intro h
   obtain ⟨j,_,h⟩:=Finset.mem_map.mp h
   exact node ⟨j,h.symm⟩
  rw[zero]
  omega
theorem NativeAlphaData.TerminalData.S_order_lower_basic {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]} (data:A.TerminalData B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  4*alphaThreeCredit D x-3*squarePolarAllowance D x≤ ord x (ext data.S):=by
 have h:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
 have z:0≤ orderOneCredit D x:=by unfold orderOneCredit;split<;>decide
 linarith only[h,z]
theorem NativeAlphaData.TerminalData.S_degree_lower {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]} (data:A.TerminalData B r)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  4*(D.n3:ℤ)-2*(D.n1:ℤ)-3*(D.n0:ℤ)≤ spatialDegree data.S:=by
 classical
 let u:=ext data.S
 let support:=(ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
 let s:=support∪(alphaThreeSites D∪orderOneSites D)
 have sub:support⊆s:=Finset.subset_union_left
 have ief:orderOneSites D⊆s:=Finset.subset_union_right.trans Finset.subset_union_right
 have tri:alphaThreeSites D⊆s:=Finset.subset_union_left.trans Finset.subset_union_right
 have ord:=sum_ord_eq_intDegree u s (Finset.subset_union_left.trans sub) (Finset.subset_union_right.trans sub)
 change (∑ x∈s,B6407NativePlace.ord x (ext data.S))=spatialDegree (ext data.S) at ord
 rw[spatialDegree_extend jK data.S data.S_ne] at ord
 have bb:=Finset.sum_le_sum (s:=s) (fun x _=> data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
  ord,sum_three_credit D cap s tri,sum_one_credit D s ief] at bb
 have allowance:=sum_allowance_le D s
 push_cast at allowance
 omega
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem extended_ne6430 (p:K[X]) (pn:p≠0):ext (planeMap p)≠0:=
 (_root_.map_ne_zero ext).mpr (fun z=>
  pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
theorem one_allowance6430 (D:KerD45Data) (x:L):
  0≤orderOneCredit D x∧orderOneCredit D x≤squarePolarAllowance D x:=by
 unfold orderOneCredit squarePolarAllowance
 split
 ·rename_i hx
  obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
  have one:=(Finset.mem_filter.mp hj).2
  have mem:x∈squarePolarLowNodes D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
  rw[if_pos mem];decide
 ·split<;>decide
private theorem change_shift6430 (v:E) (x:L) (y z:K) (m:ℤ) (pos:0 < m)
  (vn:ext (v+planeMap (C y))≠0) (vo:ord x (ext (v+planeMap (C y))) = -m):
  ext (v+planeMap (C z))≠0∧ord x (ext (v+planeMap (C z))) = -m:=by
 have eq:ext (v+planeMap (C z))=ext (v+planeMap (C y))+ext (planeMap (C (z-y))):=by
  rw[map_sub,map_sub,map_sub,map_add,map_add];ring
 rw[eq]
 by_cases h:ext (planeMap (C (z-y)))=0
 ·rw[h,add_zero];exact ⟨vn,vo⟩
 obtain ⟨n,o⟩:=ord_add_of_lt x vn h (by rw[vo,extended_constant_order];omega)
 exact ⟨n,o.trans vo⟩
private theorem double_shift6430 (x:L) (u:K) (ix:x=jK u) (a c w:K[X])
  (hc:(X-C u)^2∣c) (hw:w^2=(a*c).derivative):
  ext (planeMap w)=0∨1≤ord x (ext (planeMap w)):=by
 obtain ⟨d,hd⟩:=hc
 have vanish:w.eval u=0:=by
  have he:=congrArg (Polynomial.eval u) hw
  rw[hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
   derivative_mul,derivative_pow] at he
  simpa using he
 by_cases wz:w=0
 ·left;rw[wz,map_zero,map_zero]
 right
 rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
 have hv:0<w.rootMultiplicity u:=(rootMultiplicity_pos wz).mpr vanish
 omega
private theorem determinant_budget6430 (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0∨s≤2*ord x p) (rB:r=0∨s≤ ord x q+ord x r):
  s-2*ord x M≤ ord x k:=by
 have pb:p^2=0∨s≤ ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0∨s≤ ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
 omega
theorem one_determinant48 {D:KerD45Data} (s:KerD45Syzygy D)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (x:L) (y:K) (e m:ℤ)
  (me:ord x (ext (planeMap Ndom))=e) (m0:0≤ m)
  (mq:m≤2*ord x (ext (planeMap q)))
  (positive:0 < m→ext (planeValue s+planeMap (C y))≠0 ∧
   ord x (ext (planeValue s+planeMap (C y)))=e-squarePolarAllowance D x-m)
  (b:orderOneCredit D x=1) (cond:ord x (ext (planeMap (D.gj 2)))=0∨0< m):
  m+1≤ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x+
   2*squarePolarAllowance D x:=by
 have mem:x∈orderOneSites D:=by
  by_contra h
  rw[orderOneCredit,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have ic:squarePolarAllowance D x=1:=if_pos
  (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩)
 have cc:alphaThreeCredit D x=0:=(alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=square_polar_order_locator x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=extended_ne6430 _ (fun h=> by
  have hd:=locator_degree
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let J:=ext (planeMap (r+q*z^2))
 have both:(P=0∨m+1≤2*ord x P) ∧
   (J=0∨m+1≤ ord x (ext (planeMap q))+ord x J):=by
  by_cases hm:0< m
  ·obtain ⟨vn,vo⟩:=positive hm
   have ee:e=1:=me.symm.trans loc
   rw[ee,ic,sub_self,zero_sub] at vo
   obtain ⟨vn',vo'⟩:=change_shift6430 (planeValue s) x y (D.y j) m hm vn vo
   obtain ⟨hp,hr⟩:=native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix vn'
   rw[vo'] at hp hr
   dsimp only[P,J,z]
   exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
  ·have a:=cond.resolve_right hm
   have reg:(D.gj 2).eval (BinaryIRSProfile.domain j)≠0:=by
    rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
    intro h
    have hj':0<(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j):=
     (rootMultiplicity_pos D.g2_ne_zero).mpr h
    omega
   have dbl:=B6407OrderOneProfile.order_one_double_of_fourth_normal_form s j one reg R T norm
   obtain ⟨pp,rr⟩:=native_shifted_wronskians p q r z p2 q2 r2
   have hp:=double_shift6430 x _ ix _ _ _ dbl pp
   have hr:=double_shift6430 x _ ix _ _ _ dbl rr
   dsimp only[P,J]
   exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
 have bound:=determinant_budget6430 x (extended_ne6430 _ qn) mn kn
  (native_terminal_shifted_determinant p q r z) (m+1) both.1 both.2
 rw[cc,ic]
 omega
theorem one_regular39 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
  (A:NativeAlphaData s p q R T) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:orderOneCredit D x=1)
  (a:ord x (ext (planeMap (D.gj 2)))=1)
  (k:ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x= -2):
  0≤ord x (ext R):=by
 have mem:x∈orderOneSites D:=by
  by_contra h
  rw[orderOneCredit,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:alphaThreeCredit D x=0:=(alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=square_polar_order_locator x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=extended_ne6430 _ (fun h=> by
  have hd:=locator_degree
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let V:=ext (planeValue s+planeMap z)
 let Q:=ext (planeMap q)
 have q0:0≤ord x Q:=by unfold Q;rw[extended_polynomial_order];positivity
 have qn':=extended_ne6430 _ qn
 have fit:Q*V=0∨1≤ ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[ord_mul x qn' zero]
  change 1≤ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix zero
  change P=0∨1≤2*ord x P+ord x V at hp
  change _=0∨1≤2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=determinant_budget6430 x qn' mn kn (native_terminal_shifted_determinant p q r z)
   1 (hp.imp_right (by intro w;change 1≤2*ord x P;omega))
   (hr.imp_right (by intro w;change 1≤ ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0∨1≤ ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=native_shifted_slope_contact j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have vanish:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (native_shifted_wronskians p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr vanish
  unfold P
  rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (planeMap (C A.gamma))
 have gn:γ≠0:=extended_ne6430 _ (C_ne_zero.mpr A.gamma_ne)
 have go:ord x γ=0:=extended_constant_order x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=extended_ne6430 _ D.g2_ne_zero
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.shifted_odd_plane_equations qn (D.y j)).1
 have w:=general_ord_add_lower x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
 rw[eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
  ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
 clear * - w a go loc
 omega
