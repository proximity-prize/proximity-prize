import ProximityPrize.SubmissionBinaryLower.TZH4New66

set_option Elab.async false
section Batch68TSharp68
set_option linter.all false

section UnitTPolar67
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
/-- A positive difference away from the second numerator costs at least
two orders of the leading coefficient at any site without a polar allowance. -/
theorem polar_site67 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) (g:n.secondNumerator=0) :
 n.secondNumerator-n.firstDirection≤0 ∨ 1≤kind.lowAllowance ∨ 2≤n.leading:=by
 by_cases hi:1≤kind.lowAllowance
 ·exact .inr (.inl hi)
 have h0:kind.lowAllowance=0:=by clear * - hi; cases kind <;>norm_num [TerminalSiteKind.lowAllowance] at *
 have wi: n.secondNumerator-n.firstDirection≤
    2*n.terminalDenominator+n.finalSource+kind.lowAllowance:=(wall1_caseA_bounds p g).2.2.2.1
 have pos:=p.source_lower
 have gf:=p.first_numerator_nonneg
 have cf:=p.cross_polynomial_nonneg
 have r:=p.second_factor
 have dt:=p.D_eq
 have p₀:=p.polar_triangle
 have p₁:=p.polar_eq
 have p₂:=p.phi_eq
 have p₃:=p.w_eq
 have m:=p.effective_pole_nonneg
 have d:=p.determinant_lower
 unfold TerminalPointNumbers.halfPole at d
 have k:=p.det_eq
 clear p
 omega
theorem polar_at67 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 →
 ord x (ext (planeMap (A.secondG B)))-ord x (ext R)≤0 ∨
  1≤squarePolarAllowance D x ∨ 2≤ord x (ext (planeMap (D.gj 2))) :=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.1]
 exact polar_site67 pr
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTPolar67

section UnitTSharp68
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem red68 (A:NativeAlphaData s p q R T) :
  IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(inv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
local notation "jK" => (algebraMap K L)
private theorem exterior68 (A:NativeAlphaData s p q R T) (x:L) :
  ord x (ext (planeMap Ndom))=0 →
  0<ord x (ext (planeMap A.G)) →
  ord x (ext (planeMap A.Y))=0:=by
 let a:=A.G.map jK
 let b:=A.layer.den.map jK
 let source:=A.Y.map jK
 let γ:=(jK) A.gamma
 let M:=Ndom.map jK
 intro ho pos
 simp only[extended_polynomial_order] at ho pos ⊢
 change 0<(a.rootMultiplicity x:ℤ) at pos
 change (M.rootMultiplicity x:ℤ)=0 at ho
 change (source.rootMultiplicity x:ℤ)=0
 have an:a≠0:=by intro h; simp [h] at pos
 have Mn:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=> by
  have h:=locator_degree
  rw[z,natDegree_zero] at h
  omega)
 have cp:IsCoprime a b:=(red68 A).map (Polynomial.mapRingHom jK)
 have no_common (e:a.eval x=0):b.eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp
  have bad:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,en,mul_zero,add_zero] at bad
  exact zero_ne_one bad
 have eq:M.eval x*(b.eval x)^4=γ^4*source.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=> (p.map jK).eval x) A.layer.locator
  simpa only [M,a,b,source,γ,NativeAlphaData.G,NativeAlphaData.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 have me:M.eval x≠0:=by
  intro Mr
  have u:=(rootMultiplicity_pos Mn).mpr Mr
  omega
 have ge:a.eval x=0:=(rootMultiplicity_pos an).mp (by exact_mod_cast pos)
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro se
 rw[ge,se,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
 exact mul_ne_zero me (pow_ne_zero 4 (no_common ge)) eq
/-- A simple pole at a unit of the middle coefficient would give a pole
of the derivative of their product, which is a polynomial. -/
private theorem middle68 (s:KerD45Syzygy D) (x:L) (y:K)
  (bn:D.gj 1≠0) (vn:ext (planeValue s+planeMap (C y))≠0)
  (vo:ord x (ext (planeValue s+planeMap (C y)))= -1) :
  1≤ord x (ext (planeMap (D.gj 1))) :=by
 have b:ext (planeMap (D.gj 1))≠0:=extend_ne (plane_ne bn)
 have b0:0≤ord x (ext (planeMap (D.gj 1))):=by rw[extended_polynomial_order];positivity
 apply odd_pole_forces_positive_order x b vn b0 (by decide : (0:ℤ)<1) (by decide) vo
 right
 rw[←map_mul,rationalDerivative_extend,mul_add,←map_mul,rationalDerivative_add,
  native_plane_coefficient_derivative,rationalDerivative_algebraMap,←map_add,extended_polynomial_order]
 positivity
private theorem small68 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) (ho:kind.isNode=0)
 (outside:0<n.firstNumerator → n.initialSource=0)
 (kg:1<n.determinantRoot) (r:2*n.terminalDenominator+n.finalSource=1)
 (g:n.secondNumerator=0) (w:n.secondNumerator-n.firstDirection=1) :
 n.leading=2 ∧ n.middle=0 ∧ n.wronskianOrder=1:=by
 have hi:kind.lowAllowance=0:=by
  clear * - ho
  cases kind<;>norm_num[TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode] at *
 have al:=polar_site67 p g
 have b:=p.middle_lower
 have c:=p.source_lower
 have d:=p.D_eq
 have f:=p.first_factor
 have y:=p.first_source_simple
 have o:=p.second_factor
 have e:=p.second_source_simple
 have z:=p.cross_polynomial_nonneg
 have g0:=p.first_numerator_nonneg
 have u:=p.polar_eq
 have v:=p.w_eq
 have t:=p.phi_eq
 have x:=p.polar_triangle
 have x':=p.shift_triangle
 have q:=p.wronskian
 have m:=p.effective_pole_nonneg
 have mn:=p.effective_pole_cap
 have pe:=p.polar_exact
 unfold TerminalPointNumbers.halfPole at pe
 have low:=p.quartic_limit
 have lead:=p.quartic_first
 clear p
 obtain ⟨ha,hG⟩:n.leading=2∧n.firstNumerator=0:=by
  clear low lead pe m mn
  omega
 have hm:0<n.effectivePole:=by omega
 have he:=lead hm
 omega
/-- A simple denominator contribution at a zero of the final source
away from the numerator cannot give the unit charge at a large root. -/
theorem sharp_at68 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 let w:=g-ord x (ext R)
 let u:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
 g=0 → u=1 → w=1 → ord x (ext A.terminalK)≤1:=by
 intro g w u hg hu hw
 by_contra! hk
 obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,t⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 let n:=data.pointNumbers x m
 change n.secondNumerator=0 at hg
 change 2*n.terminalDenominator+n.finalSource=1 at hu
 change n.secondNumerator-n.firstDirection=1 at hw
 change 1<n.determinantRoot at hk
 have ho:kind.isNode=0:=by
  have he:kind.isNode=0∨kind.isNode=1:=by cases kind<;>decide
  rcases he with h|h
  ·exact h
  have hz:=t.originY1 h
  change n.finalSource=(if 0<n.secondNumerator then 1 else 0) at hz
  rw[if_neg (by clear * - hg;omega)] at hz
  clear * - hu hz
  omega
 have om:=site.site_values.1.trans ho
 obtain ⟨a,b,q1⟩:=small68 t ho (exterior68 A x om) hk hu hg hw
 change ord x (ext (planeMap (D.gj 2)))=2 at a
 change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))=0 at b
 change ord x (ext (planeMap q))=1 at q1
 have rr:ord x (ext R)= -1:=by
  change n.secondNumerator-ord x (ext R)=1 at hw
  clear * - hw hg
  omega
 have ye:ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))=1:=by
  have e:=t.second_source_simple
  change n.finalSource=0∨n.finalSource=1 at e
  change n.finalSource=1
  clear * - hu e
  omega
 obtain ⟨y,d,M,st,me,_,_,_,_,_,mp,mq,_,_,_,pos,_,_,_,_,polar,_,_,wl,_,_⟩:=
  native_alpha_terminal_plane_orders_credit A B input.p0 input.bn input.qn r input.p2 input.q2 input.r2
   data.R_ne input.Tn data input.norm input.width input.cap input.primitive x
 have iz:squarePolarAllowance D x=0:=by clear * - st me om;omega

 let a₀:=ext (planeMap (D.gj 2))
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let N:=ext (planeMap Ndom)
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+N*T₀^4
 have an:a₀≠0:=extend_ne (plane_ne D.g2_ne_zero)
 have mn:N≠0:=extend_ne (plane_ne (fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega))
 have me':ord x N=kind.isNode:=site.site_values.1
 obtain ⟨Hn,hSlope⟩:=data.slope_order x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x N+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
 have hSlope':ord x H=n.leading+3*kind.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [me'] at hSlope
 have Wform:H=(a₀*N^3)*W:=by
  have eq:H/a₀=N^3*R₀^4+N^4*T₀^4:=by
   simpa only [H,a₀,N,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext input.norm
  have hh:=(div_eq_iff an).mp eq
  unfold W
  rw[hh]
  ring
 have Wn:W≠0:=fun h=> Hn (by rw[Wform,h,mul_zero])
 have W_eq:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have wh:=congrArg (ord x) Wform
  rw[ord_mul x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,ord_mul x an (pow_ne_zero 3 mn),
   ord_pow x mn,me'] at wh
  change ord x H=n.leading+3*kind.isNode+ord x W at wh
  linarith only[hSlope',wh]
 have v3:ord x W= -3:=by
  have ye':n.finalSource=1:=ye
  rw[W_eq,ye']
  clear * - hw
  omega
 change -(max (ord x a₀ + 3*squarePolarAllowance D x)
   (max (4*M+4*squarePolarAllowance D x-d)
    (2*M+ord x a₀+2*squarePolarAllowance D x-(ord x (ext (planeMap (D.gj 1)))-d))))≤ord x W at wl
 change ord x a₀=2 at a
 rw[v3,iz,a] at wl
 have hh:M=1:=by
  change (M+1)/2>ord x (ext (planeMap q))-M →
    ord x (ext (planeMap q))-M-squarePolarAllowance D x-ord x a₀=2*ord x (ext R) at polar
  clear * - wl b me om iz q1 mq mp polar a rr
  omega
 obtain ⟨vn,vo⟩:=pos (by rw[hh];decide)
 have bp:=middle68 s x y input.bn vn (by rw[vo,iz,hh,←me,om];decide)
 clear * - bp om b
 omega

end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSharp68
end Batch68TSharp68

section Batch68TLongShort68
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68short0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-16≤d) :
  0≤26*k+26*r-12*e-5*w-26*g+61*i+5*b-62*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(-12)*e+(-5)*w+(-26)*g+(61)*i+(5)*b+(-62)*v+(26)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h2,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h2,h22,h24,h28,h6]
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
   ·linarith only[bad,h17,h18,h19,h2,h24,h25,h26,h9]
  ·linarith only[bad,h17,h19,h2,h24,h26,h31,h8,h9]
private theorem long68short1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-16≤d) :
  0≤26*k+26*r-12*e-5*w-26*g+61*i+5*b-62*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(-12)*e+(-5)*w+(-26)*g+(61)*i+(5)*b+(-62)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long68short2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-16≤d) :
  0≤26*k+26*r-12*e-5*w-26*g+61*i+5*b-62*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(-12)*e+(-5)*w+(-26)*g+(61)*i+(5)*b+(-62)*v+(26)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33|h33
 ·linarith only[bad,h2,h22,h23,h25,h33,h8,h9]
 ·linarith only[bad,h2,h22,h23,h25,h33,h8,h9]
 ·linarith only[bad,h2,h20,h22,h23,h25,h33,h4,h9]
private theorem long68short3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-16≤d) :
  0≤26*k+26*r-12*e-5*w-26*g+61*i+5*b-62*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+16 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h24 : 0 ≤ g-3*(g/3) ∧ 0 ≤ 2-g+3*(g/3) := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h33 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(-12)*e+(-5)*w+(-26)*g+(61)*i+(5)*b+(-62)*v+(26)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·rcases lt_or_ge e (1) with hh3|hh3
    ·linarith only[bad,h0,h10,h16,h18,h2,h20,h26,h3,h9,hh3]
    ·rcases lt_or_ge ((r-e)/2) (12) with hh4|hh4
     ·linarith only[bad,h10,h11,h16,h18,h2,h20,h26,h3,h6,h9,hh4]
     ·rcases h33 with h33|h33
      ·linarith only[bad,h0,h10,h16,h2,h20,h26,h3,h33,h6,h9]
      ·linarith only[bad,h0,h10,h11,h16,h2,h20,h33,h4,h9,hh3,hh4]
   ·rcases lt_or_ge r (48) with hh3|hh3
    ·linarith only[bad,h0,h16,h2,h20,h22,h26,h3,h31,h6,hh3]
    ·rcases lt_or_ge ((r-e)/2) (24) with hh4|hh4
     ·linarith only[h11,h6,hh3,hh4]
     ·rcases lt_or_ge (g/3) (24) with hh5|hh5
      ·linarith only[bad,h0,h11,h16,h2,h20,h22,h24,h26,h31,h6,hh4,hh5]
      ·rcases lt_or_ge (g/32) (3) with hh6|hh6
       ·linarith only[h13,h25,hh5,hh6]
       ·rcases lt_or_ge (g/3) (32) with hh7|hh7
        ·linarith only[h13,h24,hh6,hh7]
        ·rcases lt_or_ge d (-12) with hh8|hh8
         ·rcases lt_or_ge (g/32) (4) with hh9|hh9
          ·linarith only[h13,h16,hh8,hh9]
          ·rcases lt_or_ge k (92) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (43) with hh12|hh12
            ·linarith only[bad,h11,h13,h16,h2,h20,h21,h26,h3,h31,h6,hh12,hh9]
            ·rcases lt_or_ge a (2) with hh13|hh13
             ·linarith only[bad,h11,h16,h17,h2,h20,h26,h3,h31,hh10,hh12,hh13]
             ·rcases lt_or_ge k (91) with hh14|hh14
              ·linarith only[bad,h11,h13,h16,h2,h20,h22,h26,h3,h31,hh12,hh14,hh9]
              ·rcases h23 with h23|h23
               ·linarith only[bad,h0,h11,h17,h2,h20,h23,h25,h31,hh12,hh13,hh14]
               ·linarith only[h23,hh13]
           ·linarith only[bad,h0,h10,h17,h2,h20,h25,h26,h31,h6,hh10]
         ·linarith only[h25,hh7,hh8]
  ·linarith only[h25,h31]
 ·linarith only[bad,h0,h10,h18,h2,h20,h21,h22,h25,h6,h9]
theorem frllshort68 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤4) :
  0≤26*k+26*r-12*e-5*w-26*g+61*i+5*b-62*v+26*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-16≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^4:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long68short0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long68short1 st an dv16 te par dp ge ve gr far fd wf wc db
 ·exact long68short2 st an dv16 te par dp ge ve kn vr lg db
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long68short3 st an dv16 te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLongShort68

section Batch68TLongLow68
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68low0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+36*b-63*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68low1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤26*k+26*r+29*e-5*w-26*g+31*i+36*b-63*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(29)*e+(-5)*w+(-26)*g+(31)*i+(36)*b+(-63)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long68low2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤26*k+26*r+29*e-5*w-26*g+31*i+36*b-63*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(29)*e+(-5)*w+(-26)*g+(31)*i+(36)*b+(-63)*v+(26)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33|h33
 ·linarith only[bad,h2,h25,h33,h5,h8,h9]
 ·linarith only[bad,h2,h22,h25,h33,h5,h8,h9]
 ·rcases lt_or_ge ((r-e)/2) (2) with hh1|hh1
  ·linarith only[bad,h11,h2,h20,h22,h3,h33,h4,h9,hh1]
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·linarith only[h11,h2,h20,h3,h4,h5,h9,hh1,hh2]
   ·rcases h19 with h19|h19
    ·linarith only[bad,h19,h2,h22,h4,h5,h9,hh2]
    ·linarith only[bad,h11,h19,h2,h20,h22,h4,h9,hh1,hh2]
private theorem long68low3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤26*k+26*r+29*e-5*w-26*g+31*i+36*b-63*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+32 := by clear * - db;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(29)*e+(-5)*w+(-26)*g+(31)*i+(36)*b+(-63)*v+(26)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge r (171) with hh3|hh3
   ·linarith only[h10,h18,h3,h31,h4,hh3]
   ·rcases lt_or_ge ((r-e)/2) (86) with hh5|hh5
    ·rcases h26 with h26|h26|h26|h26|h26
     ·linarith only[h18,h25,h26]
     ·linarith only[h25,h26]
     ·linarith only[h16,h26]
     ·linarith only[h10,h11,h18,h2,h20,h26,h3,h4,h6,h9,hh5]
     ·rcases lt_or_ge k (182) with hh7|hh7
      ·rcases lt_or_ge i (1) with hh8|hh8
       ·linarith only[h11,h18,h20,h22,h26,h3,h31,hh5,hh7,hh8]
       ·rcases lt_or_ge w (343) with hh9|hh9
        ·linarith only[bad,h11,h16,h18,h2,h26,h4,hh3,hh5,hh8,hh9]
        ·linarith only[h11,h17,h22,h25,h3,h4,h6,hh5,hh9]
      ·linarith only[bad,h10,h11,h16,h17,h2,h21,h31,h4,hh3,hh5,hh7]
    ·rcases h26 with h26|h26|h26|h26|h26
     ·linarith only[h18,h25,h26]
     ·linarith only[h25,h26]
     ·linarith only[h16,h26]
     ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge w (343) with hh8|hh8
       ·linarith only[bad,h0,h11,h16,h18,h19,h2,h26,h5,hh5,hh8]
       ·rcases lt_or_ge (a/2) (2) with hh9|hh9
        ·rcases lt_or_ge i (1) with hh10|hh10
         ·linarith only[h12,h17,h20,h22,h25,h5,hh10,hh8,hh9]
         ·linarith only[bad,h11,h12,h17,h19,h2,h20,h25,h26,h5,hh10,hh5,hh9]
        ·rcases lt_or_ge r (173) with hh10|hh10
         ·linarith only[h12,h18,h20,h22,h3,h4,h5,hh10,hh9]
         ·linarith only[bad,h17,h19,h2,h22,h25,h26,h5,hh10]
      ·linarith only[bad,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h21,h25,h3,h4,h5,h9]
theorem frlllow68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=5) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+36*b-63*v+26*((2:ℤ)^l*D)+81*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long68low0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long68low1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long68low2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long68low3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLongLow68

section Batch68TLongHigh68
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68high0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤27*k+27*r-50*e-5*w-27*g+32*i+37*b-65*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68high1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤27*k+27*r-50*e-5*w-27*g+32*i+37*b-65*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-50)*e+(-5)*w+(-27)*g+(32)*i+(37)*b+(-65)*v+(27)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem long68high2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤27*k+27*r-50*e-5*w-27*g+32*i+37*b-65*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-31 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-50)*e+(-5)*w+(-27)*g+(32)*i+(37)*b+(-65)*v+(27)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·rcases h30 with h30|h30
  ·rcases lt_or_ge k (1) with hh3|hh3
   ·rcases lt_or_ge i (1) with hh4|hh4
    ·linarith only[h2,h3,h30,h36,hh3,hh4]
    ·rcases lt_or_ge k (0) with hh5|hh5
     ·linarith only[h2,h3,h30,h36,h4,hh5]
     ·linarith only[bad,h2,h20,h30,h34,h4,h6,hh4,hh5]
   ·rcases h21 with h21|h21
    ·linarith only[bad,h2,h20,h21,h23,h30,h34,h6,hh3]
    ·linarith only[bad,h2,h21,h25,h34,h36,h6,h9]
  ·linarith only[bad,h2,h24,h30,h34,h7,h8,h9]
 ·linarith only[bad,h2,h22,h3,h34,h36,h4,h6,h9]
private theorem long68high3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤27*k+27*r-50*e-5*w-27*g+32*i+37*b-65*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+32 := by clear * - db;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h28 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right; clear * - ze;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-50)*e+(-5)*w+(-27)*g+(32)*i+(37)*b+(-65)*v+(27)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h6,h9]
 ·rcases h26 with h26|h26|h26|h26|h26
  ·linarith only[h18,h25,h26]
  ·linarith only[h25,h26]
  ·linarith only[h16,h26]
  ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h6,h9]
  ·rcases lt_or_ge e (1) with hh3|hh3
   ·linarith only[bad,h16,h18,h2,h21,h22,h26,h3,hh3]
   ·rcases lt_or_ge r (171) with hh4|hh4
    ·linarith only[h10,h18,h20,h21,h3,h4,hh4]
    ·rcases h28 with h28|h28
     ·rcases lt_or_ge k (182) with hh6|hh6
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·linarith only[h18,h20,h22,h26,h28,h3,hh3,hh6,hh7]
       ·rcases lt_or_ge k (181) with hh8|hh8
        ·linarith only[h18,h22,h26,h3,h4,hh3,hh4,hh8]
        ·rcases lt_or_ge w (343) with hh9|hh9
         ·linarith only[bad,h16,h2,h26,h4,h6,hh4,hh7,hh8,hh9]
         ·linarith only[bad,h17,h2,h22,h25,h4,h6,hh7,hh8,hh9]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·linarith only[bad,h17,h2,h20,h25,h26,h28,h3,h6,hh6,hh7]
       ·linarith only[bad,h17,h2,h21,h25,h4,h6,hh4,hh6,hh7]
     ·linarith only[h28,hh3]
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h6,h9]
theorem frllhigh68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=5) :
  0≤27*k+27*r-50*e-5*w-27*g+32*i+37*b-65*v+27*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long68high0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long68high1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
 ·exact long68high2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long68high3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLongHigh68

section Batch68TLongNarrow68
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68narrow0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+73*b-129*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68narrow1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+73*b-129*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(73)*b+(-129)*v+(53)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long68narrow2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+73*b-129*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(73)*b+(-129)*v+(53)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33|h33
 ·linarith only[bad,h2,h25,h33,h5,h8,h9]
 ·linarith only[bad,h2,h22,h25,h33,h5,h8,h9]
 ·rcases lt_or_ge ((r-e)/2) (2) with hh1|hh1
  ·linarith only[bad,h11,h2,h20,h22,h3,h33,h4,h9,hh1]
  ·rcases lt_or_ge k (1) with hh2|hh2
   ·linarith only[h11,h2,h20,h3,h4,h5,h9,hh1,hh2]
   ·rcases h19 with h19|h19
    ·linarith only[bad,h19,h2,h22,h4,h5,h9,hh2]
    ·linarith only[bad,h11,h19,h2,h20,h23,h4,h9,hh1,hh2]
private theorem long68narrow3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+73*b-129*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(73)*b+(-129)*v+(53)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·linarith only[bad,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem frllnarrow68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+73*b-129*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long68narrow0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long68narrow1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 ·have pay:=long68narrow2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long68narrow3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLongNarrow68

section Batch68TLongBroad68
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68broad0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤27*k+27*r-53*e-5*w-27*g+39*i+30*b-66*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68broad1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤27*k+27*r-53*e-5*w-27*g+39*i+30*b-66*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-53)*e+(-5)*w+(-27)*g+(39)*i+(30)*b+(-66)*v+(27)*d) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·linarith only[bad,h0,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem long68broad2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤27*k+27*r-53*e-5*w-27*g+39*i+30*b-66*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g ∨ 0 ≤ r-31 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-53)*e+(-5)*w+(-27)*g+(39)*i+(30)*b+(-66)*v+(27)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33
 ·rcases h29 with h29|h29
  ·rcases lt_or_ge k (1) with hh3|hh3
   ·rcases lt_or_ge i (1) with hh4|hh4
    ·linarith only[h2,h29,h3,h35,hh3,hh4]
    ·rcases lt_or_ge k (0) with hh5|hh5
     ·linarith only[h2,h29,h3,h35,h4,hh5]
     ·linarith only[bad,h19,h2,h29,h33,h4,h6,hh4,hh5]
   ·rcases h20 with h20|h20
    ·linarith only[bad,h19,h2,h20,h22,h29,h33,h6,hh3]
    ·linarith only[bad,h0,h2,h20,h24,h33,h35,h6,h9]
  ·linarith only[bad,h2,h22,h23,h29,h33,h7,h8,h9]
 ·linarith only[bad,h2,h21,h22,h33,h35,h4,h6,h9]
private theorem long68broad3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤27*k+27*r-53*e-5*w-27*g+39*i+30*b-66*v+27*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h27 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right; clear * - ze;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((27)*k+(27)*r+(-53)*e+(-5)*w+(-27)*g+(39)*i+(30)*b+(-66)*v+(27)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25|h25|h25
 ·linarith only[bad,h10,h17,h19,h2,h20,h21,h25,h4,h6,h9]
 ·rcases h24 with h24|h24|h24
  ·linarith only[bad,h10,h17,h19,h2,h20,h21,h24,h4,h6,h9]
  ·linarith only[h24,h25]
  ·linarith only[bad,h10,h17,h19,h2,h20,h21,h24,h4,h6,h9]
 ·linarith only[h16,h25]
 ·linarith only[bad,h10,h16,h17,h19,h2,h25,h3,h4,h6,h9]
 ·rcases h27 with h27|h27
  ·rcases lt_or_ge k (362) with hh2|hh2
   ·linarith only[bad,h16,h17,h2,h20,h21,h25,h3,h4,hh2]
   ·rcases lt_or_ge w (684) with hh3|hh3
    ·linarith only[bad,h10,h16,h19,h2,h20,h25,h27,h6,hh2,hh3]
    ·rcases lt_or_ge r (342) with hh4|hh4
     ·linarith only[h20,h3,h4,hh3,hh4]
     ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
      ·linarith only[h11,h6,hh4,hh5]
      ·rcases lt_or_ge k (364) with hh6|hh6
       ·linarith only[bad,h11,h16,h2,h20,h21,h25,h4,h6,hh5,hh6]
       ·rcases lt_or_ge ((k-r+w)/64) (12) with hh7|hh7
        ·linarith only[bad,h11,h15,h16,h19,h2,h20,h25,h27,h6,hh5,hh6,hh7]
        ·linarith only[bad,h15,h16,h19,h2,h20,h21,h25,h27,h3,h6,hh7]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h20,h21,h25,h27]
theorem frllbroad68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:6≤l) :
  0≤27*k+27*r-53*e-5*w-27*g+39*i+30*b-66*v+27*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long68broad0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long68broad1 st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact long68broad2 st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long68broad3 st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLongBroad68

section Batch68TLocalF3std64
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf3std64 (ft:Frame 3 0 i b v k r e w g a z u n D) :
  0 ≤ 3*k+7*r-3*e-3*w-3*g+13*i-12*v+3*D+1*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((3)*k+(7)*r+(-3)*e+(-3)*w+(-3)*g+(13)*i+(-12)*v+(3)*(1*D)+(1)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h13,h19,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases h24 with h24|h24
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h11,h19,h20,h22,h24,h7,hh1,hh2]
     ·linarith only[bad,h0,h19,h22,h24,h4,h6,hh1]
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h11,h19,h22,h24,h7,h8,hh1,hh2]
     ·linarith only[bad,h0,h18,h19,h2,h22,h24,h4,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((3)*k+(7)*r+(-3)*e+(-3)*w+(-3)*g+(13)*i+(-12)*v+(3)*(1*D)+(1)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h14,h21,hh1]
  ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
   ·linarith only[h12,h21,h24,h6,hh2]
   ·rcases h23 with h23|h23
    ·linarith only[bad,h0,h12,h2,h20,h23,h24,h28,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·linarith only[bad,h0,h12,h13,h2,h20,h23,h28,h4,h9,hh1,hh2,hh4]
     ·linarith only[bad,h0,h13,h14,h2,h20,h24,h28,h4,h6,h9,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((3)*k+(7)*r+(-3)*e+(-3)*w+(-3)*g+(13)*i+(-12)*v+(3)*(1*D)+(1)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h14,h21,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h12,h6,h7,hh2]
   ·rcases h27 with h27|h27
    ·linarith only[bad,h0,h12,h2,h24,h27,h29,h9,hh1,hh2]
    ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
     ·linarith only[h12,h27,h6,hh4]
     ·linarith only[bad,h0,h12,h2,h24,h29,h4,h9,hh1,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((3)*k+(7)*r+(-3)*e+(-3)*w+(-3)*g+(13)*i+(-12)*v+(3)*(1*D)+(1)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge (u/2) (6) with hh1|hh1
   ·rcases lt_or_ge k (6) with hh2|hh2
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/2) (5) with hh4|hh4
      ·linarith only[h10,h11,h12,h17,h19,h2,h21,h24,h3,h4,h6,h9,hh3,hh4]
      ·linarith only[bad,h10,h12,h17,h18,h21,h22,h24,h25,h3,h6,hh0,hh3,hh4]
     ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[h10,h11,h17,h19,h21,h24,hh1,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·linarith only[h12,h6,hh3,hh5]
       ·rcases h23 with h23|h23
        ·linarith only[bad,h0,h11,h12,h13,h17,h19,h20,h23,hh0,hh1,hh2,hh3,hh4,hh5]
        ·rcases h27 with h27|h27
         ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h23,h27,h9,hh0,hh1,hh4,hh5]
         ·rcases lt_or_ge (u/2) (5) with hh8|hh8
          ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h21,h24,h27,h6,h9,hh0,hh5,hh8]
          ·linarith only[bad,h0,h12,h13,h17,h18,h22,h23,h24,h25,h27,hh0,hh4,hh5,hh8]
      ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh1,hh4]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·linarith only[bad,h10,h12,h17,h18,h21,h22,h24,h25,h3,h6,hh0,hh1,hh2]
    ·rcases lt_or_ge g (9) with hh3|hh3
     ·linarith only[bad,h0,h12,h17,h18,h22,h25,h26,h6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·linarith only[h13,hh3,hh4]
      ·rcases lt_or_ge (g/16) (1) with hh5|hh5
       ·linarith only[h13,h14,hh4,hh5]
       ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h26,h6,h9,hh5]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalF3std64

section Batch68TLocalF2std64
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2std64 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 46*k+11*r-1*e-24*w-10*g+92*i-21*b-78*v+10*D+6*(a-a%2)+6*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h21 with h21|h21
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h1,h11,h19,h20,h21,h22,h24,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h1,h18,h19,h22,h24,h6,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h11,h19,h21,h24,h8,h9,hh0,hh1,hh2]
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·linarith only[bad,h0,h1,h11,h19,h20,h22,h24,h7,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h1,h18,h19,h22,h24,h6,h9,hh0,hh1]
      ·linarith only[bad,h0,h1,h11,h19,h21,h24,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[bad,h12,h2,h20,h21,h24,h25,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge r (5) with hh7|hh7
         ·linarith only[h11,h17,h19,h21,h25,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h11,h13,h17,h19,h2,h20,h3,h6,h9,hh0,hh1,hh5,hh7,hh8]
          ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh5,hh8]
       ·rcases lt_or_ge u (3) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h17,h18,h2,h25,h27,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
          ·linarith only[bad,h1,h12,h17,h20,h22,h24,h25,h27,h6,hh0,hh1,hh6,hh7,hh8]
          ·rcases lt_or_ge g (6) with hh9|hh9
           ·linarith only[bad,h0,h12,h17,h20,h22,h27,h3,h5,h9,hh0,hh1,hh6,hh8,hh9]
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·linarith only[h13,hh10,hh9]
            ·rcases lt_or_ge (u/2) (2) with hh11|hh11
             ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh10,hh11]
             ·linarith only[bad,h0,h1,h13,h14,h17,h18,h22,h25,h27,h6,h9,hh0,hh10,hh11,hh7]
         ·linarith only[bad,h0,h2,h20,h25,h27,h6,h9,hh0,hh1,hh7]
     ·linarith only[bad,h0,h2,h20,h21,h25,h27,h3,h6,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h27,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge k (3) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,h12,h17,h18,h2,h21,h22,h24,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h15,h2,h20,h24,h27,h3,h6,h9,hh0,hh1,hh6]
       ·rcases lt_or_ge (a/2) (1) with hh6|hh6
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h20,h24,hh0,hh1,hh3,hh5,hh7,hh8]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[h13,h15,h24,h27,hh6,hh8,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h6,h9,hh0,hh10]
         ·linarith only[bad,h0,h15,h2,h20,h24,h27,h6,h9,hh0,hh1,hh7]
        ·rcases lt_or_ge k (4) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h24,h3,h9,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h13,h15,h20,h24,h27,h9,hh1,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh6,hh8]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh2|hh2
   ·linarith only[h14,h21,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[h12,h6,h7,hh3]
    ·linarith only[bad,h0,h12,h2,h24,h29,h3,h6,h9,hh0,hh2,hh3]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((46)*k+(11)*r+(-1)*e+(-24)*w+(-10)*g+(92)*i+(-21)*b+(-78)*v+(10)*(1*D)+(6)*(2*(a/2))+(6)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·rcases lt_or_ge g (5) with hh7|hh7
        ·rcases lt_or_ge k (3) with hh8|hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh8,hh9]
          ·linarith only[bad,h15,h17,h18,h2,h20,h22,h24,h3,h6,h9,hh1,hh2,hh4,hh7,hh9]
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h27,h6,hh0,hh1,hh3,hh5,hh7,hh8]
          ·linarith only[h11,h12,h17,h19,h21,h24,h27,h6,hh3,hh5,hh8]
        ·linarith only[h10,h11,h12,h17,h19,h2,h24,h3,h4,h6,h9,hh3,hh5,hh7]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h13,h17,h18,h19,h22,h25,h26,h6,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh6]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h2,h20,h21,h24,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh4,hh6]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h17,h2,h22,h3,h5,h9,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h12,h13,h15,h2,h20,h24,h3,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h6,h9,hh0,hh6,hh8]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh1,hh3,hh6,hh7,hh9]
           ·linarith only[bad,h0,h12,h2,h20,h26,h3,h5,h9,hh1,hh3,hh7,hh9]
          ·linarith only[bad,h0,h1,h12,h15,h17,h20,h22,h23,h24,h9,hh1,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge g (10) with hh10|hh10
            ·linarith only[bad,h0,h10,h2,h20,h24,h25,h26,h3,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge (g/4) (3) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge k (8) with hh12|hh12
              ·linarith only[bad,h10,h13,h2,h20,h24,h25,h3,h6,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge r (8) with hh13|hh13
               ·linarith only[bad,h1,h10,h13,h20,h24,h25,h26,h3,hh0,hh11,hh12,hh13,hh9]
               ·rcases lt_or_ge (u/2) (8) with hh14|hh14
                ·rcases h27 with h27|h27
                 ·rcases lt_or_ge (g/4) (4) with hh16|hh16
                  ·linarith only[bad,h0,h1,h11,h13,h17,h19,h20,h27,h6,h9,hh0,hh12,hh14,hh16,hh9]
                  ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh14,hh16]
                 ·linarith only[bad,h0,h11,h17,h19,h2,h20,h24,h27,h3,h6,h9,hh0,hh12,hh14,hh9]
                ·rcases lt_or_ge w (17) with hh15|hh15
                 ·rcases lt_or_ge ((r-e)/2) (4) with hh16|hh16
                  ·linarith only[h12,h6,hh13,hh16]
                  ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h25,h9,hh0,hh13,hh14,hh15,hh16,hh9]
                 ·rcases lt_or_ge r (9) with hh16|hh16
                  ·linarith only[bad,h1,h10,h20,h24,h25,h3,h6,hh0,hh12,hh15,hh16,hh9]
                  ·rcases lt_or_ge u (17) with hh17|hh17
                   ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h6,h9,hh0,hh14,hh15,hh17,hh9]
                   ·rcases lt_or_ge (g/4) (4) with hh18|hh18
                    ·linarith only[bad,h0,h1,h13,h15,h17,h20,h22,h24,h26,h3,h9,hh16,hh17,hh18,hh9]
                    ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                     ·linarith only[h13,h14,hh18,hh20]
                     ·rcases lt_or_ge g (22) with hh21|hh21
                      ·linarith only[bad,h0,h10,h2,h20,h24,h25,h26,h3,h9,hh0,hh20,hh21]
                      ·rcases lt_or_ge (g/4) (6) with hh22|hh22
                       ·linarith only[h13,hh21,hh22]
                       ·rcases lt_or_ge (g/8) (3) with hh23|hh23
                        ·linarith only[h13,h14,hh22,hh23]
                        ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h26,h3,h9,hh0,hh23]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalF2std64

section Batch68TLocalUhstd63
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fruhstd63 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤a) (ft:Frame j 0 i b v k r e w g a z u n D) (hj:4≤j) (hl : -2≤y) (t : -((e+u)%4)≤y)
  (near:u=0 → 4*((e+n)/4)≤e+y) :
  0 ≤ 108*k+100*r-45*e-20*w-104*g+267*i-252*v+55*D+8*(a-a%2)+52*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 have gv:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zv:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 clear gd zd hj
 norm_num at ord cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h14 : 0 ≤ 1*(u-z/1)-k+r-w ∧ 0 ≤ -(1*(u-z/1)-k+r-w) := by omega
  have h15 : 0 ≤ D+(u-z/1)-2*((u-z/1)/2) := by omega
  have h16 : 0 ≤ (u-z/1)-2*((u-z/1)/2) ∧ 0 ≤ 1-(u-z/1)+2*((u-z/1)/2) := by omega
  have h17 : 0 ≤ D+1 := by omega
  have h18 : 0 ≤ 2+y := by omega
  have h19 : 0 ≤ e+(u-z/1)-4*((e+(u-z/1))/4) ∧ 0 ≤ 3-e-(u-z/1)+4*((e+(u-z/1))/4) := by omega
  have h20 : 0 ≤ y+e+(u-z/1)-4*((e+(u-z/1))/4) := by omega
  have h21 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h22 : 0 ≤ r+i-w := by omega
  have hyp67:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have h24 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h27 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w+e-2 ∨ 0 ≤ -1-k+r-w-e ∨ 0 ≤ y+1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((108)*k+(100)*r+(-45)*e+(-20)*w+(-104)*g+(267)*i+(-252)*v+(55)*(1*D)+(8)*(2*(a/2))+(52)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h13,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases h24 with h24|h24
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[bad,h11,h14,h17,h18,h19,h21,h24,h4,h5,h8,hh0,hh4,hh5]
       ·linarith only[bad,h0,h11,h17,h18,h2,h21,h24,h5,h9,hh0,hh3,hh5]
      ·rcases h25 with h25|h25
       ·rcases h27 with h27|h27
        ·rcases pol0 with pol0|pol0|pol0
         ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h9,hh0,hh1,hh4,pol0]
         ·linarith only[bad,h11,h14,h18,h2,h20,h21,h22,h25,h27,h9,hh0,hh1,hh4,pol0]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[h13,hh8,pol0]
          ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h6,h9,hh1,hh4,hh8]
        ·linarith only[bad,h0,h11,h14,h2,h20,h21,h24,h25,h27,h9,hh0,hh1,hh4]
       ·linarith only[bad,h0,h14,h17,h2,h20,h21,h25,h6,h9,hh0,hh3,hh4]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h11,h17,h18,h21,h22,h25,h7,hh0,hh1,hh3]
      ·rcases h27 with h27|h27
       ·linarith only[bad,h0,h18,h2,h21,h25,h27,h4,h6,h9,hh0]
       ·linarith only[bad,h0,h18,h2,h21,h24,h25,h27,h6,h9,hh0,hh3]
    ·rcases lt_or_ge k (2) with hh3|hh3
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
         ·linarith only[h11,h14,h19,h24,hh6,hh7]
         ·rcases h25 with h25|h25
          ·rcases pol0 with pol0|pol0|pol0
           ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h9,hh0,hh1,hh7,pol0]
           ·linarith only[hh5,pol0]
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h13,hh10,pol0]
            ·linarith only[bad,h0,h11,h14,h2,h20,h21,h22,h25,h27,h6,h9,hh1,hh10,hh7]
          ·linarith only[h11,h25,h6,hh6]
        ·linarith only[bad,h0,h11,h17,h18,h2,h21,h27,h5,h9,hh0,hh3,hh6]
       ·linarith only[bad,h11,h18,h2,h21,h22,h27,h4,h7,h9,hh0,hh1,hh5]
      ·rcases h30 with h30|h30|h30
       ·linarith only[bad,h0,h11,h18,h2,h21,h27,h30,h9,hh0,hh1,hh3]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·linarith only[h11,h24,h30,hh6]
        ·rcases h26 with h26|h26|h26
         ·linarith only[bad,h0,h11,h17,h18,h2,h21,h24,h26,h5,h9,hh0,hh6]
         ·linarith only[bad,h0,h11,h17,h18,h2,h21,h26,h27,h5,h9,hh0,hh6]
         ·linarith only[bad,h0,h18,h2,h21,h26,h27,h30,h9,hh0,hh3]
       ·rcases lt_or_ge ((u-z/1)/2) (0) with hh6|hh6
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
           ·linarith only[h11,h14,h19,h24,hh10,hh9]
           ·linarith only[bad,h0,h11,h17,h2,h21,h24,h30,h5,h9,hh0,hh10,hh7]
          ·linarith only[bad,h0,h11,h14,h2,h20,h21,h24,h27,h9,hh0,hh1,hh7,hh9]
         ·rcases h26 with h26|h26|h26
          ·linarith only[bad,h0,h11,h21,h24,h26,h27,h30,hh0,hh1,hh7]
          ·linarith only[bad,h0,h14,h16,h2,h21,h26,h27,h30,h6,h9,hh0,hh6,hh7]
          ·linarith only[bad,h0,h14,h16,h2,h21,h26,h27,h30,h6,h9,hh0,hh3,hh6]
        ·rcases lt_or_ge ((e+(u-z/1))/4) (0) with hh7|hh7
         ·linarith only[h16,h19,h5,hh6,hh7]
         ·rcases h25 with h25|h25
          ·linarith only[bad,h0,h11,h14,h2,h20,h21,h24,h25,h27,h9,hh0,hh1,hh7]
          ·linarith only[bad,h0,h14,h15,h2,h21,h25,h30,h6,h9,hh0,hh3,hh6]
     ·rcases h25 with h25|h25
      ·linarith only[bad,h0,h11,h17,h18,h21,h22,h25,h7,hh0,hh1,hh3]
      ·rcases h30 with h30|h30|h30
       ·linarith only[bad,h0,h17,h18,h21,h25,h30,h4,h6,hh0]
       ·linarith only[bad,h0,h17,h18,h21,h24,h25,h30,h4,hh0,hh3]
       ·linarith only[bad,h0,h17,h2,h21,h25,h30,h4,h6,h9,hh0,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ g-16 := by omega
  have h26 : 0 ≤ r-g := by omega
  have h27 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((108)*k+(100)*r+(-45)*e+(-20)*w+(-104)*g+(267)*i+(-252)*v+(55)*(1*D)+(8)*(2*(a/2))+(52)*y) := by clear * - bad64;omega
  rcases h27 with h27|h27
  ·linarith only[bad,h0,h10,h14,h19,h2,h20,h23,h26,h27,h4,h6,h9]
  ·linarith only[bad,h0,h10,h14,h19,h2,h20,h23,h27,h4,h6,h8,h9]
 ·have hn:=near un
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h23 : 0 ≤ e+n-4*((e+n)/4) ∧ 0 ≤ 3-e-n+4*((e+n)/4) := by omega
  have h24 : 0 ≤ e+y-4*((e+n)/4) := by omega
  have h25 : 0 ≤ g-16 := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h32 : 0 ≤ 1*n-a-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by omega
  have h33 : 0 ≤ r+i-g+1*D := by omega
  have h34 : 0 ≤ g-1-n-e ∨ 0 ≤ y+e-g+0 := by omega
  have h35 : 0 ≤ g-5-n-e ∨ 0 ≤ y+e-g+4 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((108)*k+(100)*r+(-45)*e+(-20)*w+(-104)*g+(267)*i+(-252)*v+(55)*(1*D)+(8)*(2*(a/2))+(52)*y) := by clear * - bad64;omega
  rcases h32 with h32|h32
  ·linarith only[bad,h0,h10,h14,h19,h2,h23,h24,h25,h28,h32,h33,h4,h6,h9]
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h14,hh1]
   ·rcases lt_or_ge w (3) with hh4|hh4
    ·rcases lt_or_ge ((r-e)/2) (0) with hh5|hh5
     ·linarith only[h12,h6,h7,hh5]
     ·rcases h34 with h34|h34
      ·rcases lt_or_ge k (1) with hh8|hh8
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·linarith only[h12,h3,h32,h34,h4,h5,hh9]
        ·linarith only[bad,h12,h2,h23,h24,h25,h28,h32,h33,h4,h5,h9,hh1,hh8,hh9]
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge e (1) with hh10|hh10
         ·linarith only[bad,h0,h2,h23,h24,h25,h27,h28,h32,h33,h9,hh1,hh10,hh8]
         ·linarith only[bad,h0,h23,h24,h25,h27,h28,h32,h33,h34,hh1,hh10,hh4]
        ·rcases lt_or_ge v (1) with hh10|hh10
         ·linarith only[bad,h0,h23,h24,h25,h27,h28,h32,h33,h34,hh1,hh10,hh4]
         ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
          ·linarith only[h12,h27,h32,h34,h4,hh10,hh11]
          ·rcases h35 with h35|h35
           ·linarith only[bad,h0,h23,h24,h25,h27,h28,h32,h33,h35,h4,hh1,hh4]
           ·linarith only[bad,h0,h12,h2,h25,h28,h33,h35,h4,h6,h9,hh1,hh11]
      ·rcases h31 with h31|h31
       ·linarith only[bad,h0,h12,h2,h25,h28,h31,h33,h34,h6,h9,hh1,hh5]
       ·linarith only[bad,h0,h2,h25,h28,h31,h33,h34,h4,h6,h9,hh1]
    ·linarith only[bad,h2,h23,h24,h25,h28,h3,h32,h33,h4,h6,h9,hh1,hh4]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h16 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h19 : 0 ≤ D+1 := by omega
  have h20 : 0 ≤ 2+y := by omega
  have h21 : 0 ≤ e+u-4*((e+u)/4) ∧ 0 ≤ 3-e-u+4*((e+u)/4) := by omega
  have h22 : 0 ≤ y+e+u-4*((e+u)/4) := by omega
  have h23 : 0 ≤ g-16 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h26 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h27 : 0 ≤ 2*r+i-4*v-w := by omega
  have h28 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h29 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((108)*k+(100)*r+(-45)*e+(-20)*w+(-104)*g+(267)*i+(-252)*v+(55)*(1*D)+(8)*(2*(a/2))+(52)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge r (11) with hh1|hh1
   ·linarith only[h10,h23,h26,h27,h3,h4,hh1]
   ·rcases lt_or_ge ((e+u)/4) (5) with hh2|hh2
    ·linarith only[bad,h0,h10,h11,h16,h19,h2,h20,h21,h23,h26,h3,h6,h9,hh0,hh2]
    ·rcases lt_or_ge u (21) with hh5|hh5
     ·linarith only[bad,h0,h10,h11,h16,h19,h2,h22,h23,h26,h3,h6,h9,hh0,hh2,hh5]
     ·rcases lt_or_ge (g/16) (2) with hh6|hh6
      ·rcases lt_or_ge w (22) with hh7|hh7
       ·rcases h29 with h29|h29
        ·linarith only[bad,h0,h10,h16,h19,h20,h24,h26,h29,h6,hh0,hh1,hh5,hh7]
        ·linarith only[bad,h0,h14,h19,h2,h20,h23,h26,h27,h29,h6,h9,hh7]
       ·linarith only[bad,h13,h19,h2,h20,h27,h28,h6,h9,hh0,hh1,hh6,hh7]
      ·linarith only[bad,h0,h10,h13,h19,h2,h20,h26,h27,h28,h6,h9,hh0,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalUhstd63

section Batch68TLocalU3hi63
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3hi63 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤a) (src:g=0 → e=1 → i+v=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 10*k+11*r-19*e-6*w-5*g+34*i-7*b-24*v+2*(2*D)+2*(a-a%2)+1*(g-g%16)+8*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by clear * - ord zd;omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by clear * - lo zd;omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by clear * - zn;omega
  have h18 : 0 ≤ D+1 := by clear * - lo;omega
  have h19 : 0 ≤ 2+y := by clear * - hl;omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by clear * - zn;omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by clear * - hu0 zd;omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h23 : 0 ≤ r+i-w := by clear * - wi;omega
  have hh68:=src g0
  have source0 : 0 ≤ -e ∨ 0 ≤ -i-v := by clear * - hh68 eu;omega
  have sh68:=sharp g0
  have sharp0 : 0 ≤ r-2 ∨ 0 ≤ -r ∨ 0 ≤ -w ∨ 0 ≤ w-2 ∨ 0 ≤ 1-k := by clear * - sh68;omega
  have hyp67:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by clear * - hyp67;omega
  have h27 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h28 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 iv ii vn;omega
  have h30 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by clear * - zl;omega
  have h32 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by clear * - ord zd hu0;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(11)*r+(-19)*e+(-6)*w+(-5)*g+(34)*i+(-7)*b+(-24)*v+(2)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·linarith only[h11,h6,h7,hh1]
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·linarith only[h13,h22,hh2]
    ·rcases source0 with source0|source0
     ·rcases h30 with h30|h30
      ·rcases h28 with h28|h28
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·rcases lt_or_ge D (0) with hh7|hh7
         ·linarith only[bad,h1,h19,h22,h23,h28,h30,h7,hh0,hh2,hh6,hh7,source0]
         ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
          ·rcases h32 with h32|h32|h32
           ·linarith only[h15,h32,hh8]
           ·rcases lt_or_ge (u-z/2) (0) with hh10|hh10
            ·linarith only[bad,h0,h1,h15,h19,h22,h28,h30,h7,h8,hh0,hh10,hh2,source0]
            ·linarith only[h15,h32,hh10]
           ·linarith only[bad,h0,h1,h22,h23,h28,h32,h7,h9,hh0,hh2,hh7,source0]
          ·linarith only[bad,h1,h15,h19,h22,h23,h28,h7,hh0,hh2,hh6,hh7,hh8,source0]
        ·linarith only[bad,h0,h1,h19,h22,h23,h28,h30,h7,hh0,hh2,hh6,source0]
       ·linarith only[bad,h0,h1,h19,h22,h28,h30,h4,h9,hh0,hh2,source0]
      ·rcases lt_or_ge (u-z/2) (0) with hh5|hh5
       ·rcases h27 with h27|h27
        ·linarith only[bad,h0,h1,h15,h19,h22,h27,h30,h8,h9,hh0,hh2,hh5,source0]
        ·linarith only[bad,h0,h1,h15,h19,h22,h27,h30,h4,h9,hh0,hh2,hh5,source0]
       ·rcases h28 with h28|h28
        ·rcases h32 with h32|h32|h32
         ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
          ·linarith only[h15,h32,hh8]
          ·linarith only[bad,h0,h1,h15,h19,h22,h23,h28,h30,h7,hh0,hh2,hh8,source0]
         ·linarith only[h15,h32,hh5]
         ·linarith only[bad,h0,h1,h15,h22,h28,h30,h32,h7,h9,hh0,hh2,hh5,source0]
        ·linarith only[bad,h0,h1,h15,h19,h22,h28,h30,h4,h9,hh0,hh2,hh5,source0]
     ·rcases h21 with h21|h21
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge r (4) with hh11|hh11
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge (u-z/2) (0) with hh13|hh13
          ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
           ·linarith only[h11,h15,h27,h3,h6,h8,hh13,hh14,source0]
           ·linarith only[bad,h0,h1,h11,h15,h19,h22,h30,h6,h9,hh0,hh13,hh14,hh2,source0]
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh14|hh14
           ·linarith only[h20,hh13,hh14]
           ·rcases pol0 with pol0|pol0|pol0
            ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h30,hh0,hh1,hh14,hh2,pol0,source0]
            ·linarith only[h3,pol0,source0]
            ·rcases lt_or_ge (a/2) (1) with hh16|hh16
             ·linarith only[h14,hh16,pol0]
             ·rcases lt_or_ge e (1) with hh17|hh17
              ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h30,h7,hh14,hh16,hh17,hh2,source0]
              ·rcases lt_or_ge k (3) with hh18|hh18
               ·rcases lt_or_ge r (3) with hh19|hh19
                ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh22|hh22
                  ·linarith only[h11,h6,hh22,sharp0]
                  ·linarith only[h11,hh17,hh19,hh22]
                 ·linarith only[h11,hh1,hh17,sharp0]
                 ·linarith only[h11,h15,h21,hh1,hh14,hh17,hh18,sharp0]
                 ·rcases lt_or_ge ((r-e)/2) (1) with hh22|hh22
                  ·linarith only[h11,h23,h3,h6,hh22,sharp0,source0]
                  ·linarith only[h11,hh17,hh19,hh22]
                 ·linarith only[h15,h21,h23,h3,hh14,sharp0,source0]
                ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h30,h6,hh14,hh16,hh19,hh2,source0]
               ·linarith only[bad,h0,h1,h11,h18,h19,h22,h23,h6,hh1,hh16,hh18,hh2,source0]
         ·rcases lt_or_ge e (1) with hh13|hh13
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh14|hh14
           ·linarith only[bad,h0,h1,h15,h19,h20,h22,h27,h30,h8,h9,hh0,hh13,hh14,hh2]
           ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h27,h30,hh0,hh13,hh14,hh2,source0]
          ·rcases lt_or_ge k (1) with hh14|hh14
           ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
            ·rcases lt_or_ge (u-z/2) (0) with hh16|hh16
             ·linarith only[h11,h15,h27,h3,h6,h8,hh15,hh16,source0]
             ·linarith only[h11,h15,h2,h3,h9,hh1,hh13,hh14,hh16,source0]
            ·rcases lt_or_ge (u-z/2) (-1) with hh16|hh16
             ·linarith only[h15,h27,h3,h8,hh11,hh16,source0]
             ·linarith only[h11,h15,h2,h3,h9,hh13,hh14,hh15,hh16,source0]
           ·rcases lt_or_ge ((u-z/2)/2) (0) with hh15|hh15
            ·linarith only[bad,h0,h1,h15,h17,h19,h22,h27,h30,h6,hh0,hh14,hh15,hh2,source0]
            ·rcases lt_or_ge ((u-z/2)/4) (0) with hh16|hh16
             ·linarith only[h17,h20,hh15,hh16]
             ·rcases pol0 with pol0|pol0|pol0
              ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h30,hh0,hh1,hh13,hh16,hh2,pol0,source0]
              ·linarith only[h3,pol0,source0]
              ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
               ·linarith only[bad,h0,h1,h14,h15,h19,h21,h22,h23,h30,h6,hh16,hh2,pol0,sharp0,source0]
               ·linarith only[h11,hh1,hh13,sharp0]
               ·linarith only[bad,h0,h1,h11,h14,h15,h19,h21,h22,h30,hh1,hh13,hh16,hh2,pol0,sharp0,source0]
               ·linarith only[bad,h0,h1,h14,h15,h19,h21,h22,h23,h30,h6,hh16,hh2,pol0,sharp0,source0]
               ·linarith only[h15,h21,h23,h3,hh16,sharp0,source0]
        ·linarith only[bad,h0,h1,h18,h19,h22,h23,h6,h9,hh0,hh11,hh2,source0]
       ·rcases h30 with h30|h30
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh13|hh13
         ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
          ·linarith only[h11,h15,h20,h27,h6,hh13,hh14]
          ·linarith only[bad,h0,h1,h11,h15,h19,h20,h22,h30,h6,h9,hh0,hh13,hh14,hh2,source0]
         ·rcases pol0 with pol0|pol0|pol0
          ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h30,hh0,hh1,hh13,hh2,pol0,source0]
          ·linarith only[h3,pol0,source0]
          ·rcases lt_or_ge (a/2) (1) with hh15|hh15
           ·linarith only[h14,hh15,pol0]
           ·rcases lt_or_ge e (1) with hh16|hh16
            ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h30,h7,hh13,hh15,hh16,hh2,source0]
            ·rcases lt_or_ge k (3) with hh17|hh17
             ·rcases lt_or_ge r (3) with hh18|hh18
              ·rcases lt_or_ge ((r-e)/2) (1) with hh19|hh19
               ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
                ·linarith only[h11,h6,hh19,sharp0]
                ·linarith only[h11,hh1,hh16,sharp0]
                ·linarith only[h11,h15,h21,hh1,hh13,hh16,hh17,sharp0]
                ·linarith only[h11,h23,h3,h6,hh19,sharp0,source0]
                ·linarith only[h15,h21,h23,h3,hh13,sharp0,source0]
               ·linarith only[h11,hh16,hh18,hh19]
              ·linarith only[bad,h0,h1,h15,h19,h21,h22,h23,h30,h6,hh13,hh15,hh18,hh2,source0]
             ·linarith only[bad,h0,h1,h11,h18,h19,h22,h23,h6,hh1,hh15,hh17,hh2,source0]
        ·rcases lt_or_ge r (4) with hh12|hh12
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh13|hh13
          ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
           ·linarith only[h11,h15,h17,h27,h6,hh13,hh14]
           ·rcases lt_or_ge w (1) with hh15|hh15
            ·rcases lt_or_ge (u-z/2) (-1) with hh16|hh16
             ·linarith only[h15,h27,hh12,hh16]
             ·linarith only[bad,h0,h1,h11,h15,h18,h19,h22,h9,hh0,hh14,hh15,hh16,hh2,source0]
            ·linarith only[h15,h17,h2,h3,h9,hh12,hh13,hh15,source0]
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh14|hh14
           ·linarith only[h17,h20,hh13,hh14]
           ·rcases pol0 with pol0|pol0|pol0
            ·linarith only[bad,h0,h1,h11,h15,h19,h21,h22,h23,h30,hh0,hh1,hh14,hh2,pol0,source0]
            ·linarith only[h3,pol0,source0]
            ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
             ·linarith only[bad,h0,h1,h14,h15,h19,h21,h22,h23,h30,h6,hh14,hh2,pol0,sharp0,source0]
             ·linarith only[bad,h0,h1,h11,h14,h15,h19,h21,h22,h23,h30,hh1,hh14,hh2,pol0,sharp0,source0]
             ·linarith only[bad,h0,h1,h11,h14,h15,h19,h21,h22,h23,h30,hh1,hh14,hh2,pol0,sharp0,source0]
             ·linarith only[bad,h0,h1,h14,h15,h19,h21,h22,h23,h30,h6,hh14,hh2,pol0,sharp0,source0]
             ·linarith only[h15,h21,h23,h3,hh14,sharp0,source0]
         ·linarith only[bad,h0,h1,h18,h19,h22,h30,h6,h9,hh0,hh12,hh2,source0]
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
        ·rcases lt_or_ge ((u-z/2)/2) (0) with hh11|hh11
         ·linarith only[h11,h15,h17,h27,h3,h6,h8,hh10,hh11,source0]
         ·rcases pol0 with pol0|pol0|pol0
          ·linarith only[bad,h0,h1,h11,h15,h16,h17,h21,h22,h9,hh0,hh1,hh11,hh2,pol0,source0]
          ·linarith only[h3,pol0,source0]
          ·rcases lt_or_ge (a/2) (1) with hh13|hh13
           ·linarith only[h14,hh13,pol0]
           ·rcases lt_or_ge e (1) with hh14|hh14
            ·linarith only[bad,h0,h1,h15,h16,h21,h22,h23,h7,h9,hh11,hh13,hh14,hh2,source0]
            ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
             ·linarith only[h11,h6,hh10,sharp0]
             ·linarith only[h11,hh1,hh14,sharp0]
             ·linarith only[bad,h0,h1,h11,h15,h16,h17,h21,h22,hh1,hh11,hh13,hh14,hh2,sharp0,source0]
             ·linarith only[h11,h23,h3,h6,hh10,sharp0,source0]
             ·rcases lt_or_ge k (1) with hh17|hh17
              ·linarith only[h11,h15,h17,h2,h3,h9,hh1,hh11,hh14,hh17,source0]
              ·rcases lt_or_ge (u-z/2) (1) with hh18|hh18
               ·linarith only[bad,h0,h1,h11,h15,h16,h21,h22,h6,hh1,hh11,hh13,hh17,hh18,hh2,source0]
               ·linarith only[h15,h23,h3,hh18,sharp0,source0]
        ·linarith only[bad,h0,h1,h11,h18,h21,h22,h23,h6,h9,hh0,hh10,hh2,source0]
       ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
        ·rcases lt_or_ge ((u-z/2)/2) (0) with hh12|hh12
         ·linarith only[h11,h15,h17,h27,h6,hh11,hh12]
         ·rcases pol0 with pol0|pol0|pol0
          ·linarith only[bad,h0,h1,h11,h15,h16,h17,h21,h22,h9,hh0,hh1,hh12,hh2,pol0,source0]
          ·linarith only[h3,pol0,source0]
          ·rcases lt_or_ge (a/2) (1) with hh14|hh14
           ·linarith only[h14,hh14,pol0]
           ·rcases lt_or_ge e (1) with hh15|hh15
            ·linarith only[bad,h0,h1,h15,h16,h21,h22,h23,h7,h9,hh12,hh14,hh15,hh2,source0]
            ·rcases sharp0 with sharp0|sharp0|sharp0|sharp0|sharp0
             ·linarith only[h11,h6,hh11,sharp0]
             ·linarith only[h11,hh1,hh15,sharp0]
             ·linarith only[bad,h0,h1,h11,h15,h16,h17,h21,h22,hh1,hh12,hh14,hh15,hh2,sharp0,source0]
             ·linarith only[h11,h23,h3,h6,hh11,sharp0,source0]
             ·rcases lt_or_ge k (1) with hh18|hh18
              ·linarith only[h11,h15,h17,h2,h3,h9,hh1,hh12,hh15,hh18,source0]
              ·rcases lt_or_ge (u-z/2) (1) with hh19|hh19
               ·linarith only[bad,h0,h1,h11,h15,h16,h21,h22,h6,hh1,hh12,hh14,hh18,hh19,hh2,source0]
               ·linarith only[h15,h23,h3,hh19,sharp0,source0]
        ·linarith only[bad,h0,h1,h11,h18,h21,h22,h23,h6,h9,hh0,hh11,hh2,source0]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h20 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 2+y := by clear * - hl;omega
  have h25 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h28 : 0 ≤ r-g := by clear * - gr;omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by clear * - wf;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(11)*r+(-19)*e+(-6)*w+(-5)*g+(34)*i+(-7)*b+(-24)*v+(2)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·linarith only[h12,h25,h28,h6,hh2]
    ·rcases h31 with h31|h31
     ·linarith only[bad,h0,h1,h12,h20,h21,h28,h31,h4,h6,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h1,h12,h15,h20,h21,h28,h31,h4,h6,h9,hh0,hh1,hh2]
 ·have hn:=hnu un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by clear * - gd;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h25 : 0 ≤ y+2-n := by clear * - hn;omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by clear * - hn;omega
  have h27 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h29 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve iv ii vn;omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr iv ii vn;omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by clear * - nv0;omega
  have h35 : 0 ≤ r+i-g+2*D := by clear * - lg;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(11)*r+(-19)*e+(-6)*w+(-5)*g+(34)*i+(-7)*b+(-24)*v+(2)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·linarith only[h14,h27,hh2]
   ·rcases h34 with h34|h34
    ·linarith only[bad,h0,h1,h10,h25,h27,h30,h34,h35,h6,h7,h8,h9,hh0,hh2]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
     ·linarith only[h12,h6,h7,hh4]
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge ((r-e)/2) (2) with hh6|hh6
       ·linarith only[bad,h1,h12,h25,h26,h27,h30,h34,h35,h4,h6,h9,hh0,hh2,hh6]
       ·linarith only[bad,h0,h1,h12,h25,h27,h30,h34,h35,h4,h6,h9,hh0,hh2,hh6]
      ·rcases lt_or_ge D (4) with hh7|hh7
       ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
        ·linarith only[bad,h1,h12,h26,h27,h30,h35,h4,h6,h9,hh0,hh2,hh7,hh8]
        ·linarith only[bad,h0,h1,h12,h26,h30,h35,h4,h6,h9,hh0,hh2,hh7,hh8]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (3) with hh9|hh9
         ·rcases lt_or_ge r (1) with hh10|hh10
          ·rcases lt_or_ge g (9) with hh11|hh11
           ·rcases h29 with h29|h29
            ·linarith only[bad,h0,h1,h12,h26,h29,h30,h35,h9,hh0,hh10,hh11,hh2,hh4]
            ·linarith only[h12,h29,hh10,hh4]
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·linarith only[h13,hh11,hh12]
            ·rcases h29 with h29|h29
             ·linarith only[bad,h0,h1,h12,h13,h14,h25,h29,h30,h34,h35,h9,hh0,hh10,hh12,hh4]
             ·linarith only[h12,h29,hh10,hh4]
          ·rcases lt_or_ge k (1) with hh11|hh11
           ·linarith only[h2,h3,h30,h9,hh10,hh11,hh8]
           ·rcases h33 with h33|h33
            ·rcases lt_or_ge g (9) with hh13|hh13
             ·linarith only[bad,h0,h1,h26,h30,h33,h6,hh0,hh10,hh11,hh13,hh2,hh7]
             ·rcases lt_or_ge (g/8) (2) with hh14|hh14
              ·linarith only[h13,hh13,hh14]
              ·rcases lt_or_ge D (8) with hh15|hh15
               ·linarith only[bad,h0,h1,h13,h14,h25,h30,h33,h34,h35,h6,hh0,hh11,hh14,hh15]
               ·linarith only[bad,h0,h1,h14,h25,h30,h33,h34,h6,hh0,hh10,hh11,hh15]
            ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
             ·linarith only[h12,h33,h6,hh13]
             ·rcases lt_or_ge g (11) with hh14|hh14
              ·linarith only[bad,h0,h1,h12,h26,h6,h9,hh0,hh13,hh14,hh2,hh7,hh9]
              ·rcases lt_or_ge (g/8) (2) with hh15|hh15
               ·linarith only[h13,hh14,hh15]
               ·rcases lt_or_ge D (7) with hh16|hh16
                ·linarith only[bad,h0,h1,h13,h14,h25,h34,h35,h6,h9,hh0,hh15,hh16,hh9]
                ·linarith only[bad,h0,h1,h12,h14,h25,h34,h6,h9,hh0,hh13,hh16,hh9]
         ·linarith only[bad,h0,h1,h12,h25,h26,h30,h34,h35,h4,h6,hh0,hh2,hh4,hh9]
        ·rcases lt_or_ge w (2) with hh9|hh9
         ·linarith only[bad,h1,h12,h25,h26,h30,h34,h35,h4,h6,hh0,hh2,hh4,hh8,hh9]
         ·linarith only[bad,h2,h25,h26,h3,h30,h34,h35,h6,h9,hh0,hh2,hh8,hh9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by clear * - zn;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by clear * - gd;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by clear * - an;omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by clear * - ord;omega
  have h18 : 0 ≤ D+u-2*(u/2) := by clear * - lo;omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by clear * - an;omega
  have h20 : 0 ≤ D+1 := by clear * - lo;omega
  have h21 : 0 ≤ 2+y := by clear * - hl;omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by clear * - an;omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by clear * - hu1;omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by clear * - hs gd ge;omega
  have h25 : 0 ≤ g-8 := by clear * - gd ge;omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by clear * - zz;omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - va iv ii vn;omega
  by_contra! bad64
  have bad : 0 ≤ -1-((10)*k+(11)*r+(-19)*e+(-6)*w+(-5)*g+(34)*i+(-7)*b+(-24)*v+(2)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(8)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h25,hh1]
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·linarith only[h10,h11,h12,h17,h2,h22,h25,h28,h3,h6,h9,hh4,hh6,hh7]
        ·linarith only[bad,h10,h11,h17,h2,h20,h21,h22,h25,h28,h3,h6,h9,hh0,hh1,hh4,hh7]
       ·linarith only[bad,h0,h1,h10,h11,h12,h17,h20,h21,h22,h28,h3,h6,h9,hh0,hh1,hh4,hh6]
      ·rcases h24 with h24|h24|h24|h24|h24
       ·rcases lt_or_ge r (6) with hh7|hh7
        ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h28,h29,h3,h6,h9,hh0,hh1,hh3,hh7]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
         ·linarith only[h12,h6,hh7,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h20,h24,h29,h6,h9,hh0,hh1,hh8,hh9]
          ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h28,h3,h6,h9,hh0,hh3,hh9]
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·linarith only[h13,h24,hh6]
        ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h21,h28,h3,h6,h9,hh0,hh3,hh6]
       ·linarith only[h23,h24,hh4]
       ·linarith only[h19,h24,hh3,hh4]
       ·linarith only[h23,h24]
     ·rcases lt_or_ge r (6) with hh5|hh5
      ·linarith only[bad,h1,h10,h17,h18,h19,h21,h25,h26,h28,h29,h3,h6,hh0,hh1,hh3,hh5]
      ·rcases lt_or_ge k (7) with hh6|hh6
       ·rcases lt_or_ge (g/8) (2) with hh8|hh8
        ·rcases h31 with h31|h31
         ·linarith only[bad,h1,h13,h15,h17,h18,h19,h21,h26,h28,h30,h31,h6,hh1,hh3,hh5,hh6,hh8]
         ·linarith only[h13,h17,h19,h26,h28,h31,hh3,hh5,hh6,hh8]
        ·linarith only[bad,h10,h13,h14,h2,h20,h21,h28,h3,h4,h6,h9,hh0,hh6,hh8]
       ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
        ·linarith only[h12,h6,hh5,hh7]
        ·rcases lt_or_ge u (7) with hh8|hh8
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·rcases h31 with h31|h31
           ·linarith only[bad,h0,h1,h11,h12,h13,h15,h17,h18,h21,h28,h31,h6,hh1,hh10,hh3,hh6,hh7,hh8]
           ·linarith only[bad,h0,h1,h12,h13,h15,h17,h18,h19,h21,h26,h28,h29,h31,hh1,hh10,hh3,hh7]
          ·linarith only[bad,h0,h10,h11,h13,h14,h17,h18,h2,h21,h28,h3,h6,h9,hh0,hh10,hh3,hh8]
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h21,h26,h28,h29,h30,h6,hh1,hh7,hh8,hh9]
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·linarith only[h13,h14,hh10,hh9]
           ·rcases lt_or_ge r (11) with hh11|hh11
            ·linarith only[bad,h1,h10,h13,h20,h21,h28,h29,h3,h6,h9,hh0,hh10,hh11,hh9]
            ·rcases lt_or_ge i (1) with hh12|hh12
             ·rcases lt_or_ge k (11) with hh13|hh13
              ·linarith only[bad,h10,h13,h2,h20,h21,h28,h3,h6,h9,hh0,hh10,hh12,hh13,hh9]
              ·rcases lt_or_ge e (1) with hh14|hh14
               ·linarith only[bad,h0,h1,h10,h20,h21,h28,h29,h30,h9,hh0,hh10,hh11,hh14]
               ·rcases lt_or_ge (g/8) (3) with hh15|hh15
                ·rcases lt_or_ge k (12) with hh16|hh16
                 ·rcases lt_or_ge u (11) with hh18|hh18
                  ·linarith only[bad,h0,h1,h10,h11,h13,h17,h20,h21,h28,h6,h9,hh0,hh10,hh13,hh18,hh9]
                  ·linarith only[h13,h17,h26,h30,hh11,hh12,hh14,hh15,hh16,hh18]
                 ·linarith only[bad,h0,h1,h13,h20,h21,h29,h6,h9,hh0,hh10,hh15,hh16]
                ·linarith only[bad,h0,h1,h10,h13,h20,h21,h28,h29,h30,h6,h9,hh0,hh10,hh15]
             ·linarith only[bad,h1,h10,h20,h21,h28,h29,h3,h6,h9,hh0,hh10,hh11,hh12]
    ·rcases lt_or_ge u (6) with hh3|hh3
     ·rcases lt_or_ge (u/4) (2) with hh4|hh4
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h17,h2,h20,h23,h25,h28,h3,h9,hh0,hh1,hh3,hh5]
       ·rcases lt_or_ge r (6) with hh6|hh6
        ·rcases h24 with h24|h24|h24|h24|h24
         ·linarith only[bad,h10,h11,h17,h2,h20,h24,h25,h28,h3,h6,h9,hh0,hh1,hh3,hh6]
         ·linarith only[h10,h11,h17,h2,h24,h28,h3,h4,h9,hh3,hh6]
         ·linarith only[h10,h11,h17,h2,h24,h25,h28,h3,h4,h9,hh6]
         ·rcases lt_or_ge (u/4) (1) with hh8|hh8
          ·linarith only[h10,h11,h17,h2,h22,h25,h28,h3,h4,h9,hh6,hh8]
          ·linarith only[h24,hh3,hh8]
         ·linarith only[h10,h11,h17,h2,h24,h25,h28,h3,h4,h9,hh4,hh6]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,h6,hh6,hh7]
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge a (3) with hh9|hh9
           ·rcases lt_or_ge k (5) with hh11|hh11
            ·linarith only[bad,h10,h12,h2,h20,h23,h25,h28,h3,h6,h9,hh0,hh1,hh11,hh7]
            ·rcases h31 with h31|h31
             ·rcases lt_or_ge (u/2) (2) with hh13|hh13
              ·linarith only[bad,h0,h1,h10,h11,h17,h19,h20,h23,h28,h31,h6,hh0,hh1,hh11,hh13]
              ·rcases lt_or_ge u (5) with hh14|hh14
               ·linarith only[bad,h0,h1,h11,h12,h13,h17,h18,h23,h31,h6,h9,hh0,hh1,hh13,hh14,hh7,hh8]
               ·linarith only[bad,h0,h1,h12,h13,h15,h17,h20,h23,h26,h28,h31,hh1,hh14,hh5,hh7,hh8,hh9]
             ·rcases lt_or_ge (u/2) (2) with hh14|hh14
              ·linarith only[bad,h0,h1,h11,h15,h17,h19,h20,h23,h25,h28,h31,h6,h9,hh1,hh11,hh14]
              ·rcases h24 with h24|h24|h24|h24|h24
               ·linarith only[bad,h0,h1,h11,h12,h13,h17,h20,h24,h28,h31,h6,h9,hh0,hh1,hh3,hh7,hh8]
               ·linarith only[h13,h24,hh8]
               ·linarith only[h19,h24,hh14]
               ·rcases lt_or_ge (u/4) (1) with hh16|hh16
                ·linarith only[h19,h22,hh14,hh16]
                ·linarith only[h24,hh16,hh3]
               ·linarith only[bad,h0,h1,h11,h12,h17,h18,h23,h24,h28,h3,h31,h6,h9,hh0,hh1,hh14,hh4,hh7]
           ·linarith only[bad,h0,h11,h15,h17,h2,h20,h23,h25,h28,h3,h6,h9,hh1,hh3,hh9]
          ·linarith only[bad,h0,h10,h11,h13,h14,h17,h2,h20,h23,h28,h3,h6,h9,hh0,hh3,hh8]
      ·linarith only[h22,hh3,hh4]
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·linarith only[h19,hh3,hh4]
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·linarith only[bad,h1,h10,h12,h17,h18,h23,h25,h26,h28,h29,h3,h6,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge r (7) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h17,h18,h23,h26,h28,h29,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[bad,h0,h1,h13,h15,h17,h18,h23,h26,h28,h29,h6,h9,hh1,hh4,hh6,hh7]
         ·rcases lt_or_ge r (11) with hh8|hh8
          ·linarith only[h10,h13,h28,h29,h3,h4,hh7,hh8]
          ·rcases lt_or_ge (g/16) (1) with hh11|hh11
           ·linarith only[h13,h14,hh11,hh7]
           ·linarith only[bad,h0,h1,h10,h20,h23,h28,h29,h30,h6,h9,hh0,hh11,hh8]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalU3hi63

section Batch68TLocalE8lo63
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fre8lo63 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 266*k+123*r-29*e-184*w-48*g+450*i+49*b-464*v+48*(4*D)+34*(a-a%2)+51*(g-g%16)+62*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h21 : 0 ≤ r+i-w := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h25 : 0 ≤ 4*D+k-r+w ∨ 0 ≤ 4*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((266)*k+(123)*r+(-29)*e+(-184)*w+(-48)*g+(450)*i+(49)*b+(-464)*v+(48)*(4*D)+(34)*(2*(a/2))+(51)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h13,h20,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h25 with h25|h25
     ·rcases h23 with h23|h23
      ·linarith only[bad,h11,h2,h20,h21,h23,h25,h7,h9,hh0,hh1,hh2]
      ·linarith only[bad,h0,h2,h20,h23,h25,h4,h6,h9,hh0,hh1]
     ·linarith only[bad,h11,h2,h20,h21,h25,h7,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h25 : 0 ≤ r-g := by omega
  have h27 : 0 ≤ 4*r-5*g ∨ 0 ≤ w+r-2*g := by omega
  have h28 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h29 : 0 ≤ 2*r+i-w := by omega
  have h30 : 0 ≤ y := by omega
  have h31 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((266)*k+(123)*r+(-29)*e+(-184)*w+(-48)*g+(450)*i+(49)*b+(-464)*v+(48)*(4*D)+(34)*(2*(a/2))+(51)*(16*(g/16))+(62)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h28 with h28|h28
    ·rcases h27 with h27|h27
     ·linarith only[bad,h2,h20,h22,h27,h28,h3,h30,h6,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
      ·linarith only[h12,h22,h25,h6,hh4]
      ·rcases lt_or_ge r (9) with hh5|hh5
       ·linarith only[bad,h12,h2,h20,h25,h28,h3,h30,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge u (2) with hh6|hh6
        ·linarith only[bad,h11,h17,h2,h20,h25,h3,h30,h6,h9,hh0,hh1,hh5,hh6]
        ·linarith only[bad,h0,h17,h2,h20,h23,h27,h28,h30,h4,h6,h9,hh0,hh1,hh6]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
     ·linarith only[h12,h22,h25,h6,hh3]
     ·rcases lt_or_ge u (2) with hh5|hh5
      ·linarith only[bad,h11,h12,h17,h2,h20,h22,h25,h3,h30,h9,hh0,hh1,hh3,hh5]
      ·rcases lt_or_ge (u/2) (1) with hh6|hh6
       ·linarith only[h19,hh5,hh6]
       ·rcases lt_or_ge D (0) with hh7|hh7
        ·rcases lt_or_ge w (14) with hh8|hh8
         ·rcases three68 with three68|three68
          ·linarith only[bad,h0,h12,h15,h17,h18,h2,h22,h23,h25,h28,h30,hh1,hh3,hh6,hh7,hh8,three68]
          ·linarith only[bad,h0,h15,h17,h18,h2,h23,h25,h28,h30,h4,h6,hh1,hh6,hh7,hh8,three68]
         ·rcases lt_or_ge k (6) with hh9|hh9
          ·linarith only[h2,h3,h4,h9,hh8,hh9]
          ·rcases lt_or_ge (a/2) (3) with hh10|hh10
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·linarith only[h13,h15,h25,h28,hh10,hh11,hh8]
            ·linarith only[bad,h0,h13,h14,h15,h2,h20,h25,h28,h3,h30,h6,h9,hh10,hh11]
           ·rcases lt_or_ge i (1) with hh11|hh11
            ·rcases lt_or_ge u (4) with hh12|hh12
             ·rcases lt_or_ge ((r-e)/2) (5) with hh13|hh13
              ·rcases h31 with h31|h31|h31|h31|h31
               ·linarith only[h11,h12,h17,h2,h3,h31,h9,hh11,hh12,hh13,hh8]
               ·linarith only[h15,h31,hh10]
               ·linarith only[h31,hh11]
               ·linarith only[h11,h12,h17,h2,h31,h6,h9,hh11,hh12,hh13,hh8]
               ·linarith only[bad,h11,h12,h15,h17,h2,h20,h28,h3,h31,h9,hh1,hh10,hh11,hh12,hh3,hh8]
              ·linarith only[bad,h11,h12,h15,h17,h2,h20,h28,h3,h30,h5,h9,hh1,hh10,hh11,hh12,hh13]
             ·rcases lt_or_ge (u/2) (2) with hh13|hh13
              ·linarith only[h19,hh12,hh13]
              ·rcases lt_or_ge (a/2) (5) with hh14|hh14
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[bad,h0,h12,h13,h15,h17,h18,h2,h23,h28,h29,h30,h4,hh1,hh13,hh14,hh15,hh3,hh7]
                ·linarith only[bad,h0,h13,h14,h15,h2,h20,h25,h28,h3,h30,h6,h9,hh14,hh15]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh15|hh15
                ·rcases three68 with three68|three68
                 ·linarith only[bad,h12,h15,h17,h18,h2,h23,h28,h29,h30,h6,hh1,hh11,hh13,hh14,hh15,hh7,three68]
                 ·linarith only[h15,hh14,three68]
                ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                 ·linarith only[bad,h0,h12,h13,h15,h2,h20,h28,h29,h3,h30,h5,h9,hh1,hh15,hh16]
                 ·rcases lt_or_ge u (7) with hh17|hh17
                  ·linarith only[bad,h11,h13,h14,h17,h2,h20,h25,h3,h30,h6,h9,hh14,hh16,hh17]
                  ·rcases lt_or_ge (g/16) (1) with hh18|hh18
                   ·linarith only[h13,h14,hh16,hh18]
                   ·linarith only[bad,h0,h15,h17,h2,h20,h23,h25,h28,h29,h3,h30,h6,h9,hh17,hh18]
            ·rcases lt_or_ge w (15) with hh12|hh12
             ·linarith only[bad,h12,h2,h20,h22,h25,h30,h4,hh1,hh10,hh11,hh12,hh3,hh9]
             ·rcases lt_or_ge u (4) with hh13|hh13
              ·rcases lt_or_ge (g/8) (2) with hh14|hh14
               ·linarith only[bad,h11,h12,h13,h15,h17,h2,h20,h28,h30,h9,hh1,hh11,hh12,hh13,hh14,hh3,hh9]
               ·linarith only[bad,h11,h13,h14,h15,h17,h2,h20,h28,h3,h30,h4,h6,h9,hh10,hh13,hh14]
              ·rcases lt_or_ge (u/2) (2) with hh14|hh14
               ·linarith only[h19,hh13,hh14]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh15|hh15
                ·linarith only[bad,h12,h15,h17,h18,h2,h23,h25,h28,h29,h30,h4,h6,hh1,hh11,hh14,hh15,hh7]
                ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                 ·linarith only[bad,h12,h13,h15,h2,h20,h28,h29,h3,h30,h5,h9,hh1,hh11,hh15,hh16]
                 ·rcases lt_or_ge ((r-e)/2) (8) with hh17|hh17
                  ·linarith only[h12,h13,h25,h6,hh16,hh17]
                  ·rcases lt_or_ge (u/2) (4) with hh18|hh18
                   ·linarith only[bad,h11,h12,h14,h15,h17,h19,h2,h20,h25,h28,h3,h30,h5,h9,hh11,hh17,hh18]
                   ·linarith only[bad,h14,h15,h17,h18,h2,h20,h23,h25,h28,h29,h3,h30,h6,h9,hh11,hh18]
        ·linarith only[bad,h0,h12,h15,h2,h25,h28,h29,h3,h30,h6,h9,hh1,hh3,hh7]
 ·have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h22 : 0 ≤ g-8 := by omega
  have h25 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ 4*n-a-2*g+w+r ∨ 0 ≤ 8*n-2*g+r+i := by omega
  have h30 : 0 ≤ D-2*(n/2) := by omega
  have h31 : 0 ≤ n-2*(n/2) ∧ 0 ≤ 1-n+2*(n/2) := by omega
  have h32 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((266)*k+(123)*r+(-29)*e+(-184)*w+(-48)*g+(450)*i+(49)*b+(-464)*v+(48)*(4*D)+(34)*(2*(a/2))+(51)*(16*(g/16))+(62)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases h29 with h29|h29
    ·linarith only[bad,h10,h2,h22,h25,h29,h3,h30,h31,h32,h4,h6,h8,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·linarith only[h12,h6,h7,hh3]
     ·rcases lt_or_ge (n/2) (1) with hh5|hh5
      ·linarith only[bad,h2,h22,h25,h29,h3,h30,h31,h32,h4,h6,h9,hh0,hh1,hh5]
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·linarith only[bad,h12,h2,h25,h30,h32,h7,h8,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·linarith only[h13,hh6,hh7]
        ·rcases lt_or_ge (n/2) (2) with hh8|hh8
         ·linarith only[bad,h13,h14,h2,h25,h29,h3,h30,h31,h32,h4,h6,h9,hh0,hh7,hh8]
         ·linarith only[bad,h12,h13,h14,h2,h25,h30,h32,h7,h8,h9,hh0,hh3,hh7,hh8]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 4*u-z-k+r-w ∧ 0 ≤ -(4*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have three68 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by clear * - atThree iv ii;omega
  have h22 : 0 ≤ g-8 := by omega
  have h23 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h25 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h26 : 0 ≤ 2*r+i-4*v-w := by omega
  have h27 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h29 : 0 ≤ y := by omega
  have h30 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((266)*k+(123)*r+(-29)*e+(-184)*w+(-48)*g+(450)*i+(49)*b+(-464)*v+(48)*(4*D)+(34)*(2*(a/2))+(51)*(16*(g/16))+(62)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·linarith only[h14,h22,hh1]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·linarith only[h10,h11,h12,h17,h2,h22,h25,h3,h4,h6,h9,hh2,hh3]
     ·linarith only[bad,h10,h12,h17,h2,h20,h23,h25,h26,h29,h3,h4,h6,hh0,hh1,hh2,hh3]
    ·rcases lt_or_ge u (3) with hh3|hh3
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge r (8) with hh5|hh5
       ·linarith only[h10,h11,h17,h19,h2,h22,h25,h3,h4,h9,hh4,hh5]
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·linarith only[h12,h6,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[bad,h11,h12,h13,h17,h19,h2,h20,h29,h3,h9,hh0,hh1,hh4,hh5,hh6,hh7]
         ·linarith only[bad,h10,h11,h13,h14,h17,h19,h2,h20,h25,h29,h3,h4,h6,h9,hh0,hh4,hh7]
      ·rcases lt_or_ge w (10) with hh5|hh5
       ·linarith only[bad,h0,h10,h12,h17,h18,h2,h22,h23,h25,h29,h9,hh0,hh1,hh2,hh3,hh4,hh5]
       ·rcases lt_or_ge k (4) with hh6|hh6
        ·linarith only[h2,h3,h4,h9,hh5,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·rcases h30 with h30|h30|h30|h30|h30
           ·linarith only[h11,h12,h17,h2,h3,h30,h9,hh3,hh5,hh7,hh8]
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·linarith only[h11,h17,h2,h25,h3,h30,h9,hh10,hh3,hh5,hh7]
            ·linarith only[h10,h11,h12,h17,h2,h25,h3,h6,h9,hh10,hh3,hh7,hh8]
           ·linarith only[h30,hh7]
           ·linarith only[h11,h12,h17,h2,h30,h6,h9,hh3,hh5,hh7,hh8]
           ·rcases lt_or_ge g (9) with hh10|hh10
            ·linarith only[bad,h11,h12,h17,h18,h2,h3,h30,h9,hh0,hh1,hh10,hh2,hh3,hh4,hh5,hh7]
            ·linarith only[h10,h11,h12,h17,h2,h25,h3,h6,h9,hh10,hh3,hh7,hh8]
          ·rcases lt_or_ge w (11) with hh9|hh9
           ·linarith only[bad,h0,h10,h12,h17,h18,h2,h23,h25,h29,h5,h9,hh0,hh1,hh3,hh4,hh8,hh9]
           ·linarith only[bad,h10,h11,h12,h17,h18,h2,h25,h29,h3,h9,hh0,hh1,hh3,hh4,hh7,hh8,hh9]
         ·rcases lt_or_ge w (11) with hh8|hh8
          ·linarith only[bad,h10,h12,h18,h2,h25,h29,h4,h5,hh0,hh1,hh2,hh3,hh4,hh6,hh7,hh8]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·linarith only[h11,h13,h15,h17,h25,hh10,hh3,hh6,hh8,hh9]
            ·linarith only[bad,h10,h11,h13,h14,h17,h18,h2,h25,h29,h3,h4,h6,h9,hh0,hh10,hh3,hh4]
           ·linarith only[bad,h11,h12,h15,h17,h18,h2,h25,h29,h3,h9,hh1,hh2,hh3,hh4,hh6,hh7,hh9]
     ·rcases lt_or_ge w (11) with hh4|hh4
      ·linarith only[bad,h0,h10,h12,h17,h2,h20,h23,h25,h26,h29,h5,hh0,hh1,hh2,hh3,hh4]
      ·rcases lt_or_ge k (7) with hh5|hh5
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h13,h17,h23,h27,h5,hh2,hh3,hh5,hh6,hh7]
         ·rcases lt_or_ge k (6) with hh9|hh9
          ·linarith only[h12,h13,h17,h23,h27,h3,h4,h5,hh2,hh3,hh6,hh9]
          ·rcases lt_or_ge u (4) with hh10|hh10
           ·linarith only[bad,h11,h12,h13,h15,h17,h2,h20,h25,h27,h29,h4,hh1,hh10,hh2,hh6,hh7,hh9]
           ·linarith only[h13,h17,h23,h26,h27,h3,h4,h5,hh10,hh5,hh6]
        ·linarith only[h10,h13,h17,h2,h23,h25,h3,h4,h9,hh3,hh5,hh6]
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·rcases h24 with h24|h24
         ·rcases lt_or_ge w (12) with hh8|hh8
          ·linarith only[bad,h0,h12,h2,h20,h24,h29,h5,hh0,hh1,hh2,hh5,hh6,hh8]
          ·rcases h30 with h30|h30|h30|h30|h30
           ·rcases lt_or_ge u (4) with hh10|hh10
            ·linarith only[bad,h0,h11,h15,h17,h2,h20,h24,h25,h29,h30,hh1,hh10,hh5,hh6,hh8]
            ·linarith only[bad,h0,h15,h17,h2,h20,h23,h24,h25,h26,h27,h29,h5,hh1,hh10,hh6]
           ·linarith only[h12,h25,h30,h5,hh2,hh6,hh8]
           ·linarith only[bad,h15,h2,h20,h24,h25,h26,h27,h29,h30,h5,hh1,hh5,hh6]
           ·linarith only[h24,h30]
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·linarith only[bad,h15,h2,h20,h24,h25,h27,h30,h5,hh1,hh10,hh5,hh6,hh8]
            ·linarith only[bad,h0,h15,h2,h20,h24,h25,h27,h30,h5,hh1,hh10,hh5,hh6]
         ·rcases h30 with h30|h30|h30|h30|h30
          ·linarith only[h24,h30]
          ·linarith only[h12,h24,h25,h30,hh2,hh4,hh6]
          ·linarith only[bad,h12,h15,h2,h20,h24,h25,h27,h29,h30,h4,hh1,hh2,hh5,hh6]
          ·rcases three68 with three68|three68
           ·linarith only[h30,three68]
           ·linarith only[h25,h26,h30,h4,hh4,hh6,three68]
          ·rcases three68 with three68|three68
           ·linarith only[bad,h0,h12,h15,h2,h20,h24,h25,h27,h30,hh1,hh2,hh5,hh6,three68]
           ·linarith only[h12,h24,h25,hh2,hh4,hh6,three68]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·linarith only[h13,hh6,hh7]
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·linarith only[h13,h14,hh7,hh8]
          ·rcases lt_or_ge k (11) with hh9|hh9
           ·linarith only[bad,h10,h2,h20,h25,h26,h29,h3,h4,h6,h9,hh0,hh8,hh9]
           ·rcases lt_or_ge r (12) with hh10|hh10
            ·linarith only[bad,h10,h2,h20,h25,h26,h27,h29,h3,h9,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/8) (3) with hh11|hh11
             ·linarith only[bad,h0,h13,h15,h2,h20,h25,h27,h29,h3,h6,h9,hh10,hh11,hh8]
             ·rcases lt_or_ge ((r-e)/2) (8) with hh12|hh12
              ·linarith only[h10,h12,h13,h25,h26,h3,h4,h6,hh11,hh12]
              ·rcases lt_or_ge k (15) with hh13|hh13
               ·linarith only[bad,h10,h12,h13,h2,h20,h25,h29,h3,h4,h9,hh0,hh11,hh12,hh13,hh8]
               ·rcases lt_or_ge u (8) with hh14|hh14
                ·linarith only[bad,h10,h11,h13,h17,h2,h20,h25,h29,h3,h6,h9,hh0,hh11,hh13,hh14,hh8]
                ·rcases lt_or_ge (u/2) (4) with hh15|hh15
                 ·linarith only[h19,hh14,hh15]
                 ·rcases lt_or_ge w (33) with hh16|hh16
                  ·linarith only[bad,h0,h10,h12,h17,h18,h2,h23,h25,h26,h29,h3,h9,hh0,hh12,hh15,hh16,hh8]
                  ·rcases lt_or_ge k (17) with hh17|hh17
                   ·rcases lt_or_ge u (9) with hh18|hh18
                    ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                     ·linarith only[bad,h11,h12,h13,h17,h18,h2,h26,h29,h3,h9,hh0,hh12,hh15,hh18,hh19,hh8]
                     ·linarith only[bad,h10,h13,h14,h17,h18,h2,h23,h25,h29,h3,h4,h6,h9,hh0,hh15,hh17,hh19]
                    ·linarith only[h17,h2,h23,h26,h3,h4,h9,hh17,hh18]
                   ·rcases lt_or_ge u (9) with hh18|hh18
                    ·linarith only[bad,h0,h10,h11,h17,h18,h2,h25,h29,h6,h9,hh0,hh15,hh16,hh17,hh18,hh8]
                    ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                     ·linarith only[bad,h0,h13,h15,h17,h2,h20,h23,h25,h26,h27,h29,h5,h9,hh18,hh20,hh8]
                     ·rcases lt_or_ge (g/16) (2) with hh21|hh21
                      ·linarith only[h13,h14,hh20,hh21]
                      ·rcases lt_or_ge w (56) with hh22|hh22
                       ·linarith only[bad,h10,h2,h20,h25,h26,h27,h29,h3,h6,h9,hh0,hh21,hh22]
                       ·rcases lt_or_ge r (28) with hh23|hh23
                        ·linarith only[h26,h3,h4,hh22,hh23]
                        ·rcases lt_or_ge ((r-e)/2) (14) with hh24|hh24
                         ·linarith only[h12,h6,hh23,hh24]
                         ·rcases lt_or_ge g (43) with hh26|hh26
                          ·linarith only[bad,h12,h2,h20,h26,h27,h29,h3,h9,hh0,hh21,hh24,hh26]
                          ·rcases lt_or_ge (g/8) (6) with hh27|hh27
                           ·linarith only[h13,hh26,hh27]
                           ·rcases lt_or_ge (g/16) (3) with hh30|hh30
                            ·linarith only[h13,h14,hh27,hh30]
                            ·linarith only[bad,h10,h14,h2,h20,h25,h26,h29,h3,h4,h6,h9,hh0,hh30]
end ProximityPrize.SubmissionBinaryLower.T60
end Batch68TLocalE8lo63
