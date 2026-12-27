import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
set_option Elab.async false
section ProofsTLongCaps68
set_option linter.all false
set_option Elab.async false
section UnitTSourceMin67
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
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem source_at_zero67 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 →
 (squarePolarAllowance D x=1 ∨ alphaThreeCredit D x=1) →
 ord x (ext (A.terminalY B))=0:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw[atSite.site_values.2.1,atSite.site_values.2.2]
 intro g0 h
 have hk:kind.isNode=1:=by
  clear * - h
  cases kind <;> norm_num [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at *
 have hh:=pr.originY1 hk
 change (data.pointNumbers x m).secondNumerator=0 at g0
 rw[g0,if_neg (by decide)] at hh
 exact hh
/-- Even at a deeper level, truncate the two powers at level 9.
The two summands in the locator have distinct top degrees modulo 2048. -/
theorem source_lower9_67 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  1024≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 9 JJ ee jj ne gd ed num ∅ low9 high9 1024
  (by decide) (linear_degree emb low9 10 degreeCheck67low9.1 degreeCheck67low9.2) split9
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
 have low:1024≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
/-- Even at a deeper level, truncate the two powers at level 10.
The two summands in the locator have distinct top degrees modulo 4096. -/
theorem source_lower10_67 (input:NativeInputs A r) (j:ℕ) (hj:10≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
  2048≤yDegree (terminalCoordinates A B r):=by
 let JJ:=J^(2^(j-10))
 let ee:=e^(2^(j-10))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^10):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^10):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^10*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 obtain ⟨S,a,f,dy,_,_⟩:=B6444Jet.prepare A B 10 JJ ee jj ne gd ed num ∅ low10 high10 512
  (by decide) (linear_degree emb low10 11 (by decide) (by decide +kernel)) split10
 change S.U.natDegree=(alphaY (C A.eta) B.num B.den).natDegree at dy
 have top:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*a.natDegree):=f.top
 have low:2048≤(alphaY (C A.eta) B.num B.den).natDegree:=by omega
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 exact_mod_cast low
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67

section UnitTLongCaps68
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
open B6444Field
local notation "emb" => (algebraMap BF64 K)
theorem cut8_68 (input:NativeInputs A r) (j:ℕ) (hj:8≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (512≤y ∧ y≤2048 ∧ 2*mass≤y) ∨ 2560≤y:=by
 let JJ:=J^(2^(j-8))
 let ee:=e^(2^(j-8))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^8):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^8):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^8*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.caps A B 8 JJ ee jj ne gd ed num S).level256 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,b⟩|⟨a,_,_⟩|a
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·left; clear * - a b; norm_cast; omega
 ·right; exact_mod_cast a.ge
 ·right; clear * - a; norm_cast;omega
theorem cut9_68 (input:NativeInputs A r) (j:ℕ) (hj:9≤j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (S:Finset L) :
  let y:=yDegree (terminalCoordinates A B r)
  let mass:ℚ:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  (1024≤y ∧ mass≤1) ∨ 2048≤y:=by
 let JJ:=J^(2^(j-9))
 let ee:=e^(2^(j-9))
 have jj:JJ≠0:=pow_ne_zero _ Jn
 have ne:ee≠0:=pow_ne_zero _ en
 have gd:A.secondG B=JJ^(2^9):=by
  dsimp only[JJ]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact gPow
 have ed:B.den=ee^(2^9):=by
  dsimp only[ee]; rw[←pow_mul,←pow_add,Nat.sub_add_cancel hj];exact dPow
 have num:2^9*JJ.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gd,natDegree_pow] at d
  exact d
 let yd:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
 let M:=B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 have bound:=(B6444Jet.caps A B 9 JJ ee jj ne gd ed num S).level512 (by decide)
 dsimp only
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases bound with ⟨a,_,b⟩|⟨a,_,_⟩|a
 ·left; exact_mod_cast (And.intro a.ge b)
 ·right; exact_mod_cast a.ge
 ·right; clear * - a; norm_cast;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end ProofsTLongCaps68

section ProofsTSharp68
set_option linter.all false
set_option Elab.async false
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
end ProofsTSharp68
