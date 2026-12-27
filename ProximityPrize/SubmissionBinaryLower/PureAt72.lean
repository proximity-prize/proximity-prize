import ProximityPrize.SubmissionBinaryLower.ShiftM172
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
noncomputable section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6401KerDOrders in
private theorem odd72 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (B6407ExteriorNative.gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (B6407ExteriorNative.gj_derivative D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem double72 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def pureGrid72 (D:KerD45Data):Finset L:=
 (pureFive72 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def pure72 (D:KerD45Data) (x:L):ℤ:=
 if x∈pureGrid72 D then 1 else 0
theorem pureSum72 (S:Finset L):
  ((∑ x∈S,pure72 D x:ℤ):ℚ)≤terminalCoordinates A B r 24:=by
 unfold pure72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈pureGrid72 D)⊆pureGrid72 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(pureGrid72 D).card=(pureFive72 D).card:=by
  rw[pureGrid72,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((pureFive72 D).card:ℚ)
 exact_mod_cast le

private theorem divSquare72 {m q d g h f t c : EL}
 (loc:m*d^4=c^4*t+g^4) (fact:q=f^2*t*h^2)
 (qn:q≠0) (dn:d≠0) :
 m/q=(c^2/(d^2*f*h))^2+g^4/(d^4*q):=by
 have fh:=qn
 rw[fact] at fh
 have hn:h≠0:=fun z=>fh (by rw[z,zero_pow (by decide),mul_zero])
 have fn:f≠0:=fun z=>fh (by rw[z,zero_pow (by decide),zero_mul,zero_mul])
 field_simp
 linear_combination f^2*h^2*loc - c^4*fact

private theorem squareDrop72 (x:L) {F c h :EL}
 (r:F+c^2+h=0∨2≤ord x (F+c^2+h)) (hn:h≠0) (ho:2≤ord x h):
 rationalDerivative F=0 ∨ 2≤ord x (rationalDerivative F):=by
 have u:F+c^2=0∨2≤ord x (F+c^2):=by
  by_cases ne:F+c^2=0
  ·exact .inl ne
  right
  have eq:F+c^2+h+h=F+c^2:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z:=general_ord_add_lower x (eq.symm ▸ ne : F+c^2+h+h≠0) r (.inr ho)
  rwa[eq,min_self] at z
 have ds:rationalDerivative (F+c^2)=rationalDerivative F:=by
  rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 rw[←ds]
 by_cases dn:rationalDerivative (F+c^2)=0
 ·exact .inl dn
 have fn:F+c^2≠0:=fun z=>dn (by rw[z,general_derivative_zero])
 exact .inr (rational_derivative_lower_of_bound x fn dn 2 (u.resolve_left fn))

private theorem unitDrop72 (data:A.TerminalData B r) (input:NativeInputs A r)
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
 have an:a≠0:=nz _ D.g2_ne_zero
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have rn:R0≠0:=by intro he;change ord x R0= -4 at hr;rw[he,general_ord_zero] at hr;omega
 have fact:Q=f^2*t*h^2:=by
  have wf:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw[B.factor] at wf
  simpa only [Q,f,t,h,map_mul,map_pow] using congrArg ext wf
 have loc:M*d^4=c^4*t+g^4:=by
  have lo:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  simpa only [M,d,c,t,g,map_mul,map_pow,map_add] using congrArg (fun v:K[X]=>ext (planeMap v)) lo
 have rem:=shiftRr71M data input i two x atNode ha hb hq hk
 change a*V+M/Q*(c*a*R0)^2=0 ∨ 2≤ord x (a*V+M/Q*(c*a*R0)^2) at rem
 rw[divSquare72 loc fact qn dn,add_mul,←mul_pow,←add_assoc] at rem
 have n1:=pow_ne_zero 4 gn
 have n2:=mul_ne_zero (pow_ne_zero 4 dn) qn
 have n3:=mul_ne_zero cn an
 have n4:=mul_ne_zero n3 rn
 have co:ord x c=0:=extended_constant_order x _
 apply squareDrop72 x rem (mul_ne_zero (div_ne_zero n1 n2) (pow_ne_zero 2 n4))
 rw[ord_mul x (div_ne_zero n1 n2) (pow_ne_zero 2 n4),ord_div x n1 n2,ord_pow x gn,
  ord_mul x (pow_ne_zero 4 dn) qn,ord_pow x dn,ord_pow x n4,ord_mul x n3 rn,ord_mul x cn an,co]
 change ord x a=3 at ha
 change ord x d=0 at hd
 change ord x Q=7 at hq
 change ord x g=8 at hg
 change ord x R0= -4 at hr
 rw[ha,hd,hq,hg,hr]
 norm_num
open B6401KerDOrders B6401ContactKerD B6407ExteriorNative B6407HighThreeProfile
local notation (priority:=high) "X" => Polynomial.X
private theorem spatial_shift_coeff {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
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
private theorem shifted_f0_coefficients (D:KerD45Data) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=spatial_shift_coeff D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem translate72 (s:KerD45Syzygy D) (x:L) (i:BinaryIRSProfile.Index)
 (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (d:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=0 ∨
  2≤ord x (rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i)))))):
 (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0:=by
 let u:=(taylor (C (D.y i)) D.f0).coeff 4
 have eq:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=ext (planeMap u):=by
  rw[←map_mul,rationalDerivative_extend,mul_add,rationalDerivative_add,native_plane_coefficient_derivative,
   ←map_mul,rationalDerivative_algebraMap,derivative_mul,derivative_C,mul_zero,add_zero,←map_add]
  unfold u;rw[(shifted_f0_coefficients D (D.y i)).2]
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
 rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at od
 exact (rootMultiplicity_pos un).mp (by omega)
private theorem p72 {n:TerminalPointNumbers} (p:TerminalPointRows .exception n)
 (hr:2*n.terminalDenominator+n.finalSource=7) (he:n.finalSource=1)
 (hg:n.secondNumerator=8):n.secondDenominator=0∧n.wronskianOrder=7∧0≤n.middle:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.source_lower
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 have m:0≤n.middle:=by simpa [TerminalSiteKind.lowAllowance] using p.middle_lower
 omega
theorem pure_at72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (he:ord x (ext (A.terminalY B))=1)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=12)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=3)
  (hi:squarePolarAllowance D x=0) (hv:alphaThreeCredit D x=0):1≤pure72 D x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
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
  have native:i∈nativeExceptionalTwoSites D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[nativeExceptionalTwoSites_fibre] at native
  obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
  have d:=unitDrop72 data input i two x atNode ha (by omega) hq hk hg hd (by omega)
  have z:=translate72 s x i atNode d
  have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at ha
   omega
  have cond:i∈pureFive72 D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,
    Or.inr ((odd72 D _).2.trans (double72 _ _ D.g2_ne_zero lead).2),z⟩
  have mem:x∈pureGrid72 D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[pure72,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
end
end ProximityPrize.SubmissionBinaryLower.T60
