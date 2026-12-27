import ProximityPrize.SubmissionBinaryLower.ShiftM172
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
set_option Elab.async false
section ProofsPureAt72
set_option linter.all false
set_option Elab.async false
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
end ProofsPureAt72

section ProofsLightExact72
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y : ℤ}
theorem lightCost72 (ft:Frame 5 0 i b v k r e w g a z u n D)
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
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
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
    ·rcases p16 with u2p0|u2p0
     ·have u3p : e≤0 ∨ 1≤e := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·rcases p17 with u4p0|⟨u4p0,u4p1⟩
       ·have u5p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·rcases p20 with u6p0|u6p0|u6p0|u6p0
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
       ·rcases p20 with u5p0|u5p0|u5p0|u5p0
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
      ·rcases p16 with u4p0|u4p0
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
      ·rcases p20 with u4p0|u4p0|u4p0|u4p0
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
    ·rcases p16 with u2p0|u2p0
     ·linarith only[ii,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
     ·linarith only[ii,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·rcases p16 with u3p0|u3p0
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
     ·have u3p : ((r-e)/2)≤-1 ∨ 0≤((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[eu,p5,rn,p22,u0p0,u3p0]
      ·linarith only[ii,eu,p5,bad,g0,wi,p23,u0p0,u0p1,u1p0,u2p0,u3p0]
    ·rcases p19 with u2p0|u2p0|u2p0
     ·have u3p : i≤0 ∨ 1≤ i := by clear * - i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p : ((k-r+w+e)/8)≤-1 ∨ 0≤((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·rcases p16 with u5p0|u5p0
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
   rcases p16 with u0p0|u0p0
   ·rcases p18 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u1p0]
    ·linarith only[ii,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
   ·rcases p18 with u1p0|u1p0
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
   rcases p16 with u0p0|u0p0
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u1p0]
    ·rcases ng with u2p0|u2p0
     ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u2p0]
     ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u1p0,u2p0]
   ·rcases p21 with u1p0|u1p0
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u0p0,u1p0]
    ·rcases p19 with u2p0|u2p0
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
     ·rcases p16 with u3p0|u3p0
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
      ·rcases p20 with u4p0|u4p0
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
    ·rcases p16 with u2p0|u2p0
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
     ·rcases p20 with u3p0|u3p0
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
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem claimone0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h17 : 0 ≤ d+2 := by omega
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
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·linarith only[bad,h0,h19,h20,h22,h24,h27,h28]
  ·linarith only[bad,h0,h19,h22,h24,h28,h6]
 ·rcases h22 with h22|h22
  ·linarith only[bad,h19,h22,h24,h25,h31,h8]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
   ·linarith only[h11,h22,h6,hh3]
   ·omega
private theorem claimone1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ d+2 := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ r-g := by omega
 have h22 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h22 with h22|h22
 ·linarith only[bad,h0,h17,h19,h2,h21,h22,h4,h6,h9]
 ·linarith only[bad,h0,h17,h19,h2,h22,h4,h6,h8,h9]
private theorem claimone2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h21 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h23 : 0 ≤ r+i-g+d := by omega
 have h24 : 0 ≤ d+r+2*i-g-e := by omega
 have h26 : 0 ≤ k+i-3*v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
 ·linarith only[h11,h6,h7,hh0]
 ·linarith only[bad,h11,h2,h21,h23,h24,h26,h4,h9,hh0]
private theorem claimone3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:2∣d) (dp:-2≤d∧(d<0 → (k-r+w)%4=2))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤5*k+5*r-3*e-1*w-5*g+13*i-13*v+5*d:=by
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
 have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ -(g-16*(g/16)) := by omega
 have h14 : 0 ≤ k-r+w-2*((k-r+w)/2) ∧ 0 ≤ -(k-r+w-2*((k-r+w)/2)) := by omega
 have h17 : 0 ≤ d+2 := by omega
 have h18 : 0 ≤ d ∨ 0 ≤ k-r+w-4*((k-r+w)/4)-2 ∧ 0 ≤ 2-k+r-w+4*((k-r+w)/4) := by omega
 have h19 : 0 ≤ g-16 := by omega
 have h21 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h22 : 0 ≤ 2*r+i-4*v-w := by omega
 have h23 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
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
 have bad : 0 ≤ -1-((5)*k+(5)*r+(-3)*e+(-1)*w+(-5)*g+(13)*i+(-13)*v+(5)*d) := by clear * - bad65;omega
 rcases h18 with h18|h18
 ·linarith only[bad,h0,h10,h18,h19,h2,h21,h22,h23,h6,h9]
 ·rcases lt_or_ge r (11) with hh1|hh1
  ·linarith only[h10,h19,h21,h22,h3,h4,hh1]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
   ·rcases lt_or_ge ((k-r+w)/4) (5) with hh3|hh3
    ·linarith only[bad,h10,h11,h17,h18,h19,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h10,h11,h13,h17,h18,h21,h25,h3,h6,hh2,hh3,hh5]
      ·linarith only[h10,h11,h13,h21,h23,h3,h4,h6,hh2,hh5]
     ·linarith only[h11,h25,hh1,hh2]
   ·rcases lt_or_ge k (11) with hh3|hh3
    ·linarith only[bad,h0,h10,h11,h17,h2,h21,h3,h6,h9,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w)/2) (11) with hh4|hh4
     ·rcases h24 with h24|h24
      ·rcases lt_or_ge ((k-r+w)/4) (5) with hh6|hh6
       ·linarith only[bad,h0,h10,h17,h18,h2,h21,h24,h6,h9,hh3,hh6]
       ·linarith only[h14,h18,hh4,hh6]
      ·omega
     ·rcases lt_or_ge (g/16) (2) with hh5|hh5
      ·linarith only[bad,h0,h11,h13,h14,h17,h2,h22,h5,h9,hh2,hh4,hh5]
      ·rcases lt_or_ge r (22) with hh6|hh6
       ·linarith only[bad,h10,h13,h17,h2,h21,h22,h3,h6,h9,hh5,hh6]
       ·rcases lt_or_ge ((r-e)/2) (11) with hh7|hh7
        ·linarith only[h11,h6,hh6,hh7]
        ·rcases h25 with h25|h25
         ·linarith only[bad,h0,h10,h11,h17,h2,h21,h25,h3,h6,h9,hh7]
         ·linarith only[bad,h0,h10,h17,h2,h21,h22,h25,h3,h9,hh6]
theorem frllone65 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:l=1) :
  0≤7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 subst l
 norm_num at ord cs ⊢
 clear hj hl lj gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have h0: 0≤ i := by omega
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
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·rcases h23 with h23|h23
   ·rcases h21 with h21|h21
    ·linarith only[bad,h0,h1,h11,h18,h19,h21,h23,h7,hh1]
    ·linarith only[bad,h0,h1,h18,h21,h23,h4,h6]
   ·rcases lt_or_ge i (1) with hh3|hh3
    ·rcases h20 with h20|h20
     ·rcases lt_or_ge e (1) with hh6|hh6
      ·linarith only[bad,h0,h18,h19,h2,h20,h23,h8,h9,hh6]
      ·rcases h24 with h24|h24|h24
       ·linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6]
       ·rcases lt_or_ge r (3) with hh8|hh8
        ·rcases h25 with h25|h25|h25
         ·linarith only[h24,h25]
         ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
          ·linarith only[h11,h20,h25,h6,h8,hh10,hh3]
          ·linarith only[h11,hh10,hh6,hh8]
         ·linarith only[bad,h0,h11,h18,h2,h20,h24,h25,h8,h9,hh1]
        ·linarith only[bad,h0,h17,h18,h2,h20,h23,h6,h9,hh8]
       ·linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6]
     ·rcases h25 with h25|h25|h25
      ·linarith only[bad,h0,h11,h18,h2,h23,h25,h4,h7,h9,hh1]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·linarith only[h11,h20,h25,h6,hh7]
       ·rcases h22 with h22|h22|h22
        ·linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7]
        ·linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7]
        ·linarith only[bad,h0,h18,h2,h22,h23,h25,h4,h6,h9]
      ·rcases h21 with h21|h21
       ·linarith only[bad,h0,h11,h18,h2,h20,h21,h23,h25,h9,hh1]
       ·linarith only[bad,h0,h18,h2,h20,h21,h25,h4,h6,h9]
    ·linarith only[bad,h1,h11,h17,h18,h23,h4,h7,h8,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i := by omega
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
  rcases h24 with h24|h24
  ·linarith only[bad,h0,h19,h2,h20,h23,h24,h4,h6,h9]
  ·linarith only[bad,h0,h19,h2,h20,h24,h4,h6,h8,h9]
 ·have h0: 0≤ i := by omega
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
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·linarith only[h12,h6,h7,hh0]
  ·rcases h30 with h30|h30
   ·rcases h22 with h22|h22
    ·linarith only[bad,h2,h22,h28,h30,h31,h7,h9]
    ·linarith only[bad,h12,h2,h22,h28,h30,h31,h4,h9,hh0]
   ·rcases h26 with h26|h26
    ·linarith only[bad,h0,h12,h2,h26,h30,h31,h6,h9,hh0]
    ·linarith only[bad,h0,h2,h26,h30,h31,h4,h6,h9]
 ·have h0: 0≤ i := by omega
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
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[h10,h20,h23,h24,h3,h4,hh0]
  ·rcases lt_or_ge ((r-e)/2) (6) with hh1|hh1
   ·rcases lt_or_ge (u/2) (5) with hh2|hh2
    ·linarith only[bad,h10,h11,h12,h16,h18,h19,h2,h20,h23,h3,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (g/16) (2) with hh3|hh3
     ·rcases lt_or_ge (a/2) (1) with hh4|hh4
      ·rcases lt_or_ge k (12) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[h12,h13,h16,h17,h21,h25,hh0,hh1,hh2,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h13,h14,h16,h17,h19,h21,h23,h4,h6,h9,hh0,hh2,hh3,hh4,hh7]
        ·linarith only[bad,h0,h10,h2,h23,h24,h25,h6,h9,hh0,hh6]
       ·rcases h26 with h26|h26
        ·rcases lt_or_ge w (22) with hh7|hh7
         ·linarith only[bad,h0,h1,h10,h19,h23,h26,h6,hh0,hh5,hh7]
         ·linarith only[bad,h1,h12,h13,h19,h25,h26,h6,hh1,hh3,hh5,hh7]
        ·linarith only[bad,h1,h12,h19,h20,h23,h24,h25,h26,h6,hh1,hh5]
      ·linarith only[bad,h12,h14,h16,h17,h19,h20,h21,h23,h24,h25,h6,h9,hh1,hh2,hh4]
     ·linarith only[h10,h12,h13,h23,h25,h3,h4,h6,hh1,hh3]
   ·rcases lt_or_ge k (11) with hh2|hh2
    ·linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h5,h9,hh1,hh2]
    ·rcases lt_or_ge w (22) with hh3|hh3
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h5,hh1,hh2,hh3]
      ·rcases h26 with h26|h26
       ·linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h26,hh1,hh2,hh3]
       ·rcases lt_or_ge (u/2) (5) with hh6|hh6
        ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h20,h23,h26,h6,h9,hh1,hh6]
        ·linarith only[bad,h0,h1,h12,h16,h17,h21,h22,h23,h26,h4,hh1,hh3,hh6]
     ·rcases lt_or_ge (g/16) (2) with hh4|hh4
      ·linarith only[bad,h0,h12,h13,h19,h2,h24,h5,h9,hh1,hh3,hh4]
      ·rcases lt_or_ge k (21) with hh5|hh5
       ·linarith only[bad,h10,h13,h19,h2,h23,h24,h3,h6,h9,hh4,hh5]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge r (22) with hh7|hh7
         ·linarith only[h10,h13,h23,h24,h3,hh4,hh6,hh7]
         ·rcases lt_or_ge ((r-e)/2) (11) with hh8|hh8
          ·linarith only[h12,h6,hh7,hh8]
          ·rcases lt_or_ge k (22) with hh9|hh9
           ·linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h9,hh7,hh8,hh9]
           ·rcases lt_or_ge (u/2) (11) with hh10|hh10
            ·rcases h26 with h26|h26
             ·linarith only[bad,h0,h10,h11,h16,h18,h19,h23,h26,h6,h9,hh10,hh9]
             ·linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h23,h24,h26,h6,h9,hh10,hh8]
            ·rcases lt_or_ge w (46) with hh12|hh12
             ·linarith only[bad,h0,h1,h10,h12,h16,h17,h21,h23,h24,h6,hh10,hh12,hh8]
             ·rcases lt_or_ge g (35) with hh13|hh13
              ·linarith only[bad,h0,h19,h2,h24,h25,h6,h9,hh12,hh13]
              ·rcases lt_or_ge (g/16) (3) with hh14|hh14
               ·linarith only[h13,hh13,hh14]
               ·rcases lt_or_ge ((r-e)/2) (16) with hh15|hh15
                ·linarith only[h10,h12,h13,h23,h25,h6,hh14,hh15,hh6]
                ·rcases lt_or_ge w (66) with hh16|hh16
                 ·linarith only[bad,h0,h10,h12,h19,h2,h23,h24,h6,h9,hh15,hh16]
                 ·rcases lt_or_ge (g/16) (4) with hh17|hh17
                  ·linarith only[bad,h0,h13,h19,h2,h24,h25,h6,h9,hh16,hh17]
                  ·linarith only[bad,h0,h10,h13,h19,h2,h23,h24,h25,h6,h9,hh17]
        ·linarith only[bad,h10,h19,h2,h23,h24,h3,h6,h9,hh5,hh6]
private theorem claimmany0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h14 : 0 ≤ d-4*(d/4) ∧ 0 ≤ -(d-4*(d/4)) := by omega
 have h16 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h17 : 0 ≤ r+i-w := by omega
 have h19 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h21 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h23 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h24 : 0 ≤ r-e := by omega
 have h25 : 0 ≤ r-2*v := by omega
 have h26 : 0 ≤ d+r+2*i-e ∨ 0 ≤ d+k+i := by omega
 have h28 : 0 ≤ k+w+i-v := by omega
 have h29 : 0 ≤ a*0+2*(a/2) := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases lt_or_ge d (0) with hh0|hh0
 ·rcases lt_or_ge (d/4) (0) with hh1|hh1
  ·rcases h21 with h21|h21
   ·rcases h19 with h19|h19
    ·linarith only[bad,h0,h16,h17,h19,h2,h21,h24,h25,h29]
    ·linarith only[bad,h0,h16,h19,h2,h21,h25,h29,h6]
   ·rcases h26 with h26|h26
    ·rcases lt_or_ge i (1) with hh4|hh4
     ·linarith only[bad,h16,h2,h21,h23,h26,h29,h8,h9,hh4]
     ·linarith only[bad,h16,h2,h21,h26,h28,h29,h4,h8,hh4]
    ·linarith only[bad,h14,h16,h2,h21,h23,h26,h28,h29,h4,h6,hh1]
  ·linarith only[h14,hh0,hh1]
 ·linarith only[bad,h0,h16,h17,h2,h23,h24,h25,h29,h9,hh0]
private theorem claimmany1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·linarith only[bad,h0,h10,h12,h16,h17,h19,h2,h20,h4,h6,h9]
 ·linarith only[bad,h0,h10,h12,h16,h17,h2,h20,h4,h6,h8,h9]
private theorem claimmany2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h20 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
 have h21 : 0 ≤ r+i-g+d := by omega
 have h22 : 0 ≤ d+r+2*i-g-e := by omega
 have h24 : 0 ≤ k+i-3*v := by omega
 have h25 : 0 ≤ 2*(a/2) := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·linarith only[h11,h6,h7,hh1]
  ·linarith only[bad,h11,h19,h2,h20,h21,h22,h24,h25,h9,hh1]
 ·linarith only[bad,h19,h2,h20,h21,h22,h24,h25,h4,h9]
private theorem claimmany3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*d+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h29 : 0 ≤ 2*(a/2) := by omega
 have h30 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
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
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-8)*e+(-3)*w+(-16)*g+(40)*i+(1)*b+(-39)*v+(16)*d+(1)*(2*(a/2))) := by clear * - bad65;omega
 rcases h30 with h30|h30
 ·rcases h25 with h25|h25|h25|h25|h25
  ·linarith only[bad,h0,h10,h17,h19,h2,h25,h29,h3,h30,h6,h9]
  ·rcases h24 with h24|h24|h24
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h29,h3,h30,h6,h9]
   ·linarith only[h24,h25]
   ·linarith only[bad,h0,h10,h17,h19,h2,h24,h29,h3,h30,h6,h9]
  ·linarith only[h16,h25]
  ·linarith only[bad,h0,h10,h16,h17,h19,h2,h25,h29,h3,h6,h9]
  ·linarith only[bad,h0,h16,h19,h2,h21,h25,h29,h3,h30,h6]
 ·rcases h24 with h24|h24|h24
  ·linarith only[bad,h0,h10,h17,h19,h2,h20,h21,h24,h29,h6,h9]
  ·linarith only[h24,h30]
  ·linarith only[h24,h30]
theorem frllmany65 (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) :
  0≤16*k+16*r-8*e-3*w-16*g+40*i+1*b-39*v+16*((2:ℤ)^l*D)+1*(a-a%2):=by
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
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact claimmany0 st an dv16 te par dp g0 wi zero z3 zl
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact claimmany1 st an dv16 te par dp ge ve gr far fd wf wc
 ·exact claimmany2 st an dv16 te par dp ge ve kn vr lg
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
 exact claimmany3 st an dv16 te par dp ge ve wm wv va wp bl
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalLong64
