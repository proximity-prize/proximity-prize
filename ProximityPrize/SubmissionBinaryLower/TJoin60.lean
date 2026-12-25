import ProximityPrize.SubmissionBinaryLower.Narrow65
import ProximityPrize.SubmissionBinaryLower.Hasse65
import ProximityPrize.SubmissionBinaryLower.Bills65
import ProximityPrize.SubmissionBinaryLower.TLocalU3de64
import ProximityPrize.SubmissionBinaryLower.JointDerivative64
import ProximityPrize.SubmissionBinaryLower.TLocalLong64
import ProximityPrize.SubmissionBinaryLower.TLocalF3std64
import ProximityPrize.SubmissionBinaryLower.TLocalF2std64
import ProximityPrize.SubmissionBinaryLower.TLocalUhstd63
import ProximityPrize.SubmissionBinaryLower.TLocalU3hi63
import ProximityPrize.SubmissionBinaryLower.TLocalE8lo63
import ProximityPrize.SubmissionBinaryLower.TLocalU3lo63
import ProximityPrize.SubmissionBinaryLower.TLocalE8hi63
import ProximityPrize.SubmissionBinaryLower.JointEight63
import ProximityPrize.SubmissionBinaryLower.TThird60
import ProximityPrize.SubmissionBinaryLower.EvenCuts47



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0≤a) (cn:0≤c) (td8:(k-r+w)%8=0) (wi:w≤r+i) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma pd81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8≤1
 ·by_cases bc1:(r-e)/2≤2<;>omega
 have bc1:(g)/16≤0:=by omega
 have bc2:3≤(r-e)/2:=by omega
 by_cases bc3:v≤0
 ·by_cases bc4:k≤10<;>omega
 by_cases bc4:r≤8<;>omega
end
section
lemma pe80 (st:Site i b v k r e w) (an:0≤a) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 subst g
 have lb:=de8.1
 by_contra! bad
 have lim:k-r+w=0∨k-r+w=4∨k-r+w= -4:=by
  clear * - bad az lb eu rn so bi iv bn vn ii wi zero te8;omega
 clear te8
 rcases lim with h|h|h<;>first | omega | (by_cases hp:v=1<;>omega)
lemma pe81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (ve:v=1 → e=1) (gr:g≤r) (wf:w≤r+i∨w=2*g+a-r)
  (wc:w≤2*r+i) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 have lb:=de8.1
 by_contra! bad
 have gz:g=8:=by
  clear * - bad g8 cg dv8 az lb an eu en ii iv bi bn vn so rn gr wf wc;omega
 subst g
 have rhi:r≤9:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn gr wf wc;omega
 have qr:k-r+w=0∨k-r+w=4∨k-r+w=8∨k-r+w=12∨k-r+w=16∨k-r+w=20∨k-r+w=24:=by omega
 rcases qr with h|h|h|h|h|h|h<;>first | omega | (interval_cases r<;>omega)
lemma pe82 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (kn:k=r-w)
  (ne8:a+2*g-w-r≤4*n∨2*g-r-i≤8*n) (ld8:4*(n-n%2)≤d) (dn:0≤d) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 by_contra! bad
 have lim:g=8∧r≤3:=by omega
 obtain ⟨rfl,rhi⟩:=lim
 have nn:2≤n:=by omega
 have dl:8≤d:=by omega
 interval_cases r<;>first | omega | (by_cases hv:v=1<;>omega)
lemma pe83 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (te8:(k-r+w)%4=0)
  (de8 : -4≤d∧(d<0 → (k-r+w)%8=4)) (ve:v=1 → e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) (va:v=1 → a=1) :
  0≤75*k+42*r-11*e-53*w-16*g+16*d+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cg:g%16≤8:=by omega
 have lb:=de8.1
 by_contra! bad
 have ms:g=8∨g=16∨g=24∨g=32∨g=40:=by
  clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp g8 dv8 cg;omega
 rcases ms with rfl|rfl|rfl|rfl|rfl
 ·have rr:5≤r∧r≤8∧a≤6:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:10≤r∧r≤13∧a≤5:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:15≤r∧r≤17∧a≤3:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:21≤r∧r≤22∧a≤2:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
 ·have rr:26≤r∧r≤26∧a≤1:=by
   clear * - bad az lb an eu en ii iv bi bn vn so rn wm wv wp;omega
  obtain ⟨rlo,rhi,ahi⟩:=rr
  interval_cases r<;>first | omega | (interval_cases a<;>first | omega | (interval_cases i<;>omega))
end
section
lemma psm0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g)
  (cg:c=g-g%2∨(c=g-g%4∧g%2=0)) (wi:w≤r+i) :
  0≤21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 grind -ring
lemma psm1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g)
  (cg:c=g-g%2∨(c=g-g%4∧g%2=0)) (wm:w=2*g+a-r) (wc:w≤2*r+i)
  (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤21*k+39*r-15*e-40*w+20*c+100*i-11*b-42*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cut:g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨7≤g:=by omega
 rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|large<;>first | omega | grind -ring
end
section
lemma psp0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (wi:w≤r+i) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cn:0≤c:=by omega
 grind -ring
lemma psp1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w≤2*r+i) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:0≤c:=by omega
 have ex2:g%8≤4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2≤0
 ·have bc1:(g)/4≤0:=by omega
  by_cases bc2:e≤0<;>omega
 by_cases bc1:r≤2
 ·by_cases bc2:(g)/4≤0<;>omega
 by_cases bc2:(g)/8≤0
 ·by_cases bc3:(k-r+w)/2≤2
  ·have bc4:1≤(g)/4:=by omega
   by_cases bc5:i≤0
   ·have bc6:2≤(r-e)/2:=by omega
    have bc7:3≤k:=by omega
    by_cases bc8:v≤0<;>omega
   have bc6:k≤1:=by omega
   by_cases bc7:(k-r+w)/2≤1<;>omega
  by_cases bc4:w≤5
  ·have bc5:1≤v:=by omega
   have bc6:5≤k:=by omega
   have bc7:(k-r+w)/2≤3:=by omega
   by_cases bc8:(r-e)/2≤1<;>omega
  by_cases bc5:i≤0
  ·have bc6:2≤(r-e)/2:=by omega
   have bc7:2≤3*r-2*g-a:=by omega
   by_cases bc8:r≤4
   ·have bc9:1≤(a)/2:=by omega
    have bc10:(k-r+w)/2≤3:=by omega
    by_cases bc11:v≤0<;>omega
   have bc9:2≤(a)/2:=by omega
   have bc10:3≤3*r-2*g-a:=by omega
   have bc11:(r-e)/2≤2:=by omega
   have bc12:k≤5:=by omega
   by_cases bc13:v≤0<;>omega
  have bc6:1≤(a)/2:=by omega
  by_cases bc7:(r-e)/2≤1
  ·by_cases bc8:w≤6<;>omega
  have bc8:3≤k:=by omega
  by_cases bc9:(k-r+w)/2≤3<;>omega
 have bc3:4≤(r-e)/2:=by omega
 have bc4:9≤r:=by omega
 by_cases bc5:(g)/8≤1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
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
theorem small_at (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (x:L) :
  let i:=squarePolarAllowance D x
  let b:=orderOneCredit D x
  let v:=alphaThreeCredit D x
  let k:=ord x (ext A.terminalK)
  let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let e₀:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=terminalDerivativeCharge j J x
  (j≤1 → 0≤21*k+39*r₀-15*e₀-40*w+20*c+100*i-11*b-42*v+8*(a-a%2)) ∧
  (j=2 → (∃ f:EL,rho data=f^2) → 0≤43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=arithmetic_site data input atSite pr
 have hoG:=terminal_power_order j J Jn x
 dsimp only at hoG
 rw[←gPow] at hoG
 let c:=terminalDerivativeCharge j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(wall1_basic pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w]; clear * - hr this ph;omega
 have cases:w≤ r+i∨(w=2*n.secondNumerator+n.leading-r∧w≤2*r+i ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w≤ r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(wall1_caseA_bounds pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw; clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(wall1_caseB_ge pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=wall1_caseB_lt pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq; have hh:=pr.phi_eq
   dsimp only[r,w]; clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk : -i≤n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi:0 ≤ i∧i≤1:=by have:=st.ii; have hv:=st.vn; have hi:=st.iv; unfold i; omega
  have bound:w-i≤ n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢; clear * - hp qc hw qi loss rg;omega
  have lim:w≤2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *; clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.cross_formula
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i≤2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 constructor
 ·intro hj
  have lg:c=g-g%2∨(c=g-g%4∧g%2=0):=by
   clear * - dg cg hj
   unfold H at cg dg
   interval_cases j<;>norm_num at cg dg<;>omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psm0 st an gn lg h
  ·exact psm1 st an gn lg wm wc wp
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=terminal_power_order 2 e en x
  dsimp only at hoD
  rw[←dPow] at hoD
  have dz:n.secondDenominator%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*B6407NativePlace.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear * - dz ord;omega
  exact psp1 st an gn lg dg ev wm wc wp
end
section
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
section
noncomputable def basicSites (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L :=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:basicSites A B ⊆ sites) :
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,squarePolarAllowance D x) (∑ x∈sites,orderOneCredit D x)
  (∑ x∈sites,alphaThreeCredit D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,terminalDerivativeCharge j J x):=by
 intro g rv k d y lead
 have us:(((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:terminalSupport g ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have av:=sum_allowance_le D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx; apply us; simp[hx]
  have he:=reduced_leading_degree_eq_odd_sum (algebraMap K L) (D.gj 2) D.g2_ne_zero sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[extended_polynomial_order]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx; apply us; simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.g2_ne_zero ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[terminal_sum_degree lead sites cover]
  dsimp only[lead]
  rw[spatialDegree_extend _ _ nz,spatialDegree_algebraMap]
 have ch:=second_ratio_even_root_cap_tight A B j J e Jn en df₂ gPow dPow sites
 have den:=denominator_coordinate (A:=A) (B:=B) (r:=r)
 have yo:=source_coordinate (A:=A) (B:=B) (r:=r)
 have uo:=u_coordinate (A:=A) (B:=B) (r:=r)
 rw[sum_three_credit D input.cap sites sv,sum_one_credit D sites sb,asum,osum,
  terminal_sum_degree k sites sk,terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,
  terminal_sum_degree rv sites sr,terminal_sum_degree g sites sg,hg,hy,hr]
 constructor
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[terminalCoordinates]
 ·simp[terminalCoordinates]
 ·have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold qDegree
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j≤1∨(j=2∧∃ f:EL,rho data=f^2)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let sites:=basicSites A B
 have ac:=account data input j J e Jn en gPow dPow df₂ sites (Finset.Subset.refl sites)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·apply ac.sm
  have pay:=Finset.sum_le_sum (s:=sites) (fun x _ => (hp x).1 lo)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·apply ac.sp
  have pay:=Finset.sum_le_sum (s:=sites) (fun x _ => (hp x).2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
  (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S) :
  (∑x∈S,ord x (rationalDerivative f/f))≤0:=by
 rw[terminal_sum_degree _ S cover]
 exact (terminal_log_degree fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2∨j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  terminalDerivativeCharge j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=terminal_power_order j J Jn x
 dsimp only at hp
 rw[←gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:terminalDerivativeCharge j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
theorem sum_f2 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S Finset.subset_union_right
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have pt (x:L):=frf2std64 (hp x)
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 apply ac.f2 dn
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
theorem sum_f3 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S Finset.subset_union_right
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have pt (x:L):=frf3std64 (hp x)
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 apply ac.f3 dn
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1≤l) (lj:l+3≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S Finset.subset_union_right
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 apply ac.ll (mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℤ)^l by positivity) dn)
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => frll64 (hp x) (by omega) hl lj)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open AstraLog6430
theorem fre8 {i b v k r e w g a z u n D:ℤ} (ft:EFrame false 3 2 i b v k r e w g a z u n D) :
  0≤75*k+42*r-11*e-53*w-16*g+16*(4*D)+130*i+21*b-141*v+10*(a-a%2)+13*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv8:g%8=0:=Int.dvd_iff_emod_eq_zero.mp gd
 have zd:z%8=0:=Int.dvd_iff_emod_eq_zero.mp zd
 norm_num only [show (2:ℤ)^2=4 by decide,show (2:ℤ)^3=8 by decide,cond_false] at cs ord
 have te:(k-r+w)%4=0:=by omega
 have de : -4≤4*D∧(4*D<0 → (k-r+w)%8=4):=by omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact pe80 st an te de g0 wi zero z3
 have g8:8≤g:=by omega
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact pe81 st an g8 dv8 te de ve gr wf wc
 ·have nv:a+2*g-w-r≤4*n∨2*g-r-i≤8*n:=by omega
  exact pe82 st an g8 dv8 kn nv (by omega) (by omega)
 exact pe83 st an g8 dv8 te de ve wm wv wp va
section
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
theorem eight_cases63 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  59920≤y ∨ (96:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+35*y:=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases B6444Jet.joint8_63 A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high
 ·right;exact_mod_cast low
theorem eight_derivative64 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  63488≤y ∨ (8:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 262208+17*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←source_coordinate (A:=A) (B:=B) (r:=r)]
 rcases B6444Jet.joint8der64 A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high
 ·right
  rw[←denominator_coordinate (A:=A) (B:=B) (r:=r)]
  exact_mod_cast low
noncomputable def exceptionalGrid64 (D:KerD45Data):Finset L:=
 (nativeExceptionalTwoSites D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def e8Credit64 (D:KerD45Data) (x:L):ℤ:=
 if x∈exceptionalGrid64 D then 1 else 0
theorem creditSum64 (S:Finset L):
  ((∑ x∈S,e8Credit64 D x:ℤ):ℚ)≤terminalCoordinates A B r 7:=by
 unfold e8Credit64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈exceptionalGrid64 D)⊆exceptionalGrid64 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(exceptionalGrid64 D).card=B6407H16Total.nativeExceptional D:=by
  rw[exceptionalGrid64,Finset.card_map,nativeExceptionalTwoSites_fibre]
  rfl
 rw[eq] at le
 change _ ≤ (B6407H16Total.nativeExceptional D:ℚ)
 exact_mod_cast le
theorem sourceCredit64 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:squarePolarAllowance D x=0) (hv:alphaThreeCredit D x=0):
  1≤e8Credit64 D x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  have mem:x∈exceptionalGrid64 D:=
   Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩,atNode.symm⟩
  simp only[e8Credit64,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
noncomputable def narrowGrid65 (D:KerD45Data):Finset L:=
 (narrow65 D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def narrowCredit65 (D:KerD45Data) (x:L):ℤ:=
 if x∈narrowGrid65 D then 1 else 0
theorem creditSum65 (S:Finset L):
  ((∑ x∈S,narrowCredit65 D x:ℤ):ℚ)≤((narrow65 D).card:ℚ):=by
 unfold narrowCredit65
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈narrowGrid65 D)⊆narrowGrid65 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(narrowGrid65 D).card=(narrow65 D).card:=by
  rw[narrowGrid65,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((narrow65 D).card:ℚ)
 exact_mod_cast le
theorem sourceCredit65 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:ord x (ext (planeMap (D.gj 2)))=1) (hi:squarePolarAllowance D x=0) (hv:alphaThreeCredit D x=0):
  1≤narrowCredit65 D x:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨node,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim (by omega)
 | exception i atNode ex =>
  have hmid:2≤ord x (ext (planeMap (D.gj 1))):=by
   have h:=pr.first_factor
   have h1:=pr.second_factor
   have h2:=pr.source_lower
   have h3:=pr.first_source_simple
   have hd:=node
   change ord x (ext (planeMap (D.gj 2)))+(ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)))=2*_+_ at h
   change _=2*_+ord x (ext (A.terminalY B)) at h1
   change -(0:ℤ)≤_ at h2
   change ord x (ext (planeMap Ndom))=1 at hd
   omega
  rw[atNode,extended_polynomial_order,←eq_rootMultiplicity_map (algebraMap K L).injective] at hmid
  have hh:((D.gj 1).derivative).eval (BinaryIRSProfile.domain i)=0:=by
   by_cases z:(D.gj 1).derivative=0
   ·rw[z,eval_zero]
   have hr:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1) (BinaryIRSProfile.domain i) z
   exact (rootMultiplicity_pos z).mp (by omega)
  have hc:(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0:=by
   have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (B6407ExteriorNative.gj_derivative D 1).symm
   rw[coeff_map,a3];exact hh
  have mem:x∈narrowGrid65 D:=
   Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨by
    rw[←nativeExceptionalTwoSites_fibre]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩,hc⟩,atNode.symm⟩
  simp only[narrowCredit65,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
def narrowGuard65 (D:KerD45Data) (x:ℕ→ℚ) (z:ℚ):Prop:=
 eighthGuard64 x z ∧ 1000000*x 1+2362333*x 4+1181086*x 5-1103926*x 6-82689*z+25066*x 7+75000*(narrow65 D).card<285182000000
theorem sum_e8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S Finset.subset_union_left
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤4 by decide) (log_sum f fn df S Finset.subset_union_right)
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have nn (x:L):0≤e8Credit64 D x:=by unfold e8Credit64;split <;> decide
 have nc (x:L):0≤narrowCredit65 D x:=by unfold narrowCredit65;split <;> decide
 have pt (x:L):=fre8lo63 (hp x) (nc x) (sourceCredit65 data input x) (nn x) (sourceCredit64 data input x)
 have ncap:((narrow65 D).card:ℚ)≤terminalCoordinates A B r 7:=by
  change _ ≤ (B6407H16Total.nativeExceptional D:ℚ)
  exact_mod_cast Finset.card_filter_le _ _
 apply ac.e8lo63 dn (creditSum64 (A:=A) (B:=B) (r:=r) S) _ ncap gate.2 (creditSum65 S)
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
theorem sum_d8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (hf:rho data=f^(8)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L) :
  let i:=squarePolarAllowance D x
  let b:=orderOneCredit D x
  let v:=alphaThreeCredit D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=terminalDerivativeCharge 3 J x
  0≤3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order 3 J Jn x
  have hz:=terminal_power_order 3 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:terminalDerivativeCharge 3 J x=n.secondNumerator-n.secondNumerator%16 :=
   charge_at 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=arithmetic_site data input atSite pr
  have es:=evenSite (c:=terminalDerivativeCharge 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact pd80 st es.an es.cn td wi
  exact pd81 st es.an (by clear * - gg;omega) dg hc td wm wv wp
 apply ac.d8
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
section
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
local notation "jK" => algebraMap K L
section
theorem high_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j4:4≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)) :
  Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let S:=(basicSites A B ∪ terminalSupport (rationalDerivative f/f)) ∪ P.roots.toFinset
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  extended_polynomial_order _ _
 by_cases zero:twist a P=0
 ·have pt (x:L):=frzh (hp x) j4 (by rw[ey];exact (tw_local yn fn x a).1 zero)
  apply ac.zh dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=fruhstd63 (hp x) j4 ((tw_local yn fn x a).2 zero).1
    (by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
    (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero)
  have yn':(∑x∈S,twcost a P x)≤0:=tw_sum a P S Finset.subset_union_right
  apply ac.uhstd63 dn yn'
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
end
section
theorem third_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^1)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=(basicSites A B ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  (Finset.subset_union_left.trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤2 by decide)
  (log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),extended_polynomial_order];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),extended_polynomial_order];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 by_cases mz:m=0
 ·have pt (x:L):=frz3 (hp x) ((aux x).2 mz)
  apply ac.z3 dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 have cp:=native_hasseR_global_divisor_cap A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
    4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[denominator_coordinate (A:=A) (B:=B) (r:=r),source_coordinate (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 obtain ⟨pn,qn,cop,_,_,_,_⟩:=ratModel_root_relations f fn
 have pt (x:L):=fru3lo63 (hp x) ((aux x).1 mz) (by
  intro gz um
  exact h3cost65 x ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    pn qn cop mz (by have:=gm x;omega) um)
 apply ac.u3lo63 dn ym
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
  (gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) :
  Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
    (4≤j∧∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j≤1
 ·exact .inl (small_all data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left
  by_cases z:rationalDerivative (rho data)=0
  ·exact small_all data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(rational_derivative_eq_zero_iff_square _).mp z⟩)
  exact sum_f2 data input J e Jn en gPow dPow df₂ _ z (by simp)
 have j3:3≤j:=by omega
 rcases rho_power_split data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left
  by_cases der:rationalDerivative f=0
  ·obtain ⟨g,hg⟩:=(rational_derivative_eq_zero_iff_square _).mp der
   exact sum_d8 data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,←pow_mul])
  exact sum_e8 data input gate J e Jn en gPow dPow df₂ f der hf
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;exact sum_f3 data input J e Jn en gPow dPow df₂ f fd hf
  exact high_all data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact sum_ll data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 exact third_all data input J e Jn en gPow dPow df₂ f fd hf
