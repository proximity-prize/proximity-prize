import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73

import ProximityPrize.SubmissionBinaryLower.F3PayYes73

import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73


import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71





import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TU3lo70

import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68


import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69




import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZHLast70

import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67




import ProximityPrize.SubmissionBinaryLower.JointPair69





import ProximityPrize.SubmissionBinaryLower.TU3hi70

import ProximityPrize.SubmissionBinaryLower.TLocalThin369




import ProximityPrize.SubmissionBinaryLower.EvenCuts47
set_option Elab.async false

set_option linter.all false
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
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(basicSites A B ∪ terminalSupport (rationalDerivative f/f)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=B6444Jet.joint4Pair69 A B J e Jn en gPow dPow num S
 simp only[B6444Jet.CutPair69] at cuts
 obtain ⟨ht,paths⟩:=cuts
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
  rw[Finset.sum_sub_distrib,terminal_sum_degree middle S (Finset.subset_union_left.trans Finset.subset_union_right),
    terminal_sum_degree nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have nddeg:=B6407ExteriorNative.locator_degree
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:planeMap (D.gj 1)≠0:=fun he =>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  have nn':planeMap Ndom≠0:=fun he =>
   nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  unfold middle nd
  rw[spatialDegree_extend _ _ nz,spatialDegree_extend _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  exact le_rfl
 by_cases e0:120000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 ·have pt (x:L):=frf2wide73 (mid_at72 data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.f2wide70 dn qht qe0 fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤120000:=by omega
 have more73:
     (59*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤4194400+52*(B.den.natDegree:ℤ) ∧ 48*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+8*B.den.natDegree+17*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ∨
     (∀x:L,ord x (ext (planeMap (A.secondG B)))=4→ ord x (ext (A.terminalY B))=1) ∨
     240*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ·exact .inr (B6444Jet.joint4Simple73 A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  ·omega
  ·omega
  ·exact .inl h
  exact .inr (.inr h.2)
 rcases more73 with ⟨e0,jj⟩|ng|jj
 ·have pt (x:L):=frf2guard70 (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.f2guard70 dn qht qe0 qjj
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frf2nosingle73 (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.f2short70 dn qht qe0
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=frf2final73 (mid_at72 data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[source_coordinate (A:=A) (B:=B) (r:=r),denominator_coordinate (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.f2final70 dn qht qe0 qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
set_option maxHeartbeats 12000000 in
theorem sum_f3 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (crossPartF373 A B)
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));terminalDerivativeCharge 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=B6407ExteriorNative.locator_degree
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[terminal_sum_degree l S₀ lc]
  unfold l
  rw[spatialDegree_extend _ _ (div_ne_zero nz nn'),spatialDegree_div nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  apply Bill.f3log73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)≤0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=squarePolarAllowance D x
    let v:=alphaThreeCredit D x
    let d:=ord x (rationalDerivative f/f)
    0≤159500*(i)-154033*(v)+45750*(k)+77950*(t)-32200*(y)-31350*(w)-45750*(g)+45750*(d)+4250*(g-g%16)+3600*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=exists_terminalSiteAt D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=contactMiddleF373 data input x m
   have sp:=criticalF373 data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=contactFeeF373 data input x e dPow hf pr dlog N.middle le_rfl
   have res:=F3PayNon73 ft pr.middle_lower pr.source_lower t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply Bill.f3flat73
  have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)≤terminalCoordinates A B r 16-
     (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
    rw[terminal_sum_degree χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    have bound:=rational_derivative_spatial_degree_le _ bc
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
     (wall1_global_degrees data input.bn input.qn input.q2 input.width).2.2.2.2
    rw[spatialDegree_extend _ _ data.den_ne,NativeAlphaData.terminalD,spatialDegree_mul B.next_ne nc] at deg
    conv_rhs at bound =>
     rw[crossPartF373,spatialDegree_extend _ _ (div_ne_zero nd nc),spatialDegree_div nd nc,spatialDegree_algebraMap]
    have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
    have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
    push_cast at d₁ d₂
    change (spatialDegree (rationalDerivative (crossPartF373 A B)):ℚ)≤ (A.layer.den.natDegree:ℤ)-
     ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
    push_cast
    linarith only[d₁,d₂]
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=squarePolarAllowance D x
    let v:=alphaThreeCredit D x
    let d:=ord x (rationalDerivative f/f)
    0≤1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=exists_terminalSiteAt D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=contactMiddleF373 data input x m
   have sp:=criticalF373 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(rational_derivative_eq_zero_iff_square v₀).mp dlog
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,contactDirectionF373 data x m]
    rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
    omega
   have fee:=(flatRatioF373 data x J e gPow dPow df hf pr dlog).2 bc
   have res:=F3PayYes73 ft pr.middle_lower pr.source_lower t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply Bill.f3zero73
 have pt (x:L) :
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=squarePolarAllowance D x
   let v:=alphaThreeCredit D x
   let d:=ord x (rationalDerivative f/f)
   0≤92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
   have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   omega
  have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
  have me:ord x l=N.middle:=contactMiddleF373 data input x m
  have sp:=criticalF373 data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
   obtain ⟨y,hy⟩:=(rational_derivative_eq_zero_iff_square v₀).mp dlog
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,contactDirectionF373 data x m]
   rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
   omega
  have fee:=(flatRatioF373 data x J e gPow dPow df hf pr dlog).1 bc
  have res:=F3PayNo73 ft pr.middle_lower pr.source_lower t pr.cross_polynomial_nonneg
    (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def longUpper73 : LongRate70 :=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem longUpper73_ok {j l:ℕ} (lj:l+3≤j) (mid:4≤l) :
    longUpper73.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=frllupper73 node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[LongRate70.value,longUpper73,zero_mul,add_zero]
 linarith only[pr]
private theorem moved_account69 {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d≤ -64) (high:yDegree x=1024) (fee:(jm:ℚ)≤1)
  (pay:169*(db:ℤ)+106*dp≤53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent≤(cash:ℤ))
  (better:166*(db:ℤ)+104*dp≤52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
  (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨⟨high,?_,?_⟩,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]

private theorem moving_degree69 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

theorem moving_ll69 (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (hj:9≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:yDegree (terminalCoordinates A B r)=1024) : Bypass69 A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)≤1:=by
  rcases cut9_69 (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
  rw[terminal_sum_degree _ S Finset.subset_union_right]
  exact terminal_log_degree fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))≤ -64:=by clear * - dn;omega
 have cs:=moving_degree69 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=moving_degree69 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _ => moving_at69 data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _ => moving_at71 data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(refund49 D cut pole x:ℤ))≤(rebate49 D cut pole:ℤ):=by
  exact_mod_cast refund49_sum D cut pole S
 have gd73:=longUpper73_ok (j:=j) (l:=6) hj (by decide)
 have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   shifted_at72 data input cut pole T₀ (moved data) j 6 longUpper73 2 gd73 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[LongRate70.due,LongRate70.value,longUpper73,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
 exact moved_account69 ac bound gap mass pay le better pay73

private def longShort70 : LongRate70 :=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem longShort70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    longShort70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllshort69 node ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longShort70,zero_mul,add_zero]
 have le:(if 0<g then e else 0)≤e:=by split <;> first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def longShort71 : LongRate70 :=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem longShort71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    longShort71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllshort71 node ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longShort71,zero_mul,add_zero]
 linarith only[p]
private def longShortA72 : LongRate70 :=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem longShortA72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=2) :
    longShortA72.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=frllshortA72 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[LongRate70.value,longShortA72,zero_mul,add_zero]
 linarith only[p]
private def longShortB73 : LongRate70 :=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem longShortB73_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=3) :
    longShortB73.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=frllshortB73 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[LongRate70.value,longShortB73,zero_mul,add_zero]
 linarith only[p]
private def longShort73 : LongRate70 :=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem longShort73_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    longShort73.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllshort69 node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0≤g:=by
  rcases ft.cases with t|t
  ·have:=t.1;omega
  ·have:=t.1;omega
 have bound:32*(if 0<g then e else 0)≤g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split <;> omega
 simp only[LongRate70.value,longShort73,zero_mul,add_zero]
 linarith only[p,bound]
private theorem longShort70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -4) (lo:64≤yDegree x)
  (pay:76*(db:ℤ)+47*dp≤(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp≤31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp≤384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:96*(db:ℤ)+60*dp≤30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d ∨ 441*(db:ℤ)+285*dp≤135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·rcases added with added|added
  ·left
   have h:=Int.cast_le (R:=ℚ).mpr added
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  ·right
   have h:=Int.cast_le (R:=ℚ).mpr added
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]

private def longArc70 : LongRate70 :=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem longArc70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    longArc70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllarc69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longArc70,zero_mul,add_zero]
 linarith only[p]
private def longArc71 : LongRate70 :=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem longArc71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    longArc71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllarc71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longArc71,zero_mul,add_zero]
 linarith only[p]
private def longArc72 : LongRate70 :=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem longArc72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    longArc72.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=frllarc72 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[LongRate70.value,longArc72,zero_mul,add_zero]
 linarith only[p]
private theorem longArc70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:256≤yDegree x) (fee:2*(jm:ℚ)≤yDegree x+44)
  (pay:83*(db:ℤ)+52*dp≤(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp≤57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:62*(db:ℤ)+40*dp≤19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longLow70 : LongRate70 :=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem longLow70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    longLow70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlllow69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longLow70,zero_mul,add_zero]
 linarith only[p]
private def longLow71 : LongRate70 :=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem longLow71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    longLow71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlllow71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longLow71,zero_mul,add_zero]
 linarith only[p]
private def longLow72 : LongRate70 :=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem longLow72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    longLow72.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=frlllow72 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[LongRate70.value,longLow72,zero_mul,add_zero]
 linarith only[p]
private theorem longLow70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -32) (lo:512≤yDegree x) (fee:3*(jm:ℚ)≤yDegree x)
  (pay:67*(db:ℤ)+42*dp≤(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp≤83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:39*(db:ℤ)+39*dp≤7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longDeep70 : LongRate70 :=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem longDeep70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    longDeep70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlldeep69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longDeep70,zero_mul,add_zero]
 linarith only[p]
private def longDeep71 : LongRate70 :=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem longDeep71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    longDeep71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frlldeep71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longDeep71,zero_mul,add_zero]
 linarith only[p]
private def longDeep72 : LongRate70 :=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem longDeep72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    longDeep72.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=frlldeep72 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[LongRate70.value,longDeep72,zero_mul,add_zero]
 linarith only[p]
private theorem longDeep70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -64) (lo:2048≤yDegree x) (fee:4*(jm:ℚ)≤yDegree x)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp≤461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:78*(db:ℤ)+53*dp≤23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def longWide70 : LongRate70 :=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem longWide70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    longWide70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllwide69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longWide70,zero_mul,add_zero]
 linarith only[p]
private def longWide71 : LongRate70 :=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem longWide71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    longWide71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllwide71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longWide71,zero_mul,add_zero]
 linarith only[p]
private def longWide72 : LongRate70 :=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem longWide72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    longWide72.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllwide72 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longWide72,zero_mul,add_zero]
 linarith only[p]
private theorem longWide70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -128) (lo:2048≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp≤13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp≤7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private def longBroad70 : LongRate70 :=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem longBroad70_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    longBroad70.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllbroad69 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longBroad70,zero_mul,add_zero]
 linarith only[p]
private def longBroad71 : LongRate70 :=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem longBroad71_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    longBroad71.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllbroad71 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longBroad71,zero_mul,add_zero]
 linarith only[p]
private def longBroad72 : LongRate70 :=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem longBroad72_ok {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    longBroad72.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=frllbroad72 node sharp ft (by omega) (by omega) lj h mid
 simp only[LongRate70.value,longBroad72,zero_mul,add_zero]
 linarith only[p]
private theorem longBroad70_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:4096≤yDegree x)
  (pay:35*(db:ℤ)+22*dp≤(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp≤11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp≤152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private theorem oneMove73_account {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -2) (lo:32≤yDegree x)
  (plain:0≤7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (pay:64*(db:ℤ)+40*dp≤20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d):
  LLBill69 x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨lo,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]

theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1≤l) (lj:l+3≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ Bypass69 A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·right
  intro cut pole T₀ tn cn pn moved
  left
  let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
           terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=moving_degree69 cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=moving_degree69 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32≤yDegree (terminalCoordinates A B r):=by
   have le:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -2:=by
   have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
    rw[terminal_sum_degree _ S Finset.subset_union_right]
    exact terminal_log_degree fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>frllone65 (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l oneMove73 (oneMove73_ok lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,oneMove73,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  exact oneMove73_account ac bound small plain paid
 right
 by_cases special:l=6 ∧ yDegree (terminalCoordinates A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
  exact moving_ll69 data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=moving_degree69 cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=moving_degree69 pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w≤(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
   rw[terminal_sum_degree _ S Finset.subset_union_right]
   exact terminal_log_degree fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2≤l:=by omega
 have h2:(2:ℤ)^2≤2^l:=pow_le_pow_right₀ (by decide) two
 have small:64≤yDegree (terminalCoordinates A B r):=by
  have le:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l≤3
 ·have gd:=longShort70_ok lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longShort70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShort70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longShort71_ok lj two hs
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longShort71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShort71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  have gd73:=longShort73_ok lj two hs
  have limit73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longShort73 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShort73,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at limit73
  have refund72:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
   exact_mod_cast refund49_sum D cut pole S
  rcases (show l=2 ∨ l=3 by omega) with atS|atS
  ·have gd72:=longShortA72_ok lj two atS
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at72 data input cut pole T₀ (moved data) j l longShortA72 0 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longShortA72,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   exact longShort70_account ac (bound 4 h2) small paid extra71 limit73 refund72 (Or.inl extra72)
  have gd72:=longShortB73_ok lj two atS
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at72 data input cut pole T₀ (moved data) j l longShortB73 4 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longShortB73,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  exact longShort70_account ac (bound 4 h2) small paid extra71 limit73 refund72 (Or.inr extra72)
 have late:4≤l:=by omega
 have h4:(2:ℤ)^4≤2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096≤yDegree (terminalCoordinates A B r)) : LLBill69 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (rebate49 D cut pole):=by
  have gd:=longBroad70_ok lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longBroad70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longBroad70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longBroad71_ok lj two late
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longBroad71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longBroad71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  have gd72:=longBroad72_ok lj two late
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longBroad72 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longBroad72,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
   exact_mod_cast refund49_sum D cut pole S
  have gd73:=longUpper73_ok (j:=j) (l:=l) lj late
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at72 data input cut pole T₀ (moved data) j l longUpper73 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longUpper73,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  exact longBroad70_account ac (bound 16 h4) h paid extra71 extra72 refund73 pay73
 by_cases at4:l=4
 ·rcases cut7_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=longArc70_ok lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longArc70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longArc70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longArc71_ok lj two at4
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longArc71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longArc71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   have refund72:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
    exact_mod_cast refund49_sum D cut pole S
   have gd72:=longArc72_ok lj two at4
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at72 data input cut pole T₀ (moved data) j l longArc72 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longArc72,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   exact longArc70_account ac (bound 16 h4) lo mass paid extra71 refund72 extra72
  exact wide up
 have h5:(2:ℤ)^5≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases cut8_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=longLow70_ok lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longLow70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longLow70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longLow71_ok lj two at5
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longLow71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longLow71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   have refund72:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
    exact_mod_cast refund49_sum D cut pole S
   have gd72:=longLow72_ok lj two at5
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at72 data input cut pole T₀ (moved data) j l longLow72 5 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longLow72,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   exact longLow70_account ac (bound 32 h5) lo mass paid extra71 refund72 extra72
  exact wide up
 have h6:(2:ℤ)^6≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases cut9_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=longDeep70_ok lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longDeep70 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longDeep70,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=longDeep71_ok lj two at6
   have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at70 data input cut pole T₀ (moved data) j l longDeep71 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longDeep71,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
   have refund72:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
    exact_mod_cast refund49_sum D cut pole S
   have gd72:=longDeep72_ok lj two at6
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     shifted_at72 data input cut pole T₀ (moved data) j l longDeep72 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[LongRate70.due,LongRate70.value,longDeep72,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   exact longDeep70_account ac (bound 64 h6) lo mass paid extra71 refund72 extra72
  exact wide up
 have h7:(2:ℤ)^7≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases cut10_69 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have at7:l=7:=by
   have le:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=longWide70_ok lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longWide70 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longWide70,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=longWide71_ok lj two at7
  have extra71:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longWide71 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longWide71,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra71
  have gd72:=longWide72_ok lj two at7
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at70 data input cut pole T₀ (moved data) j l longWide72 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longWide72,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(refund49 D cut pole x:ℤ):ℤ):ℚ)≤(rebate49 D cut pole:ℚ):=by
   exact_mod_cast refund49_sum D cut pole S
  have gd73:=longUpper73_ok (j:=j) (l:=l) lj (by omega)
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    shifted_at72 data input cut pole T₀ (moved data) j l longUpper73 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[LongRate70.due,LongRate70.value,longUpper73,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  exact longWide70_account ac (bound 128 h7) lo.ge mass paid extra71 extra72 refund73 pay73
 exact wide up

end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
