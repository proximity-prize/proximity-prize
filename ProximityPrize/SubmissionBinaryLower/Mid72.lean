import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
set_option Elab.async false
section ProofsMid72
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "jK" => (algebraMap K L)
/-- The order of the middle coefficient supplies a separate payment
    at small sites with a simple final source. -/
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0≤y+i
 odd:0<g → 3≤r → e=1 → a≤1 → (i=0 ∨ a=1) → 2≤y
 third:0<g → 3≤r → e=1 → a=0 → i=0 → 3≤y
 even:e=0 → i=0 → a=2 → 2≤y
 zero:k=0 → r=1 → g=0 → w=0 → i=0 → 2≤y

private theorem mid_local72 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 Mid72 kind.lowAllowance n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have ys:=p.first_source_simple
 have nl:=p.middle_lower
 have tl:=p.source_lower
 have hi:kind.lowAllowance≤1:=by cases kind <;>decide
 have cn:=p.cross_polynomial_nonneg
 have sr:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have origin (hg:0<n.secondNumerator) (he:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have node:kind.isNode=1:=by
   have alt:kind.isNode=0 ∨ kind.isNode=1:=by cases kind <;>decide
   exact alt.resolve_left (fun hh=>by have:=p.exteriorY1 hh hg;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have nn:=p.first_denominator_nonneg
  have hf:0<n.firstNumerator:=by omega
  rw[p.originY node,if_pos hf]
 constructor
 ·omega
 ·intro hg hr he ha ha'
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro hg hr he ha hi0
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro he hi0 ha;omega
 ·intro hk hr hg hw hi0
  have fn:=p.first_numerator_nonneg
  have phi:=p.phi_eq
  have w:=p.w_eq
  have pt:=p.root_triangle
  have pol:=p.polar_eq
  omega
theorem mid_at72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    : Mid72 (squarePolarAllowance D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
      (ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))):=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  exact mid_local72 p
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMid72

section ProofsTLocalF3std64
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf3std64 (ft:Frame 3 0 i b v k r e w g a z u n D) :
  0≤5*k+10*r-5*e-4*w-5*g+19*i-19*v+5*D+4*(g-g%16):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩

 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h8: 0≤ k+i := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h18: 0≤ D+1 := by omega
  have h19: 0≤ g ∧ 0≤ -(g) := by omega
  have h20: 0≤ r+i-w := by omega
  have h21: 0≤ w ∨ 0≤ w+k := by omega
  have h22: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have h24: 0≤ 1*D+k-r+w ∨ 0≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h13,h19,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h11,h6,h7,hh2]
   ·rcases h24 with h24|h24
    ·rcases h22 with h22|h22
     ·linarith only[bad,h0,h11,h19,h20,h22,h24,h7,hh1,hh2]
     ·linarith only[bad,h0,h19,h22,h24,h4,h6,hh1]
    ·rcases h21 with h21|h21
     ·linarith only[bad,h0,h11,h19,h2,h21,h24,h8,h9,hh1,hh2]
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h11,h19,h2,h21,h22,h24,h9,hh1,hh2]
      ·linarith only[bad,h0,h18,h19,h2,h22,h24,h4,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-8 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h24: 0≤ r-g := by omega
  have h28: 0≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
   ·linarith only[h12,h21,h24,h6,hh2]
   ·rcases lt_or_ge (u/2) (10) with hh3|hh3
    ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h24,h4,h6,h9,hh0,hh2,hh3]
    ·linarith only[bad,h0,h17,h18,h2,h20,h22,h24,h28,h4,h6,h9,hh0,hh3]
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h7: 0≤ r := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h21: 0≤ g-8 := by omega
  have h23: 0≤ -v ∨ 0≤ e-1 := by omega
  have h24: 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have h27: 0≤ -v ∨ 0≤ r-2 := by omega
  have h29: 0≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·linarith only[h14,h21,hh1]
  ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
   ·linarith only[h12,h6,h7,hh2]
   ·rcases lt_or_ge w (1) with hh3|hh3
    ·rcases h23 with h23|h23
     ·linarith only[bad,h0,h12,h2,h23,h29,h9,hh1,hh2,hh3]
     ·rcases h27 with h27|h27
      ·linarith only[bad,h0,h12,h23,h24,h27,h29,hh1,hh2,hh3]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·linarith only[h12,h27,h6,hh6]
       ·linarith only[bad,h0,h12,h23,h24,h29,h4,hh1,hh3,hh6]
    ·linarith only[bad,h12,h2,h24,h29,h4,h6,h9,hh1,hh2,hh3]
 ·have h0: 0≤ i := by omega
  have h2: 0≤ b := by omega
  have h3: 0≤ v := by omega
  have h4: 0≤ 1-i-v := by omega
  have h6: 0≤ 1-e := by omega
  have h9: 0≤ 2*k-w-4*v+3*i-b := by omega
  have h10: 0≤ a := by omega
  have h11: 0≤ z := by omega
  have h12: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by omega
  have h13: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)) := by omega
  have h14: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have h17: 0≤ 1*u-z-k+r-w ∧ 0≤ -(1*u-z-k+r-w) := by omega
  have h18: 0≤ D+u-2*(u/2) := by omega
  have h19: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have h20: 0≤ D+1 := by omega
  have h21: 0≤ g-8 := by omega
  have h22: 0≤ z ∧ 0≤ -(z) := by omega
  have h23: 0≤ -v ∨ 0≤ e-1 := by omega
  have h24: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h25: 0≤ 2*r+i-4*v-w := by omega
  have h26: 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  by_contra! bad64
  have bad: 0≤ -1-((5)*k+(10)*r+(-5)*e+(-4)*w+(-5)*g+(19)*i+(-19)*v+(5)*(1*D)+(4)*(16*(g/16))) := by omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·linarith only[h14,h21,hh0]
  ·rcases lt_or_ge (u/2) (6) with hh1|hh1
   ·rcases lt_or_ge i (1) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·linarith only[h10,h21,h24,h25,h3,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge w (12) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[h12,h6,hh3,hh6]
        ·rcases lt_or_ge k (6) with hh7|hh7
         ·linarith only[bad,h10,h12,h2,h20,h24,h3,h9,hh0,hh2,hh3,hh6,hh7]
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h12,h13,h20,h23,hh0,hh3,hh4,hh5,hh6,hh7]
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h12,h13,h20,h23,h27,hh0,hh4,hh5,hh6,hh7]
           ·rcases lt_or_ge (u/2) (5) with hh10|hh10
            ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h21,h24,h27,h6,h9,hh0,hh10,hh6]
            ·linarith only[bad,h0,h12,h13,h17,h18,h22,h23,h24,h25,h27,hh0,hh10,hh4,hh6]
       ·linarith only[bad,h11,h13,h17,h19,h2,h20,h3,h6,h9,hh0,hh1,hh2,hh4,hh5]
      ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh1,hh4]
    ·rcases lt_or_ge k (5) with hh3|hh3
     ·rcases lt_or_ge (u/2) (5) with hh4|hh4
      ·linarith only[bad,h10,h11,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh2,hh4]
      ·linarith only[bad,h10,h17,h18,h2,h22,h24,h25,h3,h4,h6,h9,hh0,hh3,hh4]
     ·linarith only[bad,h10,h11,h17,h19,h20,h24,h25,h4,h6,hh0,hh1,hh2,hh3]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
    ·linarith only[bad,h10,h12,h17,h18,h21,h22,h24,h25,h3,h6,hh0,hh1,hh2]
    ·rcases lt_or_ge g (9) with hh3|hh3
     ·linarith only[bad,h0,h12,h17,h18,h22,h25,h26,h6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·linarith only[h13,hh3,hh4]
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·linarith only[h13,h14,hh4,hh6]
       ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h26,h6,h9,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF3std64

section ProofsRatioVolume70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio70_vol (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (ck:2*c≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0) :
  0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h31 : 0 ≤ r+i-w := by clear * - wi;omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
  ·rcases lt_or_ge (((k-r+w+e)/2)) (-1) with hh2|hh2
   ·linarith only[bad,h0,h11,h16,h19,h2,h27,h29,h30,h7,h8,h9,hh2]
   ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh3|hh3
    ·linarith only[bad,h0,h11,h16,h19,h2,h20,h28,h30,h7,h8,h9,hh2,hh3]
    ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh4|hh4
     ·linarith only[h20,h27,hh3,hh4]
     ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh5|hh5
      ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (2) with hh6|hh6
       ·rcases lt_or_ge ((k-r+w)/2) (0) with hh7|hh7
        ·linarith only[bad,h0,h11,h16,h18,h19,h2,h28,h3,h30,h6,h9,hh4,hh7]
        ·rcases h33 with h33|h33
         ·rcases lt_or_ge (k+i) (1) with hh9|hh9
          ·linarith only[bad,h0,h11,h16,h17,h2,h28,h3,h30,h31,h9,hh4,hh7,hh9]
          ·linarith only[bad,h1,h11,h16,h19,h20,h29,h30,h31,h33,hh5,hh6,hh9]
         ·linarith only[h12,h33,h6,hh1]
       ·linarith only[bad,h0,h11,h16,h19,h2,h20,h29,h3,h30,h31,hh5,hh6]
      ·linarith only[bad,h0,h11,h16,h19,h2,h20,h29,h30,h31,h6,h9,hh5]
  ·linarith only[bad,h0,h12,h19,h2,h29,h3,h30,h31,h6,h9,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ r-g := by clear * - gr;omega
  have h37 : 0 ≤ 2*r+i-w := by clear * - wc;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  linarith only[bad,h0,h19,h2,h29,h3,h30,h33,h37,h6,h9]
 ·have near:=ny un np (by omega)
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h32 : 0 ≤ y-D+8 := by clear * - near;omega
  have h33 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h34 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h36 : 0 ≤ e-i := by clear * - no ge;omega
  have h37 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h39 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h41 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h42 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h43 : 0 ≤ n-2*g+w+r ∨ 0 ≤ 2*n-2*g+r+i := by clear * - nv0 an np;omega
  have h44 : 0 ≤ D+1-n := by clear * - near;omega
  have h45 : 0 ≤ r+i-2 ∨ 0 ≤ D-g := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h46 : 0 ≤ r+i-6 ∨ 0 ≤ D-g+2 := by clear * - near nv0 an gd ge kn so bn vn ii iv np;omega
  have h50 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h51 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases h43 with h43|h43
  ·linarith only[bad,h2,h3,h32,h34,h4,h42,h43,h44,h50,h51,h6]
  ·rcases lt_or_ge (y-g) (0) with hh6|hh6
   ·rcases h33 with h33|h33
    ·rcases h39 with h39|h39
     ·linarith only[bad,h0,h1,h11,h33,h34,h37,h39,h41,h50,hh6]
     ·linarith only[bad,h0,h1,h33,h34,h37,h39,h41,h42,h50,h6]
    ·rcases h45 with h45|h45
     ·rcases lt_or_ge (k+i) (1) with hh9|hh9
      ·linarith only[h2,h3,h36,h45,h50,h51,hh9]
      ·rcases h46 with h46|h46
       ·linarith only[bad,h2,h3,h33,h34,h36,h4,h42,h43,h44,h46,h51]
       ·rcases h39 with h39|h39
        ·linarith only[bad,h1,h33,h34,h36,h37,h39,h4,h41,h46,hh9]
        ·linarith only[bad,h33,h34,h36,h37,h39,h41,h42,h46,h9,hh9]
     ·linarith only[h33,h45,h5,hh6]
   ·linarith only[bad,h0,h1,h11,h3,h34,h41,h42,h50,h8,hh6]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h27 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h28 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h29 : 0 ≤ y+2 := by clear * - yl;omega
  have h30 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h32 : 0 ≤ e-i := by clear * - no ge;omega
  have h33 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h34 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h35 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad69
  have bad : 0 ≤ -1-(2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y) := by clear * - bad69;omega
  rcases lt_or_ge (k+i) (21) with hh0|hh0
  ·linarith only[bad,h10,h19,h2,h29,h3,h30,h33,h4,h6,h9,hh0]
  ·rcases lt_or_ge (k+i) (22) with hh1|hh1
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh3|hh3
    ·rcases lt_or_ge ((r-e)/2) (11) with hh5|hh5
     ·linarith only[h10,h12,h16,h20,h3,h30,h33,h4,h6,hh0,hh3,hh5]
     ·rcases lt_or_ge ((g/32)) (2) with hh6|hh6
      ·linarith only[bad,h0,h10,h12,h13,h16,h19,h2,h20,h29,h33,h9,hh0,hh3,hh5,hh6]
      ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh1,hh6]
    ·linarith only[h16,h2,h20,h3,h34,h6,h9,hh1,hh3]
   ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh2|hh2
    ·linarith only[bad,h10,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh1,hh2]
    ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh3|hh3
     ·linarith only[h20,h27,hh2,hh3]
     ·rcases lt_or_ge (r) (22) with hh5|hh5
      ·linarith only[bad,h1,h10,h16,h19,h28,h3,h33,h34,h4,h6,hh1,hh3,hh5]
      ·rcases lt_or_ge ((r-e)/2) (11) with hh6|hh6
       ·linarith only[h12,h6,hh5,hh6]
       ·rcases lt_or_ge ((g/32)) (2) with hh7|hh7
        ·linarith only[bad,h0,h12,h13,h16,h19,h2,h28,h29,h35,h6,h9,hh3,hh6,hh7]
        ·rcases lt_or_ge (r) (43) with hh8|hh8
         ·linarith only[h10,h13,h3,h33,h34,h4,hh7,hh8]
         ·rcases lt_or_ge (k+i) (43) with hh9|hh9
          ·rcases lt_or_ge (((k-r+w+e)/2)) (42) with hh11|hh11
           ·rcases lt_or_ge ((k-r+w+e)/4) (21) with hh12|hh12
            ·linarith only[bad,h10,h13,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh12,hh7]
            ·linarith only[h20,h27,hh11,hh12]
           ·linarith only[bad,h10,h16,h19,h2,h28,h3,h33,h4,h6,h9,hh11,hh8,hh9]
          ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (1) with hh10|hh10
           ·rcases lt_or_ge (v) (1) with hh11|hh11
            ·rcases lt_or_ge ((g/32)) (3) with hh12|hh12
             ·rcases lt_or_ge ((k-r+w+e)/4) (22) with hh13|hh13
              ·linarith only[bad,h1,h13,h16,h19,h20,h29,h32,h4,hh10,hh11,hh12,hh13,hh9]
              ·linarith only[bad,h1,h13,h16,h19,h20,h29,h35,h4,h6,hh10,hh11,hh12,hh13]
             ·rcases lt_or_ge (((k-r+w+e)/2)) (64) with hh13|hh13
              ·rcases lt_or_ge (k+i) (64) with hh14|hh14
               ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh12,hh14]
               ·linarith only[bad,h10,h16,h19,h2,h27,h29,h3,h33,h4,h6,h9,hh13,hh14]
              ·rcases lt_or_ge (k+i) (65) with hh14|hh14
               ·rcases lt_or_ge ((r-e)/2) (32) with hh15|hh15
                ·linarith only[h1,h12,h16,h27,h3,h34,h4,h6,hh10,hh13,hh15]
                ·linarith only[bad,h10,h12,h16,h19,h2,h28,h3,h33,h4,h6,h9,hh13,hh14,hh15]
               ·rcases lt_or_ge ((g/32)) (4) with hh15|hh15
                ·linarith only[bad,h1,h13,h19,h29,h35,h4,h6,hh10,hh11,hh14,hh15]
                ·rcases lt_or_ge (e) (1) with hh16|hh16
                 ·linarith only[bad,h10,h13,h19,h2,h29,h3,h32,h33,h34,h9,hh15,hh16]
                 ·rcases lt_or_ge (k+i) (86) with hh17|hh17
                  ·rcases lt_or_ge ((k-r+w+e)/4) (43) with hh18|hh18
                   ·rcases lt_or_ge (k+i) (85) with hh19|hh19
                    ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,h9,hh15,hh19]
                    ·linarith only[bad,h10,h16,h19,h2,h20,h29,h3,h33,h4,h6,h9,hh18,hh19]
                   ·linarith only[h16,h2,h20,h3,h34,h6,h9,hh17,hh18]
                  ·rcases lt_or_ge ((r-e)/2) (43) with hh18|hh18
                   ·linarith only[h1,h12,h3,h34,h4,h6,hh10,hh17,hh18]
                   ·rcases lt_or_ge ((g/32)) (5) with hh19|hh19
                    ·linarith only[bad,h0,h12,h13,h19,h2,h29,h3,h35,h6,h9,hh18,hh19]
                    ·rcases lt_or_ge (r) (107) with hh20|hh20
                     ·linarith only[h10,h13,h3,h33,h34,h4,hh19,hh20]
                     ·rcases lt_or_ge (k+i) (107) with hh21|hh21
                      ·rcases lt_or_ge (((k-r+w+e)/2)) (106) with hh22|hh22
                       ·linarith only[bad,h10,h13,h16,h19,h2,h27,h29,h3,h32,h33,h6,h9,hh19,hh22]
                       ·linarith only[bad,h10,h16,h19,h2,h28,h3,h32,h33,h6,h9,hh20,hh21,hh22]
                      ·rcases lt_or_ge ((k-r+w+e)/4) (54) with hh22|hh22
                       ·linarith only[bad,h10,h16,h19,h2,h20,h29,h32,h33,h4,h6,h9,hh21,hh22]
                       ·rcases lt_or_ge (((k-r+w+e)/2)) (108) with hh23|hh23
                        ·linarith only[h20,h27,hh22,hh23]
                        ·rcases lt_or_ge (k+i) (108) with hh24|hh24
                         ·linarith only[h16,h2,h27,h3,h34,h6,h9,hh23,hh24]
                         ·rcases lt_or_ge ((r-e)/2) (54) with hh25|hh25
                          ·linarith only[h1,h12,h3,h34,h4,h6,hh10,hh24,hh25]
                          ·rcases lt_or_ge g (163) with hh26|hh26
                           ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh25,hh26]
                           ·rcases lt_or_ge ((g/32)) (6) with hh27|hh27
                            ·linarith only[h13,hh26,hh27]
                            ·rcases lt_or_ge ((r-e)/2) (64) with hh28|hh28
                             ·linarith only[h10,h12,h13,h3,h33,h34,h4,h6,hh27,hh28]
                             ·rcases lt_or_ge g (193) with hh29|hh29
                              ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh28,hh29]
                              ·rcases lt_or_ge ((g/32)) (7) with hh30|hh30
                               ·linarith only[h13,hh29,hh30]
                               ·rcases lt_or_ge w (299) with hh31|hh31
                                ·linarith only[bad,h0,h10,h13,h19,h2,h29,h3,h33,h6,h9,hh30,hh31]
                                ·rcases lt_or_ge ((k-r+w)/2) (149) with hh32|hh32
                                 ·linarith only[bad,h10,h16,h18,h19,h2,h29,h3,h33,h4,h6,h9,hh31,hh32]
                                 ·rcases lt_or_ge b (1) with hh33|hh33
                                  ·rcases lt_or_ge ((k-r+w+e)/4) (75) with hh34|hh34
                                   ·linarith only[h18,h20,hh16,hh32,hh34]
                                   ·rcases lt_or_ge (((k-r+w+e)/2)) (150) with hh35|hh35
                                    ·linarith only[h20,h27,hh34,hh35]
                                    ·rcases lt_or_ge (r) (150) with hh36|hh36
                                     ·linarith only[bad,h10,h16,h17,h28,h3,h33,h34,h4,h6,hh32,hh33,hh35,hh36]
                                     ·rcases lt_or_ge ((r-e)/2) (75) with hh37|hh37
                                      ·linarith only[h12,h6,hh36,hh37]
                                      ·rcases lt_or_ge g (227) with hh38|hh38
                                       ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,h9,hh37,hh38]
                                       ·rcases lt_or_ge ((g/32)) (8) with hh39|hh39
                                        ·linarith only[h13,hh38,hh39]
                                        ·rcases lt_or_ge (r) (171) with hh40|hh40
                                         ·linarith only[h10,h13,h3,h33,h34,h4,hh39,hh40]
                                         ·rcases lt_or_ge ((g/32)) (9) with hh41|hh41
                                          ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h35,h6,h9,hh40,hh41]
                                          ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h4,h6,h9,hh41]
                                  ·linarith only[bad,h10,h16,h17,h29,h3,h33,h34,h4,h6,h9,hh31,hh32,hh33]
            ·linarith only[bad,h10,h19,h2,h29,h33,h34,h4,h6,h9,hh11,hh9]
           ·rcases lt_or_ge (((k-r+w+e)/2)) (43) with hh12|hh12
            ·rcases lt_or_ge ((r-e)/2) (22) with hh13|hh13
             ·linarith only[bad,h10,h12,h13,h16,h19,h27,h29,h33,h4,h6,hh10,hh12,hh13,hh7,hh9]
             ·linarith only[bad,h10,h12,h16,h19,h2,h27,h29,h3,h32,h33,h6,hh10,hh12,hh13]
            ·rcases lt_or_ge (k+i) (44) with hh13|hh13
             ·linarith only[bad,h10,h16,h19,h2,h28,h3,h32,h33,h6,hh10,hh12,hh13,hh8]
             ·rcases lt_or_ge w (86) with hh14|hh14
              ·linarith only[bad,h0,h1,h10,h19,h29,h33,h34,h6,hh13,hh14,hh8]
              ·rcases lt_or_ge ((g/32)) (3) with hh15|hh15
               ·rcases lt_or_ge (v) (1) with hh16|hh16
                ·linarith only[bad,h1,h13,h19,h29,h35,h6,hh13,hh14,hh15,hh16,hh8]
                ·linarith only[bad,h10,h19,h2,h29,h33,h34,h4,h6,hh10,hh14,hh16]
               ·rcases lt_or_ge ((r-e)/2) (32) with hh16|hh16
                ·linarith only[h10,h12,h13,h3,h33,h34,h4,h6,hh15,hh16]
                ·rcases lt_or_ge g (97) with hh17|hh17
                 ·linarith only[bad,h0,h12,h19,h2,h29,h3,h35,h6,hh10,hh16,hh17]
                 ·rcases lt_or_ge ((g/32)) (4) with hh18|hh18
                  ·linarith only[h13,hh17,hh18]
                  ·rcases lt_or_ge (k+i) (86) with hh19|hh19
                   ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h4,h6,hh10,hh18,hh19]
                   ·rcases lt_or_ge w (171) with hh20|hh20
                    ·linarith only[bad,h0,h1,h10,h13,h19,h29,h33,h34,h6,hh18,hh19,hh20]
                    ·rcases lt_or_ge (((k-r+w+e)/2)) (86) with hh21|hh21
                     ·linarith only[bad,h10,h16,h19,h2,h27,h29,h3,h33,h4,h6,hh10,hh19,hh21]
                     ·rcases lt_or_ge g (129) with hh22|hh22
                      ·linarith only[bad,h1,h16,h19,h28,h3,h34,h35,h6,hh19,hh20,hh21,hh22]
                      ·rcases lt_or_ge ((g/32)) (5) with hh23|hh23
                       ·linarith only[h13,hh22,hh23]
                       ·rcases lt_or_ge (r) (107) with hh24|hh24
                        ·linarith only[h10,h13,h3,h33,h34,h4,hh23,hh24]
                        ·rcases lt_or_ge g (161) with hh25|hh25
                         ·linarith only[bad,h0,h19,h2,h29,h3,h35,h6,hh10,hh24,hh25]
                         ·rcases lt_or_ge ((g/32)) (6) with hh26|hh26
                          ·linarith only[h13,hh25,hh26]
                          ·rcases lt_or_ge (r) (128) with hh27|hh27
                           ·linarith only[h10,h13,h3,h33,h34,h4,hh26,hh27]
                           ·rcases lt_or_ge ((g/32)) (7) with hh28|hh28
                            ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h6,hh10,hh27,hh28]
                            ·linarith only[bad,h10,h13,h19,h2,h29,h3,h33,h34,h4,h6,hh10,hh28]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioVolume70

section ProofsTLongNarrow68
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68narrow0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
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
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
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
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long68narrow2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long68narrow3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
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
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·linarith only[bad,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem frllnarrow68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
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
private theorem long71reserve0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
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
private theorem long71reserve1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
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
 have bad : 0 ≤ -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem long71reserve2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long71reserve3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r+216*e-10*w-52*g+92*i+0*b-208*v+52*d+cash:=by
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
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((52)*k+(52)*r+(216)*e+(-10)*w+(-52)*g+(92)*i+(0)*b+(-208)*v+(52)*d+cash) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·linarith only[h18,h25,h26]
    ·linarith only[h25,h26]
    ·linarith only[h16,h26]
    ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h16,h18,h2,h20,h26,h3,h4,h5,h9]
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h11,h16,h18,h2,h21,h26,h3,h31,h4,hh5]
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·linarith only[h11,h18,h22,h26,h3,h4,h5,hh5,hh7]
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·linarith only[h18,h20,h22,h26,h3,h31,h5,hh8,hh9]
         ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h17,h2,h20,h25,h26,h31,h5,hh8,hh9]
        ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h15,h17,h19,h2,h25,h5,hh2,hh5,hh7,hh8]
      ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h11,h17,h19,h2,h21,h22,h25,h26,hh5]
   ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h15,h17,h2,h21,h22,h25,h3,h5,hh2]
  ·linarith only[h25,h31]
 ·linarith only[bad,pos,floor,h10,h20,h22,h18,h4,nv,ii,so,bn,h10,h18,h2,h20,h22,h25,h3,h4,h5,h9]
theorem frllreserve71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r-104*e-10*w-52*g+92*i+0*b-208*v+52*((2:ℤ)^l*D)+320*(if 0<g then e else 0)+cash:=by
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
  have pay:=long71reserve0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  linarith only[pay,pos,st.1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71reserve1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
 ·have pay:=long71reserve2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  linarith only[pay,pos,st.1]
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
 have pay:=long71reserve3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 linarith only[pay,pos,st.1]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongNarrow68
