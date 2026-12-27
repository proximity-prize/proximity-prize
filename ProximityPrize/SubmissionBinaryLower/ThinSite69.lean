import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false
set_option Elab.async false
section ProofsThinSite69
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
private theorem offNode69 (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 → n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=B6407ExteriorNative.locator_degree
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[extended_polynomial_order] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]

private theorem thin_bound69 {i r w g e q t m f c j b a y:ℤ}
    (it:0 ≤ i) (iu:i≤1) (et:0≤e) (eu:e≤1)
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (h7:(m+1)/2>q-m → q-m-i-a=2*(g-w))
    (h8:a+b=2*t+y) (h9:y=0∨y=1)
    (out:0<g → e=0 → 0<f → y=0)
    (far:w=2*g+a-r) (hg:g=8) (hr:8≤r) : w≤r+4+i:=by
  by_contra! bad
  have hc:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  have aux:0<f → e=0 → y=0:=fun fp e0=>out (by omega) e0 fp
  clear out
  by_cases hd:q≤(m+1)/2+b+i
  ·rw [max_eq_left (by omega)] at h6
   omega
  rw [max_eq_right (by omega)] at h6
  omega

structure Thin69 (i v k r e w g a:ℤ):Prop where
  node:0<g → i≤e
  width:g=8 → 8≤r → w≤r+4+i
private theorem thin_local69 {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (out:0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0)
    (st:AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Thin69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.cross_formula] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]

  have ii:=st.ii
  have iu:kind.lowAllowance≤1:=by cases kind <;> decide
  change Thin69 _ _ _ r _ w _ _
  constructor
  ·intro hg
   by_cases o:kind.isNode=1
   ·rw [p.originY1 o,if_pos hg];exact iu
   have hz:kind.lowAllowance=0:=by clear * - o;cases kind <;> simp_all[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   rw[hz];exact st.en
  intro hg hr
  by_cases u:w≤r+kind.lowAllowance
  ·omega
  have h:=far (by exact lt_of_not_ge u)
  change w=2*n.secondNumerator+n.leading-r at h
  have ep:=p.polar_exact
  unfold TerminalPointNumbers.halfPole at ep
  have pol:(n.effectivePole+1)/2>n.wronskianOrder-n.effectivePole →
      n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*(n.secondNumerator-w):=by
    unfold w;rw[sub_sub_cancel];exact ep
  exact thin_bound69 ii iu st.en st.eu p.second_factor p.wronskian sr p.middle_lower shift fee
    pol p.first_factor p.first_source_simple out h hg hr

theorem thin_at69 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame false j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Thin69 (squarePolarAllowance D x) (alphaThreeCredit D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply thin_local69 p (offNode69 data x m h p) fr.st
  have kn:=fr.st.k
  have cs:=fr.cases
  dsimp only at cs
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) → _
  intro z0
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases cs with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  ·omega
  ·exact u.resolve_left (not_le.mpr z0)
  ·omega
  ·exact u

end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsThinSite69

section ProofsTLocalF2Final70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2final72 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 96*k+35*r-17*e-61*w-18*g+192*i-26*b-161*v+18*D+14*(a-a%2)+18*(g-g%8)+19*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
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
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  have h25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(-17)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·rcases h25 with h25|h25|h25
       ·linarith only[bad,h0,h19,h20,h22,h24,h25,h6,h9,hh0,hh1]
       ·linarith only[bad,h0,h11,h19,h2,h24,h25,h6,h8,h9,hh0,hh1,hh2]
       ·linarith only[bad,h0,h11,h19,h2,h20,h24,h25,h3,h9,hh0,hh1,hh2]
      ·linarith only[bad,h0,h18,h19,h2,h22,h24,h6,h9,hh0,hh1]
     ·linarith only[bad,h0,h11,h19,h2,h24,h3,h8,h9,hh0,hh1,hh2]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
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
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases lt_or_ge (u/2) (1) with hh3|hh3
     ·linarith only[bad,h0,h11,h17,h19,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh3]
     ·linarith only[bad,h0,h17,h18,h2,h20,h22,h24,h27,h3,h5,h9,hh0,hh1,hh3]
    ·rcases lt_or_ge (a/2) (2) with hh3|hh3
     ·rcases lt_or_ge k (4) with hh4|hh4
      ·rcases lt_or_ge (a/2) (1) with hh5|hh5
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·rcases lt_or_ge (u/2) (1) with hh8|hh8
          ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h21,h27,h3,h5,h9,hh0,hh1,hh8]
          ·linarith only[bad,h17,h18,h2,h20,h21,h22,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh6,hh7]
        ·linarith only[bad,h0,h15,h17,h18,h2,h22,h24,h27,h3,h5,h9,hh1,hh4,hh5,hh6]
       ·linarith only[bad,h0,h2,h20,h21,h24,h3,h5,h9,hh1,hh4,hh5]
      ·rcases lt_or_ge v (1) with hh5|hh5
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h1,h13,h15,h20,h24,h27,h5,hh1,hh3,hh4,hh5,hh6]
        ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh0,hh6]
       ·linarith only[bad,h0,h15,h2,h20,h21,h24,h27,h5,h9,hh0,hh1,hh5]
     ·rcases lt_or_ge w (9) with hh4|hh4
      ·linarith only[bad,h0,h2,h20,h24,h28,h3,h5,h9,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·linarith only[bad,h0,h13,h15,h2,h20,h27,h28,h3,h5,h9,hh1,hh4,hh5]
       ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh3,hh5]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h2,h24,h29,h3,h5,h8,h9,hh0,hh1]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((96)*k+(35)*r+(2)*e+(-61)*w+(-18)*g+(192)*i+(-26)*b+(-161)*v+(18)*(1*D)+(14)*(2*(a/2))+(18)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h1,h10,h12,h20,h24,h27,hh0,hh1,hh2,hh3,hh6,hh8]
           ·linarith only[h12,h21,h24,h27,h6,hh3,hh8]
          ·linarith only[h12,h26,h6,hh3,hh5,hh7,hh8]
         ·linarith only[h10,h12,h24,h26,h6,hh3,hh5,hh7]
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge w (7) with hh8|hh8
          ·linarith only[bad,h12,h13,h20,h4,h9,hh0,hh1,hh2,hh3,hh5,hh6,hh7,hh8]
          ·linarith only[h12,h13,h26,h3,h4,h6,hh3,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
     ·rcases lt_or_ge w (4) with hh4|hh4
      ·linarith only[bad,h0,h10,h2,h20,h21,h24,h3,h5,h9,hh0,hh1,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh4,hh5]
       ·rcases lt_or_ge u (3) with hh6|hh6
        ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge w (5) with hh7|hh7
         ·linarith only[bad,h0,h10,h12,h17,h2,h20,h22,h24,h5,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge k (3) with hh8|hh8
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[bad,h12,h13,h2,h20,h3,h5,h9,hh0,hh1,hh3,hh7,hh8,hh9]
           ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh8,hh9]
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh1,hh8,hh9]
           ·rcases lt_or_ge w (6) with hh10|hh10
            ·linarith only[bad,h0,h10,h12,h17,h18,h2,h20,h22,h24,h5,h9,hh0,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·rcases lt_or_ge (a/2) (1) with hh12|hh12
              ·linarith only[h12,h13,h15,h24,h5,hh10,hh11,hh12,hh3]
              ·rcases lt_or_ge (u/2) (3) with hh13|hh13
               ·linarith only[bad,h0,h11,h12,h15,h17,h19,h2,h20,h24,h3,h5,h9,hh1,hh12,hh13,hh3]
               ·linarith only[bad,h0,h12,h13,h17,h18,h2,h22,h25,h26,h5,h9,hh1,hh11,hh12,hh13,hh3]
             ·rcases lt_or_ge (g/8) (1) with hh14|hh14
              ·linarith only[h13,h14,hh11,hh14]
              ·rcases lt_or_ge g (11) with hh15|hh15
               ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh15]
               ·rcases lt_or_ge r (8) with hh16|hh16
                ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh15,hh16]
                ·rcases lt_or_ge k (8) with hh18|hh18
                 ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh14,hh16,hh18]
                 ·rcases lt_or_ge (u/2) (8) with hh20|hh20
                  ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h5,h9,hh0,hh14,hh18,hh20]
                  ·rcases lt_or_ge w (17) with hh21|hh21
                   ·linarith only[bad,h0,h10,h17,h18,h2,h22,h24,h25,h5,h9,hh0,hh14,hh16,hh20,hh21]
                   ·rcases lt_or_ge r (9) with hh22|hh22
                    ·linarith only[bad,h1,h10,h20,h24,h25,h3,h5,hh0,hh14,hh18,hh21,hh22]
                    ·rcases lt_or_ge u (17) with hh23|hh23
                     ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h5,h9,hh0,hh14,hh20,hh21,hh23]
                     ·rcases lt_or_ge (g/4) (4) with hh24|hh24
                      ·linarith only[bad,h0,h13,h15,h17,h2,h20,h22,h24,h3,h5,h9,hh14,hh22,hh23,hh24]
                      ·rcases lt_or_ge (g/8) (2) with hh25|hh25
                       ·linarith only[h13,h14,hh24,hh25]
                       ·rcases lt_or_ge ((r-e)/2) (8) with hh26|hh26
                        ·linarith only[bad,h0,h10,h12,h2,h20,h24,h26,h3,h6,h9,hh0,hh25,hh26]
                        ·linarith only[bad,h0,h12,h14,h2,h20,h25,h3,h5,h9,hh0,hh26]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70

section ProofsTZ5Plain67
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
theorem z5_plain67 (ft:Frame 5 0 i b v k r e w g a z u n D)
  (tw:(e+u)%4≤1) (hc:c=g-g%64)
  (yl:-((e+u)%2)≤y) (rise:g=32 → 34≤e+u → 48≤y+e+u) :
  0≤ 5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h7 : 0≤ r := by clear * - rn;omega
  have h8 : 0≤ k+i := by clear * - ki;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h17 : 0≤ (k-r+w)-2*((k-r+w)/2) ∧ 0≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h19 : 0≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g ∧ 0≤ -(g) := by omega
  have h23 : 0≤ r+i-w := by omega
  have h25 : 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have h27 : 0≤ D+(k-r+w) ∨ 0≤ D-(k-r+w) := by omega
  have h28 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h29 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh2|hh2
  ·linarith only[h21,h22,hh2]
  ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((k-r+w)/2) (0) with hh6|hh6
      ·linarith only[bad,h0,h11,h15,h17,h20,h22,h25,h27,h28,h29,h8,hh2,hh6]
      ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh7|hh7
       ·linarith only[h17,h28,h5,hh6,hh7]
       ·rcases lt_or_ge k (1) with hh8|hh8
        ·linarith only[bad,h11,h15,h2,h20,h22,h23,h25,h27,h29,h9,hh2,hh7,hh8]
        ·linarith only[bad,h0,h11,h18,h20,h22,h23,h25,h28,h29,hh2,hh8]
     ·linarith only[h12,h25,h6,hh3]
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge y (0) with hh6|hh6
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge w (-1) with hh8|hh8
        ·linarith only[bad,h0,h11,h18,h20,h22,h25,h28,h29,h7,h8,hh2,hh8]
        ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh9|hh9
         ·linarith only[h12,h15,h19,h8,hh3,hh7,hh8,hh9]
         ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh10|hh10
          ·linarith only[h19,h28,hh10,hh9]
          ·linarith only[bad,h0,h11,h15,h2,h20,h22,h25,h27,h29,h9,hh10,hh2,hh6]
       ·linarith only[bad,h11,h15,h20,h22,h25,h27,h28,h29,h8,hh2,hh7]
      ·linarith only[bad,h0,h11,h15,h20,h22,h25,h27,h8,hh2,hh6]
     ·linarith only[h12,h25,h6,hh3]
   ·linarith only[bad,h0,h12,h18,h2,h20,h22,h23,h28,h29,h4,h5,h9,hh2,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h24 : 0≤ r-g := by omega
  have h28 : 0≤ 2*r+i-w := by omega
  have h29 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh0|hh0
  ·linarith only[h21,h22,hh0]
  ·linarith only[bad,h0,h18,h2,h20,h22,h24,h28,h29,h30,h4,h6,h9,hh0]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0≤ r-e := by clear * - rn er en eu;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h24 : 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have h26 : 0≤ -v ∨ 0≤ r-2 := by omega
  have h28 : 0≤ r+i-g+D := by omega
  have h29 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge w (2) with hh4|hh4
   ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
    ·rcases lt_or_ge k (1) with hh7|hh7
     ·rcases lt_or_ge ((k-r+w+e)/2) (0) with hh9|hh9
      ·linarith only[h15,h24,h29,h5,hh9]
      ·rcases lt_or_ge i (1) with hh10|hh10
       ·linarith only[bad,h11,h15,h2,h20,h28,h3,h30,h9,hh1,hh10,hh7,hh9]
       ·linarith only[bad,h11,h15,h2,h20,h28,h30,h4,h9,hh1,hh10,hh4,hh9]
     ·rcases h26 with h26|h26
      ·linarith only[bad,h0,h12,h20,h24,h26,h28,h29,h30,h6,hh1,hh5,hh7]
      ·linarith only[h12,h26,h6,hh5]
    ·linarith only[bad,h0,h12,h2,h20,h24,h28,h29,h30,h4,h6,h9,hh1,hh5]
   ·linarith only[bad,h2,h20,h24,h28,h29,h3,h30,h4,h6,h9,hh1,hh4]
 ·have h0 : 0≤ i := by clear * - ii;omega
  have h2 : 0≤ b := by clear * - bn;omega
  have h3 : 0≤ v := by clear * - vn;omega
  have h4 : 0≤ 1-i-v := by clear * - iv;omega
  have h5 : 0≤ e := by clear * - en;omega
  have h6 : 0≤ 1-e := by clear * - eu;omega
  have h9 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0≤ a := by clear * - an;omega
  have h12 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0≤ g-32*(g/32) ∧ 0≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h15 : 0≤ (k-r+w)-k+r-w ∧ 0≤ -((k-r+w)-k+r-w) := by omega
  have h16 : 0≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h17 : 0≤ (k-r+w)-2*((k-r+w)/2) ∧ 0≤ 1-(k-r+w)+2*((k-r+w)/2) := by omega
  have h18 : 0≤ D+1 := by clear * - lo;omega
  have h19 : 0≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h20 : 0≤ c-64*(g/64) ∧ 0≤ -(c-64*(g/64)) := by omega
  have h21 : 0≤ g-64*(g/64) ∧ 0≤ 63+64*(g/64)-g := by omega
  have h22 : 0≤ g-32 := by omega
  have h23 : 0≤ -v ∨ 0≤ e-1 := by omega
  have h24 : 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have h25 : 0≤ 2*r+i-4*v-w := by omega
  have h26 : 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by omega
  have h28 : 0≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by omega
  have h29 : 0≤ y+(k-r+w)+e-2*((k-r+w+e)/2) := by omega
  have h30 : 0≤ g-64 ∨ 0≤ 33-e-(k-r+w) ∨ 0≤ y+(k-r+w)+e-48 := by omega
  by_contra! bad64
  have bad : 0≤ -1-(5*k+5*r-2*e-3*w-3*g+12*i-12*v+3*D+1*c+2*y) := by clear * - bad64;omega
  rcases lt_or_ge (g/64) (0) with hh1|hh1
  ·linarith only[h21,h22,hh1]
  ·rcases lt_or_ge ((k-r+w+e)/2) (18) with hh2|hh2
   ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h28,h29,h3,h5,h9,hh1,hh2]
   ·rcases lt_or_ge (k-r+w) (36) with hh3|hh3
    ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h29,h3,h6,h9,hh1,hh2,hh3]
    ·rcases lt_or_ge ((k-r+w)/2) (18) with hh4|hh4
     ·linarith only[h17,hh3,hh4]
     ·rcases lt_or_ge (k-r+w) (37) with hh6|hh6
      ·linarith only[bad,h0,h10,h15,h16,h2,h20,h22,h24,h28,h29,h3,h6,h9,hh1,hh4,hh6]
      ·rcases h23 with h23|h23
       ·rcases h30 with h30|h30|h30
        ·rcases lt_or_ge (g/64) (1) with hh12|hh12
         ·linarith only[h21,h30,hh12]
         ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh12]
        ·linarith only[h30,h5,hh6]
        ·rcases lt_or_ge (k-r+w) (42) with hh10|hh10
         ·linarith only[bad,h0,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh10]
         ·rcases lt_or_ge ((k-r+w)/2) (24) with hh11|hh11
          ·rcases lt_or_ge ((k-r+w)/2) (21) with hh12|hh12
           ·linarith only[h17,hh10,hh12]
           ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh13|hh13
            ·linarith only[h19,h5,hh10,hh13]
            ·rcases lt_or_ge ((k-r+w+e)/2) (22) with hh14|hh14
             ·linarith only[h19,h28,hh13,hh14]
             ·rcases lt_or_ge r (22) with hh16|hh16
              ·linarith only[bad,h10,h15,h16,h20,h22,h24,h25,h3,h30,h6,hh1,hh12,hh16]
              ·rcases lt_or_ge ((r-e)/2) (11) with hh17|hh17
               ·linarith only[h12,h6,hh16,hh17]
               ·rcases lt_or_ge (g/32) (2) with hh18|hh18
                ·linarith only[bad,h0,h12,h13,h15,h18,h2,h20,h23,h26,h28,h30,h9,hh1,hh14,hh17,hh18]
                ·linarith only[bad,h0,h10,h13,h15,h17,h18,h2,h20,h21,h24,h28,h29,h3,h6,h9,hh11,hh18]
          ·rcases lt_or_ge (g/32) (2) with hh13|hh13
           ·linarith only[bad,h0,h13,h15,h16,h20,h25,h26,h30,h6,hh1,hh11,hh13]
           ·rcases lt_or_ge (g/64) (1) with hh16|hh16
            ·linarith only[h13,h21,hh13,hh16]
            ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh16]
       ·rcases h30 with h30|h30|h30
        ·rcases lt_or_ge (g/64) (1) with hh13|hh13
         ·linarith only[h21,h30,hh13]
         ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh13]
        ·linarith only[h23,h30,hh6]
        ·rcases lt_or_ge k (22) with hh10|hh10
         ·rcases lt_or_ge i (1) with hh11|hh11
          ·linarith only[bad,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh10,hh11]
          ·rcases lt_or_ge (k-r+w) (42) with hh12|hh12
           ·linarith only[bad,h10,h15,h18,h2,h20,h22,h24,h3,h30,h6,h9,hh1,hh11,hh12]
           ·rcases lt_or_ge ((k-r+w)/2) (21) with hh13|hh13
            ·linarith only[h17,hh12,hh13]
            ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh14|hh14
             ·linarith only[h19,h23,hh12,hh14]
             ·rcases lt_or_ge ((k-r+w+e)/2) (22) with hh15|hh15
              ·linarith only[h19,h28,hh14,hh15]
              ·rcases lt_or_ge k (21) with hh16|hh16
               ·linarith only[h15,h2,h25,h28,h3,h4,h6,h9,hh15,hh16]
               ·rcases lt_or_ge r (22) with hh17|hh17
                ·linarith only[bad,h10,h15,h18,h20,h24,h25,h3,h30,h6,hh1,hh11,hh16,hh17]
                ·rcases lt_or_ge ((r-e)/2) (11) with hh18|hh18
                 ·linarith only[h12,h6,hh17,hh18]
                 ·rcases lt_or_ge (g/32) (2) with hh19|hh19
                  ·linarith only[bad,h12,h13,h15,h18,h2,h20,h23,h3,h30,h4,h9,hh1,hh10,hh18,hh19]
                  ·linarith only[bad,h10,h13,h15,h16,h2,h20,h21,h24,h3,h30,h4,h6,h9,hh10,hh13,hh19]
         ·rcases lt_or_ge r (22) with hh11|hh11
          ·linarith only[bad,h10,h15,h18,h20,h22,h24,h25,h3,h30,h6,hh1,hh10,hh11]
          ·rcases lt_or_ge ((r-e)/2) (11) with hh12|hh12
           ·linarith only[h12,h6,hh11,hh12]
           ·rcases lt_or_ge ((k-r+w)/2) (21) with hh13|hh13
            ·linarith only[bad,h0,h10,h12,h15,h17,h18,h2,h20,h24,h30,h6,h9,hh1,hh10,hh12,hh13]
            ·rcases lt_or_ge (k-r+w) (43) with hh14|hh14
             ·linarith only[bad,h0,h10,h12,h15,h16,h2,h20,h24,h30,h6,h9,hh1,hh10,hh12,hh13,hh14]
             ·rcases lt_or_ge g (34) with hh16|hh16
              ·rcases lt_or_ge (g/32) (2) with hh17|hh17
               ·rcases h27 with h27|h27
                ·linarith only[bad,h0,h12,h13,h15,h18,h2,h20,h23,h26,h27,h30,h9,hh1,hh12,hh17]
                ·linarith only[bad,h0,h12,h13,h15,h18,h20,h23,h24,h25,h27,h30,hh1,hh12,hh14,hh17]
               ·linarith only[h13,hh16,hh17]
              ·rcases lt_or_ge (g/32) (2) with hh17|hh17
               ·linarith only[h13,hh16,hh17]
               ·rcases lt_or_ge (g/64) (1) with hh21|hh21
                ·linarith only[h13,h21,hh17,hh21]
                ·linarith only[bad,h0,h10,h18,h2,h20,h21,h24,h25,h26,h28,h29,h6,h9,hh21]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67

section ProofsTLocalF2Short70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2short70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 8*k+2*r-4*w-2*g+16*i-4*b-16*v+2*D+1*(a-a%2)+1*(g-g%8):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 1*D+k-r+w ∨ 0 ≤ 1*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases h22 with h22|h22
    ·rcases h24 with h24|h24
     ·linarith only[bad,h0,h1,h19,h20,h22,h24,h7,h9,hh0,hh1]
     ·linarith only[bad,h0,h1,h19,h22,h24,h8,h9,hh0,hh1]
    ·linarith only[bad,h0,h18,h19,h22,h9,hh0,hh1]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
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
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases h25 with h25|h25
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·linarith only[h10,h15,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases h23 with h23|h23
     ·rcases h27 with h27|h27
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge w (4) with hh6|hh6
        ·linarith only[bad,h0,h20,h21,h25,h9,hh1,hh2,hh6]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh1,hh2,hh5,hh6,hh7]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h25,h3,h9,hh1,hh2,hh5,hh7]
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge r (6) with hh8|hh8
         ·linarith only[bad,h1,h17,h18,h22,h23,h24,h27,hh1,hh2,hh5,hh6,hh8]
         ·rcases lt_or_ge g (6) with hh9|hh9
          ·linarith only[bad,h0,h20,h9,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge (u/2) (2) with hh11|hh11
            ·linarith only[bad,h0,h11,h13,h14,h17,h19,h2,h20,h25,h3,h9,hh1,hh10,hh11]
            ·linarith only[bad,h0,h1,h14,h17,h18,h22,h23,h25,h27,h9,hh1,hh11]
        ·linarith only[bad,h0,h25,h27,h9,hh1,hh2,hh6]
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h20,h21,h25,h9,hh1,hh2,hh5]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh1,hh2,hh5,hh6,hh7]
         ·linarith only[bad,h0,h11,h17,h19,h2,h20,h25,h3,h9,hh1,hh2,hh6,hh7]
        ·rcases lt_or_ge k (3) with hh8|hh8
         ·linarith only[bad,h17,h18,h2,h20,h21,h22,h24,h3,h9,hh1,hh2,hh6,hh8]
         ·rcases lt_or_ge w (6) with hh9|hh9
          ·linarith only[bad,h0,h1,h20,h23,h24,hh1,hh2,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·rcases lt_or_ge (a/2) (1) with hh11|hh11
            ·linarith only[h13,h15,h24,h27,hh10,hh11,hh9]
            ·linarith only[bad,h0,h20,h24,h9,hh11,hh2]
           ·rcases lt_or_ge (g/8) (1) with hh11|hh11
            ·linarith only[h13,h14,hh10,hh11]
            ·linarith only[bad,h0,h20,h24,h9,hh1,hh11]
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (g/8) (1) with hh6|hh6
       ·rcases lt_or_ge (g/4) (2) with hh7|hh7
        ·linarith only[bad,h0,h12,h13,h20,h23,h9,hh1,hh2,hh4,hh7]
        ·linarith only[h13,h14,hh6,hh7]
       ·linarith only[bad,h0,h20,h24,h9,hh1,hh6]
  ·linarith only[bad,h0,h10,h14,h15,h20,h21,h25,h9]
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·linarith only[bad,h0,h29,h9,hh0,hh1]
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
  have bad : 0 ≤ -1-((8)*k+(2)*r+(-4)*w+(-2)*g+(16)*i+(-4)*b+(-16)*v+(2)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge u (5) with hh5|hh5
       ·linarith only[bad,h10,h11,h12,h17,h18,h2,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·rcases lt_or_ge w (6) with hh7|hh7
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h17,h20,h22,h24,h27,hh0,hh1,hh2,hh5,hh7]
          ·linarith only[h12,h21,h24,h27,h6,hh3,hh7]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h12,h13,h26,h6,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h13,h20,h9,hh0,hh1,hh2,hh6,hh8]
        ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh6]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·rcases lt_or_ge w (4) with hh5|hh5
       ·linarith only[bad,h0,h10,h20,h21,h24,h9,hh0,hh1,hh5]
       ·rcases lt_or_ge g (5) with hh6|hh6
        ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh0,hh1,hh4,hh5,hh6]
        ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh1,hh4,hh6]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·linarith only[bad,h12,h13,h17,h2,h20,h22,h3,h5,h9,hh0,hh1,hh3,hh5,hh6,hh7]
         ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h9,hh0,hh6,hh7]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h10,h12,h20,h23,h24,h5,hh0,hh1,hh3,hh6,hh8]
          ·rcases lt_or_ge g (6) with hh9|hh9
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·rcases lt_or_ge (a/2) (1) with hh11|hh11
             ·linarith only[h12,h13,h15,h24,h5,hh10,hh11,hh3,hh8]
             ·linarith only[bad,h0,h12,h13,h20,h5,h9,hh1,hh10,hh11,hh3]
            ·linarith only[h13,hh10,hh9]
           ·rcases lt_or_ge (g/4) (2) with hh10|hh10
            ·linarith only[h13,hh10,hh9]
            ·rcases lt_or_ge (g/8) (1) with hh11|hh11
             ·linarith only[h13,h14,hh10,hh11]
             ·rcases lt_or_ge g (11) with hh12|hh12
              ·linarith only[bad,h0,h10,h20,h24,h25,h3,h9,hh0,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge w (16) with hh14|hh14
                ·linarith only[bad,h0,h10,h13,h20,h24,h9,hh0,hh11,hh13,hh14]
                ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                 ·rcases lt_or_ge g (13) with hh17|hh17
                  ·linarith only[bad,h0,h11,h17,h19,h2,h20,h3,h9,hh0,hh11,hh14,hh16,hh17]
                  ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh11,hh16,hh17]
                 ·rcases lt_or_ge r (9) with hh17|hh17
                  ·linarith only[bad,h0,h1,h10,h17,h18,h22,h24,h25,h3,h9,hh0,hh11,hh16,hh17]
                  ·rcases lt_or_ge k (9) with hh18|hh18
                   ·linarith only[bad,h10,h17,h18,h2,h20,h22,h24,h3,h9,hh0,hh11,hh16,hh17,hh18]
                   ·rcases lt_or_ge w (18) with hh19|hh19
                    ·linarith only[bad,h0,h1,h10,h20,h23,h24,hh0,hh11,hh17,hh18,hh19]
                    ·rcases lt_or_ge (g/4) (4) with hh20|hh20
                     ·linarith only[bad,h0,h13,h15,h20,h24,h26,h5,h9,hh11,hh19,hh20]
                     ·rcases lt_or_ge (g/8) (2) with hh21|hh21
                      ·linarith only[h13,h14,hh20,hh21]
                      ·rcases lt_or_ge g (23) with hh22|hh22
                       ·linarith only[bad,h0,h10,h20,h24,h25,h3,h9,hh0,hh21,hh22]
                       ·rcases lt_or_ge (g/4) (6) with hh23|hh23
                        ·linarith only[h13,hh22,hh23]
                        ·rcases lt_or_ge (u/2) (16) with hh24|hh24
                         ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h9,hh0,hh23,hh24]
                         ·linarith only[bad,h0,h1,h10,h14,h17,h18,h20,h22,h24,h25,h3,h9,hh0,hh24]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h12,h13,h20,h23,h9,hh0,hh1,hh3,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge g (11) with hh10|hh10
            ·linarith only[bad,h0,h10,h20,h23,h24,h26,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge (g/4) (3) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge w (16) with hh12|hh12
              ·linarith only[bad,h0,h10,h13,h20,h24,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge i (1) with hh13|hh13
               ·rcases lt_or_ge g (13) with hh14|hh14
                ·rcases lt_or_ge ((r-e)/2) (4) with hh15|hh15
                 ·linarith only[h10,h12,h24,h26,h6,hh12,hh13,hh15]
                 ·linarith only[bad,h0,h12,h20,h23,h9,hh0,hh14,hh15,hh9]
                ·rcases lt_or_ge (g/4) (4) with hh15|hh15
                 ·linarith only[h13,hh14,hh15]
                 ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                  ·linarith only[h13,h14,hh15,hh16]
                  ·rcases lt_or_ge g (23) with hh17|hh17
                   ·linarith only[bad,h0,h10,h20,h23,h24,h26,h9,hh0,hh16,hh17]
                   ·rcases lt_or_ge (g/4) (6) with hh18|hh18
                    ·linarith only[h13,hh17,hh18]
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh19|hh19
                     ·linarith only[h10,h12,h13,h24,h26,h6,hh13,hh18,hh19]
                     ·linarith only[bad,h0,h10,h12,h14,h20,h23,h24,h26,h9,hh0,hh19]
               ·linarith only[bad,h10,h14,h20,h24,h25,h3,h9,hh0,hh13,hh9]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70

section ProofsTLocalF2Wide70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2wide70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 58*k+14*r-6*e-34*w-8*g+116*i-24*b-88*v+8*D+7*(a-a%2)+8*(g-g%8):=by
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
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·linarith only[h11,h6,h7,hh2]
    ·rcases h25 with h25|h25|h25
     ·linarith only[bad,h0,h1,h11,h18,h19,h20,h25,h6,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h1,h11,h18,h19,h25,h6,h8,h9,hh0,hh1,hh2]
     ·linarith only[bad,h0,h11,h19,h2,h20,h25,h3,h8,h9,hh0,hh1,hh2]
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
  have h28 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h27 with h27|h27
    ·rcases h25 with h25|h25
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·linarith only[h12,h21,h24,h6,hh4]
      ·rcases lt_or_ge (u/2) (1) with hh6|hh6
       ·linarith only[bad,h0,h11,h12,h17,h19,h2,h20,h25,h3,h6,h9,hh0,hh1,hh4,hh6]
       ·rcases lt_or_ge r (5) with hh7|hh7
        ·linarith only[bad,h0,h12,h17,h18,h2,h22,h25,h27,h3,h9,hh0,hh1,hh4,hh6,hh7]
        ·rcases lt_or_ge (g/4) (2) with hh8|hh8
         ·linarith only[bad,h0,h13,h17,h18,h2,h22,h27,h3,h6,h9,hh0,hh1,hh6,hh7,hh8]
         ·linarith only[bad,h0,h13,h14,h2,h20,h25,h27,h3,h6,h9,hh0,hh8]
     ·linarith only[bad,h0,h2,h20,h21,h25,h27,h3,h6,h9,hh0,hh1]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·linarith only[h12,h21,h24,h6,hh3]
     ·rcases lt_or_ge (u/2) (1) with hh5|hh5
      ·linarith only[bad,h0,h10,h11,h12,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh1,hh3,hh5]
      ·rcases lt_or_ge w (5) with hh6|hh6
       ·linarith only[bad,h0,h12,h17,h18,h2,h21,h22,h24,h3,h9,hh0,hh1,hh3,hh5,hh6]
       ·rcases lt_or_ge k (3) with hh7|hh7
        ·linarith only[bad,h12,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh6,hh7]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·rcases lt_or_ge (u/2) (2) with hh9|hh9
          ·rcases lt_or_ge (g/4) (2) with hh10|hh10
           ·linarith only[h11,h13,h15,h17,h19,h27,hh10,hh6,hh7,hh8,hh9]
           ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h27,h3,h6,h9,hh0,hh10,hh9]
          ·rcases lt_or_ge r (5) with hh10|hh10
           ·linarith only[bad,h0,h1,h12,h15,h17,h18,h22,h24,h27,h9,hh1,hh10,hh3,hh7,hh8,hh9]
           ·rcases lt_or_ge w (6) with hh12|hh12
            ·linarith only[bad,h0,h1,h17,h18,h19,h22,h24,h6,h9,hh0,hh1,hh10,hh12,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh13|hh13
             ·linarith only[h13,h15,h27,hh10,hh12,hh13,hh8]
             ·rcases lt_or_ge ((r-e)/2) (4) with hh14|hh14
              ·linarith only[h12,h13,h24,h6,hh13,hh14]
              ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h27,h3,h5,h9,hh0,hh14]
         ·rcases lt_or_ge w (7) with hh9|hh9
          ·linarith only[bad,h0,h12,h2,h20,h24,h3,h9,hh1,hh3,hh8,hh9]
          ·rcases lt_or_ge k (4) with hh10|hh10
           ·linarith only[bad,h12,h2,h20,h24,h3,h9,hh1,hh10,hh3,hh8,hh9]
           ·rcases lt_or_ge w (8) with hh11|hh11
            ·linarith only[bad,h0,h1,h12,h20,h24,h9,hh1,hh10,hh11,hh3,hh8]
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge (g/4) (2) with hh13|hh13
              ·linarith only[h13,h15,h24,h27,hh11,hh12,hh13]
              ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh13,hh8]
             ·rcases lt_or_ge (g/4) (2) with hh13|hh13
              ·linarith only[bad,h0,h12,h13,h15,h2,h20,h27,h28,h3,h9,hh1,hh12,hh13,hh3]
              ·linarith only[bad,h0,h13,h14,h15,h2,h20,h24,h27,h3,h6,h9,hh12,hh13]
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
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh2|hh2
   ·linarith only[h14,h21,hh2]
   ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
    ·linarith only[h12,h6,h7,hh3]
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·linarith only[bad,h0,h12,h2,h29,h3,h9,hh0,hh2,hh3,hh4]
     ·linarith only[bad,h0,h2,h24,h29,h3,h6,h9,hh0,hh2,hh4]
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
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((58)*k+(14)*r+(-6)*e+(-34)*w+(-8)*g+(116)*i+(-24)*b+(-88)*v+(8)*(1*D)+(7)*(2*(a/2))+(8)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (3) with hh6|hh6
        ·linarith only[h10,h17,h19,h2,h21,h22,h24,h3,h9,hh4,hh5,hh6]
        ·rcases lt_or_ge g (5) with hh7|hh7
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·rcases h27 with h27|h27
           ·linarith only[bad,h0,h1,h10,h20,h24,h27,h6,hh0,hh1,hh2,hh6,hh8]
           ·linarith only[h12,h21,h24,h27,h6,hh3,hh8]
          ·linarith only[h12,h26,h6,hh3,hh5,hh7,hh8]
         ·linarith only[h10,h12,h24,h26,h6,hh3,hh5,hh7]
       ·rcases lt_or_ge k (2) with hh6|hh6
        ·linarith only[h17,h19,h2,h22,h3,h4,h9,hh2,hh4,hh6]
        ·rcases lt_or_ge (g/4) (2) with hh7|hh7
         ·rcases lt_or_ge w (7) with hh8|hh8
          ·linarith only[bad,h13,h20,h3,h6,h9,hh0,hh1,hh2,hh5,hh6,hh7,hh8]
          ·linarith only[h12,h13,h26,h3,h4,h6,hh3,hh7,hh8]
         ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh7]
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·linarith only[bad,h0,h10,h11,h12,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge u (3) with hh5|hh5
       ·linarith only[bad,h0,h10,h11,h12,h17,h18,h2,h24,h3,h6,h9,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge w (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h17,h20,h22,h24,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge k (3) with hh7|hh7
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h12,h13,h2,h20,h3,h5,h9,hh0,hh1,hh3,hh6,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h6,h9,hh0,hh7,hh8]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·rcases lt_or_ge v (1) with hh9|hh9
           ·linarith only[bad,h0,h1,h10,h12,h20,h24,h5,hh0,hh1,hh3,hh7,hh8,hh9]
           ·linarith only[bad,h0,h10,h12,h2,h20,h24,h25,h9,hh0,hh1,hh3,hh8,hh9]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·rcases lt_or_ge (a/2) (1) with hh10|hh10
            ·linarith only[h12,h13,h15,h24,h5,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge w (7) with hh11|hh11
             ·linarith only[bad,h0,h12,h15,h2,h20,h24,h3,h5,h9,hh1,hh10,hh11,hh3]
             ·linarith only[bad,h0,h13,h15,h2,h20,h24,h26,h3,h5,h9,hh1,hh11,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge r (7) with hh11|hh11
             ·linarith only[bad,h0,h10,h2,h20,h24,h26,h3,h9,hh0,hh10,hh11]
             ·rcases lt_or_ge g (11) with hh12|hh12
              ·linarith only[bad,h0,h2,h20,h26,h3,h6,h9,hh0,hh10,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge k (8) with hh14|hh14
                ·linarith only[bad,h10,h13,h2,h20,h24,h25,h3,h6,h9,hh0,hh10,hh13,hh14]
                ·rcases lt_or_ge r (8) with hh15|hh15
                 ·linarith only[bad,h1,h10,h13,h20,h24,h25,h26,h3,hh0,hh10,hh13,hh14,hh15]
                 ·rcases lt_or_ge (u/2) (8) with hh16|hh16
                  ·rcases lt_or_ge e (1) with hh17|hh17
                   ·linarith only[bad,h0,h10,h11,h17,h19,h2,h20,h24,h3,h9,hh0,hh10,hh14,hh16,hh17]
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh18|hh18
                    ·linarith only[h12,h6,hh15,hh18]
                    ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                     ·linarith only[bad,h0,h11,h12,h13,h17,h19,h2,h20,h3,h9,hh0,hh10,hh16,hh17,hh18,hh19]
                     ·linarith only[bad,h0,h10,h11,h13,h14,h17,h19,h2,h20,h24,h3,h6,h9,hh0,hh16,hh19]
                  ·rcases lt_or_ge w (17) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh18|hh18
                    ·linarith only[h12,h6,hh15,hh18]
                    ·linarith only[bad,h0,h10,h12,h17,h18,h2,h22,h24,h3,h9,hh0,hh10,hh15,hh16,hh17,hh18]
                   ·rcases lt_or_ge r (9) with hh18|hh18
                    ·linarith only[bad,h1,h10,h20,h24,h25,h3,h6,hh0,hh10,hh14,hh17,hh18]
                    ·rcases lt_or_ge u (17) with hh19|hh19
                     ·linarith only[bad,h0,h10,h11,h17,h18,h2,h24,h3,h6,h9,hh0,hh10,hh16,hh17,hh19]
                     ·rcases lt_or_ge (g/4) (4) with hh20|hh20
                      ·linarith only[bad,h0,h1,h13,h15,h17,h20,h22,h24,h26,h3,h9,hh10,hh18,hh19,hh20]
                      ·rcases lt_or_ge (g/8) (2) with hh21|hh21
                       ·linarith only[h13,h14,hh20,hh21]
                       ·rcases lt_or_ge r (15) with hh22|hh22
                        ·linarith only[bad,h0,h10,h2,h20,h24,h26,h3,h9,hh0,hh21,hh22]
                        ·rcases lt_or_ge g (23) with hh23|hh23
                         ·linarith only[bad,h0,h2,h20,h26,h3,h6,h9,hh0,hh21,hh22,hh23]
                         ·rcases lt_or_ge (g/4) (6) with hh24|hh24
                          ·linarith only[h13,hh23,hh24]
                          ·rcases lt_or_ge (g/8) (3) with hh26|hh26
                           ·linarith only[h13,h14,hh24,hh26]
                           ·linarith only[bad,h0,h10,h14,h2,h20,h24,h26,h3,h6,h9,hh0,hh26]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70

section ProofsTLocalF2Guard70
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frf2guard70 (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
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
  have bad : 0 ≤ -1-((6)*k+(3)*r+(1)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h14,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h13,h19,hh1]
   ·rcases h21 with h21|h21
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h21,h22,h24,h5,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h11,h19,h2,h21,h24,h4,h8,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h5,h8,h9,hh0,hh1,hh4]
    ·rcases h24 with h24|h24
     ·rcases h22 with h22|h22
      ·linarith only[bad,h0,h19,h20,h22,h24,h5,h7,h9,hh0,hh1]
      ·linarith only[bad,h0,h19,h22,h24,h4,h5,h9,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·linarith only[bad,h0,h11,h19,h2,h21,h24,h4,h9,hh0,hh1,hh4]
      ·linarith only[bad,h0,h11,h18,h19,h2,h21,h4,h5,h9,hh0,hh1,hh4]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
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
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge k (3) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·rcases lt_or_ge w (4) with hh6|hh6
        ·linarith only[bad,h0,h12,h2,h20,h21,h25,h3,h9,hh0,hh1,hh4,hh6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[bad,h11,h12,h17,h19,h2,h20,h25,h3,h9,hh0,hh1,hh4,hh5,hh6,hh7]
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·linarith only[h2,h3,h4,h9,hh6,hh8]
          ·linarith only[bad,h11,h12,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh7,hh8]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[bad,h17,h18,h2,h21,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh5,hh6]
        ·linarith only[bad,h12,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh0,hh1,hh4,hh5,hh6]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·linarith only[bad,h0,h12,h13,h2,h20,h25,h3,h5,h9,hh0,hh1,hh4,hh5]
       ·linarith only[bad,h13,h14,h2,h20,h25,h3,h4,h5,h9,hh0,hh3,hh5]
     ·rcases h27 with h27|h27
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·linarith only[bad,h0,h1,h12,h20,h23,h25,h27,hh0,hh1,hh3,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h5,h9,hh0,hh1,hh3,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h25,h27,h3,h5,h9,hh0,hh9]
       ·rcases lt_or_ge (g/4) (2) with hh6|hh6
        ·linarith only[bad,h0,h13,h2,h20,h23,h25,h27,h9,hh0,hh1,hh3,hh6]
        ·linarith only[bad,h0,h13,h14,h2,h20,h23,h25,h27,h3,h9,hh0,hh6]
      ·rcases lt_or_ge (a/2) (1) with hh5|hh5
       ·rcases lt_or_ge (u/2) (2) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·rcases h23 with h23|h23
          ·linarith only[bad,h0,h1,h11,h12,h17,h19,h20,h23,h24,hh0,hh1,hh3,hh6,hh7]
          ·linarith only[bad,h0,h12,h2,h20,h23,h24,h25,h9,hh0,hh1,hh3,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h12,h13,h2,h20,h25,h5,h9,hh0,hh1,hh3,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh9]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge u (5) with hh8|hh8
          ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h5,h9,hh0,hh1,hh6,hh8]
          ·rcases lt_or_ge r (7) with hh9|hh9
           ·linarith only[bad,h0,h1,h15,h17,h20,h22,h23,h24,h27,h5,hh1,hh5,hh8,hh9]
           ·rcases lt_or_ge w (8) with hh10|hh10
            ·linarith only[bad,h0,h1,h14,h17,h20,h22,h23,h24,h5,hh0,hh10,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,h15,h27,hh10,hh11,hh5,hh9]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·linarith only[bad,h0,h2,h20,h24,h25,h3,h5,h9,hh0,hh12]
         ·linarith only[bad,h0,h14,h17,h18,h2,h20,h22,h23,h24,h25,h9,hh0,hh1,hh6]
       ·linarith only[bad,h0,h15,h2,h20,h24,h27,h3,h5,h9,hh1,hh5]
    ·linarith only[bad,h0,h2,h20,h21,h25,h4,h5,h8,h9,hh0,hh1]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-4*(g/4) ∧ 0 ≤ -(g-4*(g/4)) := by omega
  have h14 : 0 ≤ g-8*(g/8) ∧ 0 ≤ 7+8*(g/8)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 1*u-z-k+r-w ∧ 0 ≤ -(1*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h21 : 0 ≤ g-4 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h25 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
  have h29 : 0 ≤ r+i-g+1*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·linarith only[h19,h25,hh1]
   ·rcases lt_or_ge (g/8) (0) with hh2|hh2
    ·linarith only[h14,h21,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·linarith only[bad,h12,h2,h23,h24,h29,h5,h9,hh0,hh2,hh4]
      ·linarith only[bad,h0,h12,h2,h23,h24,h29,h4,h9,hh0,hh2,hh4]
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·linarith only[h12,h2,h24,h3,h4,h5,h9,hh4,hh5]
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·rcases lt_or_ge k (2) with hh8|hh8
        ·linarith only[h12,h2,h24,h3,h5,h9,hh4,hh7,hh8]
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge r (6) with hh10|hh10
          ·linarith only[bad,h0,h1,h23,h24,h29,h5,hh0,hh10,hh2,hh8]
          ·rcases lt_or_ge g (6) with hh11|hh11
           ·linarith only[bad,h0,h17,h18,h2,h22,h23,h25,h5,h9,hh0,hh1,hh10,hh11,hh2]
           ·rcases lt_or_ge (g/4) (2) with hh12|hh12
            ·linarith only[h13,hh11,hh12]
            ·rcases lt_or_ge (g/8) (1) with hh13|hh13
             ·linarith only[h13,h14,hh12,hh13]
             ·linarith only[bad,h0,h14,h18,h2,h23,h24,h25,h29,h5,h9,hh0,hh1,hh13]
         ·linarith only[bad,h0,h14,h17,h18,h2,h22,h23,h24,h29,h4,h9,hh0,hh1,hh2]
       ·rcases lt_or_ge r (6) with hh8|hh8
        ·linarith only[bad,h24,h29,h4,h5,h9,hh0,hh2,hh5,hh7,hh8]
        ·rcases lt_or_ge g (7) with hh9|hh9
         ·linarith only[bad,h18,h2,h24,h25,h4,h5,h9,hh0,hh1,hh2,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh10|hh10
          ·linarith only[h13,hh10,hh9]
          ·rcases lt_or_ge (g/8) (1) with hh11|hh11
           ·linarith only[h13,h14,hh10,hh11]
           ·linarith only[bad,h14,h17,h18,h2,h22,h24,h29,h4,h5,h9,hh0,hh1,hh11,hh7]
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have bad : 0 ≤ -1-((6)*k+(3)*r+(3)*e+(-2)*w+(-4)*g+(12)*i+(-1)*b+(-11)*v+(4)*(1*D)+(1)*(2*(a/2))+(1)*(8*(g/8))) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·linarith only[h10,h15,hh0]
  ·rcases lt_or_ge (g/8) (0) with hh1|hh1
   ·linarith only[h14,h21,hh1]
   ·rcases lt_or_ge r (3) with hh2|hh2
    ·linarith only[h10,h21,h24,h25,h3,h4,hh2]
    ·rcases lt_or_ge ((r-e)/2) (2) with hh3|hh3
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·linarith only[bad,h10,h11,h12,h17,h19,h2,h20,h21,h24,h3,h9,hh0,hh1,hh3,hh4]
      ·rcases lt_or_ge (g/4) (2) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·rcases lt_or_ge w (6) with hh7|hh7
         ·rcases h27 with h27|h27
          ·linarith only[bad,h0,h1,h10,h12,h17,h18,h22,h24,h27,hh0,hh1,hh2,hh3,hh4,hh6,hh7]
          ·linarith only[h12,h21,h24,h27,h6,hh3,hh7]
         ·linarith only[bad,h12,h13,h2,h20,h26,h3,h9,hh0,hh1,hh2,hh3,hh5,hh7]
        ·linarith only[bad,h0,h10,h12,h13,h2,h24,h3,h9,hh0,hh1,hh2,hh3,hh5,hh6]
       ·linarith only[h10,h12,h13,h24,h25,h3,h4,h6,hh3,hh5]
     ·rcases lt_or_ge k (3) with hh4|hh4
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·rcases lt_or_ge r (5) with hh6|hh6
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·linarith only[h10,h11,h17,h19,h2,h21,h24,h3,h9,hh6,hh7,hh8]
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·linarith only[h10,h2,h21,h24,h3,h4,h9,hh6,hh9]
           ·linarith only[bad,h10,h11,h17,h19,h20,h24,h4,h5,h9,hh0,hh1,hh6,hh7,hh8,hh9]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·linarith only[bad,h10,h12,h17,h18,h2,h22,h24,h3,h5,h9,hh0,hh1,hh3,hh4,hh7,hh9]
           ·linarith only[bad,h12,h13,h15,h17,h18,h2,h20,h22,h24,h4,h5,h9,hh1,hh3,hh7,hh8,hh9]
          ·linarith only[h10,h13,h2,h24,h3,h4,h9,hh4,hh6,hh8]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·linarith only[h12,hh5,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[bad,h0,h10,h12,h13,h2,h20,h24,h3,h5,h9,hh0,hh1,hh7,hh8]
          ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh4,hh8]
       ·linarith only[bad,h10,h12,h2,h20,h24,h3,h9,hh0,hh1,hh3,hh4,hh5]
      ·rcases h23 with h23|h23
       ·rcases lt_or_ge w (5) with hh6|hh6
        ·linarith only[bad,h0,h1,h10,h12,h20,h23,h24,h5,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge a (1) with hh7|hh7
         ·rcases lt_or_ge g (5) with hh8|hh8
          ·linarith only[h12,h24,h5,hh3,hh6,hh7,hh8]
          ·rcases lt_or_ge (g/4) (2) with hh9|hh9
           ·linarith only[h13,hh8,hh9]
           ·rcases lt_or_ge (g/8) (1) with hh10|hh10
            ·linarith only[h13,h14,hh10,hh9]
            ·rcases lt_or_ge w (11) with hh11|hh11
             ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge r (6) with hh12|hh12
              ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh10,hh11,hh12]
              ·rcases lt_or_ge g (9) with hh13|hh13
               ·linarith only[h24,hh11,hh12,hh13,hh7]
               ·rcases lt_or_ge (g/4) (3) with hh14|hh14
                ·linarith only[h13,hh13,hh14]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·rcases lt_or_ge r (8) with hh16|hh16
                  ·linarith only[h10,h13,h24,h25,h3,h4,hh14,hh16]
                  ·rcases lt_or_ge k (7) with hh17|hh17
                   ·linarith only[bad,h10,h13,h2,h20,h24,h3,h4,h5,h9,hh0,hh10,hh14,hh17]
                   ·rcases lt_or_ge i (1) with hh18|hh18
                    ·rcases lt_or_ge w (15) with hh19|hh19
                     ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh10,hh14,hh19]
                     ·rcases lt_or_ge k (8) with hh20|hh20
                      ·linarith only[h2,h3,h9,hh18,hh19,hh20]
                      ·rcases lt_or_ge (u/2) (8) with hh21|hh21
                       ·rcases lt_or_ge r (9) with hh22|hh22
                        ·linarith only[h10,h11,h13,h17,h19,h24,hh14,hh20,hh21,hh22]
                        ·rcases lt_or_ge (g/4) (4) with hh23|hh23
                         ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh20,hh22,hh23,hh7]
                         ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h5,h9,hh0,hh15,hh18,hh23]
                       ·linarith only[bad,h10,h17,h18,h2,h22,h24,h25,h3,h5,h9,hh0,hh10,hh15,hh18,hh21]
                    ·rcases lt_or_ge (g/4) (4) with hh19|hh19
                     ·linarith only[bad,h13,h20,h23,h24,h5,h9,hh0,hh10,hh16,hh17,hh18,hh19,hh7]
                     ·linarith only[bad,h10,h13,h14,h2,h20,h24,h3,h4,h5,h9,hh0,hh15,hh19]
                 ·rcases lt_or_ge r (9) with hh16|hh16
                  ·linarith only[bad,h0,h1,h10,h20,h24,h25,h3,h5,hh0,hh10,hh15,hh16]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[bad,h0,h1,h13,h20,h23,h24,h5,hh0,hh10,hh15,hh16,hh17,hh7]
                   ·rcases lt_or_ge (g/8) (2) with hh18|hh18
                    ·linarith only[h13,h14,hh17,hh18]
                    ·rcases lt_or_ge g (20) with hh19|hh19
                     ·linarith only[bad,h0,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19]
                     ·rcases lt_or_ge r (14) with hh20|hh20
                      ·linarith only[bad,h10,h2,h20,h24,h25,h3,h5,h9,hh0,hh18,hh19,hh20]
                      ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                       ·linarith only[bad,h0,h10,h13,h2,h20,h24,h3,h5,h9,hh0,hh18,hh20,hh21]
                       ·rcases lt_or_ge (g/8) (3) with hh22|hh22
                        ·linarith only[h13,h14,hh21,hh22]
                        ·linarith only[bad,h0,h10,h14,h2,h20,h24,h25,h3,h5,h9,hh0,hh22]
         ·rcases lt_or_ge w (6) with hh8|hh8
          ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh1,hh3,hh4,hh7,hh8]
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·rcases lt_or_ge g (5) with hh10|hh10
            ·linarith only[h12,h15,h24,h5,hh10,hh3,hh8,hh9]
            ·rcases lt_or_ge (g/4) (2) with hh11|hh11
             ·linarith only[h13,hh10,hh11]
             ·rcases lt_or_ge (g/8) (1) with hh12|hh12
              ·linarith only[h13,h14,hh11,hh12]
              ·rcases lt_or_ge (g/4) (3) with hh13|hh13
               ·linarith only[bad,h0,h13,h15,h2,h20,h24,h26,h3,h5,h9,hh12,hh13,hh7]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
                ·rcases lt_or_ge u (17) with hh15|hh15
                 ·linarith only[bad,h11,h12,h13,h17,h2,h20,h24,h3,h9,hh0,hh12,hh13,hh14,hh15,hh7]
                 ·linarith only[bad,h12,h17,h2,h20,h22,h24,h25,h26,h3,h9,hh0,hh12,hh14,hh15,hh7]
                ·rcases lt_or_ge k (9) with hh15|hh15
                 ·linarith only[bad,h12,h2,h20,h24,h3,h5,h9,hh0,hh12,hh14,hh15,hh7]
                 ·rcases lt_or_ge g (14) with hh16|hh16
                  ·linarith only[bad,h0,h1,h12,h15,h20,h23,h24,h5,hh12,hh14,hh15,hh16,hh9]
                  ·rcases lt_or_ge (g/4) (4) with hh17|hh17
                   ·linarith only[h13,hh16,hh17]
                   ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                    ·linarith only[h13,h14,hh17,hh20]
                    ·rcases lt_or_ge (g/4) (6) with hh21|hh21
                     ·linarith only[bad,h0,h13,h2,h20,h24,h26,h3,h5,h9,hh0,hh20,hh21,hh7]
                     ·rcases lt_or_ge ((r-e)/2) (9) with hh22|hh22
                      ·linarith only[bad,h12,h13,h14,h15,h2,h20,h24,h25,h26,h3,h9,hh21,hh22,hh7]
                      ·linarith only[bad,h0,h12,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh22,hh7]
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·linarith only[bad,h12,h15,h2,h20,h24,h3,h5,h9,hh1,hh10,hh3,hh9]
            ·rcases lt_or_ge r (5) with hh11|hh11
             ·linarith only[bad,h0,h1,h15,h20,h23,h24,h26,h5,hh1,hh10,hh11,hh9]
             ·rcases lt_or_ge g (6) with hh12|hh12
              ·linarith only[bad,h0,h2,h20,h23,h5,h9,hh1,hh10,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (2) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (1) with hh14|hh14
                ·linarith only[h13,h14,hh13,hh14]
                ·linarith only[bad,h0,h14,h15,h2,h20,h24,h26,h3,h5,h9,hh14,hh9]
       ·rcases lt_or_ge w (6) with hh6|hh6
        ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h9,hh0,hh1,hh3,hh4,hh6]
        ·rcases lt_or_ge g (6) with hh7|hh7
         ·linarith only[bad,h0,h12,h2,h20,h23,h9,hh0,hh1,hh3,hh4,hh6,hh7]
         ·rcases lt_or_ge (g/4) (2) with hh8|hh8
          ·linarith only[h13,hh7,hh8]
          ·rcases lt_or_ge (g/8) (1) with hh9|hh9
           ·linarith only[h13,h14,hh8,hh9]
           ·rcases lt_or_ge ((r-e)/2) (4) with hh10|hh10
            ·linarith only[bad,h0,h10,h12,h2,h20,h23,h24,h26,h3,h9,hh0,hh10,hh9]
            ·rcases lt_or_ge k (9) with hh11|hh11
             ·linarith only[bad,h10,h12,h2,h20,h23,h24,h3,h9,hh0,hh10,hh11,hh9]
             ·rcases lt_or_ge g (14) with hh12|hh12
              ·linarith only[bad,h0,h10,h2,h20,h23,h24,h25,h9,hh0,hh11,hh12,hh9]
              ·rcases lt_or_ge (g/4) (4) with hh13|hh13
               ·linarith only[h13,hh12,hh13]
               ·rcases lt_or_ge (g/8) (2) with hh15|hh15
                ·linarith only[h13,h14,hh13,hh15]
                ·linarith only[bad,h0,h10,h14,h2,h20,h23,h24,h26,h3,h9,hh0,hh15]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Guard70
