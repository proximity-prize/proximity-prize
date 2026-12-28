import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq4cc_0:_F:=(_p (_s (_s _v2 _v3) (_m 2 _v12)))
private abbrev _cq4cc_1:_F:=(_p (_g (_s (_s _v2 _v3) (_m 2 _v12))))
private abbrev _cq4cc_2:_F:=(_p (_s _v5 (_m 8 _v10)))
private abbrev _cq4cc_3:_F:=(_p (_s (_a (_n 7) (_m 8 _v10)) _v5))
private abbrev _cq4cc_4:_F:=(_p (_s _v11 (_m 2 _v9)))
private abbrev _cq4cc_5:_F:=(_p (_s (_a (_n 1) (_m 2 _v9)) _v11))
private abbrev _cq4cc_6:_F:=(_p (_s (_s (_n 1) _v6) _v7))
private abbrev _cq4cc_7:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v4) (_m 4 _v7)) (_m 3 _v6)) _v0))
private abbrev _cq4cc_8:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 3 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10)))))
private abbrev _cq4cc_9:_F:=(_p (_g (_s _v5 (_m 4 _v15))))
private abbrev _cq4cc_10:_F:=(_p (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4))
private abbrev _cq4cc_11:_F:=(_p (_g (_s (_a (_s (_s (_m 1 _v14) _v13) _v1) _v2) _v4)))
private abbrev _cq4cc_12:_F:=(_p (_s (_a _v8 _v14) (_m 2 _v16)))
private abbrev _cq4cc_13:_F:=(_p (_a (_s (_n 1) _v14) (_m 2 _v16)))
private abbrev _cq4cc_14:_F:=(_al (_p (_g _v7)) (_p (_s _v3 (_n 1))))
section ProofsThinSite69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "jK" => (algebraMap K L)
theorem uCcH (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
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
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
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

private theorem uDiW {i r w g e q t m f c j b a y:ℤ}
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
private theorem uDiX {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (out:0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0)
    (st:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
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
  rw [p.umD] at cost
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
  exact uDiW ii iu st.en st.eu p.second_factor p.wronskian sr p.middle_lower shift fee
    pol p.first_factor p.first_source_simple out h hg hr

theorem uAXn (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:EFrame false j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Thin69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply uDiX p (uCcH data x m h p) fr.st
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
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Final70

section ProofsTZ5Plain67
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D c y h d:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Plain67

section ProofsTLocalF2Short70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Short70

section ProofsTLocalF2Wide70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Wide70

section ProofsTLocalF2Guard70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem uCGo (ft:Frame 2 0 i b v k r e w g a z u n D) :
  0 ≤ 6*k+3*r+1*e-2*w-4*g+12*i-1*b-11*v+4*D+1*(a-a%2)+1*(g-g%8)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;norm_num at ord cs gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩;rw[if_neg (by omega : ¬0<g)]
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
 exact _go 12 (_B 6 (_B 3 (_B 1 (_L b) (_B 2 (_L k) (_L r))) (_B 4 (_L e) (_B 5 (_L w) (_L g)))) (_B 9 (_B 7 (_L i) (_B 8 (_L v) (_L D))) (_B 11 (_B 10 (_L (a/2)) (_L (g/8))) (_B 12 (_L a) (_L ((r-e)/2)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m 6 _v1) (_m 3 _v2)) (_m 1 _v3)) (_m (-2) _v4)) (_m (-4) _v5)) (_m 12 _v6)) (_m (-1) _v0)) (_m (-11) _v7)) (_m 4 (_m 1 _v8))) (_m 1 (_m 2 _v9))) (_m 1 (_m 8 _v10)))))) (_B 2 (_L (_p _v6)) (_L (_p _v11)))) (_B 4 (_L _cq4cc_0) (_B 5 (_L _cq4cc_1) (_L _cq4cc_2)))) (_B 9 (_B 7 (_L _cq4cc_3) (_B 8 (_L _cq4cc_4) (_L _cq4cc_5))) (_B 10 (_L (_p (_a _v8 (_n 1)))) (_B 11 (_L (_p _v5)) (_L (_p (_g _v5))))))) (_B 18 (_B 15 (_B 13 (_L (_p _v0)) (_B 14 (_L (_p (_s (_a _v2 _v6) _v4))) (_L (_al (_p _v4) (_p (_a _v4 _v1)))))) (_B 16 (_L (_al (_p (_g _v7)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v4))))) (_B 17 (_L (_al (_p (_a (_s (_a (_m 1 _v8) _v1) _v2) _v4)) (_p (_s (_a (_s (_m 1 _v8) _v1) _v2) _v4)))) (_L _cq4cc_6)))) (_B 21 (_B 19 (_L (_p _v3)) (_B 20 (_L (_p _v2)) (_L (_p (_a _v1 _v6))))) (_B 23 (_B 22 (_L _cq4cc_7) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_C 9 (-1) (_V 3 0x21601080102) (_C 10 (-1) (_V 3 0x817010a0106) (_J 14 (_J 16 (_J 15 (_V 11 0x8170216011501120410070f020e070d040b02010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0xa1828170a160d15181403111410170e080c140b05040500) (_V 13 0x1818201708160b1502141012030e070c100b10090c030d010400))) (_J 16 (_J 15 (_V 11 0x81702160115021301120410070f050d040b04010100) (_V 11 0x817021601150112071104100518070f040b10010100)) (_C 12 0 (_V 12 0x61818170616081501110c100e0e050c0c0b03040d010300) (_V 13 0x12181817061608150c120111020e050c0c0b0c0909030d010300)))))) 22 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h13.1⟩⟩⟩,⟨⟨h13.2,⟨h14.1,h14.2⟩⟩,⟨h18,⟨h19.1,h19.2⟩⟩⟩⟩,⟨⟨⟨h2,⟨h20,h21⟩⟩,⟨h22,⟨h24,h4⟩⟩⟩,⟨⟨h5,⟨h7,h8⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel);rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩;rw[if_pos (by omega : 0<g)]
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
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq4cc_8) (_L (_p _v6))) (_B 3 (_L (_p (_s _v6 _v0))) (_B 4 (_L (_p _v11)) (_L (_p _v13))))) (_B 7 (_B 6 (_L _cq4cc_0) (_L _cq4cc_1)) (_B 8 (_L (_p (_s _v5 (_m 4 _v15)))) (_B 9 (_L _cq4cc_9) (_L _cq4cc_2))))) (_B 15 (_B 12 (_B 11 (_L _cq4cc_3) (_L _cq4cc_4)) (_B 13 (_L _cq4cc_5) (_B 14 (_L _cq4cc_10) (_L _cq4cc_11)))) (_B 18 (_B 16 (_L _cq4cc_12) (_B 17 (_L (_p (_s _v14 (_m 2 _v16)))) (_L _cq4cc_13))) (_B 19 (_L (_p _v0)) (_B 20 (_L (_p (_a _v8 (_n 1)))) (_L (_p (_s _v5 (_n 4))))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p _v13)) (_L (_p (_g _v13)))) (_B 24 (_L _cq4cc_14) (_B 25 (_L (_p (_s _v2 _v5))) (_L (_al (_p (_s (_a _v4 _v2) (_m 2 _v5))) (_p (_s (_a _v2 _v6) (_m 2 _v5)))))))) (_B 29 (_B 27 (_L (_al (_p (_s (_a _v2 _v6) _v4)) (_bo (_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2)) (_p (_s (_a (_a (_g _v4) (_m 2 _v5)) _v11) _v2))))) (_B 28 (_L (_p _v7)) (_L _cq4cc_6))) (_B 30 (_L (_p _v3)) (_B 31 (_L (_p (_a _v1 _v6))) (_L _cq4cc_7))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x220010c0103) (_C 10 (-1) (_V 3 0x8210114010a) (_J 25 (_C 1 2 (_C 12 2 (_C 16 0 (_C 4 3 (_V 13 0x525062308210220031f011b0619081404130212030603010100) (_C 6 0 (_V 16 0x32605250824062308210220051f091b0219041304120411040d030604040100) (_C 1 0 (_V 6 0x2270125011f031c071b0112) (_V 16 0x52710260224042308210220011f011d071c041804130111010d020601040100)))) (_C 6 0 (_V 15 0x62508240a2208210220061f031d0d1b0718041603140512040f040e0100) (_V 16 0xd250424022318210620081f081d011c0c1802160a130512020f020e01060300))) (_C 15 1 (_V 14 0x824042308210220031f051d011b0119041302120208020503010100) (_V 13 0xc2404220220051f031d031c0c1b031904130412010a03070100))) (_J 26 (_J 23 (_C 12 2 (_V 12 0x623062208210220041a02190b1704130306010207010100) (_C 5 5 (_V 13 0x4240623022208210220021f061d031704130112030506010100) (_C 15 1 (_V 3 0x42501240108) (_C 10 0 (_V 4 0x8260425010a0107) (_V 11 0x8260220031f031d011b011a02190413021202010100))))) (_C 15 1 (_V 13 0x823042240211020161f091a0f19181720130e12020815010800) (_V 13 0x4230220031f011b011a0219031704130212010a010702010100))) (_C 9 0 (_C 16 1 (_C 12 2 (_J 23 (_V 15 0x626042508220821022004180b1704130211020d0306020401020b010100) (_V 13 0x2260222202108200b1f03190a180b171013071201060f010400)) (_C 15 1 (_V 14 0x282712260222202108200b1f151d0319101307120a0809050f010400) (_C 10 0 (_V 4 0x8280427010a0107) (_V 11 0x8280220031f031d011b011902180413021203010100)))) (_J 23 (_C 14 4 (_V 15 0xa26182510210620081f091d0b180117021605120c0f020e010a0c010300) (_C 2 6 (_V 15 0x32706260e240821031d082314180b1706160413060e080c01020b010100) (_C 4 7 (_V 14 0x627062608280220031d03180b1706160413060e010a01020b010100) (_C 15 1 (_V 7 0x1270224082901280123010c0208) (_C 10 0 (_V 4 0x82a0429010a0107) (_V 11 0x82a0220031f031d011b011902180413021203010100)))))) (_V 15 0x425182108200b1f01190d180c1702160e130712020f020e010a0f010400))) (_V 12 0x4240821031f031d011b011a021804130212010b03010100)))) (_V 12 0x8210220021f021e031d031c031902140413011204010100)))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h11⟩⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,⟨h13.2,h14.1⟩⟩⟩⟩,⟨⟨⟨h14.2,h15.1⟩,⟨h15.2,⟨h17.1,h17.2⟩⟩⟩,⟨⟨h18,⟨h19.1,h19.2⟩⟩,⟨h2,⟨h20,h21⟩⟩⟩⟩⟩,⟨⟨⟨⟨h22.1,h22.2⟩,⟨h23,⟨h24,h25⟩⟩⟩,⟨⟨h27,⟨h3,h4⟩⟩,⟨h5,⟨h8,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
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
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq4cc_8) (_L (_p _v6))) (_B 3 (_L (_p (_s _v6 _v0))) (_B 4 (_L (_p _v11)) (_L _cq4cc_0)))) (_B 7 (_B 6 (_L _cq4cc_1) (_L (_p (_s _v5 (_m 4 _v15))))) (_B 8 (_L _cq4cc_9) (_B 9 (_L _cq4cc_2) (_L _cq4cc_3))))) (_B 15 (_B 12 (_B 11 (_L _cq4cc_4) (_L _cq4cc_5)) (_B 13 (_L _cq4cc_10) (_B 14 (_L _cq4cc_11) (_L _cq4cc_12)))) (_B 18 (_B 16 (_L (_p (_s _v14 (_m 2 _v16)))) (_B 17 (_L _cq4cc_13) (_L (_p _v0)))) (_B 19 (_L (_p (_s _v5 (_n 4)))) (_B 20 (_L (_p _v13)) (_L (_p (_g _v13)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L _cq4cc_14) (_L (_p (_a (_s _v1 _v2) _v4)))) (_B 24 (_L (_p (_g (_a (_s _v1 _v2) _v4)))) (_B 25 (_L (_p _v14)) (_L (_p (_g _v14)))))) (_B 28 (_B 27 (_L (_p (_a (_s (_a _v2 _v6) _v5) (_m 1 _v8)))) (_L (_p _v7))) (_B 29 (_L _cq4cc_6) (_B 30 (_L (_p _v3)) (_L _cq4cc_7))))) (_B 36 (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x21f010b0103) (_C 16 (-1) (_V 3 0x22001180110) (_C 10 (-1) (_V 3 0x82101120109) (_C 12 1 (_J 21 (_V 11 0x2221821061f081e081d0c1a02160115051101050300) (_V 12 0x2221821061f081e011c0c1a021608150511010501010300)) (_C 1 0 (_V 9 0x3230222011e011d031c071b011601110104) (_C 6 0 (_C 1 1 (_V 9 0x32503240222011e011d041b011601110104) (_J 21 (_C 2 5 (_V 11 0x82508210326021f031d041a02170b15010207010100) (_C 5 5 (_V 15 0x18210c270b261820061f081e091d0a190115021405110c0e020d0c010300) (_C 15 1 (_V 3 0x42801270107) (_C 10 0 (_V 4 0x829042801090106) (_V 14 0x10290220061f081e091d0b1a0119021601150511010e010901010300))))) (_V 15 0x10210220061f081e011c0b1a0116091501140511010e010d010902010300))) (_C 2 5 (_V 11 0x2250c2405230821021f011e031d071c041a01170100) (_C 5 6 (_V 14 0xc260b250d2418211820061f081e091d011c0c19021605110c0e0300) (_C 15 1 (_V 3 0x12604270107) (_C 10 0 (_V 4 0x828042701090106) (_V 15 0x22410280220061f081e091d011c0b1a011601140511010e010d01090300))))))))))) 31 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h12.1⟩⟩⟩,⟨⟨h12.2,h13.1⟩,⟨h13.2,⟨h14.1,h14.2⟩⟩⟩⟩,⟨⟨⟨h15.1,h15.2⟩,⟨h17.1,⟨h17.2,h18⟩⟩⟩,⟨⟨h19.1,⟨h19.2,h2⟩⟩,⟨h21,⟨h22.1,h22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨h23,h24.1⟩,⟨h24.2,⟨h25.1,h25.2⟩⟩⟩,⟨⟨h29,h3⟩,⟨h4,⟨h5,h9⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel);rw[if_pos (by omega : 0<g)]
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
 exact _go 12 (_B 8 (_B 4 (_B 2 (_B 1 (_L b) (_L k)) (_B 3 (_L r) (_L e))) (_B 6 (_B 5 (_L w) (_L g)) (_B 7 (_L i) (_L v)))) (_B 12 (_B 10 (_B 9 (_L D) (_L (a/2))) (_B 11 (_L (g/8)) (_L a))) (_B 14 (_B 13 (_L ((r-e)/2)) (_L z)) (_B 15 (_L u) (_B 16 (_L (g/4)) (_L (u/2))))))) (_B 28 (_B 14 (_B 7 (_B 3 (_B 1 (_L _cq4cc_8) (_B 2 (_L (_p _v6)) (_L (_p (_s _v6 _v0))))) (_B 5 (_B 4 (_L (_p _v11)) (_L (_p _v13))) (_B 6 (_L _cq4cc_0) (_L _cq4cc_1)))) (_B 10 (_B 8 (_L (_p (_s _v5 (_m 4 _v15)))) (_B 9 (_L _cq4cc_9) (_L _cq4cc_2))) (_B 12 (_B 11 (_L _cq4cc_3) (_L _cq4cc_4)) (_B 13 (_L _cq4cc_5) (_L _cq4cc_10))))) (_B 21 (_B 17 (_B 15 (_L _cq4cc_11) (_B 16 (_L _cq4cc_12) (_L (_p (_s _v14 (_m 2 _v16)))))) (_B 19 (_B 18 (_L _cq4cc_13) (_L (_p _v0))) (_B 20 (_L (_p (_a _v8 (_n 1)))) (_L (_p (_s _v5 (_n 4))))))) (_B 24 (_B 22 (_L (_p _v13)) (_B 23 (_L (_p (_g _v13))) (_L _cq4cc_14))) (_B 26 (_B 25 (_L (_p (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2))) (_L (_p (_g (_a (_s (_s _v4 (_m 2 _v5)) _v11) _v2))))) (_B 27 (_L (_p (_s (_s (_a (_m 2 _v2) _v6) (_m 4 _v7)) _v4))) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v5) (_m 4 _v2)) (_m 2 _v3)) (_m 5 _v6)) (_n 2)) (_m 5 _v4))))))))) (_B 42 (_B 35 (_B 31 (_B 29 (_L (_al (_p (_g _v7)) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11))))) (_B 30 (_L (_p _v7)) (_L _cq4cc_6))) (_B 33 (_B 32 (_L (_p _v3)) (_L (_p (_s (_n 1) _v3)))) (_B 34 (_L _cq4cc_7) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 40 (_B 39 (_L _0) (_L _0)) (_B 41 (_L _0) (_L _0))))) (_B 49 (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_L _0)))) (_B 53 (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))) (_B 55 (_B 54 (_L _0) (_L _0)) (_B 56 (_L _0) (_L _0))))))) (_C 9 (-1) (_V 3 0x222010c0103) (_C 10 (-1) (_V 3 0x8230114010a) (_C 2 2 (_V 7 0x324011e051d011a011802140103) (_C 12 1 (_C 16 1 (_V 16 0x4260625082302220421051d04180414041303120211020d0306020404030100) (_C 15 1 (_C 8 (-1) (_C 4 5 (_J 28 (_V 17 0xa2902280c2606250a24082302220b1c02180616060f060e0306020301020b010100) (_V 7 0x12902250120011c011802140106)) (_V 14 0x142980272a25182428230a220f21051d031b14130a12200815060500)) (_V 15 0x428082706250524082302220321011d0118021202080306010303010100)) (_V 10 0x82706250320011e051d011a0118020703060103))) (_C 1 2 (_C 3 0 (_C 2 4 (_C 16 0 (_C 6 0 (_V 12 0x32a042905280121041d0318061401120211020d02040303) (_C 1 0 (_V 9 0x22b01280121031e071d0118021401120103) (_V 16 0x72b102a06290228082302220121031f071e021804130311030d030402030100))) (_C 15 1 (_C 6 0 (_V 17 0xc2b08290e260a25082302220821081f151d021804160712040f040e050502030100) (_V 18 0x142b482a0829202518230721191f051e0319041608130412040f040e030c120810050300)) (_V 10 0x82a012802260121031e071d0118011202070103))) (_C 12 2 (_V 4 0x229012801270106) (_C 15 1 (_V 15 0x82a0429082302220321051f011d01180413021202080205010303010100) (_V 14 0xc2a042602220521031f031e0c1d031804130412010a030703030100)))) (_V 13 0x42702260225082302220421051d021804130312010502030100)) (_J 23 (_C 4 4 (_V 14 0x4270626022508230222041f02180b1704130105020301020b010100) (_C 11 0 (_C 5 4 (_V 7 0x229012801270225011f01190105) (_C 15 1 (_V 3 0x42a01290108) (_C 10 0 (_V 4 0x42a082b010a0107) (_C 4 10 (_V 14 0x82a022c082b02220321031f011d0318041302120207030303010100) (_C 2 5 (_V 13 0x52d022c082b02220321031f0d1d031a02180413021202030100) (_C 5 8 (_V 5 0x128022e012d012c0119) (_C 15 2 (_V 3 0x42f012e0108) (_C 1 8 (_C 2 7 (_V 8 0x331082f011e051d011a011802070103) (_C 1 6 (_V 14 0x432082f082b02220521031f031e0c1d031804130412020703030100) (_C 6 0 (_C 4 14 (_V 14 0x234082f082b02220321031f011d0318041302120207030303010100) (_C 1 7 (_V 6 0x235013403330121041d0112) (_C 16 7 (_C 2 8 (_V 10 0x23702360135082f01180111010d020701040103) (_C 15 3 (_V 14 0x228203805370635082b0222031f02190b170413080801020b010100) (_V 14 0xc380333043002220521031f091d031804130412010a030703030100))) (_V 16 0x10360e331230102b04220b21061f2a1d051a041808160912080f080e04030200)))) (_C 15 3 (_V 14 0x1281834093304320431082b02220121031f01190717041306080100) (_V 14 0xc34043002220521031f031e0c1d031804130412010a030703030100))))) (_C 2 8 (_V 13 0x7310630082b0222031f051d041a021804130203010207010100) (_C 15 3 (_V 14 0x228203205310630082b0222031f02190b170413080801020b010100) (_C 10 1 (_V 4 0x8330432010a0107) (_C 5 19 (_V 13 0x234183306220921091f0b1d021a05180c130612050307010300) (_C 2 13 (_V 13 0x7350434083302220321031f0d1d031a04180413021204030100) (_C 15 5 (_V 14 0x8360235083302220321031f011d0118041302120208010303010100) (_C 10 2 (_V 4 0x8370436010a0107) (_V 13 0x83706220921091f0b1d021a05180c130612020a050307010300)))))))))))))))) (_C 4 5 (_V 14 0x4290328062602250823041f02180b170413010c010501020b010100) (_C 9 0 (_C 5 4 (_V 8 0x22a01290225022b011f0119010c0105) (_C 15 1 (_V 3 0x42c012b0108) (_C 10 0 (_V 4 0x82d042c010a0107) (_C 15 2 (_V 14 0x1c28182e482d1b211f1f091d021b131824131212090c060811010900) (_C 12 4 (_C 14 16 (_V 16 0x4280230062f102e082d02220421051d041804130312020d0407030602040100) (_V 16 0x42802300a2f082d02220221011d011b011a0418021604130112020e05060100)) (_C 1 8 (_V 13 0x2280230022f082d02220421041f051d02180413031201050100) (_C 5 13 (_V 14 0x22a083106300a2f082d081f02190b170413020c050501020b010100) (_C 15 3 (_V 3 0x43201310108) (_C 10 1 (_V 4 0x8330432010a0107) (_C 15 5 (_V 14 0x13281834483312221b211f1f091d021b131824131212060811010900) (_C 12 8 (_V 15 0xa28103518340621061d011b011a081808130412020c020a060708060200) (_V 14 0x112806351221171f061d011b0b1818130c12060c060a03050d010600)))))))))))) (_C 1 3 (_V 13 0x62a0225022b08230421041f051d021804130312020b01050100) (_C 2 4 (_V 13 0x222a152c122b1823111f041b0e1821170c130e0b03020d010300) (_C 5 5 (_V 12 0x22a042d032c022b08230221031f03170413011206010100) (_C 15 1 (_V 3 0x42e012d0108) (_C 10 0 (_V 4 0x82f042e010a0107) (_V 13 0x382a182f1b211f1f091d021b131824131212130b060a11010900)))))))))) (_C 4 5 (_V 14 0x52702260825202308220b210818101710130712040508030f010400) (_C 5 5 (_V 13 0x1028032702261825202308220b211817101307120c050f010400) (_C 15 1 (_V 3 0x42901280108) (_C 10 0 (_V 4 0x82a0429010a0107) (_C 12 3 (_V 14 0x182a062b06220921031d011b081808170c1306120306080304010300) (_C 1 8 (_V 13 0x82a022c022b02220421051d0218041704130312010502030100) (_C 5 13 (_V 13 0x402a142d162c10220d21091a0618181720130512060330010800) (_C 15 3 (_V 3 0x42e012d0108) (_C 10 1 (_V 4 0x82f042e010a0107) (_V 13 0x182f12221b21091d021b13181f1724131212060a130311010900)))))))))))))))) 34 ⟨⟨⟨⟨⟨bad,⟨h0,h1⟩⟩,⟨⟨h10,h11⟩,⟨h12.1,h12.2⟩⟩⟩,⟨⟨h13.1,⟨h13.2,h14.1⟩⟩,⟨⟨h14.2,h15.1⟩,⟨h15.2,h17.1⟩⟩⟩⟩,⟨⟨⟨h17.2,⟨h18,h19.1⟩⟩,⟨⟨h19.2,h2⟩,⟨h20,h21⟩⟩⟩,⟨⟨h22.1,⟨h22.2,h23⟩⟩,⟨⟨h24.1,h24.2⟩,⟨h25,h26⟩⟩⟩⟩⟩,⟨⟨⟨⟨h27,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨h9,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalF2Guard70
