import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false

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

structure Middle69 (i v k r e w g a:ℤ) : Prop where
  shift : a+2*g-2*w≤k ∨ r-2*w≤2*k
  three : g=0 → v=1 → k=1-2*w ∨ 2+r-2*w≤2*k
  small : g=0 → r=1 → w=1 → False
  large : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4

private theorem middle_charge69 {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (full:r≤q) (spill:r+2*i<2*w) :
    2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4:=by
  have h:2*w-r≤2*m-q+2*i:=by omega
  clear h5
  by_cases hm:q≤(m+1)/2+b+i
  ·left;omega
  right;omega

private theorem middle_local69 {b:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n)
    (st:AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (far:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Middle69 kind.lowAllowance kind.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w;omega
  have nq:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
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
  have apply_cost:=middle_charge69 p.second_factor p.wronskian sr p.middle_lower shift fee
  have tri:=p.root_triangle
  change Middle69 _ _ _ r _ w _ _
  constructor
  ·omega
  ·intro g v
   have kt:kind=.three:=by clear * - v;cases kind <;> simp_all [TerminalSiteKind.threeCredit]
   have tp:=p.polar_triangle
   have a:=p.three_leading kt
   have cap:=p.three_effective_pole_cap kt
   have m:=p.effective_pole_nonneg
   omega
  ·intro g er ew
   have en:n.finalSource=1:=by
    have v:=p.second_source_simple
    unfold r at er
    omega
   have ho:kind.isNode=0:=by
    by_contra hn
    have ok:kind.isNode=1:=by clear * - hn;cases kind <;> simp_all [TerminalSiteKind.isNode]
    have he:=p.originY1 ok
    rw[if_neg (by omega)] at he
    omega
   have iz:kind.lowAllowance=0:=by
    clear * - ho;cases kind <;> simp_all [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   have qr:r≤n.wronskianOrder:=by
    have u:=p.source_lower
    have a:=p.first_numerator_nonneg
    have b:=p.second_factor
    have q:=p.wronskian
    omega
   have c:=apply_cost qr (by omega)
   omega
  ·by_cases z:w≤r+kind.lowAllowance
   ·exact Or.inl z
   right
   have u:=far (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u
   have ki:=st.k
   have ii:=st.ii
   have rn:=st.rn
   change 0≤r at rn
   have h:=p.shift_triangle
   exact apply_cost (by omega) (by omega)

theorem middle_at69 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    {j l:ℕ} {z u a d:ℤ}
    (fr:Frame j l (squarePolarAllowance D x) (orderOneCredit D x) (alphaThreeCredit D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Middle69 (squarePolarAllowance D x) (alphaThreeCredit D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai,av] at fr ⊢
  apply middle_local69 p fr.st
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
