import ProximityPrize.SubmissionBinaryLower.FlatSite72
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.LogToll72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


open scoped Matrix
set_option maxRecDepth 7500
private theorem uAh7 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 4700000 in
theorem uCT2 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.Hard72 (ext (A.terminalY B)) f)
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,um0 data cut pole root)
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0)
  : uAQx (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 obtain ⟨δ₁,δ₂,_,_,sites⟩:=uAvA75 data input J e Jn en gPow dPow df₂ f df hf h3
 have fn:=Z5.nz df
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S₀:=S ∪ terminalSupport Λ ∪ terminalSupport l ∪
   terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap pole)) ∪ terminalSupport (ext (planeMap B.den))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=uAh7 tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=uAh7 cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=uAh7 pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have bs:=uAh7 B.den_ne S₀ (by dsimp only[S₀];intro x hx;simp only[Finset.mem_union,hx,true_or,or_true])
 have bq:((∑ x∈S₀,ord x (ext (planeMap B.den)):ℤ):ℚ)=
    (terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
   rw[bs]
   exact uqq
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have hi:(((∑ x∈S₀,ord x Λ)+(∑x∈S₀,ord x l):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
   have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
   change (∑ x∈S₀,ord x Λ)≤0 at hΛ
   have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
   have nddeg:=ucP.udu
   have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
   have nz:=plane_ne input.bn
   have nn':=plane_ne nn
   have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
    rw[ucW l S₀ lc]
    unfold l
    rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
       spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
    rfl
   rw[←ql]
   exact Int.cast_le.mpr (add_le_of_nonpos_left hΛ)
 have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    27*ord x (ext (planeMap cut))+16*ord x (ext (planeMap pole))-32*ord x (ext (planeMap root))≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*d+2*(ord x Λ+ord x l) ∧
    0≤7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*d+3*(ord x Λ+ord x l)+
      35*ord x (ext (planeMap B.den)):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have mid:=uqy data input x ft
   rw[ai,av] at ft mid
   dsimp only
   rw[ai,av]
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have fee:=uBhW data input x e dPow hf pr dlog
   have pm:=moved data x m kind site pr
   have cost:=uCT3 (h:=ord x Λ+ord x l) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft mid (fun hu _ => Z5.near_D df x hu) nn fee
   have contact:=contact_derivative data input x J e gPow dPow df hf pr dlog
   have ct:LogContactZero72 (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)
      (data.pointNumbers x m).finalSource ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)
      (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).leading (data.pointNumbers x m).secondDenominator
      (data.pointNumbers x m).middle (data.pointNumbers x m).firstDenominator (data.pointNumbers x m).crossPolynomial
      (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x Λ+ord x l) ∨
    LogContact72 (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)
      (data.pointNumbers x m).finalSource ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)
      (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).leading (data.pointNumbers x m).secondDenominator
      (data.pointNumbers x m).middle (data.pointNumbers x m).firstDenominator (data.pointNumbers x m).crossPolynomial
      (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) (ord x (rationalDerivative (uuL A B))) (ord x Λ+ord x l):=by
    by_cases dz:rationalDerivative (uuL A B)=0
    ·exact .inl (contact.1 dz)
    exact .inr (contact.2 dz)
   have sr:=u26 data input x
   have src:(data.pointNumbers x m).secondNumerator=0 → (data.pointNumbers x m).finalSource=1 →
       kind.lowAllowance+kind.threeCredit=0:=by
    rw[ai,av] at sr
    have ii:=ft.st.ii
    have iv:=ft.st.iv
    have vn:=ft.st.vn
    intro gz e0
    have p:=sr gz
    change (kind.lowAllowance=1 ∨ kind.threeCredit=1) → (data.pointNumbers x m).finalSource=0 at p
    clear * - p ii iv vn e0
    omega
   have an:=pr.leading_nonneg
   have mb:=pr.middle_lower
   have strong:=uAk2 data x df hf pr 0 (by clear * - an;omega) (by clear * - mb;omega)
   simp only[mul_zero,add_zero] at strong
   have node:=(uAXn data input x (hw x)).node
   rw[ai] at node
   have st:=sites x
   refine ⟨cost,?_⟩
   have extra:=terminal_logarithmic_price pr ft mid st.1 st.2.1
     (fun u0 np gp=>(st.2.2.2.2 u0 np gp).1) strong src (uAkI pr) node fee ct
   simpa only [NativeAlphaData.TerminalData.pointNumbers, NativeAlphaData.terminalY] using extra
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).1)
 have extra:=Finset.sum_le_sum (s:=S₀) (fun x _ => (pt x).2)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at extra
 exact uCTu ac dn pay hi extra bq
end ProximityPrize.SubmissionBinaryLower.T60
