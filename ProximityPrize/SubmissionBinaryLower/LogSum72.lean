import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.LogToll72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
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


open scoped Matrix
set_option maxRecDepth 7500
private theorem logDegree72 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 4700000 in
theorem log_sum72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (cut pole root:K[X]) (tn:root≠0) (cn:cut≠0) (pn:pole≠0)
  (moved:∀ data:A.TerminalData B r,TSupport51 data cut pole root)
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0)
  : LogRow72 (terminalCoordinates A B r) cut.natDegree pole.natDegree root.natDegree:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have fn:=Z5.nz df
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S₀:=S ∪ terminalSupport Λ ∪ terminalSupport l ∪
   terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut)) ∪
   terminalSupport (ext (planeMap pole))
 have le:S⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (Finset.subset_union_left.trans le)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans le)
 have ts:=logDegree72 tn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have cs:=logDegree72 cn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have ps:=logDegree72 pn S₀ (by dsimp only[S₀];intro x hx;simp only [Finset.mem_union,hx,true_or,or_true])
 have hi:(((∑ x∈S₀,ord x Λ)+(∑x∈S₀,ord x l):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
   have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
   change (∑ x∈S₀,ord x Λ)≤0 at hΛ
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
   rw[←ql]
   exact Int.cast_le.mpr (add_le_of_nonpos_left hΛ)
 have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=squarePolarAllowance D x
    let b:=orderOneCredit D x
    let v:=alphaThreeCredit D x
    let d:=ord x (rationalDerivative f/f)
    27*ord x (ext (planeMap cut))+16*ord x (ext (planeMap pole))-32*ord x (ext (planeMap root))≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*d+2*(ord x Λ+ord x l):=by
   obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have mid:=middle_at69 data input x ft
   rw[ai,av] at ft mid
   dsimp only
   rw[ai,av]
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[extended_polynomial_order];exact Int.natCast_nonneg _
   have fee:=contactFee72 data input x e dPow hf pr dlog
   have pm:=moved data x m kind site pr
   have cost:=log_toll72 (h:=ord x Λ+ord x l) (u:=ord x f) (n:=ord x (f+1))
     (D:=ord x (rationalDerivative f/f)) pr pm ft mid (fun hu _ => Z5.near_D df x hu) nn fee
   exact cost
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ts,cs,ps] at pay
 exact log_account72 ac dn pay hi
end ProximityPrize.SubmissionBinaryLower.T60
