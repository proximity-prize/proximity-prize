import ProximityPrize.SubmissionLower.JetTelescope
import ProximityPrize.SubmissionLower.JetGlobalRank
import ProximityPrize.SubmissionLower.TiltRank7113
import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.FourthVault107
import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.JetQuick
import ProximityPrize.SubmissionLower.JetFund
import ProximityPrize.SubmissionLower.Windows107
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option autoImplicit false
noncomputable section
namespace Aster71.Jet
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact Banner
open scoped Classical
variable{a w z p L l:ℕ}{k:Type} [Field k]
set_option maxHeartbeats 1050000
theorem fourth_cut(a w z p J₀ L:ℕ)(x:Expo):
  x∈Bevel.Tilt.tiles a w z p J₀ L↔Cut a w z p J₀ L x:=by
 rw[Bevel.Tilt.tile,Contact.deg_eq,Contact.ord_eq]
 unfold Cut
 omega

theorem fourth_count(ha:w≤a)(hL:2*w≤L)(z p J₀:ℕ):
  flatSize a w z p J₀ L=Bevel.Tilt.Four.count a w z p J₀ L:=
 cut_count ha hL (fourth_cut a w z p J₀ L)

theorem fourth_poles(ha:w≤a)(hL:2*w≤L)(z p J₀:ℕ):
  flatPoles a w z p J₀ L=Bevel.Tilt.Four.poles a w z p J₀ L:=
 cut_poles ha hL (fourth_cut a w z p J₀ L)

theorem fourth_depth(ha:w≤a)(hL:2*w≤L)(z p J₀:ℕ):
  flatDepth a w z p J₀ L+Bevel.Tilt.Four.depth a w z p J₀ L =
  Bevel.Tilt.Four.degree a w z p J₀ L+flatIndex a w z p J₀ L:=by
 unfold Bevel.Tilt.Four.degree
 simp only[Contact.deg_eq]
 exact cut_depth ha hL (fourth_cut a w z p J₀ L)

theorem fourth_eq_shelf(ha:w≤a)(hL:2*w≤L)(z p J₀ l:ℕ):
  shaped k (rowPairs w z p J₀) (rowA a) (rowL L) (rowW w) l =
   Bevel.Tilt.Four.shelf k l a w z p J₀ L:=by
 ext P
 rw[mem_shaped,Bevel.Tilt.Four.in_shelf]
 constructor
 · intro h
   constructor
   · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
     by_contra he
     obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
     exact(not_le.mpr hi) (h i x hx).2.2.2.2
   · intro i
     refine Bevel.Tilt.Four.member.mpr fun x hx=> ?_
     obtain⟨hq,hA,hB,hw,_⟩:=h i x hx
     exact(fourth_cut _ _ _ _ _ _ x).mpr ((row_cut_iff ha hL x).mpr ⟨hq,hA,hB,hw⟩)
 · rintro ⟨hl,h⟩ i x hx
   obtain⟨hq,hA,hB,hw⟩:=(row_cut_iff ha hL x).mp
    ((fourth_cut _ _ _ _ _ _ x).mp (Bevel.Tilt.Four.member.mp (h i) x hx))
   refine⟨hq,hA,hB,hw,?_⟩
   by_contra hi
   have he:=Polynomial.natDegree_le_iff_coeff_eq_zero.mp hl _ (not_le.mp hi)
   exact(MvPolynomial.support_nonempty.mp ⟨x,hx⟩) he

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module Contact Banner
open scoped Classical
variable{k:Type} [Field k]
local notation "LC" => Polynomial.C (R:=Form k)
variable{D f₀ f₁ f₂:Polynomial k}{u b:ℕ}{H:Form k}
variable{a w z p R L a' w' z' p' R' L' l:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem fourth_panel_shelf(hw:2*w≤a)(hL:2*w≤L)(z p R l:ℕ):
  panel k a w z p R L l=Bevel.Tilt.Four.shelf k l a w z p R L:=
 fourth_eq_shelf (by omega) hL z p R l

theorem fourth_store_bound(hd:D≠0)(hs:D.Splits)(hc:∀i,(factorOrd D i:k)≠0)
  (κ:factorSet D→ℕ)(hk:∀i,κ i≤factorOrd D i*u)
  (hz:∀i,co (factorLin D i)^κ i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (factorLin D i)^(κ i+1)∣psi D f₀ f₁ f₂ (LC H))
  (S:Submodule k (Labels k))(f:Labels k →ₗ[k] Labels k)(hS:panelFinite S)
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hb:3*a≤b)
  (hw':2*w'≤a')(hL':2*w'≤L')(hb':3*a'+u≤b)
  (ha:a'≤a)(hww:w'≤w)(hzz:z'≤z)(hp:p'≤p)(hR:R'≤R)(hll:L'≤L)(hgap:L'-a'≤L-a)
  (hf:∀x∈S,f x∈Bevel.Tilt.Four.shelf k l a w z p R L)
  (hH:∀x∈Bevel.Tilt.Four.shelf k l a' w' z' p' R' L',LC H*x∈Bevel.Tilt.Four.shelf k l a w z p R L):
  ∃t s:ℕ,
   t+D.natDegree*((l+1)*Bevel.Tilt.Four.degree a w z p R L)+D.natDegree*first a w z p R L l+
    D.natDegree*((l+1)*(b*Bevel.Tilt.Four.count a' w' z' p' R' L'+Bevel.Tilt.Four.depth a' w' z' p' R' L')+Bevel.Tilt.Four.poles a' w' z' p' R' L') ≤
   s+D.natDegree*((l+1)*Bevel.Tilt.Four.degree a' w' z' p' R' L')+D.natDegree*first a' w' z' p' R' L' l+
    (l+1)*(polePart D κ).natDegree*Bevel.Tilt.Four.count a' w' z' p' R' L'+
    D.natDegree*((l+1)*(b*Bevel.Tilt.Four.count a w z p R L+Bevel.Tilt.Four.depth a w z p R L)+Bevel.Tilt.Four.poles a w z p R L) ∧
   finrank k S+s≤t+finrank k (@curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ b)
    (Bevel.Tilt.Four.shelf k l a' w' z' p' R' L') S (LinearMap.mulLeft k (LC H)) f):=by
 have hf₀:=fourth_panel_shelf (k:=k) hw hL z p R l
 have hf₁:=fourth_panel_shelf (k:=k) hw' hL' z' p' R' l
 obtain⟨m,t,s,hm,ht,hs,hr⟩:=panels_curtail (z:=z) (p:=p) (R:=R)
  (z':=z') (p':=p') (R':=R') hd hs hc κ hk hz hn S f hS
  hw hL hl hb hw' hL' (ha.trans hl) hb'
  (by rw[hf₀];exact hf) (by rw[hf₁,hf₀];exact hH)
 have hp₀:w≤a:=by omega
 have hp₁:w'≤a':=by omega
 rw[fourth_count hp₀ hL z p R,fourth_poles hp₀ hL z p R] at ht
 rw[fourth_count hp₁ hL' z' p' R',fourth_poles hp₁ hL' z' p' R'] at hs
 rw[hf₁] at hr
 exact⟨t,s,pole_subtract ht hs hm (flatP1_mono ha hww hzz hp hR hll hgap hp₁)
  (index_eq hw hl) (index_eq hw' (ha.trans hl)) (fourth_depth hp₀ hL z p R)
  (fourth_depth hp₁ hL' z' p' R'),hr⟩
end
section
def fourth_credit(l a w z p J₀ L₀:ℕ):=first a w z p J₀ L₀ l
def fourth_debit(l a w z p J₀ L₀ t₀ r₀ J₁ L₁ b u e:ℕ):=
 fourth_credit l (a-b) (w-u) (z-t₀) (p-r₀) (J₀-J₁) (L₀-L₁) +
 offset (l+1) u e (Bevel.Tilt.Four.count a w z p J₀ L₀) (Bevel.Tilt.Four.count (a-b) (w-u) (z-t₀) (p-r₀) (J₀-J₁) (L₀-L₁))
theorem fourth_count_mono(a w z p J₀ L₀ t₀ r₀ J₁ L₁ b u:ℕ):
  Bevel.Tilt.Four.count (a-b) (w-u) (z-t₀) (p-r₀) (J₀-J₁) (L₀-L₁)≤Bevel.Tilt.Four.count a w z p J₀ L₀:=by
 apply Finset.card_le_card
 intro x hx
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=Bevel.Tilt.tile.mp hx
 exact Bevel.Tilt.tile.mpr ⟨h₁.trans (Nat.sub_le _ _),h₂.trans (Nat.sub_le _ _),
  h₃.trans (Nat.sub_le _ _),h₄.trans (Nat.sub_le _ _),h₅.trans (Nat.sub_le _ _),h₆.trans (Nat.sub_le _ _)⟩
end
end Aster71.Jet
end
noncomputable section
namespace Aster71.Bevel.Tilt.Four
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
variable{A:Axis k}{f₀ f₁ f₂:Polynomial k}
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
structure JetFlexible(χ:Vault) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c:ℕ):Prop where
 meter:Sliding χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
 labels:a≤l
 wide:2*w≤a
 root:2*w≤L₀
 smallWide:2*(w-u)≤a-b
 rest:2*(w-u)≤L₀-L₁
 diff:L₀-L₁-(a-b)≤L₀-a
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c +
   h*Jet.fourth_debit l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u e <
  creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h +
   h*Jet.fourth_credit l a w z q₀ J₀ L₀

theorem jet_columns{L B:ℕ}(hn:L+131071*(a-b)≤n)(hB:a≤B)
  (w z q₀ J₀ L₀ h e κ:ℕ):
  (n+e*κ+h*B)*count (a-b) w z q₀ J₀ L₀ =
   volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+e*κ+h*B-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+
   L*count (a-b) w z q₀ J₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+e*κ+h*B-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h ((Nat.sub_le a b).trans hB)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable[Fintype ι][CharP k 2130706433]

theorem jet_archive(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hs:D.Splits)(hq:D.natDegree<2130706433)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hM:JetFlexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (LC H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   V≤Banner.palette l (stock k a w z q₀ J₀ L₀ (131071+D.natDegree) N) ∧
   (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
    (131071+D.natDegree) (N-altitude (131071+D.natDegree) H)<finrank k V:=by
 have hd:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
 obtain⟨κ,hκ,hz,hn⟩:=Jet.kappa_atom hd f₀ f₁ f₂ hh
 let K:=Jet.polePart D κ
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 let B:=4*a+u
 let n:=limitAt (131071+h) L m e
 let N:=n+e*K.natDegree+h*B
 let W:=shelf k l (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
 let T:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ (131071+h) N
 let V:= @curtail k _ (Labels k) _ _ (Jet.atPole D f₀ f₁ f₂ B) W
  (Banner.palette l T) (LinearMap.mulLeft k (LC H)) (A.swap l)
 have ht':V≤Banner.palette l T:=fun _ hv=>
  ((@in_curtail k _ (Labels k) _ _ (Jet.atPole D f₀ f₁ f₂ B) W
   (Banner.palette l T) (LinearMap.mulLeft k (LC H)) (A.swap l) _).mp hv).1
 refine⟨K,V,N,Jet.polePart_ne D κ,Jet.polePart_dvd hκ,Jet.polePart_psi hz,?_,?_,?_,?_⟩
 · exact add_right_comm n _ _
 · exact Jet.passes_curtail (A:=A) (a:=a) (w:=w) (d:=131071+h) (n:=N) (W:=W) (S:=Banner.palette l T)
    D f₀ f₁ f₂ B (fun P hP=>(in_shelf.mp hP).1)
    (palette_mono le_rfl (fun F hF=>⟨stock_full hF.1,hF.2⟩))
 · exact ht'.trans (palette_mono le_rfl reserve_leC)
 have h₁:=linear_lowerC a w z q₀ J₀ L₀ (131071+h) N
 have h₂:=jet_columns hM.whole (B:=B) (by unfold B;omega)
  (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h e K.natDegree
 have h₅:=reserve_sliding hM.meter bal ht hh hf hc (131071+h) N
 have hcap:=hM.meter
 obtain⟨t,s,h₃,h₆⟩:=Jet.fourth_store_bound (b:=B) (z:=z) (p:=q₀) (R:=J₀) (z':=z-t₀) (p':=q₀-r₀) (R':=J₀-J₁)
  hd hs (Jet.factorOrd_cast hd hs hq) κ hκ hz hn (Banner.palette l T) (A.swap l)
  (palette_finite (l:=l) (V:=T)) hM.wide hM.root hM.labels (by unfold B;omega)
  hM.smallWide hM.rest (by unfold B u;omega)
  (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) hM.diff
  (fun P hP=>stable_axis A P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  (fun P hP=>stretchC ht hcap.size hcap.width hcap.cap hcap.joint hcap.fourth hcap.sloped hP)
 rw[palette_dim] at h₆
 have hbound:K.natDegree≤u*h:=by
  rw[mul_comm]
  exact Jet.polePart_bound hd hκ
 have hg:=hM.extra
 rw[Jet.fourth_debit,Nat.mul_add, ←Nat.add_assoc] at hg
 exact Jet.paid (l+1) B n L h δ c u e K.natDegree _ _ t s _ (finrank k V)
  (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (Jet.fourth_credit l a w z q₀ J₀ L₀) (Jet.fourth_credit l (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (Jet.fourth_count_mono ..) hbound h₁ h₂ h₃ h₅ h₆ hg

end
section
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
theorem jet_interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hsplit:D.Splits)(hq:D.natDegree<2130706433)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hjt:topTag H=J₁)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:JetFlexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) Banner.scale
    (weightedTotalDegree Banner.scale (toE H)) t*bdr t≤c):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   ∃t≤w,∃y∈fleet E (project k φ) (Banner.layer V H l a w (131071+D.natDegree) N (bdr t)),y∈FourthMotion.roof φ l AB Banner.scale (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topTag H≤J₁∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 obtain⟨K,V,N,hn,hK,hJ,hN,htV,hv,h₁⟩:=jet_archive hh hD hsplit hq hh' hf hc bal hM A f₀ f₁ f₂
 letI:Module.Finite k V:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hv
 refine⟨K,V,N,hn,hK,hJ,hN,htV,?_⟩
 have hf₀:FourthMotion.FrameBounds.allows AB (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
 have hr (t:ℕ):=FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
 exact sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs hv
  (FourthMotion.roof_start φ l AB Banner.scale) (FourthMotion.roof_mono φ l AB Banner.scale)
  (fun _=>FourthMotion.roof_finite) (fun t _=>hr t)
  (fun P hP=>FourthMotion.into_roof φ (palette_mono le_rfl stock_le (hv hP))) ht h₁

end
end Aster71.Bevel.Tilt.Four
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.JetAffineSix
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{θ x y z x' y' z' R R':ℚ}


def payment(σ:Affine.Scheme)(b u:ℕ):=Affine.fuel σ b u-47000000000

def cutTest(c m n t x y z r:ℕ):=
 decide (2118*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/2118):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:2118*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]

structure Offer(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:2118*k<y
 cap:y≤2118*l
 gain:Cut (payment σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (2118*Affine.both σ b u a w l*47234) y (y-2118*k) y (y/2118)
 bend:Cut (payment σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (2118*Affine.both σ b u a w l*hazard u) y (y-2118*k) e (y/2118)

theorem Offer.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:Offer σ b u a w l e x y)(h₁:Offer σ b u a w l e x' y'):
  Offer σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/2118) (y'/2118)=blend θ y y'/2118:=by unfold blend;ring
 have hD:blend θ (y-2118*x) (y'-2118*x')=blend θ y y'-2118*blend θ x x':=by unfold blend;ring
 constructor
 · exact(blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr

end Aster71.Swell.JetAffineSix
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.JetAffineSix
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{μ τ κ y:ℚ}

def nodeTest(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (2118*k<y∧y≤2118*l) &&
  cutTest (payment σ b u) (2118*(m+n)) n (2118*m*47234) y (y-2118*k) y y &&
  cutTest (payment σ b u) (2118*(m+n)) n (2118*m*hazard u) y (y-2118*k) e y

theorem node_sound(he:0<e)(h:nodeTest σ b u a w l e k j=true):
  Offer σ b u a w l e k j:=by
 simp only[nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (2118*(m+n)) n (2118*m*47234) y (y-2118*k) y (y/2118))
  (hd:Cut c (2118*(m+n)) n (2118*m*t) y (y-2118*k) e (y/2118)):
  Affine.Slash c m n k (2118/max 47234 ((t:ℚ)*y/e)) (y/2118):=by
 unfold Cut at hc hd
 have hpay:(((2118*(m+n):ℕ):ℚ))/(y*(y/2118))=((m:ℚ)+n)/((y/2118)*(y/2118)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Affine.Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/2118-k=(y-2118*k)/2118:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-2118*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-2118*k=0
   · simp[hz]
   · push_cast
     field_simp

theorem Offer.slope(he:0<e)(h:Offer σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧2118=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.Slash (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,2118/κ,y/2118,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

end Aster71.Swell.JetAffineSix
end
end

noncomputable section
namespace Aster71.Swell.JetAffineSix
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}

theorem Offer.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:Offer σ b u a w l e i x)(h₁:Offer σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   Offer σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.JetAffineSix
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.JetAffineSix
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(11*2118*t/((20*y+42*2118*x)*z)+(2118/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Turn c m n t x y z R)(h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (20*y+42*2118*x) (20*y'+42*2118*x') =
   20*blend θ y y'+42*2118*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<20*y+42*2118*x by positivity)
  (show 0<20*y'+42*2118*x' by positivity) hz hz' (show(0:ℚ)≤11*2118*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(2118/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound(hi:0< i)(he:0<e)(hj:2118*i<j)
  (h:cutTest c (2118*(m+n)) n (21*2118*t*j) j (j-2118*i) ((20*j+22*2118*i)*e) j=true):
  Turn c m n t i (j-2118*i) e (j/2118):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(20*j+22*2118*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(2118:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((2118:ℚ)*(m+n))/(j*(j/2118))=((m:ℚ)+n)/((j/2118)*(j/2118)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(20:ℚ)*(j-2118*i)+42*2118*i=20*j+22*2118*i by ring]
 field_simp
<;>ring

structure OfferF(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:2118*k<y
 cap:y≤2118*l
 gain:Cut (payment σ b u) (2118*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (21*2118*Affine.both σ b u a w l*47234) y (y-2118*k) (20*y+22*2118*k) (y/2118)
 bend:Turn (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l)
  (Affine.both σ b u a w l*hazard u) k (y-2118*k) e (y/2118)

theorem OfferF.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:OfferF σ b u a w l e x y)(h₁:OfferF σ b u a w l e x' y'):
  OfferF σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/2118) (y'/2118)=blend θ y y'/2118:=by unfold blend;ring
 have hD:blend θ (y-2118*x) (y'-2118*x')=blend θ y y'-2118*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (20*y+22*2118*x) (20*y'+22*2118*x')=
     20*blend θ y y'+22*2118*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<20*y+22*2118*x by positivity) (show 0<20*y'+22*2118*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr


def nodeTestF(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (0<k∧2118*k<y∧y≤2118*l) &&
  cutTest (payment σ b u) (2118*(m+n)) n (21*2118*m*47234) y (y-2118*k) (20*y+22*2118*k) y &&
  cutTest (payment σ b u) (2118*(m+n)) n (21*2118*(m*hazard u)*y) y (y-2118*k) ((20*y+22*2118*k)*e) y

theorem node_soundF(he:0<e)(h:nodeTestF σ b u a w l e k j=true):
  OfferF σ b u a w l e k j:=by
 simp only[nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<20*j+22*2118*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

theorem slashF (hk:(0:ℚ)<k) (hp:2118*k<y) (he:0<e)
  (hc:Cut c (2118*(m+n)) n (21*2118*m*47234) y (y-2118*k) (20*y+22*2118*k) (y/2118))
  (hd:Turn c m n (m*t) (k:ℚ) (y-2118*k) e (y/2118)) :
  Affine.AuctionSlash c m n k (2118/max 47234 ((t:ℚ)*y/e)) (y/2118):=by
 unfold Cut at hc
 have hpay:(((2118*(m+n):ℕ):ℚ))/(y*(y/2118))=((m:ℚ)+n)/((y/2118)*(y/2118)):=by
  push_cast
  ring
 rw [hpay] at hc
 unfold Turn at hd
 unfold Affine.AuctionSlash
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/2118-k=(y-2118*k)/2118:=by ring
 have hsmall:(2118:ℚ)/max 47234 ((t:ℚ)*y/e)≤1/22:=by
  have hm:(47234:ℚ)≤ max 47234 ((t:ℚ)*y/e):=le_max_left ..
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only [hm]
 rw [show (20:ℚ)*(y-2118*k)+42*2118*k=20*y+22*2118*k by ring] at hd
 have ht:(k:ℚ)<y/2118:=by linarith only [hp]
 have hh':=Gauge.auctionJetWidth_le hsmall ht.le
 have hw:0<Gauge.auctionJetWidth (y/2118) k:=by unfold Gauge.auctionJetWidth; positivity
 have hc':((m:ℚ)+n)/((y/2118)*(y/2118))+n/(y/2118)+
   m/((2118/max 47234 ((t:ℚ)*y/e))*Gauge.auctionJetWidth (y/2118) k*(y/2118-k))<c:=by
  rw [Gauge.auctionJetWidth,hR,max_def]
  split
  · rename_i h
    have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
    have hq':(t:ℚ)≠0:=by
     intro h'
     rw [h',zero_mul,zero_div] at hq
     exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring
 refine lt_of_le_of_lt (add_le_add le_rfl ?_) hc'
 refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
 · exact mul_pos (mul_pos (by positivity) hw) (sub_pos.mpr ht)
 · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by positivity)) (sub_nonneg.mpr ht.le)

theorem OfferF.slope(he:0<e)(h:OfferF σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧2118=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.AuctionSlash (payment σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,2118/κ,y/2118,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]


end Aster71.Swell.JetAffineSix
end

noncomputable section
namespace Aster71.Swell.JetAffineSix
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}

theorem OfferF.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:OfferF σ b u a w l e i x)(h₁:OfferF σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   OfferF σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.JetAffineSix
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.JetAffineSix
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z χ:ℕ}{xs:List Node}
def pairTest(σ:Affine.Scheme)(b u a w l e i x j y:ℕ):=
 (nodeTest σ b u a w l e i x && nodeTest σ b u a w l e j y) ||
 (nodeTestF σ b u a w l e i x && nodeTestF σ b u a w l e j y)

def lineChain(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest (Affine.lane χ) b u a 0 l e i x || nodeTestF (Affine.lane χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest (Affine.lane χ) b u a 0 l e i x j y &&
   lineChain χ b u a w l e j y xs

theorem line_march(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:lineChain χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer (Affine.lane χ) b u a 0 l e s z∨OfferF (Affine.lane χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh

def MixedLin(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer (Affine.lane χ) b u a w l e k y∨OfferF (Affine.lane χ) b u a w l e k y)

def linearPage(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel (Affine.lane χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic(h:linearPage χ b u a w l e z i x xs=true):
  Affine.Basics (Affine.lane χ) b u a w l e∧LinearPermit b u a w z∧lineChain χ b u z w l e i x xs=true:=by
 rw[linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

end Aster71.Swell.JetAffineSix
end
noncomputable section
namespace Aster71.Swell.JetAffineSix
open Finset Banner
open scoped Classical
variable{σ:Affine.Scheme}{a b c d e f g h i j k l m n p q r s t u v w x y:ℕ}{xs:List Node}
def Suitable(σ:Affine.Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*Affine.stride σ*(k+1)∧y<r+1∧Offer σ b u a w l e k y

def SuitableF(σ:Affine.Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*Affine.stride σ*(k+1)∧y<r+1∧OfferF σ b u a w l e k y


def chainMix(σ:Affine.Scheme)(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*Affine.stride σ)≤ i) &&
   (nodeTest σ b u a w l e i x || nodeTestF σ b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest σ b u a w l e i x j y &&
   chainMix σ b u a w l e j y xs

theorem march_mix(he:0<e)(hk:k≤u*w/(6*Affine.stride σ))
  (h:chainMix σ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer σ b u a w l e s z∨OfferF σ b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh

def Mixed(σ:Affine.Scheme)(b u a w l e q t r:ℕ):=
 Suitable σ b u a w l e q t r∨SuitableF σ b u a w l e q t r

theorem bdr_mix(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix σ b u a w l e i x xs=true):
  Mixed σ b u a w l e q t (march (q*t/(6*Affine.stride σ)) i x xs):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*Affine.stride σ:=by unfold Affine.stride;split_ifs<;>decide
 have hx:q*t<6*Affine.stride σ*(s+1):=by
  rw[Nat.mul_comm (6*Affine.stride σ)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)


def checked(σ:Affine.Scheme)(b u a w l e x:ℕ):List Node→Bool
 | []=>false
 | ⟨i,y⟩ :: xs=>
  decide (l/180≤ i∧x=y) &&
   (nodeTest σ b u a w l e i y || nodeTestF σ b u a w l e i y) &&
   chainMix σ b u a w l e i y xs

theorem checked_march(he:0<e)(hk:k≤u*w/(6*Affine.stride σ))
  (h:checked σ b u a w l e x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧l/180≤ s∧z<(march k 0 x xs:ℚ)+1 ∧
   (Offer σ b u a w l e s z∨OfferF σ b u a w l e s z):=by
 cases xs with
 | nil=>simp[checked] at h
 | cons p xs=>
  rcases p with ⟨i,y⟩
  rw[checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain⟨⟨⟨hi,rfl⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hki=>
   refine⟨i,x,hki,hi,?_,hj.imp (node_sound he) (node_soundF he)⟩
   rw[Nat.sub_self,mul_zero,Nat.zero_div,Nat.add_zero]
   linarith
  next hki=>
   obtain⟨s,z,hs,hz,hh'⟩:=march_mix he hk hh
   exact⟨s,z,hs,by omega,hz,hh'⟩

def pageMix(σ:Affine.Scheme)(b u a w l e x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧a≤38*(l/180+1)∧(b=18→a≤37*(l/180+1))∧w≤15*(l/180+1)) && checked σ b u a w l e x xs

theorem page_basic(h:pageMix σ b u a w l e x xs=true):
  Affine.Basics σ b u a w l e∧checked σ b u a w l e x xs=true∧a≤38*(l/180+1)∧(b=18→a≤37*(l/180+1))∧w≤15*(l/180+1):=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hu,h18,hv⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn,hu,h18,hv⟩

end Aster71.Swell.JetAffineSix
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.JetTilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
def GoodB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c+h*Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h+h*Jet.credit l a w z q₀ L₀

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1059):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 have hd₁:=hr.add (hh.right (Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e))
 have hc₁:=hs.add (hh.right (Jet.credit l a w z q₀ L₀))
 exact hd₁.below.strict hc₁ hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤1059)(hline:OnLine p q N h 1059)
  (hi:i≤(131071+N)*b∨132130*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132130*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132130 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132130 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132130*b≤ i)(hj:max i (132130*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1059-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132130*b)) 1059)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1059-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1059)
  (hh:h≤1059)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1059-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1059-N)*R) (δ+(1059-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1059).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB

def cornerB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀+h*(Jet.quickFirst (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l+
    Jet.offset (l+1) u e (valueCount a w z q₀ L₀) (valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))) <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+h*Jet.quickFirst a w z q₀ w L₀ l)


theorem corner_soundB(ha:Model a w z q₀)(ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (h₃:Jet.WindowFits a w z q₀ w L₀ l)
  (h₄:Jet.WindowFits (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l)
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC,Jet.debit,Jet.credit]
 rw[Jet.first_quick h₃,Jet.first_quick h₄]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc


def checkFit(a w z p L l:ℕ):=
 decide (2*w≤a∧a≤l∧2*(a+w-L)≤w∧a+w-L≤2*z∧a+w-L≤p)
theorem fit_sound(h:checkFit a w z p L l=true):
  Jet.WindowFits a w z p w L l∧2*w≤L:=by
 rw[checkFit,decide_eq_true_eq] at h
 exact⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,by omega⟩,by omega⟩

end Aster71.Bevel.JetTilt
end
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}

def grantJet(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1059-h)*Z₀⟩

theorem grantJet_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(1059-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantJet M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantJet]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(1059-h) by omega)
 have hh:=Nat.mul_le_mul_right (1059-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
def Window.jetGuard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132130*b≤ i)∧max i (132130*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.jetFund(x:Window)(h:ℕ):=
 grantJet x.order x.wage x.rebate x.decay h
def Window.jetBound(x:Window)(h:ℕ):=x.charge+(1059-h)*x.decay

theorem Window.jetLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.jetGuard T b a d=true)(hl:L≤x.upper)(ht:T.jetMet L h μ):
  (x.jetFund h).paid μ:=by
 simp only[jetGuard,decide_eq_true_eq] at hx
 exact grantJet_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.jetBasic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=JetTilt.cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.jetGuard T b a d &&
 (JetTilt.checkFit a w z p L₀ l && JetTilt.checkFit (a-b) (w-u) (z-t) (p-r) (L₀-L₁) l &&
  decide (L₀-L₁-(a-b)≤L₀-a)) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.jetBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132130*b)) 1059 &&
 edge (x.jetBound 981) c x.upper 981 && edge x.charge c x.upper 1059 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate


end Aster71.Bevel
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Four.JetLift
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{J₀ J₁:ℕ}
def GoodB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c+h*Jet.fourth_debit l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u e<creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h+h*Jet.fourth_credit l a w z q₀ J₀ L₀

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1059):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Four.poles a w z q₀ J₀ L₀))
 have hs:=(((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
 have hd₁:=hr.add (hh.right (Jet.fourth_debit l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u e))
 have hc₁:=hs.add (hh.right (Jet.fourth_credit l a w z q₀ J₀ L₀))
 exact hd₁.below.strict hc₁ hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤1059)(hline:OnLine p q N h 1059)
  (hi:i≤(131071+N)*b∨132130*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132130*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132130 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132130 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132130*b≤ i)(hj:max i (132130*b)≤j)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1059-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132130*b)) 1059)
  (h₂:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1059-N)*R) c j N)(h₃:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 1059)
  (hh:h≤1059)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1059-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1059-N)*R) (δ+(1059-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1059).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB


def cornerB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic a w z q₀ J₀ L₀ 0 1 0 0+h*economic a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*economic a w z q₀ J₀ L₀ 0 0 0 1+h*(Jet.quickFirst (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) l+
   Jet.offset (l+1) u e (economic a w z q₀ J₀ L₀ 1 0 0 0)
    (economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0)) <
  (l+1)*(n*economic a w z q₀ J₀ L₀ 1 0 0 0+L*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*economic (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1+h*Jet.quickFirst a w z q₀ J₀ L₀ l)



theorem corner_soundB(ha:localOK a w z q₀ J₀ L₀=true)
  (ht:localOK (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)=true)
  (h₃:Jet.WindowFits a w z q₀ w L₀ l)
  (h₄:Jet.WindowFits (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l)
  (hc:cornerB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:=by
 obtain⟨hf,hj,hr⟩:=localOK_sound ha
 obtain⟨hf',hj',hr'⟩:=localOK_sound ht
 have hX:Jet.WindowFits a w z q₀ J₀ L₀ l:=
  ⟨h₃.tall,h₃.labels,h₃.narrow,h₃.third,h₃.pair,hj⟩
 have hY:Jet.WindowFits (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) l:=
  ⟨h₄.tall,h₄.labels,h₄.narrow,h₄.third,h₄.pair,hj'⟩
 dsimp only[GoodB,debitC,creditC,Jet.fourth_debit,Jet.fourth_credit]
 rw[Jet.first_quick hX,Jet.first_quick hY]
 rw[count_value hf hj,count_value hf' hj',degree_value hf hj,degree_value hf' hj',
  depth_value hf hj,depth_value hf' hj',poles_value hf hj,poles_value hf' hj']
 simp only[cornerB,economic,rapidFull_eq hr,rapidFull_eq hr',decide_eq_true_eq] at hc
 exact hc


variable{G g y M B C Z₀:ℕ}
theorem bars_sound(h₀:bars b u a w z p R r G y m e δ M B C=true)(Z₀ L h:ℕ):
  Sliding (grantJet M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1059-h)*Z₀) L h:=by
 rw[bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest_sound (sampled ..) (sampled ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
 dsimp only[grantJet]
 omega
end Aster71.Bevel.Tilt.Four.JetLift
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L R:ℕ}{T:Stipend}
def Window.jetQuad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.JetLift.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.jetGuard T b a d &&
 (JetTilt.checkFit a w z p L₀ l && JetTilt.checkFit (a-b) (w-u) (z-2) (p-r) (L₀-L₁) l &&
  decide (L₀-L₁-(a-b)≤L₀-a)) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.jetBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132130*b)) 1059 &&
 edge (x.jetBound 981) c x.upper 981 && edge x.charge c x.upper 1059 &&
 Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.jetQuad_sound{x:Window}
  (hx:x.jetQuad T b u g a w z p R r l d c=true)
  (hn:981≤h)(hh:h≤1059)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.jetGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  Tilt.Four.JetFlexible (x.jetFund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.stride (x.jetBound h) c:=by
 simp only[jetQuad,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,⟨⟨hL,hL₀⟩,hL₁⟩⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[jetGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 have hi':x.lower≤(131071+981)*b∨132130*b≤x.lower:=by omega
 obtain⟨hX,hX'⟩:=JetTilt.fit_sound hL
 obtain⟨hY,hY'⟩:=JetTilt.fit_sound hL₀
 have hleft:=Tilt.Four.JetLift.corner_soundB hA hB hX hY h₀
 exact⟨he,JetTilt.heightDown ha hn hr hh,Tilt.Four.JetLift.bars_sound hm _ _ _,hX.labels,hX.tall,hX',hY.tall,hY',hL₁,hw,
  Tilt.Four.JetLift.changing_from (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.JetLift.corner_soundB hA hB hX hY h₁) (Tilt.Four.JetLift.corner_soundB hA hB hX hY h₂) (Tilt.Four.JetLift.corner_soundB hA hB hX hY h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}


def Sheet.sixTest(s:Sheet)(k:Info):=
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 JetAffineSix.pageMix (Affine.lane k.lane) k.b k.u s.a s.w s.l s.d s.fast.origin s.fast.rest &&
 s.quadPrice k s.fast 5 6

def Sheet.sixCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.sixTest k && decide (k.u=6∧s.cut=0) &&
 x.jetQuad (k.jetFund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c

def SixCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.sixCheck k g x=true

def sixScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.sixCheck k g x && sixScan k g (x.upper+1) j rest

theorem sixScanned{xs:List (Sheet×Window)}(hx:sixScan k g i j xs=true):
  SixCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[sixScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[sixScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem SixCovered.join(ha:SixCovered k g i j)(hb:SixCovered k g j l):SixCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Step14.PackedSix
open Bevel

-- Each knot has a 20-bit horizontal coordinate and a 31-bit price.
def knots:ℕ→ℕ→ List Swell.Node
 | 0,_=>[]
 | n+1,v=>⟨v%1048576,(v/1048576)%2147483648⟩ :: knots n (v/2251799813685248)

-- The sheet header contains a,w,z,p,R,l,d,c, the starting price and the knot count.
def unpackSheet(v:ℕ):Sheet:=
 ⟨(v/1)%4194304,(v/4194304)%1048576,(v/4398046511104)%1048576,(v/4611686018427387904)%1048576,(v/4835703278458516698824704)%1048576,(v/5070602400912917605986812821504)%33554432,(v/170141183460469231731687303715884105728)%32768,(v/5575186299632655785383929568162090376495104)%309485009821345068724781056,0,0,⟨(v/1725436586697640946858688965569256363112777243042596638790631055949824)%2147483648,knots ((v/3705346855594118253554271520278013051304639509300498049262642688253220148477952)%64) (v/237142198758023568227473377297792835283496928595231875152809132048206089502588928)⟩,⟨0,[]⟩⟩

-- Adjacent windows share one boundary. The grant follows directly from jetFund.
def unpackWindow(T:Stipend)(i v:ℕ):Window:=
 let j:=(v/1)%4194304
 let M:=(v/182687704666362864775460604089535377456991567872)%32
 let B:=(v/5846006549323611672814739330865132078623730171904)%1180591620717411303424
 ⟨i,j,(v/4194304)%524288,(v/2199023255552)%4194304,(v/9223372036854775808)%32768,(v/302231454903657293676544)%604462909807314587353088,M,B,(T.floorAt M-Vault.level M j)*B/262144,0⟩

def expand(T:Stipend):ℕ→ List (Sheet×ℕ)→ List (Sheet×Window)
 | _,[]=>[]
 | i,(s,v)::xs=>(s,unpackWindow T i v)::expand T (v%4194304+1) xs

theorem sixChecked{k:Info}{g i j:ℕ}(xs:List (Sheet×ℕ))
  (h:sixScan k g i j (expand (k.jetFund g) i xs)=true):SixCovered k g i j:=
 sixScanned h
def n0:=unpackSheet 0x19c4ba852e9f02dc505ec520d653f5b31e9562c994e7a350e5e11686a1d9e6121f74365c36347387f9c125fe2864d83dc0a7f18b53bcc5122d09475ed171f0f4251c2e163444243d64a50566887d7d70d08c080ebbd34f0de421c28334615ae436b7cebc21f006c08777839912236043bbc3ac4cd699ae5b8354702fa1e8143cfa0a41b0a41a8520d974f8111700
def n1:=unpackSheet 0x1a85013bb0099af18920e548ba565bd6a899e1c9d9d5a451669d1e331c89f457a04cd66f37c5439f99226629966762e340ac940b8e53c492a9514d425f81fdac25af74de3587244b6079c5853c7ecae1988ec78edaf9670e1d41c58d1bc15ec6370a64ac221c06ca2f50839912236517a843ed3686e2ddf5745cd3f661e8143cfa0a9178a9170548bd804cd11700
def n2:=unpackSheet 0x1ac290633092d2f826d47557d257169d9a9b9549ee296111975120607d39f9be20874663385cf3a58c04663a0467f7b89cae550ba48fdd92d8594f7e2912027b25e7522e36014450add3c590d87f492a188fd18ee6bd9c0e32d1c6b2aa41603e3729819c222c86cdd3350399122366e99a840656b5e02044b92b6f54a2c8143cfa0aafa8aafa0557d58496911700
def n3:=unpackSheet 0x1b0b459fb11c03002d39c566ea57fed53a9d48ca083a9251c809234744e1ff24a0d9270d38f493ae7a98464a7468edaad4b0160bbad45b93076151bb44f2074b261f5246367b8455fe4d459c787fc7865090db8ef2842f0e4871c7d7bcc161b6374895f8223d46d174f60399122368ba7b041fe5904b4b3262ecc5f822c8143cfa0acdd8acdd0566ed88e0111700
def n4:=unpackSheet 0x1b53fb46b1a5330833aeb5760258e70efc9efc4a224c0dd1f8c1262dd4f2048aa12b1152398c43b76857665ae269e3a3bcb1d70bd1212c13366953f94b120c1b26575d4636f5a45b509c85a8188045f8d891e58efe45ca0e5e01c8fc6121632e3767908c224dc6d514cc839912236a8a664439cfae92a6ee860437be22c8143cfa0aec08aec00576058d29911700
def n5:=unpackSheet 0x1b9cb593322e6b0db4eaf5803659869c04a022aa343d0e9219ad282e79ea08312163c1a639f2c3bd9d53c665fe6a8f7254b3068be0dfd41356395594f9f20f5c26808bd23748445f5b99c5aff080ab362892998f0856700e6ca1ca0993c1642e3785b5fc225906d8b2f1839912236c5978c452bfe8949943b3690068e2c8143cfa0b0070b0068580399173511700
def n6:=unpackSheet 0x1be56c0632b79b126e2be588e65a0fb110a11d6a43a9d91235b529e7f29a0b4d2194a7823a4a13c2f958466f726b244ec4b4090bee919893714956fe0d92122126a51904378ea46301c145b6a081086fc093328f11db490e7911cb0e8ec1650637a387d4226286dc4efc039912236e277e046b876fc16775a4237a3ba2c8143cfa0b11d0b11c8588e995bcd11700
def n7:=unpackSheet 0x1c2e27173340d31712d415916e5a9664f6a2138a52d4dc12513d2b99b8aa0e5a21c4b8513a9fc3c83fea2678bc6bb6c09cb506cbfc1027138be15861dc9214d926c920de37d3a4669e1c85bd348164dba093c90f1b4d880e8541cc12564165da37c14bc0226c06dfe95b039912236ff4ad8484838c483d36ffe341f462c8143cfa0b22e0b22d8591719a06911700
def n8:=unpackSheet 0x1c76de48b3ca031ba90b4599da5b1b7c84a3068a61d28dd26c6d2d469bd2115da1f43d723af463cd771d6681e86c47899cb6014c09658693a61959c1fe32178826ecde743817e46a31d6c5c3b081c07390945d0f24b4330e9151cd1533c166ac37def518227546e381a60399122371c0d3049db3c3b3ac4010d5e03422c8143cfa0b33b8b33b0599dd9e50111700
def n9:=unpackSheet 0x1cbf95d4345333202aa5a5a21e5b9e42e2a3f50a708c585287192eec0bfa1452a222f5753b4773d297cf068ae86cd5e6dcb6f70c16874793bfd95b1d37e21a2b27101544385ac46dba4145ca0c821b5fb094ef0f2e07de0e9d21ce16d281677a37fc85ac227e46e7181503991223738c0a84b7143a1181018eb28238a2c8143cfa0b4440b44385a221a299911700
def n10:=unpackSheet 0x1d0851f534dc6b249bc625aa425c1f2bdaa4dfea7f12c112a161308b95a2173c2251099d3b9943d7a61e4693c46d627c70b7e94c237fd093d9395c73f2e21cc32732e9ee389ca4713a2345d05082757c78957e8f3750b40ea8d1cf17a2416846381a08a4228746eaace10399122375567084d0a746bda050b27cc35fa2c8143cfa0b5488b54805aa45a6e3511700
def n11:=unpackSheet 0x1d510a2db5659b28fa5595b2425c9e050ca5c6ca8d5b5e92bb313224b14a1a19227e60cb3be9a3dca0f5069c7a6decc5c0b8d70c3047d413f2295dc623621f5027554ece38dd6474afee45d67882cec3f0960b8f4086260eb441d016c5a1690c38377ad0229046ee3fa203991223771fd104ea6763af7f13af16ef87a2c8143cfa0b6488b64805b245ab2cd11700
def n12:=unpackSheet 0x1d99c6f5b5eed32d486ae5ba225d1af054a6a9ea9b6e8a12d49933b7a4721cea22ab14183c38c3e1896886a50c6e75474cb9c14c3ce2e7940ab15f1437b221d3277750e0391d24781d22c5dc8883273b2896960f49acd90ebf81d1157e0169d23854cccc2298c6f1d0c48399122378e8624504571743c2280d1231e862c8143cfa0b7448b74405ba25af76911700
def n13:=unpackSheet 0x1de6bb94367803320d2815c1de5da8e51ca78c8aabe40812ee65359ee2621fd5a2e345133c8cd3e801e1c6ae726f338f9cbacc0c4fc2cc9428016140e722250527b7c19a3975647f9ef2c5e5f08409502897948f648b150eda31d44f95816c9c38b9379c22e4c6fe2fa483a1a2237f17d245228dbb161e4705f19c00a2c8146d240b83c0b83b85c1e1b3c0111700
def n14:=unpackSheet 0xef542879c8be99b12d2030ec52d387dbc55eca4eb78428952b487418ee0ff6f0e50630a1ae4417f23f9a2c67a276d0530478e83ff98fc86fe8067077fd0a8ca0a7ac18e0f4a611ca49f4159c820bdd95021691a105eeca805622faac7258aea9458c14618bbeea061d9061d8430ec8e45f49eb10
def n15:=unpackSheet 0xf4f34431d37d1a38dbc331eea2e243ef857ac6504b6de09828089e92e1104708e939b791b676185c25202d37c280d295c48cb040ddc35071ad868318620ab170a90a14a0f72811e2865015b8c20df6f0821691a106fb78405b45c1d8b34aa54358b9542e8bbeea063dd863dd031eece9be89eb10
def n16:=unpackSheet 0xf69ef019d37d1a6e7d8931eea2e8fd7e857ac651237708982808b9b6b3104708eca3eda1b67618a0f6a82d37c28280a6448cb040ddc35071ad868318620ab170a90a14a0f72811e2865015b8c20df6f0821691a106fb78405b761515dd57136f8f604d548bbeea063dd863dd031eece9be89eb10
def n17:=unpackSheet 0x101bb0fe1e8c61bb70ad13463a30ca54845beee54f37a1c9f6e092039dd910a18f72a6bf1ca6b19ad94d22f32829c405544bce44302a9a875fd06af5aed0b0b10ac2e5c00fd40121668f415fdc2121969021691a1090cb48066d4019383edc53164c7cd548bbeea068c7868c703463cf46309eb10
def n18:=unpackSheet 0x111d1e102073d1d98be7837f2634159d04622405aa59658aa1e49bb7cdd122be107672151e8811b56b9d8323e62c68c94c5095c46c58ed07d2b87068ba50bade0b3caf7410a8812c3efe416f7c22412a88229e1a112095440797a5d4aa544bfe49edc8d548c2b8c06fe506fe4837f29039e89eb10
def n19:=unpackSheet 0xf39db929cd8a9a6328d231d462e7cd052577ee5104497897da48b6a51b103ee8ec5a32e1b5a1189a8cfa2d2282820b1fc48ab04051ed80717f866ed3fe0aadb0a6060ea0f6e611718a5c15b601fe8e29021691a0ff4714805a23b66d7e10652aedca0c1c0bbeea063a9063a8831d48e6c549eb10
def n20:=unpackSheet 0x2041c5d5bd3c6374d1bfc68a6a6164a14ab7bf6a9a8fd653ee1d23cbf45a21cd1ee5640f396d6336931e05ec0853bd23d89886086fae238ee288d7f36071666015c428682058e249640902d77842eedc9845e71a21776e4c6f33ac1ef0d327a1e327e1be41893360d14d8d14d068a6de9e314c080
def n21:=unpackSheet 0xff8d7541e54c1b3d594d338fe2ff403a25a7fc537e19749cfb08f818f090c870f2e9e531c3b3193c36e22e87e290ab68c4aca841e30db874898690345f0aece0a8914ea0fb3211a2423815e682031c42821691a1018e2140659ab9bac16e860a6b198d548bbeea067200671f833900f2a609eb10
def n22:=unpackSheet 0x10ca8b7e1fe401ce22b6e36b1232d1ebae5ff1e586d2de4a653497dbfe511c49900c6f521ddb81aa327d03124a2b3cf7484ed6c44f1ce387a8086d3ea180b6fb0ae0a24410534121241c4168a020ddaf8822049a106ed7c4074fc49194f999dc9ac820d548bf59506d6286d62036b14ff2009eb10
def n23:=unpackSheet 0xf108bcb1cd8a9a104ba931d462dd696ba577ee4fb693f897da488cba36903ee8e7142531b5a117f04c4c2d22826c7e6c048ab03d73c208717f85f984270aadb093322ec0f6e60e846e3c15b60194e760821691a0ca73b0405219ae8cdb9dfc5bbbcf0c1c0bbeea063a9063a8831d48e6c549eb10
def n24:=unpackSheet 0xff161b29e9051b619668346a6301df27e5bfa85397c0709f8208f457b4110c30f19f0fe1caa218f9d9782f37e2856d4e04bd683fc5278076088629c9bd0b0c00969872c0fd520eb6db3415fe81981131821691a0cc0898c05f65ac2c8a50f8f279b04d548bbeea068d5068d48346a8f48289eb10
def n25:=unpackSheet 0x106e87499f80e1c388693360723193d9905ec7c5618e91ca44e4937e66e918d60f8966b41d7ec19acb128308be296b7a704de1c414d51f87903864ade960b4c20991a7fc1020a0ee2a6941644019b85218219b1a0cdc290c0679cb5e168ff4943f8cccd548bd07e06c0e86c0e036074fc0709eb10
def n26:=unpackSheet 0x1fe2c6f73d19136720abb6828a5fbef4a8b6e4ea67c8c793d6cd1dabb4f21f5b9e27c812392d731f8ffe65e5b050ee4de497eb880b3f6b0ed4b8c8756a4165411355260e204561e9a74442d69c357d7dc845e71a1abebee4674cef385a20c3e6a00149be41893360d0518d05106828de8c894c080
def n27:=unpackSheet 0xfcd611d9e41b1bb0ffe934f1f30aa1f9c5ce58548ca27ca113490ec3bd913638f46ef2c1ceef194541e42fa5228d2c5404c7c8404d516076f6863609520b1f5097ae9880fea20ed175a4160d419b1a80821691a0cd8d404060c657b2580d0950011b8c1c0bbeea069e4069e3c34f20f20d89eb10
def n28:=unpackSheet 0x101467719eca59c5013f23624331be125e5ef8656644054a49dc9403b26119530f980f2d1d8a719c64884309be2997cddc4df40415d45c0790f864bf05b0b4af0992e3e01019a0ee5d36c162f019c2352021691a0ce11a90065d3257c96e28d60ffddcc1c0bbeea06c4886c48436244f652c9eb10
def n29:=unpackSheet 0x10e789e9a06571cef06c5375d232d5f33a6120c584b7454a8624974940391fd38ff09cff1e3b51a597e0031c3e2a870bd84fd98430952a07c1a06774ec40b96f09d9706e108dc0f5bdf5416e001a96f518228e9a0d4b7a8c07333a68c3b5130910afb0d548c261906eba86eba0375d5032b89eb10
def n30:=unpackSheet 0x1ff565a93d19136975d636828a6009c29ab6e4ea7128f713d6cd1ed8c6721f5b9e4d96ec392d7324519045e5b05187e3a897eb88226f8e0ed4b8cc31f731654113f0f6c020456202660682d69c390a3dd045e71a1c851ee869c1a34441f85d0c1b24d9be41893360d0518d05106828de8c894c080
def n31:=unpackSheet 0xfe156981e5dc1b30ef3233e522fcf15285b138531d24509df788e9302810e2e0f0b7b7e1c66818eb9ab62ecc8285596e44b33040152280751f06405daf0af9009b36bcc0fc060f865ed815efc1b6db17821691a0db6d8bc0624d5bad5953f4c00b970d548bbeea067ca867ca033e54f2ee09eb10
def n32:=unpackSheet 0x1070604a9f7071c25b54335baa3178832a5e42855f5f8e0a3698935e0f4917540f89c0361d56d19b5bb48304ba298d2d904d7e041c741b87870066477600b3f609de43901010c0fb41ab4163341ba7345021899a0dd39a2806c0fa1bd992bc585ea1ccd548bca5706b7586b75035bacfb8389eb10
def n33:=unpackSheet 0xfc9ad321e0ef9ba3b8303480f309f5f0e5c21a549551a49fc4c9137397111330f571f331cb5919729cc82f4a22945fc604bf2041708dd87630066d43d70b0f30a17872e0fd88106eda18160101d6fccf021691a0eb7e67806633f6662a0c241bb174cc1c0bbeea0690206901c34810f077c9eb10
def n34:=unpackSheet 0xfedad541e5f21b496a9a33e762fffd89a5b176537e55549dfe08f552a810e390f23c1eb1c67a191c55662ece628b79b504b35c40f553287523066445730af950a104e560fc0c106f804415f001d7ead7821691a0ebf56bc06770bac9c738df1cda990d548bbeea067cf067ce833e78f2f909eb10
def n35:=unpackSheet 0x110585102073d1d2907d23775e334701a0614c259282a94a8ad898f8b7a9205410257dac1e48e1ac1620031da22b5411ac4ffd044bdadd87c5186bc0c670b9c20a8a93c210954111b906416ea41e9745c8229e1a0f4ba2e407ca4a87a3d0498d31be18d548c2b8c06eec06eeb837761039e89eb10
def n36:=unpackSheet 0xfefe4b61e5601b2b20b43391e2fcf2fd65a83453339b349d0108eeab4010c910f1b86661c3c41915620e2e89828bb8cc84acd04130e9f0748d0673cb3e0aed30a40d1be0fb3810f1cab815e6c1ea9f4b821691a0f54fa5c06ab130fbc3b4638297800d548bbeea0672406723833920f2b009eb10
def n37:=unpackSheet 0x1075b9b09f4991d23a8f537432333e131c60e9e5919dc88a7ef498e2e6f91ee3102395901e1c11abf40e4318302b53864c4f53c446214487b0706b480a80b73d0a86082210460112c6438164e81ede819821691a0f6f40cc077690fcc50977046f9c8cc1c0bbeea06e8686e86037434fa4c89eb10
def n38:=unpackSheet 0x110d3faca073d1d3889c63775e33661e5a614c25966a300a8ad899764c09205410354b841e48e1ae1492c31da22b94b9a44ffd04547c7f07c5186d23cea0b9c20ac3dd361095411aa4aac16ea41fd89a40229e1a0fec4d20081af224cc1658d98c58f4d548c2b8c06eec06eeb837761039e89eb10
def n39:=unpackSheet 0x108b32f41f5409d502912375ae339415f06113259c04ac8a835c9a25b8c91f59904ad8591e2841b0bfd20319682bea53e84f718457b4e887b3286dfdfaf0b7760af30372104a41236481c16520212e1c40216b1a10970e20081301e4d7c1dc4cb49930c1c0bbf9e06eb606eb58375b0faa049eb10
def n40:=unpackSheet 0x10951f9a9f75e1c491ac4357b631c886d05dd5056a7e60ca2af094e44b21161c0fbec0c11d3711a27f678301982a8216e44d3244405a248780506c503fa0b36f0add507410082123554e0162f0214dd348218f1a10a6e9a407f0471a9c6775826fda6cd548bcc4606af706af68357b8fbaf09eb10
def n41:=unpackSheet 0x10533a331f3249bae767134c8630aae9d25c9d854995c10a0984911b1f9912958f4f592b1cd9e196f85f62f83a29977f484c49c42cf7c6876ad86a065f20b1960a934d3c0fe3a1197df3c1608c200284b021691a10014258076d5240b585cc542ea17136c0bbeea069928698f034c94f99249eb10
def n42:=unpackSheet 0x109e045d1f9461c560d3435af231dbc8ce5e2fe56c199d4a34c894ff334117290fbf37d81d5351a237556304822a6e91644d7d043bfbc68787986b5f3640b41d0ab0e6781017a11c11700164442045b9f821af9a1022dcfc07bdaa7950b7684919f62cd548bd7b306b5e86b5e035af4fca309eb10
def n43:=unpackSheet 0x10aad3129f9d41d999ba0380123411496c6235e5a917294aa2c09b79c65922b0106c1f411e8171b3d499a322822c2cd8d45058845bef6387c9306de3b310b9770adb8bfc1076011e42838168a020639c3021b91a1031ce1808640fc7989decd7a3ffb4c1c0bdb0a0700287002038014fcea09eb10
def n44:=unpackSheet 0x10735f319f4321c0d6e0135252315c50b25d3e455e487eca1aac93852d4914618f977eb11d08f19e1f8dc2fce62a0551304cbb443275fc8775086a7fa8a0b2690a9d5faa0ff2011a5f67816130201a809821691a100d404c07dc250fb2a1a4021a8d10d548bbeea06a4a86a4a035254fa1909eb10
def n45:=unpackSheet 0x10bc8bc69fb021dbfd86f382c334585336628145b153b98aaae49c6dfb39238d90886c2e1e9891b71cc72324dc2c8eca6050940467612407cee06f635060b9fb0b13efc410814126857841698821846e6821cd1a10c23734085f72606ef64e64071fc4c1c0be21207058870584382c4fd8109eb10
def n46:=unpackSheet 0x10edea25200c39e300ef038fe7351d7dc063f105c6ba3e8ad2949eb8eae927c610c645371f0951bd8265e3305e2d34358c51b804779ba887eab870ca42f0bc830b350be810b8a129aa4f416df821db0d38222f9a10ed869c08ae0430710847a3ed7ad0c1c0c04b3071fd071fcc38fe90061c9eb10
def n47:=unpackSheet 0x107a2c311f4321c1b15c3352523177ba3c5d3e4561b9d04a1aac93f4030114618fa5760e1d08f19fe36ca2fce62a3eb1584cbb443a3b0b8775086bbbdf70b2690acf7eca0ff20121fe01c161302128468821691a1094234407cb2a60348e2bdbe9fa44d548bbeea06a4a86a4a035254fa1909eb10
def n48:=unpackSheet 0x109fd3c31f9d41d838cff3801233e504626235e5a3883a0aa2c09ac6e28922b0105597101e8171b0fc06a322822bd06a4450588450ded807c9306c1c3480b9770a9212de10760112d9d14168a01eca18b821b91a0f650c5c083ac785ee3b42c11218f8c1c0bdb0a0700287002038014fcea09eb10
def n49:=unpackSheet 0x106992379f4321bf9c20c352523134d6be5d3e455953da4a1aac92e5b85914618f836a9a1d08f19b969082fce629b306a84cbb442726d687750868b10570b2690a5368380ff2010eff710161301e84729021691a0f42394807b4f96c70bd3b830d5b54d548bbeea06a4a86a4a035254fa1909eb10
def n50:=unpackSheet 0x106992379f4321bf9c20c352523134d6be5d3e455953da4a1aac92e5b85914618f836a9a1d08f19b969082fce629b306a84cbb442726d687750868b10570b2690a5368380ff2010eff710161301e84729021691a0f42394807b4fa76665eab54b719d8d548bbeea06a4a86a4a035254fa1909eb10
def n51:=unpackSheet 0x10e6cb3aa02291e2d5f393941b350efc00646665c3d1d28adf389e39f841291c90b261021f2cf1ba88a36333fa2cc5c0d85212c467e6b607f3486e2ec120bd460ac1d98a10c881173c84016f281f3f923822479a0f9fc91c08ae2ae0a00fdec3148334c1c0c0d23072838728343941d011489eb10
def n52:=unpackSheet 0x108d138e9f4321cc98c01362d232b0a5a85f07e58494828a4b8497cf2169197f9011e8e11d8ef1abbc9d830a322c2c32c84dff048504b10791f8765e8e30b4c30c5cb2ae101b015af7a641630028d1081021691a146884080961ec7d6ad011d43734fd23e8bbeea06c5a86c5a0362d4fa1909eb10
def n53:=unpackSheet 0x112c9b05a008c9ead6afd38f67361aacce63e305e6bb334ad114a2c60d49279d1149edea1f0511ce48dac32fee2f5aeb0c51ad04bef12a07e9b07a6b5dc0bc6b0cb6a53210b681631f62416dd029af3f28222c1a14d79f940a677c2e9480bba35d7d78c1c0c0378071ed071ecc38f69004649eb10
def n54:=unpackSheet 0x113ad131a02291ed3e29a393d7365e5092645f05ee14d3cade70a38fbab12907915f3e171f2ad1d07ea26333c42f942e04520d84c49a2007f2d07ae13350bd3c0cc19af410c7e1643114c16f2029cdb4a022479a14e6da500a84b573ae36111807fa68c1c0c0d230727b0727ac393d9011489eb10
def n55:=unpackSheet 0x108b19ee9f6191c5d94d635a1231ebee2c5e15c56e420d4a31c09548a51116cf0fc8f2911d48e1a380c843034c2a9a32f84d5904425d658783686c7ca6d0b3a00ae14d0810090123c34cc16288215c23a821799a10ae11d408456dbbb5eef9bd677de4d548bc4b706b4286b42035a14fb0c89eb10
def n56:=unpackSheet 0x10f7df46201cd9e466ff33924735455c2e643385cb20010ad9c09f33f379288910d39b4d1f1db1bef03ac332722d5b077851ecc47bb0c387efc071357030bcf80b41c67210c2812b46fd416ec4220fdca022411a1107ee50092870279e9f8b154f023cc1c0c0ada0724907248c3924900e6c9eb10
def n57:=unpackSheet 0x1053add11f33d9c06a4a53574531438b785dc78559d9d5ca295492ce41e115ea8f7bb6301d31219a8be9a300e229e16fcc4d1c84314c2d877db069f90f60b31e0a7fe0040ffe411547f20161bc1f5eceb821691a0faf675c07f165c74ccd12563e1c0d27b0bbeea06ae906ae8435748f99ec9eb10
def n58:=unpackSheet 0x10e9e57ca01cd9e2a5e8839246350d01d2643365c40df9cad9c09e504531288910b6e88c1f1db1bb4e542332702ce4e5e051ec846c94f307efc06f02ae90bcf80ae7770010c2811d5be1c16ec4201f19b022411a100f8cd808f28de0cd6a12f11518c0c1c0c0ada072490724883924900e6c9eb10
def n59:=unpackSheet 0x1089f5e59f5001d4d13af3751a338f2a006103059b8f2eca81a49a1b8b691f2b104a1be61e2371b0b89c6318ec2beb62b84f658458097487b2086e16c590b75e0af7e92c1048412439d6016500214cab7021691a10a655b8087025df83b9c9b4d0f0a0c1c0bbeea06ea386ea303751cfa8009eb10
def n60:=unpackSheet 0x10f7df46201cd9e4667ae3924635454ba4643365cb20010ad9c09f33f379288910d39b4d1f1db1beef328332702d5ae67c51ec847bb0c387efc071357030bcf80b41c67210c2812b46fd416ec4220fdca022411a1107ee5009286e74d2f8f4840c0544c1c0c0ada072490724883924900e6c9eb10
def n61:=unpackSheet 0x10de4d319f9461cb1bd5835666329e84005db1c585d743ca27509863e3c115c0103180951d2e61b13f29c300d82c6998f44d23c47f3c49877fa07636bab0b3770c65f620100c615d3840c163c82925789021af9a1492bc48098c47db01b998a93c38d4d548bd7b306acd06acc835668fca309eb10
def n62:=unpackSheet 0x113ad131a02291eedcf58396fa368b3da264b605f2df314ae7b8a41028512a00916c59001f4441d1cacfc3364a2fb3b218524b04c766e787f8507b0fb270bdae0cc4457210cfa164483bc16f7829cdb4a022479a14e6da500a8af3d01f8f89f1f9cb9cc1c0c0d23072df872df0396fd011489eb10
def n63:=unpackSheet 0x10a5d57e1f9461c40254d3566631ba1ea05db1c56919990a275094c43d0115c00fbc38e41d2e61a25bd74300d82a82b9604d23c4411eb8077fa06c806f60b3770ae61668100c6124afd28163c8217cb7d821af9a10be5bec08b428ac7fa07effc6fe04d548bd7b306acd06acc835668fca309eb10
def n64:=unpackSheet 0x10fa8126a02291e52b5f1393d7355a8a8a645f05cd62534ade709f700f19290790d9b9ab1f2ad1bf89652333c42d6938b4520d847cec6507f2d0714744e0bd3c0b41f0ac10c7e12b18ff416f2022072bc822479a110395e40995f9e6dc189da88aca44c1c0c0d230727b0727ac393d9011489eb10
def n65:=unpackSheet 0x1100bb21a02291e8e5ece3998b35c55bf264fd25d942078aef50a0bfb6612acc90fe766e1f5921c387c4e3385c2dd7d2a4527d8488da0907fcd0729a6170be0c0b6ed6a210d601314e33c16fc022dc324022479a116e192009ee659f6d6ff1b263a1c4c1c0c0d23073318733143998d011489eb10
def n66:=unpackSheet 0x8675595cfa190e9425f91af291a2c49b9301d72ea51ed8552f252735ffc955ac9069d29102f50fa62e481bb3d1ad55b962eb702d7a925c4d7204c4e5f687dfa0830266a0c8f90e4d231e13bd819c8f2901f2b830dee3a8353f9c186f71d40a5c94dc0ac744d2882e78d5492b87b06bca86bca035e54fa1909eb10
def n67:=unpackSheet 0xf13f2e69c83f9a0f7b7b311bb2def0822563ec5019567495b7889f0a289005a0ea14d9b1afc518663b7c2c8dc27dda95847c88401fc7d0703b86734aa60a9360a7d4ce80f51c11cb3cd815a1c20bc4b8821691a105e25c405674c40dbd224c258dd88c1c0bbeea06237862374311bce41fc9eb10
def n68:=unpackSheet 0xf6bd1109d2c29acf6c8b328b72f3c3bfc58bc452534aa499f808dae3c51077a8f039a9d1bb701902f1982db6028cdc594498b4415d5e0072c0868cae070ac7c0a99922e0f8ac11e6f08815ca020dd291821691a106e948c05c0256c5b177b25c0eaa0c1c0bbeea0651706516c328b8e96149eb10
def n69:=unpackSheet 0xfc3ab259dd451b912d2533feb308c9b285b3fe5492adf49e4309174e5610eac8f66cfac1c73719a1251e2ee1229c037244b528429e6428754b86a657410afca0ab61bdc0fc461202b8e815f2c20fde57021691a107ef2b8061cad5228da3b1c493580c1c0bbeea067fd867fd433feceea289eb10
def n70:=unpackSheet 0x101b897f9e7c81c54bd703575731e015685dc9856d78100a298895449ef115f00fcaf5301d31b1a40d65a300f22ab4bcb04d1dc43e3156877dd06c046980b3200ad2de9c0ffe8121e8390161bc211e83f821691a108f41fc067cf963b1a113f1129b74c1c0bbeea06aeb06aeac35758f3e409eb10
def n71:=unpackSheet 0x107363c11f24a9d1a1d3a36efb3336bae0605945921a1e4a6f84991d67611d45103002b21df1b1ae1f45e313fe2bab97544eed8452b31b07a7486da7bd80b67e0aefda3e10392123a63d816454213f020021691a109f810006e1113172cd8bfccb4c60c1c0bbeea06ddf86ddf436efcf92549eb10
def n72:=unpackSheet 0x111d1e102073d1d721aa037a7a33d29d3061a265a333f2ca94109af81e01214b1062d9f11e6221b37a05e320222c397ab4503a04687bda87ca88701d8c60ba340b382282109ce12c1646016efc22412a88229e1a1120954407917260b263c016f68d34d548c2b8c06f4f86f4f037a7d039e89eb10
def n73:=unpackSheet 0xf88a6301d6f89b1003f7331fb2fa8e37859bd453058e489baf08ec866610a5a0f1e21fd1c0241927a9742e2d828f8b8e84a41041718c7073c48685de360adce0a7a0a360fa1c118a6f7c15da42005e3b821691a1002f1dc05f5b8b2add45ba7a6fe48c1c0bbeea0663f8663f4331fceb7c49eb10
def n74:=unpackSheet 0x20408041bd39f374b04a868a2a6160f702b7b86a9a2d2a93ed6123c16e3a21b91ee45579396b6336777fc5ebd453ba76949881086f75d98ee218d7eed771665715c3df9c205862495f57c2d77442ee64c045e71a217732606f28393928f6595b6062d5be41893360d1458d145068a2de9cf94c080
def n75:=unpackSheet 0x108d3ebb1f70a1c787f4335eb23217c4ce5e96a57288a24a3f9095ad5dc918448fd1391c1d6f71a4077863072c2a9bca3c4db944401d2e878c506bcb6750b4640abd317a1018411da62c416388207bdd4021899a103deea007061de644962d5d345b58d548bca5706bd686bd6035eb4fb8509eb10
def n76:=unpackSheet 0xf108bcb1cd8a9a1053ef31d472dd6a746577f04fb693f897da488cba36903ee8e714a991b5a217f05cd62d22a26c7e6c048ab03d73c208717f85f984270aadb093322ec0f6e60e846e3c15b60194e760821691a0ca73b0405219c8d6baed3977bb1c8c1c0bbeea063a9063a8c31d48e6c549eb10
def n77:=unpackSheet 0x1fe3dbc93d1f936952833687565ffaa18eb76a0a6dfaf3d3e5011e4bd8c220d89e37493039546320f9cdc5e98c510c1c789849880c882c8edd20c852388165f01346f772205141e6bb78c2d7243509598045e71a1a84acc064edacccc0ddaa362af135be41893360d0eb0d0ea868759e8fc94c080
def n78:=unpackSheet 0xffbb37a1e9d41c18f2b535bef315dc36e5e48e55be1c1ca372092e9c361175d0f7aa7f01d57019966f10304a4294c4f9c4d78040ed8698785e06411f1e0b3c8098171821009e0ec63c101623c19828ef821691a0cc1477c06160728d56c6464d4fd14c1c0bbeea06b7e06b7dc35bf0f4ea09eb10
def n79:=unpackSheet 0x10edd073a073d1d133a5837a7a3314531a61a2658b54e04a941097f8b0d9214b100254c41e6221a74f2ac320222aaf64c4503a0433a99b07ca88679bb620ba3409d6f826109ce0f49e7d016efc1a638cd0229e1a0d31c668070bc2abcda64436efae64d548c2b8c06f4f86f4f037a7d039e89eb10
def n80:=unpackSheet 0xf5eb2fd1d75e1a4e843e3258e2e40c7c25864a506820f49962889eceb9906800e8dabb61b9d5181ab49a2d8d427020728494d43dedaee872680603aeb70ac09093f63c00f8300e91fb7c15c4819609a4021691a0cb04d2005631b32da418c820c58ecd548bbeea064b2064b1832590ebaf09eb10
def n81:=unpackSheet 0xfad4f841e0661b69f154346df302e3a1a5c00c53b755049f8c88f82f97110d48f21751e1cabf19088ec82f3ac2873a74c4bdac3fc24d58760f06290a440b0c80967236a0fd5a0eb02b0815fec19713c1821691a0cb89e0c05c16b20531b855e72074cc1c0bbeea068dc068dbc346e0f03309eb10
def n82:=unpackSheet 0x10edd073a073d1cf9811e3775e32e7babe614c258690afca8ad89778fd9120540ff547171e48e1a60459631da22a8fdea44ffd0430f7d807c51867650190b9c209d38a68109540f47b93416ea41a638cd0229e1a0d31c668070762a18fb5cd0d4d2c8cd548c2b8c06eec06eeb837761039e89eb10
def n83:=unpackSheet 0xf5307e19d4c21a3d6db3321162e28837057e8a504a8dc8988ec89d5bf69051d0e8f11811b7911825837c2d53c27269a5848f5c3e74be5871ea861e9ae00ab66098d696a0f77e0f62364015bc81b46abd821691a0da355ec0593af35ada230b83a2c20d548bbeea0642306422832118ea6109eb10
def n84:=unpackSheet 0xfda6a271e5071b00e60c338862f7bcf6e5a72c528ec6209ce4c8da44d510c618ef30acc1c37618c4dfee2e81e281a9fb44ac183fc4c900747c063a11100aebd09ace48a0fb200f81d2bc15e5c1b6bcca821691a0db5e6540617bfdc9b5a5483ea1ef4d548bbeea0671106710833888f28389eb10
def n85:=unpackSheet 0x107865259f7fb1c336b6235d4a3190a3b85e702561fe4e0a3b8893a603e917db0f915b3f1d65019c25c0c3063029a1872c4da3441e6231878aa06676ced0b44d09e2a11e101860fbabb5c163dc1bb27db821999a0dd93edc06ca5efbc504cafbc207ecd548bcff706ba986ba9035d4cfbfd89eb10
def n86:=unpackSheet 0x10e611d2205031cef5c5f3738e32db49a060e12585f1f30a7f409781a8511f170ff9b9271e2791a6f82a231a342aba81f44fa54438f6a987bc886900c6c0b8f60a1f805c1083010171e7c16d101c4ee3f822781a0e2771fc074e5205a4e323a7a4942cd548c1e3006e7206e71837391028189eb10
def n87:=unpackSheet 0xf9e79e51dc731a9e6ab5329f22ed717ea58de65182ed0c9a3288c00fb4107dc8ecc55c71bc1018910a0e2dc5e27e28e5449a383fd3da0872e3064cedf30aca909f626a60f8de105671b015cc41d62743021691a0eb13a18061ad396b41da55702b320d548bbeea0653e8653e0329f4ee3989eb10
def n88:=unpackSheet 0x100cbf3f1e8f89c396e7b35a0331a33cae5e13a5651aea0a31709421bf0116c48fa3b21d1d47619ec9aec303182a00d6044d524426e0a8878280681b3ba0b3820a2e5d461005210847968162081d87a5f821691a0ec3d2fc06b3ca926b326c1d6ed214c1c0bbeea06b4086b40435a04f47c49eb10
def n89:=unpackSheet 0x104fd57d9f1021cd02da936c1732a8d95a6009058112674a66f497112f691c5f8ff0d1d61dda41a678106311aa2abcda304eb4c436d70907a23869645e80b6150a454f7010320109a2354164041d9f6e1021691a0ecfb7080707091b0f2baff82c95e4c1c0bbeea06d8306d82c36c18f88109eb10
def n90:=unpackSheet 0x1ff40cdd3d3a5368f8bdc686165ff224bcb7474a6d40ed93e14d1e3ecd6a20759e36d6f9394a43210e9425e88a5112e1a49831080e69ad0edaf0c8b6f8c165c21359c6c4204e41e9ea8182d70035818aa045e71a1ac0c55067e5ee78f004fb295de331be41893360d0c30d0c2868619e9d294c080
def n91:=unpackSheet 0xfcd611d9e41b1bb0f7a334f1e30aa0f105ce56548c8168a113090ec3bd913638f46ef2c1ceef194541e42fa5228d2c5404c7c8404d516076f6863609520b1f5097ae9880fea20ed175a4160d419b1a80821691a0cd8d404060c63d1b7a99dd6e56388c1c0bbeea069e4069e3834f20f20d89eb10
def n92:=unpackSheet 0x1087dcd61faef1c4b34c83625631b5dc645efdc5656c17ca4ae493ee0391197e8f95f9a61d91219c349c630aba2993dae44e17c41973448795f06541e260b55b09a53dbc1030a0f0dcc40165f41a14d9a821cc1a0d0a6cd406c11ec178ba78dfa4a528d548be1b806c4b06c4a836258fd7789eb10
def n93:=unpackSheet 0xff8ac191e66d1b3a2a2833aea2fe940e25ab5053603df89d5608f35c1910d1f8f2339f11c4ad1921af1a2ea0a28ce777c4af04414aa7a874bf8675e3160af140a434ee40fb8010f4852c15ea01ead982021691a0f56cc1006b53aa080d1409c5fee88d548bbeea0675d8675d033aecf33689eb10
def n94:=unpackSheet 0x10292e5e9ea839c75659935d763213c1845e7345724eaa4a3ba895adf7b117d60fd24ae51d6371a4470b2305e02aa744844d95c43a205a0788906af39db0b4000a9dd502100da11926ad8162681fe0c3e021691a0ff061f0074c82ec6f692dec87b1e0c1c0bbeea06baf06bae835d78f541c9eb10
def n95:=unpackSheet 0x108789e91f9461c28f59435af23181583a5e2fe560c13d0a34c893927db917290f915aa61d53519d53c8a304822a36e99c4d7d043bfbc68787986b5f3640b41d0ab0e6781017a11c11700164442045b9f821af9a1022dcfc07b822fdbbb79b04905b953218bd7b306b5e86b5e035af4fca309eb10
def n96:=unpackSheet 0x1114fea12073d1d4815ef3775e33855270614c259a5519ca8ad899f46019205410452c8c1e48e1b015f9231da22bd5d9744ffd045d11f987c5186e836550b9c20afc2be6109541235174c16ea4210e9818229e1a10874c0c086c0504720ba1fcba4c5cd548c2b8c06eec06eeb837761039e89eb10
def n97:=unpackSheet 0x108a88799f8b91c3056dd35a0231920ab85e15856313f4ca31ec93e4348116db0f9c70961d4b219decd5a303aa29e647884d674429d9d9878578688aad10b3ea0a3e8dc61013210a8dae0163e01dd473e821a61a0eea39f407a89238b797525ced0bc0d548bd45c06b4086b40035a04fc5c89eb10
def n98:=unpackSheet 0x10d4cb73200c39dfdadad38fe734b85f4a63f105ba07ddcad2949d2041b127c61092cb111f0951b701b043305e2c60fad051b8045ca40987eab86ccb3310bc830a8ff1f810b8a1100313416df81e41cf68222f9a0f20e7b4084f26885aafe66504d36cc1c0c04b3071fd071fcc38fe90061c9eb10
def n99:=unpackSheet 0x108c52a01f8ef1c3366d635a5e319774be5e1fa563aa788a330493f46fb916f90f9e2d9f1d4e519e1b2c2303fe29eb0a544d6fc42a4f498786506895fa40b3fe0a3fad781015010aaacd01640c1dd78db821aa1a0eebc6dc07ab078897d08c218154ecd548bd5c406b4c06b4b835a60fc7789eb10
def n100:=unpackSheet 0x10820c9c9f9dd9c391aa435f6a3197d6345eac2562671d4a421893a3a451188f8f8f4fb41d78419c764543083229f8ddac4dd8042f266e878fe868ff7b90b4d10a47cade1025210b3dd0c165101de3f88021b99a0ef1fc4007b7a22a5162b7a55bded13388bdb3706bed86bed035f6cfceec9eb10
def n101:=unpackSheet 0x110588b2a073d1d290f963775e3347121e614c259284df8a8ad898f904a120541025884d1e48e1ac179fe31da22b5449504ffd044be3a387c5186bc27780b9c20a8ae8c010954111c8d0c16ea41e99b970229e1a0f4cdcb8085e4c752ae902996f98f0d548c2b8c06eec06eeb837761039e89eb10
def n102:=unpackSheet 0x10faf269a02291e5de73b39516356e26ac648185cf83470ae2209faa6191296a90dfdb581f34f1c02aa82334c42d798a3c5226047e84ba87f500716c5d90bd690b45df0e10cb012b8d2f016f4422159ae022479a110acd70093148e4a0d749e7368ef4c1c0c0d23072a3072a2839519011489eb10
def n103:=unpackSheet 0x10735f319f4321c32a671356d2319cdd2c5dbb25652bf60a2800943de9b915c70faa61f51d2d819ffeb42300862a32d7504d1384363264877ce86ac947a0b30e0aa1cb680ffd211a87cf0161ac201a809821691a100d404c07e46b3b587ad301ffed04d548bbeea06ada86ada0356d4fa1909eb10
def n104:=unpackSheet 0x10f21b93a02291e44076e3941a353c757c646645c987844adf349ef1fef9291c90c98ef61f2cf1bd762ca333fa2d24d9405212c4740dd807f3486ffa6130bd460b0c19ea10c88122c949016f2820de97a822479a106f4bd408d9da8d2f4098faf2c480c1c0c0d23072838728303941d011489eb10
def n105:=unpackSheet 0x1089caf21f8011c30b3dc358ca31955a965df36563cb05ca2e389404903916760fa197031d40819eb3cfe302922a0356cc4d4b442e8e990782c0696442b0b3a90a640e20100d6110977cc163641eb07e40219a1a0f583f2007e1c6d3812a0da654eb1cd548bd02406b1986b190358ccfc0089eb10
def n106:=unpackSheet 0x108351189f6191c0345f43510a314b266c5d1b455c844a8a170493581a5914020f933ed91cff919e617242fc062a9e0ae04ca80452e0810773906fb32970b2570b6fdd4a0ff2a13a0e7a41618c2473477021799a1239a3b808a9592ae4d7a60acbda9d28d8bc4b706a2186a2103510cfb0c89eb10
def n107:=unpackSheet 0x11130b4aa021c9e7dac0f392fb35b2cece644725d8b7cecadbe4a0e48d8128c3110993bf1f23c1c5b3264333102e353bbc51fc4497802807f140750a8b10bd1b0bdb9d7210c581426b70016f00253d591822469a129eac8c09bdb5c6ed565ff9107e44c1c0c0cc90725f8725f4392fd010e49eb10
def n108:=unpackSheet 0x108607bc1f6799c79196a35f6232174f185ea96572490a0a4188959f5ab118778fcec9cb1d7471a4220fe307a42b2750cc4dc3845ec278078d10709c00e0b46d0b7e72461017c13ab5bb0163502479aa3821801a123cd51c08ca0cb3076f0b47e101512ae0bc70006bec86bec035f64fb3cc9eb10
def n109:=unpackSheet 0x10a05fc21f6191c3da49d3510a31c05b045d1b456b3daa4a170495324e0114020fcf05a41cff91a5508122fc062af469e44ca80452e0810773906fb32970b2570b6fdd4a0ff2a13a0e7a41618c2473477021799a1239a3b808b22729941e1b2dc784acd548bc4b706a2186a2103510cfb0c89eb10
def n110:=unpackSheet 0x11130b4aa021c9e7da3ca392fa35b2be44644705d8b5bdcadbe0a0e44b6928c2910993bf1f23c1c5b21e63330e2e353bbc51fc4497802807f140750a8b10bd1b0bdb9d7210c581426b70016f00253d591822469a129eac8c09bdb40eb3dac00c7b4054c1c0c0cc90725f8725f0392fd010e49eb10
def n111:=unpackSheet 0x217eece33e9333a238d006c03c6973cb78c3120be1365395dcd954369a626e3b25c238a64489642744508777e073c80f28cdb98c77159315cf81533ecd22459e23b5752c3b53c3d1681285e770699d4d9092460bb041000dc82157643e4149c0293a09e8219d20149d04f409ac4c239dd079ae54de60cb20bd14986c0406c03836020fa4cc9eb10
def n112:=unpackSheet 0x8675595cfa190ea6bd4b9b1691a4ce86c305ca2edd9f24559ca52d3ccc49615c910b50d1042e8fb6ac241bd3e1aef875a2eea02da230984dbf84c7f1f987e690833ce250c9890e50b72613c7619cb10301f32430dee3a8353f9c186f71d40a66b510e782db7ee24c10d5492b87b06c5a86c5a0362d4fa1909eb10
def n113:=unpackSheet 0x11397aa4202291f0055273998b36aa8ede64fd25f61c0d0aef50a46356092acc91744f5f1f5921d2805a83385c2fc1e884527d84c82e0687fcd07b059a40be0c0cbf107a10d60163482ac16fc029a8d3e022479a14d469f00ac3eeb8f5140e627338ecc1c0c0d23073318733143998d011489eb10
def n114:=unpackSheet 0xf13f2e69c83f9a0f7336311ba2deef798563ea5019356095b7489f0606900598ea14d9b1afc518663b7c2c8dc27dda95847c88401f8c08703b06734aa60a9360a7d4ce80f51c11cb3cd815a1c20bc4b8821691a105e25c405674a95b6bdc13841ece4c1c0bbeea06237862370311bce41fc9eb10
def n115:=unpackSheet 0xf74d4511d4cb1a812ddc321262eb04ef257ea6515af5349891c8bf8d2a105220ed3da451b79918b03c322d548283f9ab048f7040fcf61871ec0685a4d10ab690a9386f80f78011e5a44815bcc20e380d021691a1071c06805c1f1532507eb59e5fd0cd548bbeea0642506424832128ea6589eb10
def n116:=unpackSheet 0xfc3ab259dd451b9124e033fea308c8a9e5b3fc5492adf49e4309174e5610eac8f66cfac1c73719a1251e2ee1229c016284b524429e6428754b86a657410afca0ab61bdc0fc461202b8e815f2c20fde57021691a107ef2b8061cab9bd1075e012bded0c1c0bbeea067fd867fd033feceea289eb10
def n117:=unpackSheet 0x101b897f9e7c81c54b52b3575631e004de5dc9656d75feca298495449ef115f00fcaf5301d31b1a40c5d6300f02ab4bcb04d1dc43e3156877dd06c046980b3200ad2de9c0ffe8121e8390161bc211e83f821691a108f41fc067cf7ae815f0f94d022f8c1c0bbeea06aeb06aea835758f3e409eb10
def n118:=unpackSheet 0x10bf041a9fc311cd0003a3678a32b4e7925f8ee5840edf8a5a78979de4391b241007cd001dbcb1a9fc32230f1e2b413f5c4e8544517cfa87a0206de3a200b63e0b01808c10428126ad1a01672c21a910f021e19a10d488780720de54ca9f94b27e7fdcd548be94706cf186cf103678cfe1889eb10
def n119:=unpackSheet 0xed615861c22f998b1aa8304922d031ce654d1c4e783ba89348487156928fc450e51fad01a91717ddd90a2be4226f5510446c683ea3a7606eca06459a240a7570a1f1b700f31210ffed74158a81f0d4ae021691a0f86a57004f9cc6b4b79d41fafba54c1c0bbeea0609286092030494e117c9eb10
def n120:=unpackSheet 0xf30611c1cd019a4f528d31c1a2e57a43c575e650bea4a497a2c8ae7ca7103918eb6543d1b509187dc0762d13827ea0058489403fe9ecd0715e865fa9ec0aab10a3be36c0f6b8111b077c15b3c1f2b0b4021691a0f9585a0054e875bd14d6abb257688c1c0bbeea0638386383031c1ce680c9eb10
def n121:=unpackSheet 0xf6d93439d52b1a88f2893249a2eb80ed0584a2515b92a0993548bdd987106340ecd0acf1b959189c2f5c2d810280b2190493ac40654ca8724d0669f30a0abe70a4878a60f80a112a17f015c2c1f416a8021691a0fa0b540058510d86372f4a89b0454d548bbeea064938649303249cea9589eb10
def n122:=unpackSheet 0xf8aacc79d7d39b157b21333de2faf992659f1a530abf1c9c0848ec37d910af00f1ba64a1c119191f25682e45c28e105484a6604133e7d073f9867a01250ae130a58f38a0fa6811363b2c15dd81f48b06021691a0fa4583005a6dad4ac7ee0a8d9a6e4c1c0bbeea0667c0667b8333e0ebe9c9eb10
def n123:=unpackSheet 0xfe4f8879e2a59bdd945e34bde310ada885c8b4555cac0ca079092a906a112618f81f9351cd4819c239622f7b429da80b44c3cc42819560769b0694a6f20b17e0a763f6c0fe20115188fc1607c1f663a9021691a0fb31d480602d3f8bd82518bc59d2cc1c0bbeea0697c0697b834be0f152c9eb10
def n124:=unpackSheet 0x103f44599ed779ca79e3f3641a3269896c5f2b857b46b64a4f509698234119e58fe94cf61d9961a66cac430b3a2ad651884e18043d32fc0794386af9b590b4f20a93d452101e2116cdc24163241f83aa1021691a0fc1d50806627f189128afe601e050c1c0bbeea06c8386c8303641cf6bbc9eb10
def n125:=unpackSheet 0x1111af6fa073d1d81cc3c37f2633e78d6a622405a4909b8aa1e49afd986122be105efbf31e8811b274a62323e62c0870505095c45fd91787d2b86e69ffe0bade0aeb3da210a8811fc659016f7c20859278229e1a1042c93c073b5ae4faa96a38921138d548c2b8c06fe506fe4837f29039e89eb10
def n126:=unpackSheet 0xf68ff849d4111a6b483331fea2e87248257c82510d9410985748b67521104c00ec2b3811b6f8188fde3c2d44a2801fef048dec407e4c3871c98673022a0ab3c0a66c1b40f750117c1b1015ba81ffcf78021691a0ffe7bc005cbb4e1bcfdb006f93734d548bbeea063fd863fd031fecea0889eb10
def n127:=unpackSheet 0xfd76caf9e0661bbe5bcd346de30d78cc05c00a550b38ec9f8c4922e3e1910d48f7767911cabf19b5f0402f3ac29d2b1104bdac42943870760f069d241e0b0c80a93ea5a0fd5a11a3590415fec2022ca0821691a10116504064c62974878c284830be4c1c0bbeea068dc068db8346e0f03309eb10
def n128:=unpackSheet 0x1001412a1e64e1b4b971533ab2300cbf765aaf053a874f09d4bc8fc892210d0e0f35f1961c4911947e4542e9de291ca3dc4aec041faea5874b9069226300af0c0a8b54940fb7611a49f2015e982034d82821691a101a6c14066288bdf0a67a59d83848d548bbeea0675686756033ab4f32709eb10
def n129:=unpackSheet 0x109ef9a31f9201c970c1136246324d91b85efb0578672c4a4a74964ed711196e0fe257781d8eb1a5cf6cc30a622aca59504e0bc444717c8794506c36da60b5240ac769f81029411ea832c1650020981df021ad1a104c0ef8071b38740a7452ec0ed574d548bd6d206c4906c48836248fc9009eb10
def n130:=unpackSheet 0xf5c75a21d7191a4a9e74325162e3a04ee5857a505c8bb4994c489d95fc1065a8e8bae0f1b998181790662d87426fd4bd8494443de6d2a0725a860324c70abf8093ebf840f81c0e915f8815c3819601b0821691a0cb00d840560f9b6e6d70dcc237d7cd548bbeea064a3064a2832518eb8c89eb10
def n131:=unpackSheet 0x104a134b9f3419cc9601e3712b328fd2186095e57c92754a75fc965746611df28fd499101e0381a25793c315c02a2685344f184421b75707ab2065967d50b6ce099beeb8103e80edc5db8164901993d5e821691a0cc9eaf4066dd2051f4a4a3bd4b7b0c1c0bbeea06e2586e2543712cf9a0c9eb10
def n132:=unpackSheet 0x2006b8eabd3a636b4e8ae68616603d0702b7474a76a3a753e14d1f6c303a20759e5cafff394a4325d16bc5e88a51aca0409831082597060edaf0cc7351f165c213f59cd2204e4202acb182d700390f019845e71a1c8780cc6a5d74ae8ac29c412b8855be41893360d0c30d0c2868619e9d314c080
def n133:=unpackSheet 0xfd75cd11e41b1bc5014634f1f30d238e25ce5854dd0e34a1134918da7a913638f5b356c1ceef196e12de2fa5229252ca44c7c840f9f50876f6865212360b1f509c4c9b20fea20f8f9ea8160d41b69b36021691a0db4d9b00630047d5cfca99cacc508c1c0bbeea069e4069e3c34f20f20d89eb10
def n134:=unpackSheet 0x10913f371faef1c5e03ae3625631db8dfa5efdc56a256e0a4ae49485b0f9197e8fa9052b1d91219e99d5a30aba29e131304e17c42468b38795f06709f550b55b09f077361030a0fcfba78165f41bd5fc8821cc1a0deafe4406e7bc9d7a2309857484fcd548be1b806c4b06c4a836258fd7789eb10
def n135:=unpackSheet 0x200185823d30636a725926846e60253002b7196a74166893dc651f27b8321ff21e55ae27393cd3251eb345e734519b963c9810882423008ed808cc55c4e1658613f396b8204a220290cb42d6d0390d937845e71a1c86c9bc6a27e9d4c89a5b264aab71be41893360d08e0d08d868471e98314c080
def n136:=unpackSheet 0xfd75cd11e41b1bc4f90034f1e30d228565ce5654dced1ca1130918da7a913638f5b356c1ceef196e12de2fa5229252ca44c7c840f9f50876f6865212360b1f509c4c9b20fea20f8f9ea8160d41b69b36021691a0db4d9b0063002d185514b5ee6d958c1c0bbeea069e4069e3834f20f20d89eb10
def n137:=unpackSheet 0x1026f6de9ee3a1ba8051434c9e309dc6945ca02547e6a98a09c890e45119129d0f4854b81cdaa194c8c002f84e28e9d8b84c4b840e0caa876b00650e8650b19a09c6061c0fe3e0f981208160901b80b5e021691a0dc05af0066f3ca4628c7b7bede130d548bbeea0699406993834ca0f71d09eb10
def n138:=unpackSheet 0x106594781f52f9d04874f3758632fca880610ec5890d944a82e497c4a9c11f4c8ffe56d31e26f1a71c188319462ab21d344f6e44319ce507b2d067dd1ab0b76f09f4df8c1049a0fb9fc88165141b910f88216a1a0dc887c406d6eab1a8953ecaa1fc98c1c0bbf4406eb106eb0837588fa97c9eb10
def n139:=unpackSheet 0xf8696fd9d8e61b0f2bb83363f2f9d92e85a33a52dc51109c7908e52a6290bad0f0b21351c24e18f986522e648288cafc44a94c40757518743c865904b00ae6a0a00e7100fac6105943e015e1c1d57dfd021691a0eabefe806155a28582b974ebc1b00c1c0bbeea066c8066c7c33640ec7309eb10
def n140:=unpackSheet 0xfe028129e4531b32517433bb22fd7ca385acac5339b9d49d7b08ee1ed290d5d8f17f0131c513190979fe2eaac289aae304aff840cdace074d5066113a10af310a0c97880fb9e106bb39c15eb41d79dde021691a0ebceef00668161a416a9ce862878cd548bbeea0677686776033bb4f22989eb10
def n141:=unpackSheet 0x110585102073d1d6965a937f2633b69b946224059e6c8dcaa1e49a38244922be104624e71e8811af52bfc323e62ba2eed05095c452707407d2b86c4364f0bade0a929e0e10a8811204e7416f7c1e9745c8229e1a0f4ba2e407d6a3bacd0d1384becef8d548c2b8c06fe506fe4837f29039e89eb10
def n142:=unpackSheet 0xfe319b51e3d81b39598633ade2fe7c0065ab3c535d7cb89d5408f303aa10d1b8f2298df1c4a719207b722ea0028cc2b504aef44145ed3074be067530f10af120a41a0400fb7e10f06d7015e9c1ea4a6b021691a0f52535806a2d276ace241404e6400d548bbeea0675c0675b833ae0f1ec09eb10
def n143:=unpackSheet 0x10c033021fe2a1c8e371736342323b26065f194575fe778a4e1095feb19119dd0fd7e8f41d9c01a473e4630bfc2a9ce2ec4e3d043dbd53079a406b03be50b5db0a923fd4103f8116086fc167b81f5c1ed822031a0fae0f6c07ab212aa74a6710c70310d548bf50e06c6886c68036344ff1509eb10
def n144:=unpackSheet 0x10292e5e9ea839c756dde35d773213d20e5e7365724eaa4a3ba895ae39d117d68fd24ae51d6371a4470b2305e02aa765844d96043a205a0788906af39db0b4000a9dd502100da11926ad8162681fe0c3e021691a0ff061f0074c84a0e8c515e58d8130c1c0bbeea06baf06baec35d78f541c9eb10
def n145:=unpackSheet 0x1082f9021f6191c27e8c43558e318a6a7c5d9885633a898a2460940ad35915688fa548f21d24319f82aca2ffa82a27d32c4d0084355c4a877b806aba2410b2fc0aa0ebda0ffde11a77ad01620c20182e3021799a100c1718079936185633b8af63f044d548bc4b706ab206ab1835590fb0c89eb10
def n146:=unpackSheet 0x108e14b21f68b1c3d05973564e31b344765dada5682acb4a26a894a42c0115a70fb7ee581d2ac1a1ca38a300562a6f6e004d11c43ea03e877d306c24d750b3240ad918e810018122e5ca81625821417c2021811a10a0be1007e666d4cb39b860500318d548bc75a06aca06ac9835650fb4589eb10
def n147:=unpackSheet 0x108692131f5aa1c304325354d2319cb8165d83e565b6390a222494607169152b8fb0c1421d1dd1a109b2e2ff002a5bbd0c4cef843cc7748779d86bf68300b2d40ad485fa0ffa4122709cc161bc213447e821721a109a23f407dbecede3d3f15d36bd40d548bc21406a9a86a9a0354d4fad509eb10
def n148:=unpackSheet 0x108373a69f6191c28df5b3558e318c5a205d98856378e14a24609412ae6915688fa647001d24319fa2e3e2ffa82a2bef1c4d008435ec2b077b806ad145a0b2fc0aa4a45c0ffde11b0ac801620c202cb9b821799a10165cdc07f281665f4fce846e6fe0d548bc4b706ab206ab1835590fb0c89eb10
def n149:=unpackSheet 0x10799af31f6191c151bdc3558e3164b0ec5d98855e7e4dca246093727a7915688f921ad71d24319d16dc02ffa829d941ac4d00842a98fc877b806901e340b2fc0a5a881c0ffde10fa43001620c1e95ac8821799a0f4ad64407caf6bc0a0e41400009a4d548bc4b706ab206ab1835590fb0c89eb10
def n150:=unpackSheet 0x109fd3c31f9d41d8395453801333e514ec623605a38a4b4aa2c49ac724b122b090559f551e8181b0fc06a322822bd06a4450588450ded807c9306c1c3480b9770a9212de10760112d9d14168a01eca18b821b91a0f650c5c083ac935735da1ab2d9fc0c1c0bdb0a0700287002438014fcea09eb10
def n151:=unpackSheet 0x10b4ebca1fd151c7a6cbc3616e321739fe5ee5e571f1b14a4880958a1d7119448fcae4a61d8c01a300a6030a562a73af7c4e12c439222a0796206a6bb740b5790a7d74641036c1131debc166f41ef7e2d821f09a0f7bf16c081f734aa5dd59cb9e6614d548bee8d06c2e06c2d836170fe8a89eb10
def n152:=unpackSheet 0x106992379f4321c1efb1f356d2317564ac5dbb256037870a2800939e7ca115c70f964f071d2d819d75e3e3008629e093b04d13842aedc0077ce868fbfa10b30e0a57f5ec0ffd210f29b38161ac1e84729021691a0f42394807bd334f8cc74a03735394d548bbeea06ada86ada0356d4fa1909eb10
def n153:=unpackSheet 0x10e6cb3aa02291e2d56f43941a350eeb76646645c3cfc14adf349e39f841291c90b261021f2cf1ba88a36333fa2cc5c0d85212c467e6b607f3486e2ec120bd460ac1d98a10c881173c84016f281f3f923822479a0f9fc91c08ae2935f9de924d078180c1c0c0d23072838728303941d011489eb10
def n154:=unpackSheet 0x10719b169f6739c6e6d813630031f9ae725f0da56d97f74a4c3c94eaba2119968fb48c091d91d1a075fa830a8c2a80ce4c4e0a44424e608793606bdb9b20b4f00ab95b5a1020a11ca4428163b420541970217f9a102a0cb808653bfc3af11abf14a1892c68bc6d306c6086c5f836304fb39c9eb10
def n155:=unpackSheet 0x10f2b7702021c9e3cc9ee392fb353073fa644725c8549a0adbe49ed448c928c310c6e6121f23c1bd40f8e333102d21d8dc51fc44741cd407f14070105fe0bd1b0b11912810c58123c4df016f0021035e1822469a1081af0c0942d644264e47e678c288c1c0c0cc90725f8725f4392fd010e49eb10
def n156:=unpackSheet 0x105b82459f4321c02c8d3356d2313cdc745dbb255920e58a280092bac1b915c70f79b1991d2d819a627da3008629ddb8a84d138431096a077ce869f66e90b30e0a8027120ffd21155f620161ac1f62d0e021691a0fb1687007f8917ac89ab7819b4aa12888bbeea06ada86ada0356d4fa1909eb10
def n157:=unpackSheet 0x10b394d79f71b9da52f4e379e23435dfe86188c5af48120a90109c71ab3920b310912a471e4c51b932fda31d162cf03c0c4fcf04774d6e87bc107249e960b8450b992ad2105be13be24401668c24841cc0218a9a12420e6009132e344d97ceedaefbdcc1c0bcab106f3c86f3c0379e4fb8dc9eb10
def n158:=unpackSheet 0x11397aa4202291f004ce33998a36aa8ede64fd25f61c0d0aef50a46314092acc117447211f5911d27f5323385a2fc1c7b4527d44c82e0687fcd07b059a40be0c0cbf107a10d60163482ac16fc029a8d3e022479a14d469f00ac3ed0e59f3c980b4946cc1c0c0d23073318733103998d011489eb10
def n159:=unpackSheet 0x11397aa4202291eedd53c3974e368a8a7664bf25f2b0a18ae8b0a40785d92a1a916af0761f46f1d192c2e3368e2fab5b20525184c62cb607f8e07ae412a0bdba0cbd2a7010d081633851816f8429a8d3e022479a14d469f00abf5a417a9dc1f944636cc1c0c0d23072ea072e9839751011489eb10
def n160:=unpackSheet 0x1188299420bf21eada59639013370565ca65be361f05d24b40b8acdcf8813b7f12e3795e222a220ac70f03a6ca37dc0934626865e4ef128a2e4c9daf07c9086d90ca29421a4ab1d10a0962929e33f764b040b08620315386e161c31018a9cc3eae234d67889c5070911be426b3d00e4050e40487202a0bf214c080
def n161:=unpackSheet 0x1a3c4165af806ae9816fc539a255737616982e49bfbf67d135e51b4bb601eef11ffada0a372d9396a92de61928666cc604aad34b782081127a494b072651f8dc2577a3f4350ce44613bf05799c7e4c8dc08dbd0ecf309b0e07a1c4672a615d4e36eb2f64220b46c689b2039912236344d903d45cb475d82a2eee54e621e8143cfa0a7348a7340539a57c03511700
def n162:=unpackSheet 0xf5db66e1d3441a568c6631e8a2e60a43857a2050c6361c981648ae2f94104530eb35f381b646187351ee2d32e27ccac7c48c3c40125c3871a3066361670ab090a41794e0f71811242fd815b801f3c350821691a0f9e1a840573885ac3a557f8a59c08d548bbeea063d1863d1031e8ce9a209eb10
def n163:=unpackSheet 0x1097c7be9f8de1caee01236662327408b05f6ce57c1ba8ca569496a40dc91ab28fe90fec1dafd1a62feb830da82ac86b444e5ac4420953879b506b8ba2e0b5b20aa582be10326118fd99c165501fc93fe021a89a0fe49ff006b19138dc4a39102ae244d548bd53d06ccc86ccc036664fc6f09eb10
def n164:=unpackSheet 0xf1d8baa9cb9219ff9391314262dc993fa5681c4fc3a5b4962a0893050a9011a0e86b3951b0ff182c02222cace275f41cc47f803f7e5198707f06574d0b0a98f0a3349ca0f57c1114b2f015a601f271a5821691a0f938d2c053c2cc223faba7ea6743cd548bbeea0628506284831428e5c909eb10
def n165:=unpackSheet 0xf65f4101d4411a64a3663203a2e79127a57d0c50eff668986608b294a2104d90eba93eb1b721187ed2b82d48a27de404c48e4c4029dff071d206654e840ab470a43abb40f75c112666a415bb01f3ee9e021691a0f9f74f0057b1bbf98510ffbc08178d548bbeea064078640703203cea2089eb10
def n166:=unpackSheet 0x10a45ecd9fa5a1cc490fc368ee329a3f6c5fb4658045690a5e549716ac991b868ff531e31dc611a77322230ff22ae9792c4e95c4451d7507a1086bd734d0b63a0aacbe12103ea119b265c166601fdccc4821c21a0fee662406bf7cda7d0f6dd26fc500d548bde3406d1e06d1d8368f0fd2d09eb10
def n167:=unpackSheet 0x110c58e1a069c1d51f6e93796633945cb26184259ba7278a90c89a0d26b920f110463af51e58b1aff9c8231f2a2bcb30245021445aa06c07c8186dfcade0b9f90ae37fc41097c11f4e6cc16e88207d2df022931a103e96f8072f7127b7ea7daea99cfcd548c27ae06f2d06f2c837969034e09eb10
def n168:=unpackSheet 0xf39db929cd8a9a63311731d472e7ce0de577f05104497897da48b6a51b103ee8ec5ab711b5a2189a9d7e2d22a2820b1fc48ab04051ed80717f866ed3fe0aadb0a6060ea0f6e611718a5c15b601fe8e29021691a0ff4714805a23d160bbc7ee1a92044c1c0bbeea063a9063a8c31d48e6c549eb10
def n169:=unpackSheet 0x2041c5d5bd3c6374d1bfc68a6a6164a14ab7bf6a9a8fd653ee1d23cbf45a21cd1ee5640f396d6336931e05ec0853bd23d89886086fae238ee288d7f36071666015c428682058e249640902d77842eedc9845e71a21776e4c6f33b471f63088a893d5b1be41893360d14d8d14d068a6de9e314c080
def n170:=unpackSheet 0xfd76caf9e0661bbe6413346df30d79d4a5c00c550b5a009f8c8922e3e1910d48f7767911cabf19b5f0402f3ac29d2b1104bdac42943870760f069d241e0b0c80a93ea5a0fd5a11a3590415fec2022ca0821691a10116504064c644a53e1317136a980c1c0bbeea068dc068dbc346e0f03309eb10
def n171:=unpackSheet 0x10b2e6321fb781cb956c83664a328a037a5f6bc57efb518a56a897042c911abc0ff58e3c1db1c1a7d01d430dfe2afeb62c4e688449506b079d506caf4d20b5fb0ad2f6b4103c811fcadd8166a820b7ed0021d51a105bf680073320642d6741c0cc54c4d548be4e206cc986cc903664cfdbc09eb10
def n172:=unpackSheet 0x1ff18e663d39f36acac9a68a2a6023654eb7b86a72573353ed611ec0e25a21b91e434c3d396b63222b96a5ebd4512949249881080f0f2d0ee218c88679a16657134aa878205861e6f01142d774350c645845e71a1a86322c65631f91af0106153a2479be41893360d1458d145068a2de9cf94c080
def n173:=unpackSheet 0x10b6cbb3a00ad1cb4b3ad36f3a326e26886066a5794624ca71d896094dd11da38fce08fd1dffd1a1e6140316062a2352fc4f368426585407b15866576440b7d909b8fd22106720f1d44e416a581a1985f8222e1a0d0cc2fc06cbb5f9e69e92c2cac1e4d548c042c06de786de7036f3d005689eb10
def n174:=unpackSheet 0xfc6dc3a1e3e71adc96b93369e2f374e925a3de520d91009c8a88cb094a90bca8ed642c91c27f188e48ea2e69427b2c58c4a9c03ee30b6874468617b64c0ae7709561f540fad40ea7a98015e241977ad5021691a0cbbd6a805c2b6757b0ce9acdfcac4d548bbeea066d4066d38336a0f1f389eb10
def n175:=unpackSheet 0x108771ef1fb071c4a1b943627e31b354e05f022565106fca4b5c93e17631198b8f9444471d92819bf95a230ade298bfa784e1b84183739879648650b0130b563099bd174103160ef4b8f01660419d9bcb821cd9a0cecde5c0691a922f600b36ab27c50d548be23f06c5006c4f836280fd8389eb10
def n176:=unpackSheet 0x1fe2c6f73d19136720abb6828a5fbef4a8b6e4ea67c8c793d6cd1dabb4f21f5b9e27c812392d731f8ffe65e5b050ee4de497eb880b3f6b0ed4b8c8756a4165411355260e204561e9a74442d69c357d7dc845e71a1abebee4674ce702fa122f5d713dd5be41893360d0518d05106828de8c894c080
def n177:=unpackSheet 0x106102189f64d1c089d0c35a6a3140c4785e1f6558b334ca32cc92910f5116ec0f711b9b1d4be198647963039c293116344d6104100d45878430645d3620b3b30990042c100ac0eee1954162b019dffd28217d1a0ceffe940694196e746cb7881a7444d548bc5f206b4d86b4d035a6cfb2689eb10
def n178:=unpackSheet 0xf8696fd9d8e61b0f23723363e2f9d825c5a33852dc2ffc9c78c8e5264010bac8f0b21351c24e18f975ca2e646288cafc44a94c40753770743c065904b00ae6a0a00e7100fac6105943e015e1c1d57dfd021691a0eabefe80615587e992422f5db15e4c1c0bbeea066c8066c7833640ec7309eb10
def n179:=unpackSheet 0xff1fa419e6761b50da9d33f5a300cc83a5b302539474e09e2848f7a6e990e800f2793571c6ee19226b2c2ed9e28c0ef004b47441020758753c066552520afb60a1183760fc301070caf015f1c1d80351021691a0ec01a88067bd58d4ef04ceed81b78d548bbeea067eb867eb033f5cf33b09eb10
def n180:=unpackSheet 0x110585102073d1d2907d23775e334701a0614c259282a94a8ad898f8b7a9205410257dac1e48e1ac1620031da22b5411ac4ffd044bdadd87c5186bc0c670b9c20a8a93c210954111b906416ea41e9745c8229e1a0f4ba2e407ca49736edd41eb8b9478d548c2b8c06eec06eeb837761039e89eb10
def n181:=unpackSheet 0xfd8d2029e29d1b03e5c93346e2f8b00d65a01252bf043c9c2308e267df90b1c8f075c631c16218f532602e4d0288a2a504a71040edd9b87409866e49c00ae280a3a5bbc0fa7e10eab6e415de81ea062c821691a0f5031640690a10f6976cdab104060d548bbeea0668e0668d833470f14e89eb10
def n182:=unpackSheet 0x10b19b751fc721c9b2a03364ea3250d6ec5f46257836308a52b89636a0c91a550fdd269a1da7a1a4e69b030d0a2aa53c504e53443e04b3879bb86af6e0b0b5e50a8e63ac103ce1155bd0c167001f4473e021e59a0fa239f0079f6a2c7f103c2376f090d548beaaf06c9d86c9d0364ecfe3909eb10
def n183:=unpackSheet 0xfdb127a1e2e21b07b0b5334e22f919e7e5a0dc52ca4f2c9c3888e3975510b408f094fc41c19d18f852a02e52e288efef44a7a040f43c687416066ece570ae380a3afc320fa9010eb630815df41ea1520021691a0f50a90006933202ddece286ad0e7cd548bbeea0669c8669c0334e4f17109eb10
def n184:=unpackSheet 0x1075b9b09f4991d23b13a37433333e23a660ea05919fda0a7ef898e2e6f91ee310239dd41e1c21abf516a318322b53864c4f53c446214487b0706b480a80b73d0a86154010462112c6438164e81ede819821691a0f6f40cc077692ad83e54c1d94ce44c1c0bbeea06e8686e86437434fa4c89eb10
def n185:=unpackSheet 0x110d3faca073d1d3889c63775e33661e5a614c25966a300a8ad899764c09205410354b841e48e1ae1492c31da22b94b9a44ffd04547c7f07c5186d23cea0b9c20ac3dd361095411aa4aac16ea41fd89a40229e1a0fec4d20081af33a289fff7503f360d548c2b8c06eec06eeb837761039e89eb10
def n186:=unpackSheet 0x109533c99f83d1c4712263593231c160285dfec56937fe0a2f7494afe8c916978fb6d2ba1d4411a15604e302ee2a578dfc4d548439d3ee0783a86b298970b3bf0aabb4a8100f411b8c80c1638c2036f180219e1a101b78c007b1c0ce60d78254818c14d548bd18c06b2686b26035934fc1e89eb10
def n187:=unpackSheet 0x1042bbc71f2389bbe0fec3508f30c11a8e5d0d654b49428a157491312a9913d60f4e38e81cfaa195d89d82fb7a29520b304c98c41f54d28771f0678f90c0b2290a27a8640feda10867798160fc1d999c0821691a0eccce04075f1bc68a17654b9948252e00bbeea06a1206a11c35090f91c49eb10
def n188:=unpackSheet 0x109f50e09fb2d1c53d4c535e2e31d08fdc5e8aa569e2344a3e9c949fc2c118368fb04d0d1d6fa19ffd0423076a2a1c2e904dc7c42ef05d078ed8690924d0b4cb0a4aaf421027410bbf18c1659c1df5d91021d01a0efaec8807c51adbcc8b65a12761a4d548be32006bc606bc5835e30fd9689eb10
def n189:=unpackSheet 0x103e75761f1df9bb24ee434f7a30abfa0a5cef6548ed29ca124090ee1e2113800f46d4e71cf1d195679fc2fa9c29474ee84c83841e610e877008677c5530b2020a26592e0feb010854ffc160e01d9862c821691a0ecc3164075a8ed57bb98cdc62fc253888bbeea069ef869ef034f7cf8efc9eb10
def n190:=unpackSheet 0x10af774e9fd151c6f7aa63616e320144945ee5e56f30480a488095317ea919448fbfbdd51d8c01a19884430a562a4613f44e12c432e3c3079620696afcc0b5790a540bca1036c10cabc60166f41e0fb75821f09a0f07dbac07db796b56ca8ffbed2710d548bee8d06c2e06c2d836170fe8a89eb10
def n191:=unpackSheet 0x107afaac1f4321c1cb4d635252317afc5c5d3e456222b58a1aac940139c914618fa7213f1d08f1a0199242fce62a45985c4cbb443b29c88775086be1f3b0b2690ad58c780ff20122e9f7c161302148eba821691a10a475d40825528e7c472d1f2ebd3cd548bbeea06a4a86a4a035254fa1909eb10
def n192:=unpackSheet 0x10faf269a02291e5def8039517356e37366481a5cf85584ae2249faaa3b1296b10dfdb581f34f1c02bb04334c62d798a3c5226047e84ba87f500716ccf60bd6a0b45df0e10cb012b8d2f016f4422159ae022479a110acd7009314a8ffe7f0be2212d1cc1c0c0d23072a3072a2c39519011489eb10
def n193:=unpackSheet 0x10aad3129f9d41d99a3e638013341159f6623605a9193a4aa2c49b7a088122b0906c27851e8181b3d499a322822c2cd8d45058845bef6387c9306de3b310b9770adb8bfc1076011e42838168a020639c3021b91a1031ce1808641179a6b1e7015a3af8c1c0bdb0a0700287002438014fcea09eb10
def n194:=unpackSheet 0x1093b4389f8011c4498aa358ca31bd46b25df36568ce024a2e3894a5d33916760fb5e5601d4081a1442c4302922a5691444d4b4439e9e58782c06b34f750b3a90aae61bc100d611c06e24163642048cdb8219a1a102466dc0809c0ad77fd04ea91b814d548bd02406b1986b190358ccfc0089eb10
def n195:=unpackSheet 0x10f21b93a02291e440fb33941b353c8606646665c989958adf389ef1fef9291c90c98ef61f2cf1bd762ca333fa2d24d9405212c4740dd807f3486ffa6130bd460b0c19ea10c88122c949016f2820de97a822479a106f4bd408d9dc3a5b8444640215f0c1c0c0d23072838728343941d011489eb10
def n196:=unpackSheet 0x10a3e82d9fb021d8e6d3e382c333f522ec628145a4df704aaae49add2221238d9055ee401e9891b0bbf90324dc2bbf9ddc5094044ddce407cee06b6acd40b9fb0a7009ae1081410d1507c169881df37cf821cd1a0ef9be7c08041571237eff4ec244bcc1c0be21207058870584382c4fd8109eb10
def n197:=unpackSheet 0x10f560a9a05551d0d45683741a3316255060f0858d31da0a80ec986668311f449015fb711e2c51aa79a4e31ab22b2a35804fb1c447ec4f87bdc86b602800b9130a817ec01085a110dc27816d4c1e7fdc98227d9a0f3fee4c0846ecd728389fa8c424a4d548c201f06e8386e8303741d02aa89eb10
def n198:=unpackSheet 0x107eee651f6191c45262b35a1231bae2d45e15c5681956ca31c094825f1116cf0faff72e1d48e1a0589be3034c2a3399cc4d590434835d0783686a478850b3a00a8766021009011609690162881f74d1f021799a0fba68f80814a80d7187ae828e9374d548bc4b706b4286b42035a14fb0c89eb10
def n199:=unpackSheet 0x10e9e57ca01cd9e2a66ce39247350d125c643385c40df9cad9c09e504531288910b6e88c1f1db1bb4f5c8332722ce506e451ecc46c94f307efc06f02ae90bcf80ae7770010c2811d5be1c16ec4201f19b022411a100f8cd808f28f90687c8fa75ceb80c1c0c0ada0724907248c3924900e6c9eb10
def n200:=unpackSheet 0x107afaac1f4321c1cb4d635252317afc5c5d3e456222b58a1aac940139c914618fa7213f1d08f1a0199242fce62a45985c4cbb443b29c88775086be1f3b0b2690ad58c780ff20122e9f7c161302148eba821691a10a475d408255181e8689cbb0e8ba0d548bbeea06a4a86a4a035254fa1909eb10
def n201:=unpackSheet 0x108b19ee9f6191c12e2f63510a316a74a25d1b4560712aca170493d631f914020fa3155e1cff919fbfb482fc062a3ef1404ca8043ae9958773906bebe1a0b2570ad89b4a0ff2a12373dd01618c215c23a821799a10ae11d40833b9f4605af1900956d0d548bc4b706a2186a2103510cfb0c89eb10
def n202:=unpackSheet 0x10d2491f9fd7b1df0f4073886334aedcd2631ea5bac2058abbe09d720599255c10a409c31ec8e1b9fea06329ca2cda653c5111446ef0de07dad070141660bb110b25d698109901287254c16b7021be4a9021f79a10df2548094b7b1bf8928a1a0e0568c1c0bf1030710c8710c438864febd89eb10
def n203:=unpackSheet 0x2185f1993ea0a3b2c409c6e03e6b4d4c0cc6a64c15af9116426959f720a2795e2661ad8445be443844560798d4758f1940d12c8ca5839d1629c157d495624e8e2415f7783c2d03d9642d05fac86a30cfd093d60bb8b5b80de30157b2b3414ae0293a6bd02199a0149d35e809d220998281d8cce01780cb20bd00ec6e0406e03c37020fa8289eb10
def n204:=unpackSheet 0x1198d27220bf21ecf2ff5390133748e4f865be362785fcab40b8adef84353b7f130630eea22a220f2e7323a6ca386baaa4626865f757e54a2e4c9fc972b9086d9119d0d71a4ab1dca3cd02929e35999d9840b08657d8c706e161c32bec638c806f597662944299714a9be426b3d00e4050e40487202a0bf214c080
def n205:=unpackSheet 0x8675595cfa190ea6bd4b9b1691a4ce86c305ca2edd9f24559ca52d3ccc49615c910b50d1042e8fb6ac241bd3e1aef875a2eea02da230984dbf84c7f1f987e690833ce250c9890e50b72613c7619cb10301f32430dee3a8353f9c186f71d40a66b60fc71e0d3622b9e0d5492b87b06c5a86c5a0362d4fa1909eb10
def n206:=unpackSheet 0xed615861c22f998b22ed304932d031ce654d1c4e783ba8934848715ab50fc458e51fad01a91717ddd90a2be4226f5510446c683ea3a7606eca06459a240a7570a1f1b700f31210ffed74158a81f0d4ae021691a0f86a57004f9ce152897ab2a871174c1c0bbeea0609286092430494e117c9eb10
def n207:=unpackSheet 0xf30611c1cd019a4f5ad331c1b2e57b4c6575e850bea4a497a2c8ae7ca7103918eb6543d1b509187dc0762d13827ea0058489403fe9ecd0715e865fa9ec0aab10a3be36c0f6b8111b077c15b3c1f2b0b4021691a0f9585a0054e89098a79903391f788c1c0bbeea0638386383431c1ce680c9eb10
def n208:=unpackSheet 0xf8aacc79d7d39b158366333df2fafa9b059f1c530ae0309c0888ec3bfb90af08f1bae8e1c11a191f35ee2e45e28e126484a6644133e7d073f9867a01250ae130a58f38a0fa6811363b2c15dd81f48b06021691a0fa4583005a6dc879413adae15fec4c1c0bbeea0667c0667bc333e0ebe9c9eb10
def n209:=unpackSheet 0xfe4f8879e2a59bdd9ca334bdf310aeb125c8b6555ccd20a079492a906a112618f8201791cd4919c239622f7b429da80b44c3cc42819560769b0694a6f20b17e0a763f6c0fe20115188fc1607c1f663a9021691a0fb31d480602d5aabbeb183bd0c868c1c0bbeea0697c0697bc34be0f152c9eb10
def n210:=unpackSheet 0x103f44599ed779ca7a6843641b326999f65f2ba57b46b64a4f509698234119e58fe94cf61d9961a66cac430b3a2ad6728c4e18443d32fc0794386af9b590b4f20a93d452101e2116cdc24163241f83aa1021691a0fc1d508066280cbf61002a8540600c1c0bbeea06c8386c8343641cf6bbc9eb10
def n211:=unpackSheet 0xf60b5919d3a01a5ba30331f262e6975f457b2e50d543b0983308afc2ac904830eb5f8c21b69518777c422d3ac27d310c848cfc401ade2071b4066417f30ab200a424dee0f73211250b7015b941f3d310021691a0f9e9880057647af8a62a393ee1188d548bbeea063e5063e4831f28e9d009eb10
def n212:=unpackSheet 0x101242af9e8eb1bc8395034ae230e241805c700550f66cca04a89215701912130f705f4a1ccc819a075062f6e8299981c04c298427c33e8767f8694dee80b15a0a786cac0fdfa1158a038160601f774d6821691a0fbba6b40627a6342f6f48a4de4408d548bbeea0695c8695c034ae4f47589eb10
def n213:=unpackSheet 0x10a956f71faf01ca7796736562326804705f52457af23e8a53e89688ffe11a708fe6e1f41da9e1a60d9d630d2e2ac850dc4e53844282c6079b486baa7500b5ca0aab073410382119cdfdc166481fe4794821cc1a0ff23ca406bfa3824b9f7f43e40ae0d548be1b806cac86cac036564fd7809eb10
def n214:=unpackSheet 0xf8496101d75f1a9a71673258e2ed90dde5864a5199be88996288c52ec7106800edae2411b9d518b668d22d8d4283d1d38494d440cdc1c8726806796d710ac090a6e29e60f8301183f1dc15c4820071e7021691a10038f3805e74c8ea255019791a650d548bbeea064b2064b1832590ebaf89eb10
def n215:=unpackSheet 0x104df4261ef7e1c0bc09e351c2315a32d25d2ea55e2a650a19009386227914350f9824a01d04619e4452a2fc722a0bd1804cb04433a08b0774086ab8b770b2550aa723ca0ff0a11be62dc161202050dab021691a10286d5806bec20aa2ffde26f336ecd548bbeea06a3886a380351c4f7bf09eb10
def n216:=unpackSheet 0x1074fe089f3419d1f60c23712a333c4fa06095c59237ea8a75fc990f27c11df2902c15b81e0371ad5fd62315c02b8bd14c4f18444e185c87ab206cc4e350b6ce0ac82ba0103e811d5670016490205c4d6021691a102e26b007037e009a2a606509f5ecc1c0bbeea06e2586e2503712cf9a0c9eb10
def n217:=unpackSheet 0xfad4f841e0661b69e90e346de302e29905c00a53b733ec9f8c48f82f97110d48f21751e1cabf19088ec82f3ac2873a74c4bdac3fc24d58760f06290a440b0c80967236a0fd5a0eb02b0815fec19713c1821691a0cb89e0c05c169779c54a96626dce4c1c0bbeea068dc068db8346e0f03309eb10
def n218:=unpackSheet 0x1009f4019ebfa1b73622e348c6303ce2c65c35853cc94b89fe688f9e5661116b8f2313d41cbb6190870502f534286d29b44c0003fe4ea107644862c6e070b10d096cc6920fda60ebaa9c81602419867fd821691a0cc33fec060bab825feb000bf6136cd548bbeea06919069188348c8f5fd09eb10
def n219:=unpackSheet 0x104a134b9f3419cc957d83712a328fc18e6095c57c92754a75fc965746611df28fd490cb1e0371a25793c315c02a2685344f184421b75707ab2065967d50b6ce099beeb8103e80edc5db8164901993d5e821691a0cc9eaf4066dd05bf9774668dc7db4c1c0bbeea06e2586e2503712cf9a0c9eb10
def n220:=unpackSheet 0xf767ddc9da3b1a8eb61d32d4a2eb01b00593b2512654989ad0c8b2c0bb108e60eae5aa21bdc2184eb0f82df1027514e5c49e503e5aea507341060c6f210ad230948d17a0f9620e9996cc15d201965e14821691a0cb2f0a4057d192e8c3565c8578ea4d548bbeea065a9865a9032d4ced1d89eb10
def n221:=unpackSheet 0xfe71fe39e7c91b37bebb3419a2fd561525b6e8531bb0ac9e92c8e75b1b90f328f04a7911c81218d811462ef6e28234ce44b7383f7e4cc8757b062424c20b00809637fb80fc880eb253f815f58197ecf1021691a0cbf678805e859ca8828a22b050744d548bbeea068338683303419cf3e489eb10
def n222:=unpackSheet 0x106603cb9f70a1c29d33735eb2317a00cc5e96a55ebf024a3f909331618118448f81427a1d6f7199f40623072c2955a2844db94412c43e078c50647b5bb0b464098cfc1c101840edbb8f01638819acc43021899a0cd6621806704b1c1e5c3a91fe0de4d548bca5706bd686bd6035eb4fb8509eb10
def n223:=unpackSheet 0xf9043dd9db911b2702cf33c222fc01ea65ad6e53085b209d8fc8e7afe910d800f0a965d1c54c18edbb942eb0628611f904b0843fed7e5874e1863c79370af4009ad0ea60fbb00f7ab80815ec01b563b5021691a0dab1da805e0ccd7d11a21d3f34f28c1c0bbeea0678486784033c24edc889eb10
def n224:=unpackSheet 0xfd8e30d1e4d81b227ce633c962fb600d25ae3652f238e89da548e4adf990da40f0414cb1c58618dfe7862eb6428439e4c4b1103ffc430874ee063e5e7f0af5109b130320fbc20f843e6015ecc1b6b61a821691a0db5b0d4061bf54d49344596f20c30d548bbeea0679306792833c98f26c09eb10
def n225:=unpackSheet 0x105070e29f3361beef35e355223118d4045d8c45550f8b0a23009245b05115410f6c8d661d1fc198640d82ff2a29421d884cf28415a36f0779f065abcac0b2d009d118180ff900fa294e4161801b8c041821691a0dc6020c069ca259c87b6d690f6f20d548bbeea06aa486aa4035524f99b09eb10
def n226:=unpackSheet 0x10b7e88c9ff871ca038ca36a2e325012a05fda0576d0198a62c095e1a7111c0b0fcdc3d41dd5a1a26a3f6311c82a4422c04eccc42dc79e87a78867ef4fb0b7000a05e3b0105620ff056c8169341c0d2900221a9a0e069480071606f29e3339916d6aa4d548bfd5106d4606d45836a30ffc389eb10
def n227:=unpackSheet 0xfda211b1e39a1b28024733a762fc5e2d65aa88531b37d89d40c8eae7a110cfb8f12a33c1c4721901024a2e9ac288de1644ae7840bc21b874b2865fa3fc0af040a0af6840fb6e1069f5fc15e901d77b89821691a0ebbdc4c066171d7eafa10cfc1c914d548bbeea0674f0674e833a78f1cd09eb10
def n228:=unpackSheet 0xfe53d2c1e4ef1b3b0f9d33cbe2fe6f2de5ae7c5353c70c9dacc8f0d7f890db08f1c6a301c59b19109efa2eb8428a5bd044b14440dcaa7074f286624a0c0af570a0e01460fbc8106d1e1c15ed01d7bace821691a0ebdd674066db49e2acbc662d06890d548bbeea0679806797833cc0f27789eb10
def n229:=unpackSheet 0x10c8c4d02000f1cc0b77736b16328f51705ff3657e85634a658096d2b5411c568feb43be1ddd91a608cce312982ab683ec4ee1c43d075c07a9906a5368e0b7300a67df94105a810e58a20169901e39dc8822239a0f1cee44077b89aac589c81edc649cd548c007b06d6306d62836b19000789eb10
def n230:=unpackSheet 0xfeca99b1e4fd1b25a2b1338762fc59fd45a710532353349ce208ecf0d790c5c8f18aec01c36e1910dc882e81028b4b4004ac0441277b40747a867305790aebb0a3fea760fb1e10f0c4f015e581ea89dd821691a0f544eec06a75be1a917ec353c9384d548bbeea0670f0670e833878f27e89eb10
def n231:=unpackSheet 0x104fcce79f0001bd09f8e34b2e30f2768a5c784552ea964a058892523f89122b0f77be041ccef19aed80c2f72629b5b73c4c2f442b816d87688069e23a80b1650a8fb1140fe0411919a54160681ff63dc021691a0ffb1ee00757eb3221b8ab732969f0d548bbeea0696606965834b30f80009eb10
def n232:=unpackSheet 0x10c946741fe5a1cc607d63682e32a0164a5fa1e58157c5ca5ca89743bf511b650ffc18df1dc431a87658230ffa2b0e93c84e9ec44a711c07a3106cb35ce0b6950acf345e104ca11ed142816860208ef24822069a10477924080105e6ac089b4b232dd8d548bf64906d0606d05836830ff2d09eb10
def n233:=unpackSheet 0x1044c03b1eeae1bbde29a348f230d1e61a5c3a454f6f8189feec91f4710111798f6e1dd51cbcd199f678e2f558299e120c4c0384297da987649069b81780b1140a8c8d2a0fdac118df7fc160281ff113f021691a0ff889f8074a252ef8c32c01c4cb38d548bbeea0691e8691e0348f4f75709eb10
def n234:=unpackSheet 0x1114fea12073d1d4815ef3775e33855270614c259a5519ca8ad899f46019205410452c8c1e48e1b015f9231da22bd5d9744ffd045d11f987c5186e836550b9c20afc2be6109541235174c16ea4210e9818229e1a10874c0c086c061af7b85c1bd3ca18d548c2b8c06eec06eeb837761039e89eb10
def n235:=unpackSheet 0x10a569f49f9461c64e7bf35af231f99aec5e2fe56fd87b8a34c89577ce4917290fce6b251d5351a423424304822aad0d084d7d04445ef98787986cb4ee90b41d0ae7250c1017a12453e0016444216a70d821af9a10b5386c080739a6fe569b909ef1acd548bd7b306b5e86b5e035af4fca309eb10
def n236:=unpackSheet 0x10799af31f6191c151bdc3558e3164b0ec5d98855e7e4dca246093727a7915688f921ad71d24319d16dc02ffa829d941ac4d00842a98fc877b806901e340b2fc0a5a881c0ffde10fa43001620c1e95ac8821799a0f4ad64407caf5b04ba7bc22b600f4d548bc4b706ab206ab1835590fb0c89eb10
def n237:=unpackSheet 0x110b35b7a073d1d0dcdf0372b2331ae86460ca858e3cff8a7d0498957bf11ee1101d88901e22f1ab9c74a319de2b54851c4fa1844e4a5f87bce06c7a57c0b9180ab054d61089a1182fe4416e201f86f348229e1a0fc379a4089e948b97bd4c96e8850cd548c2b8c06e5686e560372b5039e89eb10
def n238:=unpackSheet 0x1096e5931f8489ce7cd8a36c4e32d8bf086010c58725a50a680897d678a11c851009de611ddf41a9aa1ec312562bab08d44ecb846a9ce987a5387197fbe0b6790b9158aa103ee13c0e8f8165a82497d938219e9a124bec9c08f5d7967a07b4625e65c12528bd1b906d8a06d89836c50fc2449eb10
def n239:=unpackSheet 0x1113884fa036e1d282d4136c36335d823e601485983cb20a694c9a092c591cc590524a1d1dea41b2faa44314082c5945684f0bc473448507ae5872d470d0b7bc0bbd3bf2106a8141dd64016b70255385c0225d1a12a9c2e00975106ca0cafbd6ab1158d548c14b206d8706d86836c3901b709eb10
def n240:=unpackSheet 0x10a1006e9f9449d849ba537eca33e9dce6621205a479528a9ee49aeedd612246905bced91e7671b1e80ac321622bf281ac503c04556f0387c6786cf18630b9380ab701ec1070a118ce628168341fa2ebd821af9a0fd175ec087945a8acdaef98189d28c1c0bd7b306fd986fd9037eccfca249eb10
def n241:=unpackSheet 0x106edde21f4321c0462ec35252314a2a885d3e455c012fca1aac933bd9e914618f8e42a61d08f19cf50062fce629df72f04cbb442d483a07750869ac34f0b2690a7bac1a0ff2011536280161301f62d0e021691a0fb1687007f513df9c348d146245e4d548bbeea06a4a86a4a035254fa1909eb10
def n242:=unpackSheet 0x10b3e1609fac69dadec833823b34357a4e627265ad15874aa9489be968312361907838ed1e9401b51fd80324662c4fd2e45088445f840487cdc06e45e5f0b9e10ae74c10107f011fc29581695c2094ead021c91a104a756808d5a6a80e1bcd5aba20e8c1c0be0aa070478704743823cfd6349eb10
def n243:=unpackSheet 0x109f61549f9461c58ca7935af231e149a25e2fe56ccab6ca34c895157fb917290fc208431d5351a292914304822a7a2f144d7d043d8e978787986b9fc0d0b41d0abb3d0c1017a11da86e816444207e6c1021af9a103f36080876804310ff4bf31b4b24d548bd7b306b5e86b5e035af4fca309eb10
def n244:=unpackSheet 0x113ad131a02291ed3da56393d6365e400c645ee5ee12c34ade6ca38fbab12907915f35d91f2ac1d07d9b2333c22f942e04520d84c49a2007f2d07ae13350bd3c0cc19af410c7e1643114c16f2029cdb4a022479a14e6da500a84b3b4fb789de45f507cc1c0c0d230727b0727a8393d9011489eb10
def n245:=unpackSheet 0x1088b5841f34a9c59ac3d3548931f084105d7bc57050f54a213c95b8691115118fdc76bd1d1af1a69cd542feae2b9e99484ce6c4785eb28778e875519230b2ba0c47bd1c0ff78159464c01616c28a5372821691a14529b94096695b1aabbc7733ee1f51838bbeea06a9306a8f435498f9a549eb10
def n246:=unpackSheet 0x1198d27220bf21ecf2ff5390133748e4f865be362785fcab40b8adef84353b7f130630eea22a220f2e7323a6ca386baaa4626865f757e54a2e4c9fc972b9086d9119d0d71a4ab1dca3cd02929e35999d9840b08657d8c706e161c32bec638c806ecb160787b10f4972dbe426b3d00e4050e40487202a0bf214c080
def n247:=unpackSheet 0xf1d8baa9cb9219ff9391314262dc993fa5681c4fc3a5b4962a0893050a9011a0e86b3951b0ff182c02222cace275f41cc47f803f7e5198707f06574d0b0a98f0a3349ca0f57c1114b2f015a601f271a5821691a0f938d2c053c2d9ec4765bbd5a5ab4d548bbeea0628506284831428e5c909eb10
def n248:=unpackSheet 0xf91574b9d8351ac972bd329d22f2db62a58dae52316ea89a2c88d60fbb907d28ef8ca731bc0018eb0bbc2dc4428998cb849a1041740d2872df868f16620aca50a9ddb020f8d811ef4d8815cc020ee249821691a1077124c05e0ff0f02b9e584b47498d548bbeea0653a8653a0329d4ec1a89eb10
def n249:=unpackSheet 0x10b9ec559fb981cc72bfd3668232a5503a5f71e5825c044a5754976f05d91ace1002d8751db3b1a9776a430e302b33bd7c4e6d84503b74079dd06dc429c0b6060afe7b68103d81266020c166bc21a0a4f821d71a10d0527c071ae091a3214a022c9ff8d548be59606cd086cd0036684fdcc09eb10
def n250:=unpackSheet 0xf4e6bd99d3641a379db531ec22e22263857a825047c0f89820889e31fb104640e9303201b662185b11062d35a280ba54848c8040db82e071a90682e8840ab110a906d640f72211e24e9015b8820df210821691a106f908405b396e3c3892ecc47609942b8bbeea063d8863d8031ec4e9b209eb10
def n251:=unpackSheet 0xf691e399d3641a6d2eb431ec22e8d9d8457a82511f86a4982088b94d56104640ec9957c1b662189fd5962d35a28266d9848c8040db82e071a90682e8840ab110a906d640f72211e24e9015b8820df210821691a106f908405b69a8f88c282c4cf1374d548bbeea063d8863d8031ec4e9b209eb10
def n252:=unpackSheet 0x1014e7ed1e7f61bab691c344d630b61ad45bc8454d0d7fc9f2c091c977b110330f6cb52e1c9b719a4055c2f20829b56c644bb3042ef269075d606adc42c0b07e0ac11cfe0fd0a12147a3c15fb4211f127821691a108f893c0666304d7b870cd5d46208d548bbeea0689b0689a8344d8f3fb09eb10
def n253:=unpackSheet 0x10c9ba9b9fd731ce27477369b232d56b9e5fcb6587990e8a610497ffabc11bd7901226e91dcf81ab10c323110e2b5d823c4eb70454197487a4f06e245790b6b10b07b5d2104cc1274b0c01681021ba6a2021f71a10dd3510072d79a163b4f7a7072668d548bf0d606d3686d360369b4feb989eb10
def n254:=unpackSheet 0x1026376c1e9d41c6e307d35bef3208bbf45e48e57154a04a3720959b55d1175d0fd1638a1d5701a4561b0304a42aae7a1c4d78043b97868785e06b49edc0b3c80aadf5981009e11bc5d781623c203f98d821691a101fcc6c06a64f5c7dd11bff7e65acc1c0bbeea06b7e06b7dc35bf0f4ea09eb10
def n255:=unpackSheet 0x10be30529fccc1cb39da4365863280a3e65f57457e0fadca549496edfd291a878ff3b13b1dacf1a7ae8ee30d962afd87144e6144498931079d106cc1a350b6050ad675cc103fc120527c81674020c9d87821eb9a1064ec3c073c8d68f22e65160f482cd548beccb06cb106cb0836588fe6609eb10
def n256:=unpackSheet 0x1ff2d278bd3c636aec0eb68a6a6027098eb7bf6a72b91dd3ee1d1ecb505a21cd1e4457ce396d632246d445ec08512bea489886080f483b0ee288c88b0e816660134aedb02058e1e6f39682d778350cac5045e71a1a865628656de0367a854a8d6aa881be41893360d14d8d14d068a6de9e314c080
def n257:=unpackSheet 0x10e893292069d1cf072883764a32d7d016612de584d7990a879497499bd11ffa8ff042731e3f71a57fad631caa2a8283d04fe4442fb26f87c2b067465c70b98909d0b050109020f43842016e341a5c97c822939a0d2e4be407013a5164759d073467ecd548c27db06ec986ec903764d034e89eb10
def n258:=unpackSheet 0xf492aef1d3071a8a5fe23294f2eb0583858ccc5137cb509a1448b6f511107aa0eba9cdb1bbbd186e7dc02dbdc279e9ff4499703ee3785072d106271a6d0ac92099580400f8c40f65dfd415cb01b42b61021691a0da15b0805945c1b6a628a579f1c30c1c0bbeea0652a06529c32950e98389eb10
def n259:=unpackSheet 0x101e79f29eca59c6442823624331e685f05ef8656b56060a49dc94a6864919530fac825b1d8a719ef7330309be29eae8784df4042089d78790f8667d6830b4af09dcb1c01019a0fa4ac4c162f01b7d1f7821691a0dbe8fbc06820d6d074fff78e7b928c1c0bbeea06c4886c48436244f652c9eb10
def n260:=unpackSheet 0x10f8cfea2073d1d2944e537a7a33407f5c61a26590de148a941098aa7011214b1018a6331e6221aa1dc3e320222b0a0450503a04402f5087ca8869a582c0ba340a2d3934109ce1028fd3816efc1c699828229e1a0e34cc14076a2eb0b51432ff7c1500d548c2b8c06f4f86f4f037a7d039e89eb10
def n261:=unpackSheet 0xfe361c51e4b61b37cca533c5a2fe1440a5adce534a17989d9a48efd3ad90d918f1abc9a1c568190de9422eb3228a19c704b0c840d714f874e78661d0750af480a0d78c20fbb8106ca62815ec81d7b03c021691a0ebd81e0066ba45254ede338a970c4d548bbeea0678b8678b033c5cf25b09eb10
def n262:=unpackSheet 0xf8c64fe9da481aa2e74732a862edec5a458ee6518fd2789a4dc8c161b91080a0ece74e71bc5b18944ea22dcd627e722f049aec3fd8b3f872f3064d13400acbe09f58ee40f8f41053eae415cd41d5bff0021691a0eadff80060d59c7bd02f6646553bcd548bbeea0655106550832a88ed2409eb10
def n263:=unpackSheet 0xfe2e7949e3d21b51207333dbe3010f7e65b03853a3c4b89ddc08fa649d90e000f2eabb01c61d1933a5f02ec5228e94fdc4b27c416c56b0750e867825f90af7b0a4480ee0fbf010f214d815eec1ea491e821691a0f5248f406a6da103a634caebd2d6cd548bbeea067b8067b7833dc0f1e909eb10
def n264:=unpackSheet 0x109082bf1f7b01c3f0b603584231b332265de46567ac1aca2c989485654916498fb248811d3bd1a0dd800302162a4b52a44d3f0438adfd0781906b0ce8a0b38d0aa8e988100ac11b449d416328202ef62821949a10177b1407ab69cb395063110057e8d548bce3506b0886b08035844fbd809eb10
def n265:=unpackSheet 0x10ccc7411fdde9de6d166389473498a31e6337a5b7bb040abe909d09787925a5109608df1ed081b820be432a922c9aaf00512504666e7407dcb06ec4c330bb3d0aee697e109cc11fc90a416bbc2087d8d021fe1a1043ec680835f1ab33754c570985c0c1c0bf34c0712907128c38948feef49eb10
def n266:=unpackSheet 0x1077078b1f4b01c137283353263166880a5d55455f57320a1d2093a07da114a38f9a1f9f1d0fb19e5b72a2fd902a0a23fc4ccb8432a7700776786a795960b2880a9af94a0ff42119e6c641614820088c1821691a1004460c0789722eea051dc57a93e8d548bbeea06a6506a64835328fa5809eb10
def n267:=unpackSheet 0x10d97a52a00411cbbb950366d2328ef8a65f7d257fa1fb8a58e49719bd491b050ff85f711dbb21a82bf8030f2e2b0a82584e8f444a906c07a2386ccaf340b69a0ad4333e1050a11f9a8ac1693020aa029022269a10550148080f740cd1f04f83babc80d548c018906cda86cda0366d5002089eb10
def n268:=unpackSheet 0x107308e99f5409d1fb92c375af3332de386113458fcfc58a8360989cd8f91f5a10195bbc1e2851aa7e846319682b1f49804f71c43f26b287b3286a0c0110b7760a50518e104a410a2adf0165201da57370216b1a0ed2b9b807bae3c3d2d3c96faede0cc1c0bbf9e06eb606eb5c375b0faa049eb10
def n269:=unpackSheet 0x106d9d971f54f1bff089535436313b30605d72c559a0594a204c92e01f4114f90f80e69e1d18819b0f3ba2fe74299b99884ce18422cbe287787867dc4130b2b40a2dcd6a0ff76108e7a301617c1da63d68216c1a0ed31eb4078159f7fc75f3036ddc00d548bbff806a8706a86835438faa789eb10
def n270:=unpackSheet 0x1054032e9f3e39bd67510352aa30ed45c85d47c55043570a1bb091bfd679147d0f5e27551d0bc197b65d42fd2c298e72404cc2042767690775a068b59810b2760a538d2e0ff2e10ef9b50161381e83434021691a0f41a1a007aeb3844066df21253ed53030bbeea06a5586a550352acf9f1c9eb10
def n271:=unpackSheet 0x10b4ebca1fd151c7a6cbc3616e321739fe5ee5e571f1b14a4880958a1d7119448fcae4a61d8c01a300a6030a562a73af7c4e12c439222a0796206a6bb740b5790a7d74641036c1131debc166f41ef7e2d821f09a0f7bf16c081f72384081d6d2306370d548bee8d06c2e06c2d836170fe8a89eb10
def n272:=unpackSheet 0x107afaac1f4321bf77cfe34dd2313a81c85cc1855b3f708a0d589348c6d112fc8f943f111ce4619e3a95a2f9462a1818a04c6304377247876d206b99d770b1c50ad13ac60fe6e122c1a3c160b02148eba821691a10a475d4081c81e653396e8b3b76f8d548bbeea069ba869ba034dd4fa1909eb10
def n273:=unpackSheet 0x108373a69f6191c28df5b3558e318c5a205d98856378e14a24609412ae6915688fa647001d24319fa2e3e2ffa82a2bef1c4d008435ec2b077b806ad145a0b2fc0aa4a45c0ffde11b0ac801620c202cb9b821799a10165cdc07f2827399582e176bbbb0d548bc4b706ab206ab1835590fb0c89eb10
def n274:=unpackSheet 0x105abf261f4199bf2afcd354de3120eeba5d84e55625860a2234926b1cb1152c0f718c851d1da19998cea2fef429cad5c04ced442f62e687797869d59360b2c60a7e2a6e0ff861154b354161781f626a1821691a0fb1350c07f41827e0b06881ec9c592850bbeea06a9c06a9b8354e0fa0cc9eb10
def n275:=unpackSheet 0x10d56899a00411cb38e8d366d2327e95485f7d257d935d8a58e496d78e291b050ff00a481dbb21a71eaea30f2e2ae85f2c4e8f444601af87a2386c10f390b69a0ab690f21050a11b10e14169302008824022269a10044120088c941ef6128d60ba3fb0d548c018906cda86cda0366d5002089eb10
def n276:=unpackSheet 0x10f618912036e1ced075436c3632e6b14a601485894d7c0a694c9827d9c91cc590158dba1dea41ab49e5a314082b5ea6e44f0bc452f73c07ae586db8c9b0b7bc0aefcf26106a8122feb8c16b7021172eb0225d1a108b975808fdf854a21d0047f1eb1cd548c14b206d8706d86836c3901b709eb10
def n277:=unpackSheet 0x10de4d319f9461cb1bd5835666329e84005db1c585d743ca27509863e3c115c0103180951d2e61b13f29c300d82c6998f44d23c47f3c49877fa07636bab0b3770c65f620100c615d3840c163c82925789021af9a1492bc48098c48fc1edd19c8cc3cbcd548bd7b306acd06acc835668fca309eb10
def n278:=unpackSheet 0x113ad131a02291eedd79c396fb368b4e2864b625f2e141cae7bca4106a592a01116c613e1f4451d1cbd703364c2fb3d2e4524b44c766e787f8507b101ae0bdaf0cc4457210cfa164483bc16f7829cdb4a022479a14e6da500a8af579bafa9a9da2c1d0c1c0c0d23072df872df4396fd011489eb10
def n279:=unpackSheet 0x11118c329fd7b1e6fffc53886235ae5a4e631e85daec75cabbe0a1804129255b912758e61ec8d1caacfc4329ca2efc243c511104b5713787dad079a01970bb110ca2febc109901611e0ec16b70297525e021f79a14ba92f00a333d3ffc699737dc3afcc1c0bf1030710c8710c038864febd89eb10
def n280:=unpackSheet 0x113ad131a02291efab9573988a36a1a3b064e165f542510aec58a4501d592a7c9172e25d1f50f1d2706403378c2fc3744c5269c4c8cd5187fb107b26f630bde70cc59af810d3816453d0c16fa429cdb4a022479a14e6da500a8e07401488391685fad8c1c0c0d23073118731103988d011489eb10
def n281:=unpackSheet 0x1100bb21a02291e8511093986b35b5460264de05d789ca8aebfca0917ae12a7310f9c04b1f5001c310130337742dcc5c0452674487d71387fad872884b60bde30b6dc50e10d341314434816fa022dc324022479a116e192009ec2af5ea65271a6b43dcc1c0c0d230730d8730d43986d011489eb10
def n282:=unpackSheet 0x8675595cfa190e9425f91af291a2c49b9301d72ea51ed8552f252735ffc955ac9069d29102f50fa62e481bb3d1ad55b962eb702d7a925c4d7204c4e5f687dfa0830266a0c8f90e4d231e13bd819c8f2901f2b830dee3a8353f9c186f71d40a5c93d5d30debd402fb70d5492b87b06bca86bca035e54fa1909eb10
def n283:=unpackSheet 0xf6926939d3651a6d2edd31ec22e8d9dd657a82511f874c982088b94d6b104640ec995a61b662189fd5ea2d35a28266e4448c8040db846071a90682e8c10ab110a906dfc0f72211e24ffc15b8820df242821691a106f921405b6a1a2fa2bef21c1ca0cd548bbeea063d8863d8031ec4e9b289eb10
def n284:=unpackSheet 0x111d1e102073d1d98be7837f2634159d04622405aa59658aa1e49bb7cdd122be107672151e8811b56b9d8323e62c68c94c5095c46c58ed07d2b87068ba50bade0b3caf7410a8812c3efe416f7c22412a88229e1a112095440797a6e03877b938e2e70cd548c2b8c06fe506fe4837f29039e89eb10
def n285:=unpackSheet 0xf624e279d3d11a5e605931f7a2e6e3a9a57bc050dd60f0984288b0a1191049d8eb75a9a1b6bf1879bb8e2d3f027d686a448d64401f5f8871bd066477660ab2c0a42b3640f73e1125725815b9c1f3db73021691a0f9edb980577bf9bc9cecd9f2de104d548bbeea063ef863ef031f7ce9e889eb10
def n286:=unpackSheet 0x109caf2b1f9721cb743053675e3282cde45f88857db85e4a599496d068e91b048fedbc361db861a6acaf030e8a2ad54ecc4e71c4433b67079d886ba91c00b5e70aa852b210372119438a4165b81fd0e7b021b29a0fe873d806b6f97ac50fa22f7e99d8d548bd8c106cec06ceb836760fcb909eb10
def n287:=unpackSheet 0x10c947c89feb41d046fac3706e330abdac6086e58c841d4a75209867bff11df61018e7f71e0791ab29e40316ae2b4a468c4f42844e254807b1d06cb62180b7cc0ac1dc5a1062611bc09a8169742015efd0220c9a100af7e806e8ba73b25a27c8a72da8d548bf86506e0e06e0d837070ff5a09eb10
def n288:=unpackSheet 0xf6b7fdd9d3ad1a713bf631f3e2e949eba57b58512b98a4983788ba91889048a8ecbaa0d1b6a118a3279c2d3be282b849c48d1840e2413071b6868377a60ab230a9107e20f73411e2f2f415b9420e004c821691a1070026405b8e814741b134986fb5cd548bbeea063e8063e7831f40e9d689eb10
def n289:=unpackSheet 0xf848db71d75e1a9a71403258e2ed90d905864a5199bde8996288c52eb3106800edae2191b9d518b668802d8d4283d1c94494d440cdc058726806796d360ac090a6e29520f8301183f07815c4820071b5821691a10038dac05e7471dd47f2373713444d548bbeea064b2064b1832590ebaf09eb10
def n290:=unpackSheet 0x10af25a21fb071c99bb543627e3253024e5f022579178d4a4b5c96652f21198b8fe5349e1d9281a62c5f630ade2ad624cc4e1b8445de088796486c66f030b5630acdd1401031611f78e8c1660420b1f4c021cd9a1058fa60072a70e3f3985eff653b70d548be23f06c5006c4f836280fd8389eb10
def n291:=unpackSheet 0x1fe3dbc93d1f936952833687565ffaa18eb76a0a6dfaf3d3e5011e4bd8c220d89e37493039546320f9cdc5e98c510c1c789849880c882c8edd20c852388165f01346f772205141e6bb78c2d7243509598045e71a1a84acc064eda4b01ca0839e412885be41893360d0eb0d0ea868759e8fc94c080
def n292:=unpackSheet 0xffb2f2c9ea331b5a2d29345be301121125be165381dd989f5708f20f391107b0f1637431ca2c18f404002f2c4284e02f04bc4c3fb95f2075ef0628efa40b09f0968e0b00fd2e0eb7310015fd019833d4021691a0cc19ea005fca4177b6bebf6878638d548bbeea068b8068b78345c0f51989eb10
def n293:=unpackSheet 0x10c11c78201e81cc66cae37156328d440e60a1c57ca78d4a78409665f8a91e528fd7d7771e1241a2ea238317ec2a3da1b84f674428d71307b61066942c00b84a09bea19c107140f25921c16b341a27679822431a0d13b3cc06d79aa037ddb4cd300728d548c0b8e06e2b06e2a83715900f409eb10
def n294:=unpackSheet 0x1fe3c0523d1af3673bb40682be5fc1e1deb6ea8a681a0593d7691db44f8a1f6c1e28a17b392f131fa4f725e5d850f0689c97ef880b6c3c0ed510c878fb316548135568ce2045e1e9abfc02d6a4357db84045e71a1abedc206755953c478cf7a7029b75be41893360d0580d0578682c1e8d794c080
def n295:=unpackSheet 0x105b6adb1f52f9cf033303758732d3e9ec610ee583f236ca82e89720aac91f4d0fe9b6101e26f1a483bd6319462a5e4cb04f6e4426fb9387b2d06620d690b76f09ab23881049a0efa73601651419d345a0216a1a0ce9a2d006b0cf94575ad315f2e6e4c1c0bbf4406eb106eb0c37588fa97c9eb10
def n296:=unpackSheet 0x10ef13962073d1cfc08ae3775e32eccc60614c2587334a0a8ad8978d616920540ff7d6561e48e1a656bba31da22a9a41004ffd04326b5887c51867a1ad30b9c209dda172109540f6214ac16ea41aa14d98229e1a0d50a6cc073c709b7044baf901c2c4d548c2b8c06eec06eeb837761039e89eb10
def n297:=unpackSheet 0x2006b098bd3a536b4e89568616603d06d0b7474a76a3a113e14d1f6c2f7220759e5cafe5394a4325d168a5e88a51ac9fd89831082596f70edaf0cc734f7165c213f59c6c204e4202aca142d700390eff5045e71a1c877fa86a5d34b19024628da3ae31be41893360d0c30d0c2868619e9d294c080
def n298:=unpackSheet 0x10913f371faef1c5e03ae3625631db8dfa5efdc56a256e0a4ae49485b0f9197e8fa9052b1d91219e99d5a30aba29e131304e17c42468b38795f06709f550b55b09f077361030a0fcfba78165f41bd5fc8821cc1a0deafe4406e7bb967fb09c0a9253f4d548be1b806c4b06c4a836258fd7789eb10
def n299:=unpackSheet 0x1feedaf83d3053681cbbb6846e5fda53acb7196a6ab46c53dc651dfa6cfa1ff21e2fd811393cd3205c3905e7345101e33c9810880cf34f0ed808c8992a7165861357bcd2204a21e9cf4142d6d0358052d845e71a1ac0296c67b142958c030c0a08bc11be41893360d08e0d08d868471e98294c080
def n300:=unpackSheet 0xff30f1b1e5c11b54ad8333e2230173b605b0e653ae9ea09dee88fb8e6790e1f0f309c7f1c64f1936e3802eca228eea5384b2f84174972075198679057b0af890a4621460fc0010f555ec15ef81eab44a021691a0f55a25006b5421b914c684b9da9e4d548bbeea067c4867c4033e24f2e089eb10
def n301:=unpackSheet 0x10ca04771ff521cc522c1369d6329ad5885fd06580462e0a61b4971477091bee8ff4a7061dd2a1a759c56311782ae532704ec5044402de07a6c06b8b9c90b6ed0a9cb06610548116c60881690c1f6c227022171a0fb6113807bfdb96b262adf87faac0d548bfc1606d3b06d3a8369d8ffa909eb10
def n302:=unpackSheet 0xffaf2099e5ea9c0fc4683532a315f12125d55a55e66f78a1d2c9381f56914a48f9643e41d0fd19dde1502fd9429fa1db04ccc0428f4db07768068ec03c0b2880a5b722a0ff4211021d70161481eabd45021691a0f55ea2806d6e6d32bafc6efa2f6dcc1c0bbeea06a6586a6503532cf2f549eb10
def n303:=unpackSheet 0x1090b76c1f8921c3d34a7359c231ac61845e0e856670e80a312894527b1916c68faa843d1d48f19fb9dac303702a2178184d618432251a0784e869e45770b3dd0a76aac8101201134d76c163c81f0f64b821a39a0f87b25c076cf0ad91945f77beec54d548bd37b06b3886b380359c4fc4909eb10
def n304:=unpackSheet 0x108b32f41f5409d503157375af3394267a6113459c06bd8a83609a25fae91f5a104ae09c1e2851b0bfd20319682bea74e84f71c457b4e887b3286dfdfaf0b7760af30372104a41236481c16520212e1c40216b1a10970e20081303998ea2f5e6d255ecc1c0bbf9e06eb606eb5c375b0faa049eb10
def n305:=unpackSheet 0x108388ab1f54f1c2b074f3543631937a8e5d72c564b5c9ca204c9444c71114f90fadd0111d1881a0bb0402fe742a53b4584ce1843c05b18778786be3f5c0b2b40ad2b34a0ff76122411c81617c212efb70216c1a10977db807d7af8627c60633b7293cd548bbff806a8706a86835438faa789eb10
def n306:=unpackSheet 0x107308e99f5409d1fb0e6375ae3332cdac6113258fcdb44a835c989c96d11f59901953771e2841aa7e846319682b1f28784f71843f26b287b3286a0c0110b7760a50518e104a410a2adf0165201da57370216b1a0ed2b9b807bae21423919064b23894c1c0bbf9e06eb606eb58375b0faa049eb10
def n307:=unpackSheet 0x106d5fd11f75e1bf95c4c357b6312893245dd505566d204a2af0925f1781161c0f6d98741d3711990c9fc3019829a317b44d3244270d85078050684578a0b36f0a37e96e10082109e7388162f01dc21f28218f1a0ee10f940794d198b16c53a4f3a93d3108bcc4606af706af68357b8fbaf09eb10
def n308:=unpackSheet 0x107f0d469f75e1c1ccd2b357b6316f9e305dd5055f55060a2af0937d2171161c0f9186511d37119cc95e43019829c8ae244d3244270d85078050684578a0b36f0a37e96e10082109e7388162f01dc21f28218f1a0ee10f940798f106acf7c23884f578d548bcc4606af706af68357b8fbaf09eb10
def n309:=unpackSheet 0x107b83e71f45b1c1d515e35296317b9c8a5d45a562237d8a1b7493ff275114768fa6986e1d0b11a0007ca2fd1c2a418cfc4cc0843a74f78775786bc11a70b2730acfde6c0ff2a1220593c161382128f86021691a10947c3007cceeec930db41c457d80d548bbeea06a5306a52835298fa2d89eb10
def n310:=unpackSheet 0x10a3e82d9fb021d8e64f9382c233f51260628125a4dd5f0aaae09adcdff9238d1055e5fc1e9881b0bbf90324dc2bbf9ddc5094044ddce407cee06b6acd40b9fb0a7009ae1081410d1507c169881df37cf821cd1a0ef9be7c080413c32a3b1036a9a0f0c1c0be21207058870580382c4fd8109eb10
def n311:=unpackSheet 0x10f560a9a05551d0d45683741a3316255060f0858d31da0a80ec986668311f449015fb711e2c51aa79a4e31ab22b2a35804fb1c447ec4f87bdc86b602800b9130a817ec01085a110dc27816d4c1e7fdc98227d9a0f3fee4c0846ebc4b9cbb555d4b27cd548c201f06e8386e8303741d02aa89eb10
def n312:=unpackSheet 0x1083412d1f6191c0325fe3510a314ae6485d1b455c7c3d4a17049357173914020f931e391cff919e617242fc062a9e0ae04ca80452e0810773906fb32970b2570b6fdd4a0ff2a13a0e7a41618c2473477021799a1239a3b808a957d0f81c67cd6430892918bc4b706a2186a2103510cfb0c89eb10
def n313:=unpackSheet 0x10cad39b9fb339d77b6ef376f533e26f3c6139e5a5bec38a87f89b5b67f91fe590717eae1e38e1b598e6831b622d0d06244fadc49a637387ba5878546650b8530c8a04281064c15f478f4168582949fcb021d09a14a4fe5809da47bc0235aa85a948411fb0be34d06efa06ec34377d0fd99c9eb10
def n314:=unpackSheet 0xea6819a9bc5019244e8a2f7e62c51768c537244d4a1ea090f00851de658f8570e1edc391a2a8178da5d62b40c267d8d6c45ce03e0dc9f06d66863b957a0a5890a19989e0f11c110925cc157441f31b0d021691a0f98d86804b58a73cf317cb6ccb4d0c1c0bbeea05efd05efc82f7e8de2809eb10
def n315:=unpackSheet 0xf1ed1d79cb921a24615b3184a2e0a15a656f4a50333d8c96ee089eebfe102628e9aac8c1b319184cd16a2ce242793ce40484943fcdc97070f3865f56aa0aa260a4100440f620112e590c15ad41f5a6c7821691a0fad363c05246cd43565d96d497f14d548bbeea063098630903184ce5c909eb10
def n316:=unpackSheet 0xf4e76a21d1491a53e8f431df22e5cabb45791850c0c29497fa08adcd04904238eb32a8c1b5f818740c642d2b427d00f1c48b80401fd61871920666300f0aaf40a4972660f70211386eb415b701f69a11021691a0fb4d088054a3cad506b765958a6fcd548bbeea063be863be031df4e8a489eb10
def n317:=unpackSheet 0x102b29a31ebc21bf381a134fc6312e0a405cf7a55927334a132092f51a0113978f87c9dc1cf4419c6cce22fad829d6ce344c89842d76a187709069dfc810b20d0a87b1ba0febc1174d814160e81fafb4e821691a0fd7da74061a3e180f08afbc5fa530d548bbeea069f9069f8834fc8f5e109eb10
def n318:=unpackSheet 0x10cd7a351ff0e1d0c0fb63710a3318c6fa6098058e209f8a76fc9896c0d91e28901e47ba1e0ce1abc70c03173a2b5c3ca84f508450396587b3306cfe9140b7ec0acc50781065611d4063c169b42049fbd022129a1024fde806c08c5cc1704b46392238d548bfa8106e2186e2103710cff8709eb10
def n319:=unpackSheet 0xf04fc729c7a319f091cb310662db3f2445619c4fa84cbc9578489180e98fff00e874edf1af18183410de2c7ca277c283847ae83f603b707016065691120a9060a374e980f4e81124ff60159f41f4ff10021691a0fa7f8800509451d22f870251028a0c1c0bbeea0620d0620c831068e3d189eb10
def n320:=unpackSheet 0xf0eed789c9aa1a08dcc8314fe2dda5a60569944fe19c3c9652089659aa1015d0e8c99ea1b16d18365c5c2cb7c27715cac480883f9fb2587097065b9a260a9ad0a3cd4080f59e112a136415a741f55587821691a0faaac3c0516aa729d5b030c925648d548bbeea062a00629f831500e4d509eb10
def n321:=unpackSheet 0xf659e219d4101a7bb09f322b62ea1c2525815c5136e60898dbc8ba35739059e0ec78de11b86418947c702d68a2801cf64491584062a7987218066b91d30aba20a4f7d340f7be113e907815bf81f71024021691a0fb88120055ec27bfa97c7f1fad7a8d548bbeea06457064568322b8ea0809eb10
def n322:=unpackSheet 0x101d6b771ea1c1bdbc50c34cee3104d6305ca8c554c10e8a0ab8927e91d912b58f7b9f4b1cdd219b371e22f88e29b9249c4c51c42af6a0876b9069ac3020b1a50a840b880fe4a11713dac160981fab5c2821691a0fd5ae14060d04afbbb9a442dc2a78d548bbeea0699e0699d834cf0f50e09eb10
def n323:=unpackSheet 0xf69ef019d37d1a6e7d8931eea2e8fd7e857ac651237708982808b9b6b3104708eca3eda1b67618a0f6a82d37c28280a6448cb040ddc35071ad868318620ab170a90a14a0f72811e2865015b8c20df6f0821691a106fb78405b7623a29550fbec71a6cd548bbeea063dd863dd031eece9be89eb10
def n324:=unpackSheet 0xf88a6301d6f89b0ffbb2331fa2fa8d2ee59bd253056d389baec8ec866610a5a0f1e21fd1c024192798f02e2d628f8b8e84a41041718c7073c48685de360adce0a7a0a360fa1c118a6f7c15da42005e3b821691a1002f1dc05f5b70113b22c720c4170c1c0bbeea0663f8663f0331fceb7c49eb10
def n325:=unpackSheet 0xfee894c9e4101b67cea133e26303d8cd25b0ec53fb92189def490535cb90e200f440e491c651195e27ea2eca6293e24584b2fc42258b18751a069522bb0af8a0a8d741c0fc0011a3770815ef8202dfe9821691a1016ff4c065802db23c2735b1c3a6cd548bbeea067c5067c4833e28f20809eb10
def n326:=unpackSheet 0x10b1c5c29fb561cb77928366123286bbfe5f65a57ea0d9ca560096fa6a511aaa0ff487861dafe1a7b46f630dcc2afbe5604e6384490f73079cd86ca8aaa0b5ef0ad25cd2103b811fbc6101669420b649b021d31a105b24d80731c90cc31794d9436e60d548be42e06cc286cc2036614fdab09eb10
def n327:=unpackSheet 0xfe5918c1e2fd1b58647933c4e3022caf85adba53cdd00c9d980900695510d8e0f3c2bd71c56219518dc22eb2a292ac0ec4b0b8420baf3074e68693093b0af470a8b04640fbb611a0ed7815ec4202ab60021691a10155b00064e8fda6ffe289a6fc6a8d548bbeea0678a06789833c50f17e89eb10
def n328:=unpackSheet 0x1073fa2c9f40c1c4d11d03599231cba3b45e07656a4d350a302494cc2d6916a10fb9a0861d43d1a19baf8302be2a5dcba84d49843a81cf0781b86b47b690b3720ab15f361004011c916e0161fc205eb4d021691a102f5a6806e8d6b894bedf183f0884d548bbeea06b3286b32035994fa0609eb10
def n329:=unpackSheet 0x10cf6dc71fed31cea94ac36c0e32e0ce12600da588712a8a683498088ca91c9b90112a561de421aab11a23132e2b49d4684eed8450509087aa406d5c5dc0b7300ae37d5a105801216bdb01690820e59988220e9a1072ccc40755b8979389d48113c7c0d548bf91906d8206d81836c10ff6989eb10
def n330:=unpackSheet 0x1ff565a93d19136975d636828a6009c29ab6e4ea7128f713d6cd1ed8c6721f5b9e4d96ec392d7324519045e5b05187e3a897eb88226f8e0ed4b8cc31f731654113f0f6c020456202660682d69c390a3dd045e71a1c851ee869c1ab84f25a35401d8235be41893360d0518d05106828de8c894c080
def n331:=unpackSheet 0x10991aa49fbde1c6b7780363ee31f33a765f2a856cb7bdca4fbc94cc9be91a038fb07efe1d9f119f5fbb630c2829f5482c4e3c842652960799886738ca00b5b109f4d2c8103840fd656041669c1be13a1021dc1a0df09d0806f115746aec497c6412b0d548be75806c7e06c7d8363f0fdef09eb10
def n332:=unpackSheet 0x1ff4152cbd3a6368f8bf0686165ff224e4b7474a6d40f293e14d1e3ece0a20759e36d70e394a43210e96a5e88a5112e1f89831080e69b98edaf0c8b6fac165c21359c718204e41e9ea8f02d70035818c9845e71a1ac0c64c67e62d52b2d94326dee35dbe41893360d0c30d0c2868619e9d314c080
def n333:=unpackSheet 0xfe05a1d9e4591b32b58833bbe2fd8714a5acc0533ae6e09d7d48ee3c2e90d610f1822841c5191909ce542eab6289b35c04b00840ce6d8074d686611c300af320a0ca8000fba0106bbb8815eb41d79efb021691a0ebcf7d806684fc5964ed252455394d548bbeea0677806777833bc0f22c89eb10
def n334:=unpackSheet 0x10514ddf9f02e1bd33e3634b7e30f6fdd85c80e55366d1ca0674925f313112438f791a0b1cd1819b0fb402f76629b9161c4c35842bc70f87690869e86600b1710a902b580fe1211921534160701ff6f19821691a0ffb78cc0759d131e673c41c5dc1fcd548bbeea069700696f834b80f81709eb10
def n335:=unpackSheet 0x108036481f5c61c23193b354fe3181f5145d88c5624efe4a22ac93f183b9153a0fa29ae41d1f519f3b5c62ff282a2074c04cf38434ad5e077a406aa91290b2de0a9f3e180ffb211a4d374161d0201389c821741a1009c4e407957d7d13fbd6a4c46c54d548bc2c806aa006a9f835500fae309eb10
def n336:=unpackSheet 0x10d97a52a00411ce1d95336b6e32d112125ffd0586b0dbca668c97d6ddf91c73100bb6651de091aa1781c312e62b3910744ee9844e68a487aa506d161010b7420ad8bc26105c011fc5c00169b420aa029022269a1055014808179a58bf4ea3c8f7d554d548c018906d6e06d6d836b71002089eb10
def n337:=unpackSheet 0x104b3ffd9f16b9bd358b934f7630ee49945cef05513e020a123491f959a1137e8f68751f1cf1b1997796e2fa9829e75e544c834437828f8770006b7fbf80b2010aca766c0feae1218d468160e0211c3a6821691a108e1d3407aa2121312ea41a5c36652eb0bbeea069f0069ed834f80f8b5c9eb10
def n338:=unpackSheet 0x10b5ac569fb2d1c80b55735e2e322a9fba5e8aa57530ac8a3e9c960b989918368fde1e6d1d6fa1a5c62903076a2ad805c44dc7c4485fe9878ed86d199830b4cb0af1054410274125539481659c218709b021d01a10c384d8081e5140b11414520b38dcd548be32006bc606bc5835e30fd9689eb10
def n339:=unpackSheet 0x107d2f641f9461c1432f335af23157b9265e2fe55b893c8a34c892ead17117290f7c481f1d53519a95dd63048229cae90c4d7d042b00eb87879868a750b0b41d0a4146021017a10ad282c164441ddbfe0021af9a0eedff0007aaad6713f58148bfae2932b0bd7b306b5e86b5e035af4fca309eb10
def n340:=unpackSheet 0x108f331a9f9461c3850c035af231a01eda5e2fe5649c978a34c8940e4f3917290fa0e5531d53519e63ae23048229f26d704d7d042b00eb87879868a750b0b41d0a4146021017a10ad282c164441ddbfe0021af9a0eedff0007aef41e0aa61839e726c4d548bd7b306b5e86b5e035af4fca309eb10
def n341:=unpackSheet 0x10d4cb73200c39dfda56738fe634b84ebe63f0e5ba07ddcad2949d1fff8927c59092cb111f0951b701b043305e2c60fad051b8045ca40987eab86ccb3310bc830a8ff1f810b8a1100313416df81e41cf68222f9a0f20e7b4084f24db6801fc8bfdea04c1c0c04b3071fd071fc838fe90061c9eb10
def n342:=unpackSheet 0x10ecf414202291e41d56c395163535cb8c648185c86f180ae2209ec66e79296a90c320051f34f1bc88b8a334c42d0367a45226046f64ab07f5006f3a04e0bd690aeb955810cb011da101016f4420248c1022479a1012460808fb42b29eafad1841a69cc1c0c0d23072a3072a2839519011489eb10
def n343:=unpackSheet 0x10ae927d9f9449d9fd56937eca34208618621205ab56f98a9ee49bcbf36922469077ac891e7671b56ded4321622c6512c4503c0463872e87c6786f1e8990b9380b10477e1070a1268b48c16834218ccc3021af9a10c6661808ac3550addb5712705814c1c0bd7b306fd986fd9037eccfca249eb10
def n344:=unpackSheet 0x10ae927d9f9449d9fddae37ecb342096a2621225ab56f98a9ee49bcc358922471077b4cc1e7681b56ef58321642c6512c4503c0463872e87c6786f1e8990b9380b10477e1070a1268b48c16834218ccc3021af9a10c6661808ac3704dd7b2b99561e58c1c0bd7b306fd986fd9437eccfca249eb10
def n345:=unpackSheet 0x10a05fc21f6191c3da49d3510a31c05b045d1b456b3daa4a170495324e0114020fcf05a41cff91a5508122fc062af469e44ca80452e0810773906fb32970b2570b6fdd4a0ff2a13a0e7a41618c2473477021799a1239a3b808b22841fdfd59b0809f3cd548bc4b706a2186a2103510cfb0c89eb10
def n346:=unpackSheet 0x1110e846a073d1d193d84372b23331db5060ca85911e7f4a7d0498f22e111ee11029348d1e22f1ad15b4c319de2b845a044fa18454a5fb07bce06d7efea0b9180ada273e1089a11ea617c16e20206e6128229e1a1037309408e82c05106c4408d87bc4d548c2b8c06e5686e560372b5039e89eb10
def n347:=unpackSheet 0x11118c329fd7b1e7008093886335ae6ad4631ea5daec75cabbe0a1808329255c112761251ec8e1caacfc4329ca2efc4508511144b5713787dad079a01970bb110ca2febc109901611e0ec16b70297525e021f79a14ba92f00a333f02567f8fed11cddcc1c0bf1030710c8710c438864febd89eb10
def n348:=unpackSheet 0x113ad131a02291efac19a3988b36a1b43664e185f544618aec5ca4505f592a7d1172ea9b1f5101d2716b43378e2fc3744c5269c4c8cd5187fb107b275eb0bde80cc59af810d3816453d0c16fa429cdb4a022479a14e6da500a8e08e3cef83ed98f2c8cc1c0c0d23073118731143988d011489eb10
def n349:=unpackSheet 0x1100bb21a02291e8e56883998a35c55bf264fd25d942078aef50a0bf74412acc10fe6e2b1f5911c386bcc3385a2dd7b1ac527d4488da0907fcd0729a6170be0c0b6ed6a210d601314e33c16fc022dc324022479a116e192009ee6401843d5e3a362f24c1c0c0d23073318733103998d011489eb10
def n350:=unpackSheet 0xf0da6811c9aa19e44f94310e22d9a4950562744f72a360958f488a8270900168e78c0621af571815cbdc2c82e273d2c8447b803f5097e0702386539a9a0a9180a2f14040f4fa11106e0c15a041f21dde021691a0f90eef0052dfdd63dd125e8295eacd548bbeea0621c8621c0310e4e4d509eb10
def n351:=unpackSheet 0xea6819a9bc50192456cf2f7e72c518716537264d4a1ea090f00851e2878f8578e1ee47c1a2a9178da5d62b40c267d8d6c45ce03e0dc9f06d66863b957a0a5890a19989e0f11c110925cc157441f31b0d021691a0f98d86804b58c1b7f9e28919726acc1c0bbeea05efd05efcc2f7e8de2809eb10
def n352:=unpackSheet 0xf04fc729c7a319f09a10310672db402d05619e4fa86dcc95788891850b8fff08e874edf1af18183410de2c7ca277c283847ae83f603b707016065691120a9060a374e980f4e81124ff60159f41f4ff10021691a0fa7f880050946c970f2cbbe98c348c1c0bbeea0620d0620cc31068e3d189eb10
def n353:=unpackSheet 0xf6377651d2f61abeef29329272f1a1dec58c86520cd21c9a0cc8d1cd451079d8ef0d3141bba918dc1ac22dbba287d5b4c4994040b6b81072cc8671dd7c0ac8c0a554e7a0f8be1140f24015cac1f6e152821691a0fb70a940560a30c269614b5eb7f78c1c0bbeea0652506524c32928e97b09eb10
def n354:=unpackSheet 0xfc1ee449de489b8f77183422b308409d85b7e45477cf709eadc912c36a90f5f8f5b70fe1c85c1985f4da2efe2298126384b7e84211b4e0758b068d88e30b01d0a73a5460fca0115ce93815f681f8c1c4021691a0fc60e2005bbacae842a454e001968c1c0bbeea068458684543422cef2449eb10
def n355:=unpackSheet 0x102069669e99b9c6210e435b6f31f184a85e3b056e8e1f4a35a89545b24917350fc718331d52f1a317e523043e2a87896c4d6e043707978785006a97e030b3b60a923a6c1008a11791038162301faa093821691a0fd5049c061a7043d15c15375815bcc1c0bbeea06b6e06b6dc35b70f4cdc9eb10
def n356:=unpackSheet 0xf6377651d2f61abee6e4329262f1a0d6258c84520cd21c9a0cc8d1c9231079d0ef0cad01bba818dc1ac22dbba287d3a4c4993c40b6b81072cc8671dd7c0ac8c0a554e7a0f8be1140f24015cac1f6e152821691a0fb70a940560a159cb537f7d976af0c1c0bbeea0652506524832928e97b09eb10
def n357:=unpackSheet 0xf71d4739d5871a90b0393253a2ec63270585b851754d88995308c0bfb5106658ed24eaa1b9ab18a5a9502d892281c2564494704085d270725e866e632b0abfd0a52b26a0f8221141b85415c3c1f74e60021691a0fba73000569a9b939f6058580fc8cd548bbeea064a7864a703253ceac389eb10
def n358:=unpackSheet 0xfc1ee449de489b8f6ed23422a3083f94e5b7e25477ae5c9ead8912bf4890f5f0f5b68ba1c85b1985f4da2efe2298126384b7e84211b4e0758b068d81bb0b01c0a73a5460fca0115ce93815f681f8c1c4021691a0fc60e2005bbaafb8153788fd948bcc1c0bbeea068458684503422cef2449eb10
def n359:=unpackSheet 0x102069669e99b9c62089f35b6e31f1741e5e3ae56e8c0e4a35a49545b24917350fc718331d52f1a316dce3043c2a87896c4d6e043707978785006a97e030b3b60a923a6c1008a11791038162301faa093821691a0fd5049c061a6e912ff14c949e5d80c1c0bbeea06b6e06b6d835b70f4cdc9eb10
def n360:=unpackSheet 0xf27cf189cb921a142edb314262df2f2f05681c5016c9e8962a089d7a251011a0e9bc9fb1b0ff1856a8ac2cace27b5ebf447f80404460d0707f067683880a98f0a8199380f57c11d1534015a6020c6b21821691a1063590c057b4ecc9b6e5b1edce218d548bbeea0628506284831428e5c909eb10
def n361:=unpackSheet 0x2032bd55bd1f937335fac687566137f21cb76a0a95c8c793e501234b603220d89ed831de3954633541a3e5e98c539cc71c9849886cf87f8edd20d7bb4a6165f015c01f742051424920ae42d72442e9537845e71a2174a9bc6eaaddab4e950edfd93995be41893360d0eb0d0ea868759e8fc94c080
def n362:=unpackSheet 0x10aa2a791fa711caa64623648a326fac385f3aa57c1df24a515896b528591a2a8fed31f71da281a6f0f3630c6c2ae7d7184e40044732a30799686c7aa060b59d0acdeda21034211f4c254165f020aa011021c39a105500880728a3dda78cc06489afb4d548bdebb06c9186c9103648cfd3889eb10
def n363:=unpackSheet 0x1026376c1e9d41c6e283735bee3208ab6a5e48c57154a04a3720959b13b1175c8fd1638a1d5701a4561b0304a42aae591c4d77c43b97868785e06b49edc0b3c80aadf5981009e11bc5d781623c203f98d821691a101fcc6c06a64da78f0d638d159b5cc1c0bbeea06b7e06b7d835bf0f4ea09eb10
def n364:=unpackSheet 0x10be30529fccc1cb39da4365863280a3e65f57457e0fadca549496edfd291a878ff3b13b1dacf1a7ae8ee30d962afd87144e6144498931079d106cc1a350b6050ad675cc103fc120527c81674020c9d87821eb9a1064ec3c073c8c5bf6bdc81487e6bcd548beccb06cb106cb0836588fe6609eb10
def n365:=unpackSheet 0xf33f35d1d2391a055d7931cc22dc1de4c5770a4f8f25c897c1c8880c3f103c58e685c341b55e17df56962d1be26a7581448a0c3d700600717105f988640aac9093407c00f6d20e87c43815b5019571c4821691a0cab8e24053af98e14a802b4dbf420d548bbeea0639886398031cc4e91c89eb10
def n366:=unpackSheet 0x10a746309fed31c9a0db936c0e323f5116600da5742febca6834957d87e11c9b8fbf4f3d1de421a0608443132e29fbedd84eed8422982a07aa4065fc7340b73009b08d20105800f10a9c4169081a04b070220e9a0d02583806b9e961367c383a681a80d548bf91906d8206d81836c10ff6989eb10
def n367:=unpackSheet 0xf5fd3bc1d7009a547ae6325452e4d55ee585ca5082a718995508a245b5906690e94f2331b9b0184042b02d89a27a1d7e44947c3f8dbba072600646eff70abff09ee69ca0f824104c534015c401d5237c821691a0ea91be405eec29016d4ae40ea9cd532b0bbeea064a9064a8432548eb8049eb10
def n368:=unpackSheet 0x1033a8749ee561bc1363e34cce30cfd49c5ca5454e2312ca0a5891ab211112ac0f611fd11cdc2197e2f9c2f874294db1304c4f441c202f876b58674f6b10b1a00a238a100fe4610835dd0160941d97882821691a0ecbc41406c5f4c6b95476372db6c0d548bbeea0699a06999834cd0f72b09eb10
def n369:=unpackSheet 0x10936d371f90b9d68f0ec37e4a33b367566204059dc32d0a9d609a1aec91221d90418f701e7221aea5cfe320f22b8a41445030c44902f407c5686afa1010b91f0a664abe106e810c3f6ac168081dde631021ab9a0eef3188075f67353fa53cb260d268c1c0bd64b06fc986fc9037e4cfc85c9eb10
def n370:=unpackSheet 0xfc9ad321e0ef9ba3afea3480e309f4e845c218549530909fc489136f74911328f571f331cb5919728c422f4a02945fc604bf2041708dd87630066d43d70b0f30a17872e0fd88106eda18160101d6fccf021691a0eb7e67806633db7c66364a426bb5cc1c0bbeea0690206901834810f077c9eb10
def n371:=unpackSheet 0x103b69771ef441bce85ab34e6630e6f5f25cd185509bb08a0f1091ed89b9132a8f67f05a1ce91198919ce2f9be295e5a404c6e841d8a63876e20676d09d0b1da0a25a3ba0fe8410858c2c160c01d9a47f021691a0ecd23f806cedb462361ec2403fdd8d548bbeea069cd069cc834e68f7a209eb10
def n372:=unpackSheet 0x10ca6b3fa00411cc3a11636b6e32946eb85ffd057f14600a668c96e1ff591c730fece29c1de091a6335ce312e62abacdb44ee9843d6e1207aa506a5d4970b7420a68c24e105c010e6fabc169b41e3c350022269a0f1e1a80077da7d316da9b9899eaf0d548c018906d6e06d6d836b71002089eb10
def n373:=unpackSheet 0x102003351ebfb1b9f8b52348c630956a325c358547e2a6c9fe689102e039116b8f4fdfa01cbb61962aa062f534292371504c000418889c87644867045a60b10d0a1e24400fda6107dd378160241d90900021691a0ec8480006af8ce467bc8bd9f03564d548bbeea06919069188348c8f5fd89eb10
def n374:=unpackSheet 0x10ce5a30200b81cca65c036c3a32a05a8c60136580603d4a68f89705cbf91cb58ff0a65a1de781a6983603139e2ac5168c4efc043e63cb07ac186a7525d0b76d0a6b0a0e105fe10ea7b9c16a081e424bd0222e9a0f2125e80782b35620fafbcb07e62cd548c045906d8786d87036c3d005c09eb10
def n375:=unpackSheet 0x10b19b751fc721c754ba736056320f301a5ec72571359d8a452c957ac47118e98fc9efc41d8271a2ff0e63095a2a76eaa44df9843a2c698793b06aab3ed0b53e0a89c1e810318115308c0166801f4473e021e59a0fa239f00797deaa3a6ea12fede14cd548beaaf06c0b06c0a836058fe3909eb10
def n376:=unpackSheet 0x106213199f22f1befce9b34ee631289f585cdf6558b782ca108c92ee22b913520f87c55f1ced219c870c22fa2429dd275c4c78442ed503076f006a28d2f0b1ed0a94f1e80fe9811979238160d01ffec61021691a0fff6308076ee4cdef20d8bdad4f4cd548bbeea069dd069dc834ee8f91789eb10
def n377:=unpackSheet 0x104776f99f1c39bd28e30350f930e944f05d18e550371a0a16b091cbd6d913f68f614bb71cfe0198bc6fe2fbd029c149b44ca1043085218772a86a4864e0b2380a96ae440feea1197f9a4161081ffd223021691a0ffe9118076a2af0a5d3cddd58d8e53868bbeea06a1f86a1ec350fcf8e1c9eb10
def n378:=unpackSheet 0x10521f5a1f2409bdbf4033508130fd2c585d0be552d6140a154c9224151113d18f6cd4391cfa3199e78602fb7029f20b904c97c4387bcb0771d86b94c7f0b2270acc29880fed8121b05b8160fc211fd77021691a108febb807b28e209297f4cec571d52f18bbeea06a1086a0fc35084f92049eb10
def n379:=unpackSheet 0x10edea25200c39e3006ab38fe6351d6d3663f0e5c6ba3e8ad2949eb8a8c927c590c645371f0951bd8265e3305e2d34358c51b804779ba887eab870ca42f0bc830b350be810b8a129aa4f416df821db0d38222f9a10ed869c08ae027dd074a77c48c890c1c0c04b3071fd071fc838fe90061c9eb10
def n380:=unpackSheet 0x111cceee2073d1d57c6683775e33a4d24e614c259e49fc4a8ad89a73c7f1205410553b7e1e48e1b21db4831da22c17def04ffd0465a9ab87c5186fe1e1b0b9c20b33e6cc1095412bd216816ea4223c48f0229e1a111e247808bdbf17860257c01bf61cd548c2b8c06eec06eeb837761039e89eb10
def n381:=unpackSheet 0x10735f319f4321c0d6e0135252315c50b25d3e455e487eca1aac93852d4914618f977eb11d08f19e1f8dc2fce62a0551304cbb443275fc8775086a7fa8a0b2690a9d5faa0ff2011a5f67816130201a809821691a100d404c07dc261b210c61043771e8d548bbeea06a4a86a4a035254fa1909eb10
def n382:=unpackSheet 0x10799af31f6191c3a760535a1231a570785e15c565682e8a31c0942bc30116cf0fa50fcd1d48e19ef84003034c2a06efb44d59042e63e2078368694c6780b3a00a5f16121009010fce734162881e95ac8821799a0f4ad64407d34a240bf74f394c2bfcd548bc4b706b4286b42035a14fb0c89eb10
def n383:=unpackSheet 0x1099f77a9f9461c4dec3535af231cb79205e2fe56a0d7bca34c894bd54c917290fb6ecef1d5351a12b5b6304822a4c996c4d7d0437627e8787986aa39000b41d0a9302e81017a1177e3ec164441fa2f22021af9a0fd17910083392830096eedfc1a960d548bd7b306b5e86b5e035af4fca309eb10
def n384:=unpackSheet 0x10a1006e9f9449d84a3ea37ecb33e9ed72621225a479528a9ee49aef1f892247105bd71d1e7681b1e9132321642bf281ac503c04556f0387c6786cf18630b9380ab701ec1070a118ce628168341fa2ebd821af9a0fd175ec08794759b14c9cbb4e5a00c1c0bd7b306fd986fd9437eccfca249eb10
def n385:=unpackSheet 0x106edde21f4321bdf2a3634dd23109adf85cc185551da14a0d5892835c4112fc8f7b5ee11ce4619b15c6a2f94629b1e9d04c63042983d7076d2069627fa0b1c50a7732700fe6e1150ba34160b01f62d0e021691a0fb1687007ec545e14456b6a5d2914d548bbeea069ba869ba034dd4fa1909eb10
def n386:=unpackSheet 0x106edde21f4321c0462ec35252314a2a885d3e455c012fca1aac933bd9e914618f8e42a61d08f19cf50062fce629df72f04cbb442d483a07750869ac34f0b2690a7bac1a0ff2011536280161301f62d0e021691a0fb1687007f514ea5d2e13002d9ae4d548bbeea06a4a86a4a035254fa1909eb10
def n387:=unpackSheet 0x85f47a28fa190e9684b79b1691a2c4316305ca2e9bd4f2559ca524efbf09615c8ffe9061042e8f94939a1bd3e1aaa048c2eea02d139f884dbf84b7b49687e69080d70c50c9890df77fce13c7619025b841f3242f33e0c8353f9c1799f0640a2fa054d009398b75d2a4d5492b87b06c5a86c5a0362d4fa1909eb10
def n388:=unpackSheet 0xf0eed789c9aa1a08dcc8314fe2dda5a60569944fe19c3c9652089659aa1015d0e8c99ea1b16d18365c5c2cb7c27715cac480883f9fb2587097065b9a260a9ad0a3cd4080f59e112a136415a741f55587821691a0faaac3c0516ab47f61735af66cdb8d548bbeea062a00629f831500e4d509eb10
def n389:=unpackSheet 0xf7b39159d6ce1aa06ddd3276a2ee0d0ea5898251a1533099ba88c52dd3107138ed9153b1bac718af5aa42da5428286bdc4971c408cd040729c066d1f530ac4d0a4c18680f87a112dc4c415c7c1f45e51821691a0fa2f28c0591bf02c134444d2960a4d548bbeea064ed864ed03276ceb6709eb10
def n390:=unpackSheet 0x110b7473a06811d505fad3793633919178617ee59b58164a90349a04d16920e1904559a01e5711afe2c7231f002bc8d418501d045a6d0087c7b86df7ba80b9f00ae300a81096e11f421c416e74207bfb3822919a103dfd9c072e6a67fa656b156b92b8d548c272706f2706f26837939034089eb10
def n391:=unpackSheet 0xf6993249d3721a6df77131eda2e8eecd057aaa5121e308982508b98c791046b8ec9faf11b66e18a07f642d36e28277efc48ca040dcc34871ab868307cb0ab150a908e680f72611e276ac15b8c20df4cb821691a106fa65c05b70c9067d681aa104980d548bbeea063db863db031edce9b909eb10
def n392:=unpackSheet 0xf824db11d7191a968623325162ed240165857a518e1364994c48c3f34d1065a8ed8df201b99818b339a42d87428384bdc4944440c6fff8725a8678e5300abf80a6d83cc0f81c11833d9815c382006478021691a100323c005e5013a93508b4392276cd548bbeea064a3064a2832518eb8c89eb10
def n393:=unpackSheet 0x10b6d1a91fbee1ca6f1953640a326a550a5f2da57ba0c20a501096ab3ac11a0c8fec9b1c1da001a6f1f9630c422aea34c04e3f0447bec40799c06c957220b5b60ad2416a1038c11fe94d8166a820be435821dd1a105f21ac0733ac0a7e704f79d2a550d548be7b206c8186c8103640cfdf709eb10
def n394:=unpackSheet 0x1ff2d278bd3c636aec0eb68a6a6027098eb7bf6a72b91dd3ee1d1ecb505a21cd1e4457ce396d632246d445ec08512bea489886080f483b0ee288c88b0e816660134aedb02058e1e6f39682d778350cac5045e71a1a865628656dd81317edc17a49a2b5be41893360d14d8d14d068a6de9e314c080
def n395:=unpackSheet 0x1010ff2c1ecd31b97e5df34d2e307c27745cafa5438c27ca0b749053c9d912c98f35a76b1cdf31925f6aa2f8c2289a1e644c56840229cd076c0063158100b1ae0971e7c80fe540ebe6450160a019880dc021691a0cc406e006169e56e39a910ef2228cd548bbeea069a6069a5834d30f66989eb10
def n396:=unpackSheet 0x10e893292069d1cf072883764a32d7d016612de584d7990a879497499bd11ffa8ff042731e3f71a57fad631caa2a8283d04fe4442fb26f87c2b067465c70b98909d0b050109020f43842016e341a5c97c822939a0d2e4be40701394143dd05ae412420d548c27db06ec986ec903764d034e89eb10
def n397:=unpackSheet 0xf9043dd9db911b270b1533c232fc02f305ad7053087c389d9008e7b40b90d808f0a965d1c54c18edbb942eb0628611f904b0843fed7e5874e1863c80b60af4109ad0ea60fbb00f7ab80815ec01b563b5021691a0dab1da805e0ce838fad6cde98258cc1c0bbeea0678486784433c24edc889eb10
def n398:=unpackSheet 0xf43d9d51d2ef1a23875831dfa2dfb90b4579264ffdb6c897fb88954a13904260e81d6551b5fd18106a782d2ba27065c4048b8c3e485cf07193061b06b70aaf50989596a0f7020f5e6d2015b741b427f2021691a0da13f900584c1db61946450238ba0d548bbeea063bf863bf031dfce97789eb10
def n399:=unpackSheet 0x10f8cfea2073d1d0f8bf53775e3313e7a8614c258c19fc4a8ad8982ac0592054100b990d1e48e1a8d306e31da22aea81544ffd043d85b107c518696fe680b9c20a29ea20109541026ef0016ea41c699828229e1a0e34cc14076581c5582836e3a6d288d548c2b8c06eec06eeb837761039e89eb10
def n400:=unpackSheet 0x1043d1489f0461bdce0873501e30ffdb6c5d012553469e0a14289234f17913b28f6f50391cf711994cffa2fb20297059104c90441f150f877128678d34d0b2190a27efc80fec81087eaf8160f01d9d428821691a0ecea14406d8869d90b70691e27c50d548bbeea06a0406a03835020f82309eb10
def n401:=unpackSheet 0x10ba53e31fe5a1ca808d83682e3263e5e65fa1e579c9bb0a5ca89650b1d11b650fdd7fb71dc431a4999d030ffa2a9142204e9ec43986db07a31069fd3e80b6950a5faada104ca10d8d240168601e23b8d022069a0f11dc68076924d2964fa5c8ce453cd548bf64906d0606d05836830ff2d09eb10
def n402:=unpackSheet 0xf492aef1d3071a8a579d3294e2eb047ac58cca5137aa3c9a1408b6f0ee907a98eba9cdb1bbbd186e6d382dbda279e9ff4499703ee3785072d106271a6d0ac92099580400f8c40f65dfd415cb01b42b61021691a0da15b0805945a72822bc83e1b5670c1c0bbeea0652a06529832950e98389eb10
def n403:=unpackSheet 0xfd3d0ec9e43c1b19c4ae33b8a2fa6e4145ac6652d864989d73c8e1f7d010d510effa0ab1c4fe18d8ce902ea8c2838c8b84afc83fed88b874d1063d2a4c0af2b09afd0f00fb980f82fc6415eb01b69fe8021691a0db4ff400616a3cafcca33dde8709cd548bbeea0677186771033b8cf21e09eb10
def n404:=unpackSheet 0x1047f5049f2311be080f63536630ffbf7a5d5c255260cdca1ddc91fd8c9114b70f652edd1d11b197a7ce42fdc42930247c4cd0841419080776e8658bd000b29109cedc4e0ff4c0fa05d701614c1b89b47821691a0dc4da3c06934afdd3a71627d5d248d548bbeea06a6d06a6c835368f91889eb10
def n405:=unpackSheet 0x10b2d8199feed1c97a4f23692a3240fc4e5fbd85752b570a5fa895b48d591bb68fc8ffda1dccc1a1ea8c2310dc2a37457c4eb5442c8ff607a54067d147d0b6c90a031704105140febf930168c41c05cf6822101a0e02e7b4070fee3fd276d7d630d1f4d548bf9a006d2586d2503692cff7689eb10
def n406:=unpackSheet 0x10521f181f0471bd48ded34ba630f94a8c5c854553a6110a06ec9265ce4112500f79c4531cd2c19b20da62f78629bab6ac4c38842bebff87695069eb12b0b1760a9063900fe1811925628160741ff7535021691a0ffba9a8075ad3178314fba855a6b8d548bbeea0697506974834ba8f82389eb10
def n407:=unpackSheet 0xfe781941e45f1b40eee033bc62ff4e9ce5acce5373ef889d7ec8f5625510d638f267f211c51d1926baf02eabc28d5d2904b0144152ec5074d7867640b40af330a42df500fba210f1d67c15eb81ea67a7821691a0f533d3c06a7e8c45d177672786d60d548bbeea0677906778833bc8f22f89eb10
def n408:=unpackSheet 0x105933bd1f2f51bdc07da3503630fdfcf25d03c55303508a146c922c26f113ba0f6e24ab1cf7d199cc6602fb3229efd0404c92043852b88771506b9402f0b21d0acc71a60fecc121c4098160f42122e70821691a1091738407b7b4f7b1251ea4e2b6ad28d0bbeea06a0706a06835038f97a89eb10
def n409:=unpackSheet 0x10b5ac569fb2d1c80b55735e2e322a9fba5e8aa57530ac8a3e9c960b989918368fde1e6d1d6fa1a5c62903076a2ad805c44dc7c4485fe9878ed86d199830b4cb0af1054410274125539481659c218709b021d01a10c384d8081e502d874ae37faf365cd548be32006bc606bc5835e30fd9689eb10
def n410:=unpackSheet 0x10a0b4b01f8b91c5cd87b35a0231eb5bd85e15856e4a728a31ec954d059116db0fc9e0731d4b21a3a9a20303aa2aa08c984d67444332da8785786c977930b3ea0ae449d61013212409788163e021621ab821a61a10b10d5c08009230e672419553e380d548bd45c06b4086b40035a04fc5c89eb10
def n411:=unpackSheet 0x1052e9401f2589bd531a034faf30f177045cf5255195358a12dc9202b2f113908f6966611cf381999365e2fac629ea510c4c87c437cde10770606b880c80b2090acb75ae0feb8121abb74160e421203fa821691a10901fd407b1dfd72e6ef96194a4952f10bbeea069f7069f4c34fb8f92c49eb10
def n412:=unpackSheet 0x10a30bbb9f8ff1c60e13735a7a31f285de5e22c56f12c68a335c956272e117020fcc2b0e1d4f41a3e696a304162aa6e1f04d724443c98a0786886ca685a0b4040ae5c7ec101581242fe9c1641421666ba821ab1a10b335d40803e3a86a5bd36ce66b1cd548bd61e06b4f86b4f035a7cfc7f89eb10
def n413:=unpackSheet 0x108373a69f6191c4e38df35a1231cd18365e15c56a628c0a31c094cbef1916cf0fb93acb1d48e1a1841ae3034c2a5996384d590439ac888783686b1a76d0b3a00aa910621009011b3330416288202cb9b821799a10165cdc07fae2411008996e1b7010d548bc4b706b4286b42035a14fb0c89eb10
def n414:=unpackSheet 0x109024dd1f4321c6c731e356d23210f5da5dbb2573c33b4a2800961418f115c70fe5b3ce1d2d81a781182300862b277c3c4d1384569f1b077ce86feaad60b30e0b7049e00ffd2139960b0161ac245dd95021691a122eeca808abe3a464a19948a6f0e8d548bbeea06ada86ada0356d4fa1909eb10
def n415:=unpackSheet 0x19b9d60db0e08ad0846af555624f35933895ac489c5294103658ec7c2a69bb3818f9ecd52e877296bd2a04c89c43f4edd07aafc6de861a8be680b08bf5b11be411f625b8194161ea5366422b5c38beed5834231a1c5f76ac33fb8c3a12e37e396bd089c7412544e0aabb0aa9d8555d987044f5f8c
def n416:=unpackSheet 0x10bbcb089f9461c91e11335af23253f5d65e2fe57b345e8a34c896e5f8d917290ffca2ea1d5351a9fdf98304822b6bf0204d7d045d5c6e87879870a6f380b41d0b85601c1017a13c050081644424a892c021af9a1254496008e6cfe90251a6d9bc5a10d548bd7b306b5e86b5e035af4fca309eb10
def n417:=unpackSheet 0x108446d39f6191c052e2f3510a314ef0585d1b455cfc648a17049366e90914020f950ed81cff919df9cf62fc062a054a844ca804331da90773906aaedba0b2570aa66d040ff2a11bd64701618c204ece3821799a1027671c08440ee180b0808118d1b0d548bc4b706a2186a2103510cfb0c89eb10
def n418:=unpackSheet 0xf75f73b9d6061a97bb62326122ed268e25872e518a1bc0997ac8c2f20f106a88ed5e4871ba1818ab68fc2d9402824edd44957840918e287276066f58c80ac1c0a53c9600f8441142cef815c541f76372021691a0fbb1b90056d5c0f932b55be9e5380d548bbeea064c2864c2032614eb0309eb10
def n419:=unpackSheet 0xf611fa59d3861a73fe9a321ca2e945f4457fc2512000c898b008b7d0c3905550ec39ba21b7ec188e35a22d5cc27f83adc490384055b02871fe066a84c20ab800a4e54160f79a113d577015bdc1f6f93b821691a0fb7c9dc055ac3b6fa0633e4556f74d548bbeea06439864390321cce9c309eb10
def n420:=unpackSheet 0x104a43631ef7d1c293d6235636318b49545daa256320d90a263094011d0915968fa34f951d28919f2a9aa300082a19fa304d07c4331b3e077bd86a53f6c0b2f70a8fda620ffba117cf8a81619c1fb988f821691a0fdcc47c06386d3a1c4ea4ed80c2d0d548bbeea06ac706ac6835638f7be89eb10
def n421:=unpackSheet 0xf5dff4f1d3261a6ea598321262e8b194c57ea651102bd89891c8b624c0105220ec0e0cf1b7991889d94a2d54827f193a048f70404cb5a071ec0669ce3a0ab690a4d7f520f780113c8ff415bcc1f6e94b021691a0fb74a580557fd75d6e6ed7c8fdb34d548bbeea0642506424832128e99309eb10
def n422:=unpackSheet 0x109e86b41f9851cbae33a367823289cf9a5f8c857e8ecb4a5a0096ea44e91b100ff0e2c31db9a1a70f12830eac2ae136304e750444c015879dd86be48ae0b5ef0ab183d01037e11aa5370165c82001bbf821b41a1000ddfc068e1c5c4b121d45aeb0fcd548bd94806cf086cf0036784fcc289eb10
def n423:=unpackSheet 0xf7254ae9d5bd1a912a6a325962ec65c7e5865851740af4996408c06c76106828ed140bd1b9d918a2ecfe2d8dc28156198494e040730de87268866b0a330ac0a0a49b5600f830112b607815c481f42fa1821691a0fa17d0c05897b0cf8c1a7087b817cd548bbeea064b3064b2832598eade89eb10
def n424:=unpackSheet 0xf6b77839d3ac1a713bcd31f3e2e949e6857b58512b97fc983788ba91739048a8ecba9e21b6a118a327482d3be282b83f048d1840e23fb071b6868377690ab230a91074a0f73411e2f18815b9420e001a821691a107000d405b8e0ff415f3e53ae34e8d548bbeea063e8063e7831f40e9d609eb10
def n425:=unpackSheet 0x100c10ba9e6e71b9c401234306309bcaae5b96054a3d8409ed64917df2c90fa38f64ea851c8cb19979ac82f09229a247144b8f442d5a49075a306abb5680b03c0abebfa60fcc21211f61415f80211bcaf821691a108de57c065d042318a5c2aaadc5ecd548bbeea0686106860834308f37389eb10
def n426:=unpackSheet 0x10c224041fc8f1cd558813682a32be4d685fa0658514568a5c5c97ba2f411b58100ac9f71dc221aa4c57830fae2b4976744e93c4523bc287a1806df62690b65f0b033fea10456126d9a941676c21adf53021e79a10d6fa98072486a68551e5e10aa680d548beb6306d0586d0503682cfe4789eb10
def n427:=unpackSheet 0x1105d2aa204811d49f9aa375ca338bd9fa611ec59b7cda4a85cc9a2392f91fc5104c50ee1e3931b1208da31bec2bfc12a84fce0462cabe87c0086f908c90b9390b2a9f3e1086812abf9a016d0c221ba110226f9a110dd088077530c9ea5d54fc4c33e4d548c1b3306eb986eb90375cd024089eb10
def n428:=unpackSheet 0x2032bd55bd1f937335fac687566137f21cb76a0a95c8c793e501234b603220d89ed831de3954633541a3e5e98c539cc71c9849886cf87f8edd20d7bb4a6165f015c01f742051424920ae42d72442e9537845e71a2174a9bc6eaad55f2347a6037f30e1be41893360d0eb0d0ea868759e8fc94c080
def n429:=unpackSheet 0x1004498b9e6ab1b50d0b933b523015c6b85ac0453b7ed909d6948fe299d10d3f8f389da11c4e2194c23242ea5e2923312c4af844203b22074ca8692de420af230a8c2d780fb9011a5726415ea82035f42021691a101afa100665c054bd4b11a365dd70d548bbeea0676a8676a033b54f35589eb10
def n430:=unpackSheet 0x10aa2a791fa711caa64623648a326fac385f3aa57c1df24a515896b528591a2a8fed31f71da281a6f0f3630c6c2ae7d7184e40044732a30799686c7aa060b59d0acdeda21034211f4c254165f020aa011021c39a105500880728a2d77fef46b1e876a4d548bdebb06c9186c9103648cfd3889eb10
def n431:=unpackSheet 0x1013b0dd1ed261b9c722434dba308416285cbee54464c30a0d14906a781912f50f37f8d31ce3a1929a1482f932289fc5704c614402a827076cf8631fac20b1c209729ea20fe6a0ebf0aa8160b01988a5e821691a0cc452f40619604007bd86807258a0d548bbeea069b7869b7034dbcf69309eb10
def n432:=unpackSheet 0x10edd073a073d1d133a5837a7a3314531a61a2658b54e04a941097f8b0d9214b100254c41e6221a74f2ac320222aaf64c4503a0433a99b07ca88679bb620ba3409d6f826109ce0f49e7d016efc1a638cd0229e1a0d31c668070bc19fcf6b7b90e08028d548c2b8c06f4f86f4f037a7d039e89eb10
def n433:=unpackSheet 0x20017d2fbd30536a725796846e60252fd0b7196a74166253dc651f27b76a1ff21e55ae0e393cd3251eb025e734519b95d49810882422f10ed808cc55c261658613f39652204a220290bb42d6d0390d913045e71a1c86c8986a27ba8383d23c14d71c11be41893360d08e0d08d868471e98294c080
def n434:=unpackSheet 0x106594781f52f9d048f943758732fcb90c610ee5890fa58a82e897c4ebf11f4d0ffe56d31e26f1a71c188319462ab21d344f6e44319ce507b2d067dd1ab0b76f09f4df8c1049a0fb9fc88165141b910f88216a1a0dc887c406d6ec5d4f9bdc6cda5d10c1c0bbf4406eb106eb0c37588fa97c9eb10
def n435:=unpackSheet 0x1fe3c0523d1af3673bb40682be5fc1e1deb6ea8a681a0593d7691db44f8a1f6c1e28a17b392f131fa4f725e5d850f0689c97ef880b6c3c0ed510c878fb316548135568ce2045e1e9abfc02d6a4357db84045e71a1abedc2067558d067aefb04087f83dbe41893360d0580d0578682c1e8d794c080
def n436:=unpackSheet 0xff8d3ed9e9c71b565f8234502300b25bc5bcd0537907009f3448f1547c910410f15720e1c9cd18f3baf42f22c284fd8a84bb643fc534d875da862bb4cd0b084097183a00fd100ecf34e815fb819bca6e821691a0cde537406237d6a608fbd1eca7314d548bbeea068a0868a0034504f4e389eb10
def n437:=unpackSheet 0x10907aa89fbf61c59eb2c3641631cfbb3a5f2ee5683a588a5034943b63891a108f9e18ad1da0619d0c0b830c4c29a9bf444e40441b88f48799e0657493f0b5b909a9efb8103900f14ca84166ac1a208f9021dd9a0d1047c806cb329177eb754a9e62b4d548be7df06c8306c82836418fdfb09eb10
def n438:=unpackSheet 0x1feee3483d3063681cbcf6846e5fda53d4b7196a6ab47153dc651dfa6d9a1ff21e2fd825393cd3205c3b85e7345101e38c9810880cf35b8ed808c8992c7165861357bd26204a21e9cf4ec2d6d0358054c845e71a1ac02a6467b170d6c0d8ec95ad835dbe41893360d08e0d08d868471e98314c080
def n439:=unpackSheet 0x101467719eca59c500bac3624231be125e5ef8656641f40a49d89403b26119530f9806e81d8a619c64884309be2997cddc4df40415d45c0790f864bf05b0b4af0992d58c101980ee5d36c162f019c2352021691a0ce11a90065d30ad96ff68075e7d80c1c0bbeea06c4886c48036244f652c9eb10
def n440:=unpackSheet 0x10ef13962073d1cfc08ae3775e32eccc60614c2587334a0a8ad8978d616920540ff7d6561e48e1a656bba31da22a9a41004ffd04326b5887c51867a1ad30b9c209dda172109540f6214ac16ea41aa14d98229e1a0d50a6cc073c6f8a90945f9834bf9cd548c2b8c06eec06eeb837761039e89eb10
def n441:=unpackSheet 0x10895b661f6d91c32bd5f356d2319d7e425dbc0565508bca283c944447b115d20fab5ea91d2f41a025688300cc2a386e944d1dc436e6c5077e506ae076f0b33f0aa4a5821003e11ad71e0162902022c82821861a1011641407a1c201fd0e845d602d98d548bc91c06ada86ada0356d4fb6c89eb10
def n442:=unpackSheet 0xffaf2099e5ea9c0fccad3532b315f229e5d55c55e6908ca1d309382379114a50f9643e41d0fd19dde1502fd9429fa1db04ccc0428f4db07768068ec03c0b2880a5b722a0ff4211021d70161481eabd45021691a0f55ea2806d6e88419aac98e85228cc1c0bbeea06a6586a6543532cf2f549eb10
def n443:=unpackSheet 0x10b41eac9fbf09db0ee03384df3435da2262bc45ac76394ab1449bc0e6d1243b1070acd01eaab1b3e2178326b62c1ef81050c30458972287d3586cfcf3b0ba640aad2d8c108a21165607c16a401f3d98a021dd1a0f9ecc5007cea36ba18fe63929d804c1c0be7b20709c0709bc384e0fdf849eb10
def n444:=unpackSheet 0x10bc8bc69fb021dbfd02a382c2345842ac628125b151a88aaae09c6db919238d108863eb1e9881b71cc72324dc2c8eca6050940467612407cee06f635060b9fb0b13efc410814126857841698821846e6821cd1a10c23734085f70acc9f94c329e47e0c1c0be21207058870580382c4fd8109eb10
def n445:=unpackSheet 0x1065a2229f45b1bf1654e35296312377ca5d45a55712beca1b74929b166114768f79c1f51d0b119a5718a2fd1c2989bfc04cc084213c5787757867b9c560b2730a2b127a0ff2a108b1bc4161381da11e9821691a0ed08f4c0776f7d8e118b16fae6bdcd548bbeea06a5306a52835298fa2d89eb10
def n446:=unpackSheet 0x10429d111f23a1bb0a31234efa30a9be245ce18548c7278a10c490ed4ea913580f4739b91cedc19534b422fa342942b0bc4c79c41dfd91876f2867757370b1f00a260cc00fe9c108583c0160d01d99a15021691a0eccd0a8075c6e3b045df0c40c8fb92f40bbeea069df869df034efcf91d09eb10
def n447:=unpackSheet 0x109f50e09fb2d1c53d4c535e2e31d08fdc5e8aa569e2344a3e9c949fc2c118368fb04d0d1d6fa19ffd0423076a2a1c2e904dc7c42ef05d078ed8690924d0b4cb0a4aaf421027410bbf18c1659c1df5d91021d01a0efaec8807c519cc07aa69f0bbcd80d548be32006bc606bc5835e30fd9689eb10
def n448:=unpackSheet 0x107afaac1f4321c41ecb6356d231bb878e5dbb256905fdca280094b9ef5115c70fba037d1d2d81a1f8914300862a7318704d13843ede39077ce86c2a93d0b30e0ad9df8c0ffd21231112c161ac2148eba821691a10a475d4082dfe0045c92458f5b470d548bbeea06ada86ada0356d4fa1909eb10
def n449:=unpackSheet 0x10a645959f9461c66a13c35af231fd121c5e2fe570480bca34c89585dbf117290fd031711d5351a45cd62304822ab463c84d7d04455a4f0787986cdd0590b41d0aed84d01017a1254c62816444218cd32821af9a10c6699408652e0a3915ce55ad1048d548bd7b306b5e86b5e035af4fca309eb10
def n450:=unpackSheet 0x107eee651f6191bfa728e3510a313965545d1b455a47e20a1704930fd69914020f8a16d01cff919c970dc2fc0629d845504ca8042cf5dc07739069b39180b2570a7e63fc0ff2a115b5a981618c1f74d1f021799a0fba68f8080314654b266196c36d68d548bc4b706a2186a2103510cfb0c89eb10
def n451:=unpackSheet 0x113ad131a02291ee0c44e395663674a60a648a45f075e10ae30ca3cfaf6929839165bf2b1f3771d1232dc335042fa3cf34522c04c5fc6f07f5887af87170bd750cc2f01c10cbc1643ca7816f4c29cdb4a022479a14e6da500a87d29c873fab379ae7acc1c0c0d23072ad072ac839569011489eb10
def n452:=unpackSheet 0xf1ed1d79cb921a24615b3184a2e0a15a656f4a50333d8c96ee089eebfe102628e9aac8c1b319184cd16a2ce242793ce40484943fcdc97070f3865f56aa0aa260a4100440f620112e590c15ad41f5a6c7821691a0fad363c05246dab1a3f96c0e8726cd548bbeea063098630903184ce5c909eb10
def n453:=unpackSheet 0xf9ba6499d9711adb178932bee2f4c585a591565265e8949a9088db92149087a0f01d6761bd1218f9852c2ddf828afc71449ca8419187f0731a86917c1a0acf20aa09d6e0f92c11f2287815cf820f1fc9821691a1078fe4c05eb2a5ce52bfd29d0bc48d548bbeea0657e0657d832bf0ecb889eb10
def n454:=unpackSheet 0x107363c11f24a9d1a14f536efa3336aa5660592592180d0a6f80991d25391d44903002b21df1b1ae1e3da313fc2bab97544eed8452b31b07a7486da7bd80b67e0aefda3e10392123a63d816454213f020021691a109f810006e10f7c98711b6b4b4d6cc1c0bbeea06ddf86ddf036efcf92549eb10
def n455:=unpackSheet 0x111d1e102073d1d721aa037a7a33d29d3061a265a333f2ca94109af81e01214b1062d9f11e6221b37a05e320222c397ab4503a04687bda87ca88701d8c60ba340b382282109ce12c1646016efc22412a88229e1a112095440791714dcbd360006f0c2cd548c2b8c06f4f86f4f037a7d039e89eb10
def n456:=unpackSheet 0xf6993249d3721a6df77131eda2e8eecd057aaa5121e308982508b98c791046b8ec9faf11b66e18a07f642d36e28277efc48ca040dcc34871ab868307cb0ab150a908e680f72611e276ac15b8c20df4cb821691a106fa65c05b70ba7a9ee6de62e39acd548bbeea063db863db031edce9b909eb10
def n457:=unpackSheet 0x109380ad1f7151c84fd8a35ec63230a5825e98c575a40a8a3fcc9610d641184b0fddafa81d7021a5986143073e2ace65484dbb0446d41e078c786cdb6fe0b4680ae8210a101881242a6141638c21627920218a1a10b13c9006ee33d4b3729fa27bcbf4d548bca8406bd906bd8835ec8fb8a89eb10
def n458:=unpackSheet 0x10eaef26a01591d1bb11837062333a43dc6087059298db0a755c992e95211e0390324e391e09f1ae6a702317102bb525544f51445c3b1787b3f06eed87a0b8170b1afb82106ca129334d816ad021f0164822399a10f80b240754e4ff6e39ba0a16632cd548c083706e0c86e0c03706500ac89eb10
def n459:=unpackSheet 0x111642452066f1d6653303791a33bdd552617bc5a0efb00a8fe09ab9a7b120d8905c34741e5611b2c970431ee62c2765ac501a4466cdbd07c7706ff36ac0b9e90b341ef41096412baff3016e682235ec5022901a111af6280789180e5f5d334b5ba3e4d548c26a006f2386f2303791d033789eb10
def n460:=unpackSheet 0xf599b309d2391a50e4c631cc22e5958c25770a50bf2c3097c1c8ae3968903c58eb52cf01b55e187a3ef42d1be27e0d51448a0c4051f1a87171066f691b0aac90a62993a0f6d21177c11815b501ff74c2821691a0ffba61405bc728c09c984701ab764d548bbeea0639886398031cc4e91c89eb10
def n461:=unpackSheet 0x1095e1221f80e1c8770a53607232321a0a5ec7c57567d14a44e495fc59c918d60fd99c9b1d7ec1a4e680c308be2ab2a5104de1c4423ab58790386c0009d0b4c20ac238f61020a11e24a7c164402089c0f0219b1a1044e078071064bcdf1e4ab48af0c8d548bd07e06c0e86c0e036074fc0709eb10
def n462:=unpackSheet 0x1ff65f4d3d1af36990e7a682be600cb0f4b6ea8a717a5913d7691ee165921f6c1e4e70e7392f1324669b45e5d8518a00a897ef88229c380ed510cc3585b1654813f139ca2045e2026ae282d6a4390a827845e71a1c85413c69ca6df2ccc2b61ca875f5be41893360d0580d0578682c1e8d794c080
def n463:=unpackSheet 0x1001f0e19e9c71b68a35c34502302fc0ca5bcd053c26e3c9f3448fa8960110410f27f12f1c9cd1918f4562f22c289af64c4bb6440745ac075da8648192c0b08409bc221c0fd100f8ea2c415fb81b769ab021691a0dbb4d580647623bec07e27808d254d548bbeea068a0868a0034504f4e389eb10
def n464:=unpackSheet 0xf52ff8f9d4c11a3d6d9a321162e28833e57e8a504a8d64988ec89d5bea1051d0e8f11681b791182583482d53c272699f048f5c3e74bd6071ea861e9ab90ab66098d69040f77e0f62353c15bc81b46a99021691a0da354c80593a9fb2633cb435f4dd0d548bbeea0642306422832118ea6089eb10
def n465:=unpackSheet 0x1ff65f4d3d1af36990e7a682be600cb0f4b6ea8a717a5913d7691ee165921f6c1e4e70e7392f1324669b45e5d8518a00a897ef88229c380ed510cc3585b1654813f139ca2045e2026ae282d6a4390a827845e71a1c85413c69ca7633ea1ab1d900c0e1be41893360d0580d0578682c1e8d794c080
def n466:=unpackSheet 0x1099dc281fbf51c6cc8e63641631f58a8c5f2ee56cf7698a503494d388c11a108fb133411da0619f732a230c4c29f752e04e40442681670799e0673d27d0b5b909f53f80103900fd6f6ac166ac1be2493021dd9a0df1249806f1fce89c78b53086c04cd548be7df06c8306c82836418fdfa89eb10
def n467:=unpackSheet 0xf897eb39d9ef1a9df1ce329ee2ed6362a58de0518128489a31c8bfd6e8107db0ecbebe91bc0e1890455c2dc5c27e1009c49a343fd0507872e2864c672e0aca909f4cd580f8de105304d015cc01d5af5c021691a0ead7ae0060a44a95effc2e971f25cd548bbeea0653e0653d8329f0ecf789eb10
def n468:=unpackSheet 0x104fd57d9f1021cd0256336c1632a8c8d06008e58110560a66f09710ed411c5f0ff0c9921dda31a67707e311a82abcda304eb4c436d70907a23869645e80b6150a454f7010320109a2354164041d9f6e1021691a0ecfb7080707076c003ad63e5012dcc1c0bbeea06d8306d82836c18f88109eb10
def n469:=unpackSheet 0xfe704429e4501b1c16c1337522fb50d405a5165306f6709cac08e9f60490c020f13ca151c2da190913fe2e72628a8a0044aa9c411727d0745a8671ab710ae910a3e529c0faf010ef0b5015e381ea6468021691a0f53234006a0e19f93c8d761166668d548bbeea066ea866ea033754f22809eb10
def n470:=unpackSheet 0xfccb6749e12a1aef3cbd331f62f672d2c59bcc528193289bae08dbf41990a588efcc86e1c02218e44e442e2d4287043c04a40c40ca6d0073c4066b64340adce0a36f5000fa1c10e7063815da41e9b5c0021691a0f4dae000682da3ccbee5c566da914d548bbeea0663f0663e8331f8f09509eb10
def n471:=unpackSheet 0x1069ab0d9f23a1bfefcf734efa3146e6c65ce1855c7ebaca10c49367401913580f96f7aa1cedc19e70a5e2fa342a1b10684c79c437372c876f286b7c6c40b1f00acaae6e0fe9c121a1a24160d0211fbb3821691a108fdd9c07b5611d4ecdb3917ec970d548bbeea069df869df034efcf91d09eb10
def n472:=unpackSheet 0x107812171f68b1c10d7953564e315a9b4c5dada55d096a8a26a8933e037115a70f8ad4571d2ac19c184ae3005629b68af84d11c4255b31077d30681b4a30b3240a33e616100181097fd98162581db6f76821811a0edb7bb4078f77b3b8adbaadf60310d548bc75a06aca06ac9835650fb4589eb10
def n473:=unpackSheet 0x10b394d79f71b9da53793379e33435f0706188e5af4a230a90149c71ed4920b3909132891e4c61b932fda31d162cf03c0c4fcf04774d6e87bc10724a5700b8460b992ad2105be13be24401668c24841cc0218a9a12420e6009132feda3220329e64788c1c0bcab106f3c86f3c4379e4fb8dc9eb10
def n474:=unpackSheet 0x109024dd1f4321c09387434ad23164f3f65c6e4561682c0a04789427f3d1120e0fb3619c1ccc01a2857cc2f6dc2aae675c4c28444cf1278767d86f30f5c0b1580b6561600fdf61393485c1605c245dd95021691a122eeca808932d4fe391243ace8b7cd548bbeea0695a8695a034ad4fa1909eb10
def n475:=unpackSheet 0x10b0dfcb9f4321c8919eb352523254eb145d3e457d8ee64a1aac977643e91461901703361d08f1ae4d1362fce62c15f0d44cbb4476daff87750875392ef0b2690c471e680ff20159648e81613028ab593821691a1455ac9c097737125bd8290acc3f00d548bbeea06a4a86a4a035254fa1909eb10
def n476:=unpackSheet 0x11397aa4202291ef708cb3986b369a7c2264de05f464468aebfca4352be12a73116f9bca1f5001d2090ae337742fb680fc526744c72d5d87fad87af4d5c0bde30cbe1d6a10d341633fb6816fa029a8d3e022479a14d469f00ac1a2ca86826fbecee7acc1c0c0d230730d8730d43986d011489eb10
end Aster71.Step14.PackedSix
end
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 40000
set_option maxHeartbeats 36000000
namespace Aster71.Step14
open Bevel PackedSix
private theorem v0:SixCovered ⟨2,6,2,2,0,0⟩ 5 262142 526191:=
 sixChecked [(n0,0xe3205d2287b67e643b241d9aefe06e0688076e)] Kq
private theorem v1:SixCovered ⟨2,6,2,2,0,0⟩ 5 526191 781561:=
 sixChecked [(n1,0xf2bd69bc0d4401addda4019b1d48715e48e9cb),(n2,0xfa771c9daf56970458a4691b463a72a249923b),(n2,0xfcb7ef8aacb9029b74e46b1b5fb272a24a0b75),(n2,0xfe353b8b6339ce1b4fa4699b704a72a24a5b3e),(n2,0xff521efa7559c6b1bca3569b6b00637a8a973f),(n2,0x100901ed23e3fe83dbb63589b78f6637a8adb62),(n3,0x106d3a2ed3fbd001a24e3b99b8e0264938b2290),(n3,0x1082aab89db63c44613a3bc1b9cbc64938b6985),(n3,0x10970dd0e6f9950fab223be9baab664938bacbe),(n3,0x10aa93f832e249dff55a3c09bb80a64938becf8)] Kq
private theorem v2:SixCovered ⟨2,6,2,2,0,0⟩ 5 781561 851406:=
 sixChecked [(n4,0x110de5bebb00a0edaf5a4231bcac265ac8c24b9),(n4,0x111e24cd7876b7277ec64261bd556595c8c569a),(n4,0x112ae0611c6fcc2c9dae4279bddd4595c8c7ef6),(n4,0x1135b014b00d3ffebcee4291be50c595c8ca12b),(n4,0x113e9b336ea54c0d8a1a4299beaf0595c8cbd57),(n4,0x1145d72ed30192a0be3e4299befae595c8cd432),(n5,0x119abb7cfd547272b33a4739bf8fa5a538ce51c),(n5,0x119f30afdf1e80e3b7364739bfbd85a538cf2ce),(n5,0x11a2c34c7aa7997f849a4739bfe245a538cfdcd)] Kq
private theorem v3:SixCovered ⟨2,6,2,2,0,0⟩ 5 851406 901551:=
 sixChecked [(n5,0x11a59867015905088fea3551be9945a538d0788),(n5,0x11a93e592b194fd76b7e3511beb9c5a538d1319),(n5,0x11ade73d1b4f3731bae23529bee80504a4d20c4),(n5,0x11b2a9bd1c1e37f3799a3531bf198504a4d2fd2),(n5,0x11b8315ffc4732d78e2a3541bf538504a4d4145),(n5,0x11be87ded7efbad6eb363551bf95c504a4d554d),(n5,0x11c5c3b08600623cbe123561bfe12504a4d6c16),(n5,0x11cdeb200266af4a112e3579c0368504a4d85c9),(n5,0x11d6ff4e4f2c82a1d63e3591c0954504a4da25d),(n5,0x11e0f75c5c63bbf4c58635a9c0fd0504a4dc1ae)] Kq
private theorem v4:SixCovered ⟨2,6,2,2,0,0⟩ 5 901551 988956:=
 sixChecked [(n6,0x123b4a49b64b5d007d8639a9c1b9c5125cde15f),(n6,0x124663cc8319d3b7fa2639c9c22b85125ce0350),(n6,0x125226f7f4ebbd7d31f239e9c2a3c5125ce2739),(n6,0x125e5df6ac562832c2323a09c32065125ce4c74),(n6,0x126ad2b0dd42cec4a2063a29c39f45125ce725e),(n6,0x1276578b7e977938e5ca3a49c414a5125ce955d),(n6,0x1281a2dbc61867ee8e4a3a69c487a5125ceb797),(n7,0x12defcf497aa90f0207e3e61c54f652014ed8e1),(n7,0x12e9d1f3adecbac17a6e3e81c5bbc52014ef8dd),(n7,0x12f4164318f284b5276e3ea1c622852014f171b)] Kq
private theorem v5:SixCovered ⟨2,6,2,2,0,0⟩ 5 988956 1032779:=
 sixChecked [(n7,0x12fd9d030f1c3961a2be3eb9c681452014f332d),(n7,0x13065d45cb74843392fe3ed1c6d8652014f4ce7),(n7,0x130d9d027194400d15523ee1c720252014f6230),(n7,0x131424fe7bcb9f25d2be3ee9c760252014f7559),(n7,0x1319f82b089d2c3ef7f63ee9c798852014f8669),(n7,0x131f237246314bfdb3863f01c7ccc52014f958f),(n7,0x1323b07f962b7fe7fe663f19c7fb052014fa2e2),(n7,0x1327a90aa1ec7b1cbd123f19c821652014fae7e),(n7,0x132b1a26cc5d5c9e4a1e3f19c842a52014fb88b),(n7,0x132e0a50f78ad27376062c99c6a3052014fc24a)] Kq
private theorem v6:SixCovered ⟨2,6,2,2,0,0⟩ 5 1032779 1081760:=
 sixChecked [(n8,0x138658ecb4248c10f45e3031c71ea52dccfcdae),(n8,0x138ada2f00c4ff8d78aa3039c74a252dccfdafb),(n8,0x139018eadc1f3bc1ed1a3051c77e252dccfea6f),(n8,0x13962d0d182bc7b8e2f23069c7ba052dccffc55),(n8,0x139d32f090b4dbf300ce3071c7fd452dcd010f7),(n8,0x13a53920eb7489e295ea3091c84c452dcd02889),(n8,0x13ae46b6bae87074dede30a9c8a4252dcd0431a),(n8,0x13b8578e8caf3fad601630c9c906452dcd060a3),(n8,0x13c39f1c9049bd96455230f1c974852dcd0819f)] Kq
private theorem v7:SixCovered ⟨2,6,2,2,0,0⟩ 5 1081760 1144033:=
 sixChecked [(n9,0x1426665efba14b637dfa34a1ca47253b850a5d0),(n9,0x1433a6346df501e2575e34c9cac5a53b850cb8f),(n9,0x1441d8fc1a52a90ae9f634f9cb4d853b850f3f7),(n9,0x1450c830b871c86e8e163529cbdc053b8511e57),(n9,0x146043fab1073ab49b823559cc6f653b8514a3b),(n9,0x146f5a039d6163d17e263589ccfee53b85174e0)] Kq
private theorem v8:SixCovered ⟨2,6,2,2,0,0⟩ 5 1144033 1195484:=
 sixChecked [(n10,0x14d73b87611af89459223941cdef05493d19ff7),(n10,0x14e6c78131d7244bd93e3971ce8005493d1cabf),(n10,0x14f5ea6dcde674ee860239a9cf0e05493d1f457),(n10,0x1503bfdb47124c93d14639d9cf8f45493d21a41),(n10,0x1510c1dd074eec3c25f239f9d00745493d23ddb)] Kq
private theorem v9:SixCovered ⟨2,6,2,2,0,0⟩ 5 1195484 1265333:=
 sixChecked [(n11,0x15774ebc8f66768d81de3d81d0d7a556f525f47),(n11,0x1582e4f45f7797cc61a23d81d13d8556f527e2c),(n11,0x158e3537862a2faec7262c81cfc4e556f529e79),(n11,0x159b99553f9263f3fdca2c81d03a6556f52c33e),(n11,0x15aabb68da5a2a3c9b3e2c81d0bf0556f52ecc0),(n11,0x15bbb31544db0cdba82a2c81d1538556f531b34),(n11,0x15ce89a6efc13eccdcc22c81d1f82556f534eb4)] Kq
private theorem v10:SixCovered ⟨2,6,2,2,0,0⟩ 5 1265333 1391000:=
 sixChecked [(n12,0x1640ce64740de1e8569e2ef1d2fc8564b138979),(n12,0x1658d453fde2f37a4b9e2f49d3d40564b13c961),(n12,0x167266efd26116c7646a2fa9d4b94564b140d2d),(n12,0x168b82e2d764e41f473e3009d59a2564b144f8d),(n13,0x1704998cd7f1a8ceedce33a1d6e6057269493c2),(n13,0x171f1cc260df55adfa8233f9d7cd6572694d7e5),(n13,0x1737a93914ae415abf923461d8a6057269516c2),(n13,0x174549fb175acf0be7663441d912e5726953997)] Kq
theorem n39P:SixCovered ⟨2,6,2,2,0,0⟩ 5 262142 1391000:=(((v0.join v1).join (v2.join (v3.join v4))).join ((v5.join (v6.join v7)).join (v8.join (v9.join v10))))
private theorem v11:SixCovered ⟨5,6,3,2,0,0⟩ 0 655355 1255850:=
 sixChecked [(n67,0x1f30815894050b89b014a31052623e818dfa0f),(n68,0x215f720b1c33676eb75470107a4e3ff24f72c6),(n69,0x237a37c04322aa8f8c94fa90a7724162d07ebd),(n69,0x2414d7a29a2c2b38dd945990b5b84162d180ee),(n70,0x263f6c9d92dcc68cab14dd10df7e42d3926ad4),(n70,0x26baee6b2637b68712d43610e34e42d39329a9)] Kq
private theorem v12:SixCovered ⟨5,6,3,2,0,0⟩ 0 1255850 1750000:=
 sixChecked [(n71,0x28eb7a3b6f232c86fb54b0910850444413eb79),(n72,0x2c439bfef8de02a7ae1518112e06495794bd8a),(n72,0x2cdacc9718321e2ef15522114708495795816c),(n72,0x2d67bf457f5dbb8af9d46f1146ac49579640e9),(n72,0x2e0fcb582521cbe515147b1162424957971df8),(n72,0x2eb0128bcabb6624fed486917c6a495797ee7b),(n72,0x2f49ef410d9af3a976d3da117b92495798bd32),(n72,0x2fff033d696c0ad2c1d3e81198ec495799ac06),(n72,0x30b043dc852aa92bcdd3f591b57249579a92f2),(n72,0x30c86a91a5d92203f9d352919f9049579ab3ef)] Kq
theorem n4aA:SixCovered ⟨5,6,3,2,0,0⟩ 0 655355 1750000:=(v11.join v12)
private theorem v13:SixCovered ⟨6,6,3,2,1,0⟩ 5 786426 1238173:=
 sixChecked [(n73,0x22a6cbd42bb4dd100194af10a3dc62e7909f65),(n74,0xb10f18652f2104e29bbb29b58b34581b99e934a2ef14a2dc91fddc),(n74,0x2a5cafc61d4badf6b07293fa326eea2dc92e49c)] Kq
private theorem v14:SixCovered ⟨6,6,3,2,1,0⟩ 5 1238173 1770000:=
 sixChecked [(n75,0x291525ed3dea6cb3e4546710fbd0470dd3cb1b),(n75,0x86f9eccac038e10029ba110e790be03b661470911886470dd4b628),(n75,0x1c48fa43f48e39002a4abaaab13ab849cc547991319e470dd58226),(n75,0x2ad9c023b8110ce4e053d511349a470dd65492),(n75,0x2b6e8dbb134c205feed3df114e32470dd72937),(n75,0x2c04a4753941f43044d3e91167d8470dd7fd91),(n75,0x2c8e1cf8c7a218988c134991677c470dd8c689),(n75,0x3a043f8094ebb9402d1eb342787a2178101353917ff8470dd995ed),(n75,0x2b9fb6710d5f05402daefbb6039e781bad935e119858470dda62c0),(n75,0x10110c382f9192151402e1c4ef0f1f0c269eb52c411918c470ddb020f)] Kq
theorem n4a0:SixCovered ⟨6,6,3,2,1,0⟩ 5 786426 1770000:=(v13.join v14)
private theorem v15:SixCovered ⟨6,6,3,2,2,0⟩ 4 786426 1253675:=
 sixChecked [(n76,0x2131b7a8c84f939b17d4609093984e7650572f),(n77,0x299d669d32350e1540de92922ee609040120014),(n77,0x2a6696eb65e89405c132939233488904013212a)] Kq
private theorem v16:SixCovered ⟨6,6,3,2,2,0⟩ 4 1253675 1770000:=
 sixChecked [(n78,0x27abecf365569b8559944791012653455418bf),(n79,0x2c8b9ef237571ac1f715071135d84957950fac),(n79,0x2d2edd6dd77ec2e0d69510915084495795e253),(n79,0x2decb6b1224c2d77549464915870495796e472),(n79,0x2ea6cc3620a923fc0c94719176b0495797d71a),(n79,0x2f596e1b9c585b10c353c9117a16495798c609),(n79,0x301b31f3e0202f893693d791994e495799c55a),(n79,0x30e1082be70bc3fa9653e611b8ec49579ac6ad),(n79,0x310b8d872efd75d535933911a42c49579b020f)] Kq
theorem n4a6:SixCovered ⟨6,6,3,2,2,0⟩ 4 786426 1770000:=(v15.join v16)
private theorem v17:SixCovered ⟨6,6,3,2,2,0⟩ 0 786426 1056826:=
 sixChecked [(n76,0x2114cd4dfd93b7bc2cd48110904e3f3b502039)] Kq
private theorem v18:SixCovered ⟨6,6,3,2,2,0⟩ 0 1056826 1770000:=
 sixChecked [(n80,0x2312dcef7d45b411f2d3db10acfc429491a870),(n81,0x257b8425d9ffe1d341d48610e6b841d092f939),(n78,0x27ab33081a7511adc054511101f8431b54161c),(n82,0x2c8406ba052e68e3e3d509913902495795274b),(n82,0x2d3b1adc6c78f3298a145c113ffa4957961d28),(n82,0x2e0f2773d806fae7da946a1162a6495797352c),(n82,0x2ee1aeb3330515273d94781184ce4957984763),(n82,0x2fa3704fd1c9075f1dd3d2118ada4957994db6),(n82,0x30731ed84c0c8a30bc53e111ac3a49579a5e6e),(n82,0x30f12476c5b6862826d3ea11c05849579b020f)] Kq
theorem n4a2:SixCovered ⟨6,6,3,2,2,0⟩ 0 786426 1770000:=(v17.join v18)
theorem n4a9:SixCovered ⟨7,6,2,2,0,0⟩ 4 917497 1810000:=
 sixChecked [(n83,0x2314cdd8cd222065b3541f10c4d44f1a5238bf),(n84,0x263472268200df5e52944990f5d0448293b585),(n84,0x27050c0b7f234a257813b4910af64482950ab5),(n85,0x2ac20b20d1e9906548947711418c472fd60c75),(n85,0x2b8994f34aad4006fed3d9914e72472fd73218),(n86,0x2e88746c02c2d41ba61451917f624907184848),(n86,0x2f530a446bd601f685d3af9187744907195d4d),(n86,0x301be5786b7808e59213bd91a7c649071a67d7),(n86,0x30dc605a5ffc374cc193ca91c67849071b6418),(n86,0x3101ba91b4632e1046532311b1d649071b9e4f)] Kq
theorem n4bF:SixCovered ⟨8,6,3,2,0,0⟩ 3 1048568 1890000:=
 sixChecked [(n87,0x25127018fcada1c17a53f790f1c0434c53e5f1),(n88,0x28660d71f0ec4e8ed394421125de42fd555a22),(n89,0x2a78348b3e78bfba5153f8113bac44171669fa),(n35,0x2e702ff176062db8001458916dae495797a849),(n35,0x2f484f9c568ffbd898146511903a495798c047),(n35,0x303387e66c6405367fd3c6119d3c495799ff72),(n35,0x311a885b3b2d90d6d8d3d511c1c449579b2bf7),(n35,0x31f33bf03fdf858252933a11c95a49579c516b),(n35,0x3258da9eb8f3197c7c934111d94649579cd6cf)] Kq
theorem n4bh:SixCovered ⟨7,6,2,2,2,0⟩ 1 917497 1810000:=
 sixChecked [(n90,0x29e6636fac6984fff196a2b2317ee8150123944),(n91,0x2688711c694452139b94af110116425293b030),(n92,0x2a743e1cf95987dd51d49111251e479a94fef6),(n92,0x2b4b7b1544ebc07a19d49c1149a0479a9627da),(n92,0x2c23eb981f6b91ca3113fd1158be479a97615c),(n92,0x2cee2e6b59881fcf355409917ab6479a98797a),(n92,0x2dae48bbb95cd0c618d36d91831e479a998f00),(n92,0x2e731597bede87790a537b11a3dc479a9aa169),(n92,0x2f23d7e7ef041943dfd2e291a758479a9b9e4f)] Kq
theorem n4bK:SixCovered ⟨9,6,2,2,0,0⟩ 1 1179639 1950000:=
 sixChecked [(n93,0x278e8123e4a7e0ff0d540891234044b51582bd),(n93,0x287a504fdcfebdb10d933611334844b517076c),(n38,0x2f1934aaebd25c6dce94611188c44957988592),(n38,0x302b5f382ed0ded59c13c5119c16495799f6bd),(n38,0x313d07607e1a90557313d611c73849579b5a81),(n38,0x32408740710bcbd4e4133f11d5a049579cb8f4),(n38,0x330b6fdea3b7f50ffa134c91f53249579dc12f)] Kq
theorem n36A:SixCovered ⟨10,6,2,2,0,0⟩ 5 1310710 1990000:=
 sixChecked [(n94,0x2a1f2bca2429cfa67753f3115c626702178d5c),(n95,0x2d1201fe055d0a141e93cf1187225543d93129),(n96,0x30d7f74453dc77400f53bc91b30049579acc6a),(n96,0x31d5b120cfbe91d7f6d32691c0be49579c20c6),(n96,0x32f686a97c43a60aa9533911ed8849579d9ab5),(n96,0x3385f0c3eb074b12cbd2a111e7e849579e5d6f)] Kq
theorem n37h:SixCovered ⟨11,6,3,2,2,0⟩ 3 1441781 2050000:=
 sixChecked [(n97,0x2d84afc2d740568ceb53d2919da4501fd9f253),(n97,0x2ec7ba010080ff4e53134911bcde501fdbca49),(n98,0x3296c465165917e8ecd37c11f396463fdd68a2),(n98,0x33984580fdf5b2cf4292e891ff4a463fdebf4b),(n98,0x340088e040357130f412ef920f66463fdf47cf)] Kq
theorem n37g:SixCovered ⟨11,6,3,2,2,0⟩ 2 1441781 2050000:=
 sixChecked [(n99,0x2d881520b1fa56bd39d3d8919da84c5f19ea74),(n99,0x2ebfd1df4dc0af10c3934d11bad64c5f1bb211),(n98,0x328865ea8e55f94f8e537e11f210463fdd57fa),(n98,0x338d03bbf514418a81d2ea91fe40463fdeb273),(n98,0x33ff17db7992adb5d412f2120fdc463fdf47cf)] Kq
theorem n36T:SixCovered ⟨11,6,2,2,2,0⟩ 3 1441781 2050000:=
 sixChecked [(n100,0x2dfe73a879ba90cf9353e911a85650e19a31bf),(n100,0x2f2a6fe825db9c84d2535f91c39e50e19be5e2),(n101,0x330f9c92e44c2bdccdd33991f16c49579dbd35),(n101,0x3435e273cef862738592ad12032e49579f47cf)] Kq
theorem n37N:SixCovered ⟨13,6,2,2,1,0⟩ 0 1703923 2160000:=
 sixChecked [(n59,0x301fdaf27d191e4b68138011f15644a31d4e82),(n60,0x344ae65c6feae632e4d2f692132446641f5e80),(n60,0x357737d7c7c50893be9307924070466420e04a),(n102,0x1145382ab12112ebb8035a3c555b24b39387511da9208904670a0f57f)] Kq
theorem n37m:SixCovered ⟨12,6,2,2,1,0⟩ 1 1572852 2120000:=
 sixChecked [(n103,0x2dc34a05d2026a8158933391ac2a4a675b52c8),(n104,0xec73ac4eaa9d6032dfd4f4a88ff1374e138a11f4ea46709d5ef7),(n104,0x3414bda23b5f37f4f012f992083c46709ef540),(n104,0x35293d2ac64e2a6b88130b12325a4670a0593f)] Kq
theorem n37K:SixCovered ⟨12,6,3,2,2,0⟩ 4 1572852 2120000:=
 sixChecked [(n105,0x2edbfc275d318bdd72133c11c2b0550cdc1242),(n105,0x30191fac9ee8d74e6ad2b691de84550cdde27b),(n51,0x346d5367f635a35ac492f692145a57685f6985),(n51,0x3527c3ec5bf3af2b1613021230a4576860593f)] Kq
theorem n38x:SixCovered ⟨14,6,3,2,0,0⟩ 1 1834994 2230000:=
 sixChecked [(n106,0x30d8a3ebba1e0584e992a7920bea46ebdfa2e8),(n107,0x362c305ebd5cadc06a530a925728466f21aac6),(n107,0x366829d17ff5c2a2919274124338466f2206ef)] Kq
theorem n38u:SixCovered ⟨14,6,2,2,0,0⟩ 5 1834994 2230000:=
 sixChecked [(n108,0x31587cc5866776377512ae120d4264e3dfa425),(n109,0x32086e9e434af9ebda921d92212054baa16520),(n109,0x326f9cdf4662ff36c691999217a254baa206ef)] Kq
theorem n38t:SixCovered ⟨14,6,2,2,0,0⟩ 4 1834994 2230000:=
 sixChecked [(n109,0x30cde475cab32d093612909205f450f69f930c),(n110,0x360589b41248aeb3cf92ff924fba5766217a9a),(n110,0x36679d33dfc6e953cc926b92418657662206ef)] Kq
theorem n38Z:SixCovered ⟨16,6,2,2,0,0⟩ 1 2097136 2340000:=
 sixChecked [(n111,0x33618553c0b7c321ff11d3123b7a4324e2f523),(n111,0x33e383648f0049f1e2d1519234004324e3b49f)] Kq
theorem n39y:SixCovered ⟨17,6,2,2,0,0⟩ 4 2228207 2390000:=
 sixChecked [(n112,0x347f0be8f1c6d4519791d29262f64a676477ef)] Kq
theorem n39r:SixCovered ⟨16,6,3,2,2,0⟩ 3 2097136 2340000:=
 sixChecked [(n65,0x37f4aac4e5c24f6450928b9275aa4670a3b49f)] Kq
theorem n39k:SixCovered ⟨16,6,3,2,1,0⟩ 2 2097136 2340000:=
 sixChecked [(n113,0x37f31b722bf9d3e5dfd28d9276144670a3b49f)] Kq
theorem n39C:SixCovered ⟨17,6,3,2,0,0⟩ 1 2228207 2390000:=
 sixChecked [(n66,0x34550c3604b6edd95251d792640846a72477ef)] Kq
end Aster71.Step14
