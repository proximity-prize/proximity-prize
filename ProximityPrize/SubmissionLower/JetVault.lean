import ProximityPrize.SubmissionLower.JetTelescope
import ProximityPrize.SubmissionLower.JetGlobalRank
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.JetAllPoles
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.Vault107
set_option linter.all false

set_option Elab.async false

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
theorem bevel_cut(a w z p L:ℕ)(x:Expo):
  x∈Bevel.tiles a w z p L↔Cut a w z p w L x:=by
 rw[Bevel.tile,Contact.deg_eq,Contact.ord_eq]
 unfold Cut
 omega

theorem bevel_count(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatSize a w z p w L=Bevel.count a w z p L:=
 cut_count ha hL (bevel_cut a w z p L)

theorem bevel_poles(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatPoles a w z p w L=Bevel.poles a w z p L:=
 cut_poles ha hL (bevel_cut a w z p L)

theorem bevel_depth(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatDepth a w z p w L+Bevel.depth a w z p L =
  Bevel.degree a w z p L+flatIndex a w z p w L:=by
 unfold Bevel.degree
 simp only[Contact.deg_eq]
 exact cut_depth ha hL (bevel_cut a w z p L)

theorem shaped_eq_shelf(ha:w≤a)(hL:2*w≤L)(z p l:ℕ):
  shaped k (rowPairs w z p w) (rowA a) (rowL L) (rowW w) l =
   Bevel.shelf k l a w z p L:=by
 ext P
 rw[mem_shaped,Bevel.in_shelf]
 constructor
 · intro h
   constructor
   · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
     by_contra he
     obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
     exact(not_le.mpr hi) (h i x hx).2.2.2.2
   · intro i
     refine Bevel.member.mpr fun x hx=> ?_
     obtain⟨hq,hA,hB,hw,_⟩:=h i x hx
     exact(bevel_cut _ _ _ _ _ x).mpr ((row_cut_iff ha hL x).mpr ⟨hq,hA,hB,hw⟩)
 · rintro ⟨hl,h⟩ i x hx
   obtain⟨hq,hA,hB,hw⟩:=(row_cut_iff ha hL x).mp
    ((bevel_cut _ _ _ _ _ x).mp (Bevel.member.mp (h i) x hx))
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
variable{a w z p L a' w' z' p' L' l:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem panel_shelf(hw:2*w≤a)(hL:2*w≤L)(z p l:ℕ):
  panel k a w z p w L l=Bevel.shelf k l a w z p L:=
 shaped_eq_shelf (by omega) hL z p l

theorem store_bound(hd:D≠0)(hs:D.Splits)(hc:∀i,(factorOrd D i:k)≠0)
  (κ:factorSet D→ℕ)(hk:∀i,κ i≤factorOrd D i*u)
  (hz:∀i,co (factorLin D i)^κ i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (factorLin D i)^(κ i+1)∣psi D f₀ f₁ f₂ (LC H))
  (S:Submodule k (Labels k))(f:Labels k →ₗ[k] Labels k)(hS:panelFinite S)
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hb:3*a≤b)
  (hw':2*w'≤a')(hL':2*w'≤L')(hb':3*a'+u≤b)
  (ha:a'≤a)(hww:w'≤w)(hzz:z'≤z)(hp:p'≤p)(hll:L'≤L)(hgap:L'-a'≤L-a)
  (hf:∀x∈S,f x∈Bevel.shelf k l a w z p L)
  (hH:∀x∈Bevel.shelf k l a' w' z' p' L',LC H*x∈Bevel.shelf k l a w z p L):
  ∃t s:ℕ,
   t+D.natDegree*((l+1)*Bevel.degree a w z p L)+D.natDegree*first a w z p w L l+
    D.natDegree*((l+1)*(b*Bevel.count a' w' z' p' L'+Bevel.depth a' w' z' p' L')+Bevel.poles a' w' z' p' L') ≤
   s+D.natDegree*((l+1)*Bevel.degree a' w' z' p' L')+D.natDegree*first a' w' z' p' w' L' l+
    (l+1)*(polePart D κ).natDegree*Bevel.count a' w' z' p' L'+
    D.natDegree*((l+1)*(b*Bevel.count a w z p L+Bevel.depth a w z p L)+Bevel.poles a w z p L) ∧
   finrank k S+s≤t+finrank k (@curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ b)
    (Bevel.shelf k l a' w' z' p' L') S (LinearMap.mulLeft k (LC H)) f):=by
 have hf₀:=panel_shelf (k:=k) hw hL z p l
 have hf₁:=panel_shelf (k:=k) hw' hL' z' p' l
 obtain⟨m,t,s,hm,ht,hs,hr⟩:=panels_curtail (z:=z) (p:=p) (R:=w)
  (z':=z') (p':=p') (R':=w') hd hs hc κ hk hz hn S f hS
  hw hL hl hb hw' hL' (ha.trans hl) hb'
  (by rw[hf₀];exact hf) (by rw[hf₁,hf₀];exact hH)
 have hp₀:w≤a:=by omega
 have hp₁:w'≤a':=by omega
 rw[bevel_count hp₀ hL z p,bevel_poles hp₀ hL z p] at ht
 rw[bevel_count hp₁ hL' z' p',bevel_poles hp₁ hL' z' p'] at hs
 rw[hf₁] at hr
 exact⟨t,s,pole_subtract ht hs hm (flatP1_mono ha hww hzz hp hww hll hgap hp₁)
  (index_eq hw hl) (index_eq hw' (ha.trans hl)) (bevel_depth hp₀ hL z p)
  (bevel_depth hp₁ hL' z' p'),hr⟩
end
section
def credit(l a w z p L₀:ℕ):=first a w z p w L₀ l
def debit(l a w z p L₀ t₀ r₀ L₁ b u e:ℕ):=
 credit l (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁) +
 offset (l+1) u e (Bevel.count a w z p L₀) (Bevel.count (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁))
theorem count_mono(a w z p L₀ t₀ r₀ L₁ b u:ℕ):
  Bevel.count (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁)≤Bevel.count a w z p L₀:=by
 apply Finset.card_le_card
 intro x hx
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Bevel.tile.mp hx
 exact Bevel.tile.mpr ⟨h₁.trans (Nat.sub_le _ _),h₂.trans (Nat.sub_le _ _),
  h₃.trans (Nat.sub_le _ _),h₄.trans (Nat.sub_le _ _),h₅.trans (Nat.sub_le _ _)⟩
end
end Aster71.Jet
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
section
variable{A:Axis k}{f₀ f₁ f₂:Polynomial k}
structure JetPlan(χ:Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:VaultSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 wide:2*w≤a
 root:2*w≤L₀
 smallWide:2*(w-u)≤a-b
 rest:2*(w-u)≤L₀-L₁
 diff:L₀-L₁-(a-b)≤L₀-a
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c +
   h*Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h +
   h*Jet.credit l a w z q₀ L₀

theorem jet_columns{L B:ℕ}(hn:L+131071*(a-b)≤n)(hB:a≤B)
  (w z q₀ L₀ h e κ:ℕ):
  (n+e*κ+h*B)*count (a-b) w z q₀ L₀ =
   volume (a-b) w z q₀ L₀ (131071+h) (n+e*κ+h*B-L)+(131071+h)*degree (a-b) w z q₀ L₀+
   L*count (a-b) w z q₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+e*κ+h*B-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h ((Nat.sub_le a b).trans hB)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable[Fintype ι][CharP k 2130706433]

theorem jet_archive(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hs:D.Splits)(hq:D.natDegree<2130706433)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (LC H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   V≤Banner.palette l (stock k a w z q₀ L₀ (131071+D.natDegree) N) ∧
   (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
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
 let W:=shelf k l (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)
 let T:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ (131071+h) N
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
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) N
 have h₂:=jet_columns hM.whole (B:=B) (by unfold B;omega)
  (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h e K.natDegree
 have h₅:=reserve_vault hM.meter bal ht hh hf hc (131071+h) N
 have hcap:=hM.meter
 obtain⟨t,s,h₃,h₆⟩:=Jet.store_bound (b:=B) (z:=z) (p:=q₀) (z':=z-t₀) (p':=q₀-r₀)
  hd hs (Jet.factorOrd_cast hd hs hq) κ hκ hz hn (Banner.palette l T) (A.swap l)
  (palette_finite (l:=l) (V:=T)) hM.wide hM.root hM.labels (by unfold B;omega)
  hM.smallWide hM.rest (by unfold B u;omega)
  (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) hM.diff
  (fun P hP=>stable_axis A P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  (fun P hP=>stretchC ht hcap.size hcap.width hcap.cap hcap.joint hcap.sloped hP)
 rw[palette_dim] at h₆
 have hbound:K.natDegree≤u*h:=by
  rw[mul_comm]
  exact Jet.polePart_bound hd hκ
 have hg:=hM.extra
 rw[Jet.debit,Nat.mul_add, ←Nat.add_assoc] at hg
 exact Jet.paid (l+1) B n L h δ c u e K.natDegree _ _ t s _ (finrank k V)
  (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (Jet.credit l a w z q₀ L₀) (Jet.credit l (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (Jet.count_mono ..) hbound h₁ h₂ h₃ h₅ h₆ hg

end
section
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
theorem jet_full_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hsplit:D.Splits)(hq:D.natDegree<2130706433)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   ∃t≤w,∃y∈fleet E (project k φ) (Banner.layer V H l a w (131071+D.natDegree) N (bdr t)),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 obtain⟨K,V,N,hn,hK,hJ,hN,htV,hv,h₁⟩:=jet_archive hh hD hsplit hq hh' hf hc bal hM A f₀ f₁ f₂
 letI:Module.Finite k V:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hv
 refine⟨K,V,N,hn,hK,hJ,hN,htV,?_⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 exact sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs hv
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (hv hP)))) ht h₁

end
end Aster71.Bevel
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:Labels k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax
variable{F H R:Form k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:Labels k →ₗ[k] Labels k}
 {χ:Vault}{ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem jet_weighted_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hsplit:D.Splits)(hq:D.natDegree<2130706433)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   ∃t≤w,∃y∈fleet E (project k φ) (Banner.layer V H l a w (131071+D.natDegree) N (bdr t)),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
 obtain⟨K,V,N,hn,hK,hJ,hN,htV,hv,h₁⟩:=jet_archive hh hD hsplit hq hh' hf hc bal hM A f₀ f₁ f₂
 letI:Module.Finite k V:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hv
 refine⟨K,V,N,hn,hK,hJ,hN,htV,?_⟩
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hS]
  exact⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 exact sieveC (project_faithful hφ hh) hz₀ hp₀ (Or.inl hS) hv
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_slope (palette_mono le_rfl stock_le (hv hP)) hL hω) ht h₁

end Aster71.SlopeTrim
end
