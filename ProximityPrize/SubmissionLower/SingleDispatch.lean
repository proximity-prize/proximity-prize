import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.JetFund
import ProximityPrize.SubmissionLower.SevenApex
import ProximityPrize.SubmissionLower.SevenBudget
import ProximityPrize.SubmissionLower.UpperSevenRates
import ProximityPrize.SubmissionLower.SevenPermit
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.TwinJetWindows
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.JetPrice
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Guard107
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace Aster71
def Vault.sevenWork(M j:ℕ):=if 100≤M then M%100-j else Vault.work M j
def Vault.sevenPaid{ι:Type} [Fintype ι](v:Vault)(μ:ι→ℕ):=
 262144*v.refund≤v.wage*∑i,Vault.sevenWork v.order (μ i)
end Aster71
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
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure SevenSlide(χ:Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀

 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 localFee:∀j≤b+u, ∃U,L₀≤U ∧
  bill a w z q₀ U (payAt m e ξ j)+χ.wage*Vault.sevenWork χ.order j≤δ+χ.refund +
   bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (payAt m e ξ j-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_seven[CharP k 2130706433](h:SevenSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:χ.sevenPaid μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 have fee:=h.localFee
 choose U hu hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
 let T (i:ι):=Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   χ.wage*Vault.sevenWork χ.order (μ i)≤δ+χ.refund:=by
  have hv:=payAt_le h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=h.high
  have hcut:stock k a w z q₀ L₀ d n≤frame k a w z q₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hu i)⟩
  have hh':=modTest_boundC (H:=H) hh
   h.size h.width h.cap h.joint (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i≤u by omega)
   (stock k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold Vault.sevenPaid at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end
section
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_seven(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:SevenSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.sevenPaid μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_seven hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i=>payAt m e ξ (μ i))
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure SevenPlan(χ:Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:SevenSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable[Fintype ι][CharP k 2130706433]

theorem seven_full_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.sevenPaid μ)
  (hφ:principal φ (toE H))
  (hM:SevenPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_seven hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩

end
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
theorem seven_weighted_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.sevenPaid μ)
  (hφ:principal φ (toE H))
  (hM:SevenPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
 have h₁:=archive_seven hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hS]
  exact⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) hz₀ hp₀ (Or.inl hS) store_le
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def grantScalarSeven(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1059-h)*Z₀⟩

theorem grantScalarSeven_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.sevenWork M (μ i))+Vault.level M L+α*(1059-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantScalarSeven M B C Z₀ h).sevenPaid μ:=by
 dsimp only[Vault.sevenPaid,grantScalarSeven]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.sevenWork M (μ i))+α*(1059-h) by omega)
 have hh:=Nat.mul_le_mul_right (1059-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

def sevenVaultCheck(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 hotTest (a-b) (w-u) (z-t) (p-r) m &&
 Tests.check (fun j=>
  let θ:=payAt m e 0 j
  let U:=a+w-trimAt b u a w z p 0 t r 0 g y θ j
  decide (a+w-y≤U∧B*Vault.sevenWork M j≤δ+C) &&
  feeAt b u a w z p t r U (b+g) θ j (δ+C-B*Vault.sevenWork M j)) (b+u+1)

theorem sevenVaultCheck_sound(h₀:sevenVaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  SevenSlide (grantScalarSeven M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1059-h)*Z₀) L h:=by
 simp only[sevenVaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantScalarSeven]
 omega
end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
theorem sevenHeightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1059):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

/-- The left endpoint moves with the minimum available height N. -/
theorem sevenTiltLine(hn:N≤h)(hh:h≤1059)(hline:OnLine p q N h 1059)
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

theorem sevenChanging(hn:N≤h)(hs:allowed (131071+N) j m e)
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
 have hx:=sevenHeightDown hs hn (hh₀.trans hr) hh
 have hy:=sevenHeightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (sevenTiltLine hn hh hq hi) hq hx₀
  (sevenHeightDown hs le_rfl hleft (hn.trans hh)) hx
  (sevenHeightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (sevenHeightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (sevenHeightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (sevenHeightDown hs hn hr hh) hy hA hB

end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
abbrev SevenRule:=ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool

/-- In a special order the final two digits store the pointwise threshold,
    the next three store the height correction, and the next four store the
    slope in hundredths. The leading digits give the base credit. -/
def Window.ceiling7(x:Window):=x.order/1000000000
def Window.rate7(x:Window):=(x.order/100000)%10000
def Window.depth7(x:Window):=(x.order/100)%1000
def Window.quote7(x:Window)(b:ℕ):=
 (100*x.ceiling7+x.rate7*132130*b-x.rate7*x.upper)/100

def Window.sevenGuard(x:Window)(pass:SevenRule)(T:Stipend)(b u g a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132130*b≤ i)∧max i (132130*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  (if 100≤x.order then
   u=7∧b≤17∧pass b g (x.order%100) x.ceiling7 x.rate7 100 x.depth7=true ∧
   262144*x.rebate≤x.wage*x.quote7 b∧x.wage*x.depth7≤262144*x.decay
  else
   262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
   x.wage*T.depthAt x.order≤262144*x.decay))

def Window.sevenFund(x:Window)(h:ℕ):=
 grantScalarSeven x.order x.wage x.rebate x.decay h
def Window.sevenBound(x:Window)(h:ℕ):=x.charge+(1059-h)*x.decay
variable{pass:SevenRule}

theorem Window.sevenLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.sevenGuard pass T b u g a d=true)(hl:L≤x.upper)(ht:T.jetMet L h μ)
  (hx':u=7→ b≤17→pass b g (x.order%100) x.ceiling7 x.rate7 100 x.depth7=true →
   100*x.ceiling7+x.rate7*132130*b≤100*(∑i,(x.order%100-μ i))+
    x.rate7*L+100*x.depth7*(1059-h)):
  (x.sevenFund h).sevenPaid μ:=by
 simp only[sevenGuard,decide_eq_true_eq] at hx
 have hc:=hx.2.2.2.2
 by_cases hm:100≤x.order
 · rw[if_pos hm] at hc
   obtain⟨hu,hb,hallow,hc,hz⟩:=hc
   have hr:=hx' hu hb hallow
   have hq:x.quote7 b≤(∑i,(x.order%100-μ i))+x.depth7*(1059-h):=by
    have:=Nat.mul_le_mul_left x.rate7 hl
    rw[Nat.mul_assoc 100 x.depth7] at hr
    unfold quote7
    omega
   dsimp only[sevenFund,grantScalarSeven,Vault.sevenPaid]
   simp only[Vault.sevenWork,if_pos hm]
   have he:=Nat.mul_le_mul_left x.wage hq
   have hh:=Nat.mul_le_mul_right (1059-h) hz
   rw[mul_add,←mul_assoc] at he
   rw[mul_assoc 262144,mul_comm x.decay] at hh
   rw[Nat.mul_sub]
   omega
 rw[if_neg hm] at hc
 refine grantScalarSeven_paid (M:=x.order) (L:=L) (J:=x.upper) ?_ hl hc.1 hc.2
 simp only[Vault.sevenWork,if_neg hm]
 exact ht x.order

def Window.sevenBasic(x:Window)(pass:SevenRule)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.sevenGuard pass T b u g a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.sevenBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132130*b)) 1059 &&
 edge (x.sevenBound 981) c x.upper 981 && edge x.charge c x.upper 1059 &&
 sevenVaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.sevenBasic_sound{x:Window}
  (hx:x.sevenBasic pass T b u g a w z p t r l d c=true)
  (hn:981≤h)(hh:h≤1059)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.sevenGuard pass T b u g a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  SevenPlan (x.sevenFund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.sevenBound h) c:=by
 simp only[sevenBasic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[sevenGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+981)*b∨132130*b≤x.lower:=by omega
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.sevenHeightDown ha hn hr hh,sevenVaultCheck_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.sevenChanging (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩


end Aster71.Bevel
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact
section
open MvPolynomial Finset Raw
open Aster71.Bevel
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
namespace Triple
namespace UpperSeven
open LineEight

variable{k:Type} [Field k]{b d h v l t M G n a:ℕ}{H:Form k}{x:Shape}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

namespace Summit

/-- A maximal slope term leaves only coefficients in the X variable after cutting. -/
theorem flat[CharP k 2130706433](hx:Finsupp.weight slope x=topSlope H):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hs:Finsupp.weight slope (y+x)≤topSlope H:=
  Finset.le_sup (f:=Finsupp.weight slope) h
 rw[map_add,hx] at hs
 omega

def check(b v M G d:ℕ):Bool:=
 decide (14≤b∧b≤17∧5≤v∧M≤b) &&
 ((List.range 8).all fun l=>decide (l<v) ||
  ((List.range (d+1)).any fun c=>
   ((List.range (b+1)).all fun m=>
    decide (G+c*132162*b ≤
     262144*(M-m+c*Seven.apexDue (b+v-2*l) m)+c*132162*(b+v-l)))))

structure Paid(b v M G d:ℕ):Prop where
 first:14≤b
 last:b≤17
 gap:5≤v
 cap:M≤b
 cost:∀l,v≤l→l≤7→ ∃c,c≤d∧ ∀m,m≤b →
  G+c*132162*b≤262144*(M-m+c*Seven.apexDue (b+v-2*l) m)+c*132162*(b+v-l)

theorem tested(hc:check b v M G d=true):Paid b v M G d:=by
 simp only[check,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
  List.any_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨hb,ht,hv,hm⟩,hc⟩:=hc
 refine⟨hb,ht,hv,hm,?_⟩
 intro l hl hr
 obtain⟨c,hd,hc⟩:=(hc l (by omega)).resolve_left (by omega)
 exact⟨c,by omega,fun m hm=>hc m (by omega)⟩

theorem account(rate:Paid b v M G d)(size:Fintype.card ι=262144)
  (hh:h≤1091)(hl:v≤l)(hl':l≤7)
  (ht:t+l=b+v)(ha:a+l=t)(ht':t≤b)(floor:(131071+h)*b≤n)
  (budget:(∑i,Seven.apexDue a (min b (μ i)))+t*(131071+h)≤n):
  G+d*132162*b≤(∑i,(M-μ i))+d*n+d*b*(1091-h):=by
 obtain⟨c,hc,hz⟩:=rate.cost l hl hl'
 let z:=fun i=>Seven.apexDue a (min b (μ i))
 have each (i:ι):G+c*132162*b ≤
   262144*(M-μ i+c*z i)+c*132162*t:=by
  have hx:=hz (min b (μ i)) (min_le_left ..)
  have hu:=rate.cap
  rwa[show b+v-l=t by omega,show b+v-2*l=a by omega,
   show M-min b (μ i)=M-μ i by omega] at hx
 have hs:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) fun i _=>each i
 rw[sum_const,sum_add_distrib, ←mul_sum,sum_const,card_univ,size,
   smul_eq_mul,smul_eq_mul, ←Nat.mul_add] at hs
 have hi:=Nat.le_of_mul_le_mul_left hs (by decide:0<262144)
 rw[sum_add_distrib, ←mul_sum] at hi
 let total:=n+(1091-h)*b
 have hx:131071+h+(1091-h)=132162:=by omega
 have hd: ∑i,z i+132162*t≤total:=by
  rw[←hx,add_mul,mul_comm (131071+h) t,←add_assoc]
  exact Nat.add_le_add budget (Nat.mul_le_mul_left _ ht')
 have hb:132162*b≤total:=by
  rw[←hx,add_mul]
  exact Nat.add_le_add_right floor _
 have cost:G+c*(132162*b)≤(∑i,(M-μ i))+c*total:=by
  apply le_trans (b:=(∑i,(M-μ i))+c*((∑i,z i)+132162*t))
  · simpa only[mul_assoc,mul_add,add_assoc] using hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_left c hd) _
 have step:=Nat.add_le_add cost (Nat.mul_le_mul_left (d-c) hb)
 calc
  G+d*132162*b=G+c*(132162*b)+(d-c)*(132162*b):=by
   rw[add_assoc G,←add_mul,Nat.add_sub_of_le hc,mul_assoc]
  _≤(∑i,(M-μ i))+c*total+(d-c)*total:=step
  _=(∑i,(M-μ i))+d*n+d*b*(1091-h):=by
   rw[add_assoc (∑i,(M-μ i)),←add_mul,Nat.add_sub_of_le hc]
   unfold total
   ring

theorem paid14_5_11_4:Paid 14 5 11 519928 4:=tested Kq
theorem paid14_5_12_2:Paid 14 5 12 522108 2:=tested Kq
theorem paid14_5_12_4:Paid 14 5 12 782072 4:=tested Kq
theorem paid14_6_11_2:Paid 14 6 11 522108 2:=tested Kq
theorem paid14_6_11_4:Paid 14 6 11 782072 4:=tested Kq
theorem paid14_6_14_2:Paid 14 6 14 1048576 2:=tested Kq
theorem paid14_6_14_3:Paid 14 6 14 1310720 3:=tested Kq
theorem paid14_6_14_4:Paid 14 6 14 1568504 4:=tested Kq
theorem paid14_7_11_4:Paid 14 7 11 1048576 4:=tested Kq
theorem paid14_7_12_2:Paid 14 7 12 786432 2:=tested Kq
theorem paid14_7_12_4:Paid 14 7 12 1310720 4:=tested Kq
theorem paid15_5_12_4:Paid 15 5 12 519928 4:=tested Kq
theorem paid15_5_14_4:Paid 15 5 14 1044216 4:=tested Kq
theorem paid15_5_15_4:Paid 15 5 15 1304180 4:=tested Kq
theorem paid15_6_12_2:Paid 15 6 12 522108 2:=tested Kq
theorem paid15_6_12_4:Paid 15 6 12 782072 4:=tested Kq
theorem paid15_7_12_4:Paid 15 7 12 1048576 4:=tested Kq
theorem paid16_5_13_4:Paid 16 5 13 519928 4:=tested Kq
theorem paid16_5_15_4:Paid 16 5 15 1044216 4:=tested Kq
theorem paid16_5_16_4:Paid 16 5 16 1304180 4:=tested Kq
theorem paid16_6_13_4:Paid 16 6 13 782072 4:=tested Kq
theorem paid16_6_15_4:Paid 16 6 15 1306360 4:=tested Kq
theorem paid16_6_16_4:Paid 16 6 16 1568504 4:=tested Kq
theorem paid16_7_13_4:Paid 16 7 13 1048576 4:=tested Kq
theorem paid16_7_15_4:Paid 16 7 15 1572864 4:=tested Kq
theorem paid17_5_14_4:Paid 17 5 14 519928 4:=tested Kq
theorem paid17_5_17_4:Paid 17 5 17 1304180 4:=tested Kq
theorem paid17_6_14_4:Paid 17 6 14 782072 4:=tested Kq
theorem paid17_7_14_4:Paid 17 7 14 1048576 4:=tested Kq

end Summit

variable[CharP k 2130706433]

theorem summit(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pderiv 2 (pderiv 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (rate:Summit.Paid b v M G d):
  G+d*132162*b≤(∑i,(M-μ i))+d*altitude (131071+h) H+d*b*(1091-h):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (Finsupp.weight slope)
 have hw:Finsupp.weight slope x=topSlope H:=he.symm
 have hsl:=hw.trans hs
 rw[slope_eq] at hsl
 have hd:x.degree≤b:=(le_totalDegree hx).trans_eq hb
 have ho:ord x≤7:=(Finset.le_sup (f:=fun y:Shape=>ord y) hx).trans hu.le
 rw[ord_eq] at ho
 have hn':=cut_ne7 hx (hd.trans rate.last)
 have hc:=cut_cost hn' (131071+h)
 have hflat:=Summit.flat hw
 obtain⟨y,hy⟩:=support_nonempty.mpr hn'
 let val:=fun i=>Seven.apexDue (x 0) (min b (μ i))
 have hr:=g.roots _ val (mem_support_iff.mp hy) (fun i=>
  line_coeff.mp (to_flat_dvd hflat (Seven.apex (pin i) (msg i) hu ht hm hb
   rate.first rate.last rate.gap hs hx hw (hp i).divides)) y)
 have ceil:=Raw.ceiling (131071+h) _ y hy
 have floor:=Raw.altitude_degree (131071+h) hn
 rw[hb] at floor
 exact Summit.account (a:=x 0) (l:=x 1+x 2+x 3) rate g.size hh (by omega) (by omega) hsl
  (by rw[deg_eq];omega) hd floor
  (Nat.add_le_add_right (hr.trans ((Nat.le_add_right _ _).trans ceil)) _ |>.trans hc)

end UpperSeven
end Triple
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace UpperSeven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
open LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

def SignRate(b v M G p q depth:ℕ):Prop:=
 ∀{k ι:Type} [Field k] [Fintype ι] [CharP k 2130706433]
  {pin msg:ι→k}{h l n:ℕ}{μ:ι→ℕ}{P:Polynomial (Polynomial k)},
 4≤l→l≤7→Odd.Samples pin msg (131071+h) 178305→h≤1091→ P≠0 →
  P.natDegree≤ min (b-l) (b+v-2*l) →
  (∀i j,j≤min (b-l) (b+v-2*l)→(Polynomial.X-Polynomial.C (pin i))^(Odd.dues7 l (min b (μ i)) j) ∣
   (Polynomial.taylor (Polynomial.C (msg i)) P).coeff j) →
  Odd.height (131071+h) P+(131071+h)*l≤n→(131071+h)*b≤n →
   q*G+p*132162*b≤q*(∑i,(M-μ i))+p*n+q*depth*(1091-h)

theorem charge{M G p q depth:ℕ}(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hg:SignRate b v M G p q depth):
  q*G+p*132162*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1091-h):=by
 obtain⟨x,hx,ho,hl,hr,hx',he⟩:=Seven.chooseSeven hu ht hm hb hb' hp
 obtain⟨P,hP,hn,hdeg,hc⟩:=Seven.singleLayer (r:=min (b-x.degree) (b+v-2*x.degree)) hu ho (by omega) hx hx' (131071+h)
 have hnH:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 have h₀:=Raw.altitude_degree (131071+h) hnH
 rw[hb] at h₀
 exact hg hl hr g hh hn hdeg (fun i j hj=>mapCut7 hP (by omega) (he i j (by omega))) hc h₀
theorem n4Uc:SignRate 14 0 14 1083616 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ud:SignRate 14 1 14 1083616 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ue:SignRate 14 2 14 1080536 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uf:SignRate 14 3 14 1080536 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ug:SignRate 14 4 14 1079632 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uh:SignRate 15 0 15 1125635 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ui:SignRate 15 1 15 1117158 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_7 g hh hn ht hv hm h₀
   omega
theorem small_15_2_12_160:SignRate 15 2 12 318213 160 100 24:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_7 g hh hn ht hv hm h₀
   omega
theorem n4Uj:SignRate 15 2 12 320533 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_2_12_170:SignRate 15 2 12 326657 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uk:SignRate 15 2 14 844821 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_7 g hh hn ht hv hm h₀
   omega
theorem n4Ul:SignRate 15 2 14 846519 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Um:SignRate 15 2 14 849612 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_7 g hh hn ht hv hm h₀
   omega
theorem n4Un:SignRate 15 2 14 850945 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uo:SignRate 15 2 15 1106965 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_162:SignRate 15 3 12 310058 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_164:SignRate 15 3 12 311353 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_170:SignRate 15 3 12 313991 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Up:SignRate 15 3 14 838279 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uq:SignRate 15 3 14 839405 180 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_7 g hh hn ht hv hm h₀
   omega
theorem n4Ur:SignRate 15 3 14 839799 185 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_7 g hh hn ht hv hm h₀
   omega
theorem n4Us:SignRate 15 4 12 310496 166 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_168:SignRate 15 4 12 313112 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_170:SignRate 15 4 12 313991 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Ut:SignRate 15 4 14 837399 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_7 g hh hn ht hv hm h₀
   omega
theorem n4Uu:SignRate 15 4 14 838279 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uv:SignRate 15 4 14 839162 178 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_7 g hh hn ht hv hm h₀
   omega
theorem n4Uw:SignRate 15 5 12 297109 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_5_12_164:SignRate 15 5 12 300274 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Ux:SignRate 15 5 13 562418 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Uy:SignRate 16 0 16 1161528 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uz:SignRate 16 1 16 1155452 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UA:SignRate 16 2 16 1147274 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UB:SignRate 16 3 16 1140349 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UC:SignRate 16 4 12 83843 174 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_7 g hh hn ht hv hm h₀
   omega
theorem n4UD:SignRate 16 4 13 341522 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UE:SignRate 16 4 13 345579 172 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_7 g hh hn ht hv hm h₀
   omega
theorem n4UF:SignRate 16 4 15 865231 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UG:SignRate 16 4 15 867338 164 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_7 g hh hn ht hv hm h₀
   omega
theorem n4UH:SignRate 16 4 15 869867 172 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_7 g hh hn ht hv hm h₀
   omega
theorem n4UI:SignRate 16 4 16 1127375 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UJ:SignRate 16 4 16 1129482 164 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_7 g hh hn ht hv hm h₀
   omega
theorem n4UK:SignRate 16 5 13 333092 160 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_7 g hh hn ht hv hm h₀
   omega
theorem n4UL:SignRate 16 6 16 1119524 160 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_7 g hh hn ht hv hm h₀
   omega
theorem n4UM:SignRate 17 0 17 1205896 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UN:SignRate 17 1 17 1195731 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UO:SignRate 17 2 17 1188825 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UP:SignRate 17 3 17 1176389 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UQ:SignRate 17 4 17 1170294 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_7 g hh hn ht hv hm h₀
   omega

structure Allow where
 b:ℕ
 v:ℕ
 M:ℕ
 G:ℕ
 p:ℕ
 q:ℕ
 depth:ℕ
deriving DecidableEq

def book:List Allow:=[
 ⟨14,0,14,1083616,200,100,34⟩,
 ⟨14,1,14,1083616,200,100,34⟩,
 ⟨14,2,14,1080536,200,100,34⟩,
 ⟨14,3,14,1080536,200,100,34⟩,
 ⟨14,4,14,1079632,200,100,34⟩,
 ⟨14,5,11,519928,400,100,56⟩,
 ⟨14,5,12,522108,200,100,28⟩,
 ⟨14,5,12,782072,400,100,56⟩,
 ⟨14,6,11,522108,200,100,28⟩,
 ⟨14,6,11,782072,400,100,56⟩,
 ⟨14,6,14,1048576,200,100,28⟩,
 ⟨14,6,14,1310720,300,100,42⟩,
 ⟨14,6,14,1568504,400,100,56⟩,
 ⟨14,7,11,1048576,400,100,56⟩,
 ⟨14,7,12,786432,200,100,28⟩,
 ⟨14,7,12,1310720,400,100,56⟩,
 ⟨15,0,15,1125635,200,100,34⟩,
 ⟨15,1,15,1117158,200,100,34⟩,
 ⟨15,2,12,318213,160,100,24⟩,
 ⟨15,2,12,320533,162,100,25⟩,
 ⟨15,2,12,326657,170,100,26⟩,
 ⟨15,2,14,844821,162,100,25⟩,
 ⟨15,2,14,846519,164,100,25⟩,
 ⟨15,2,14,849612,168,100,26⟩,
 ⟨15,2,14,850945,170,100,26⟩,
 ⟨15,2,15,1106965,162,100,25⟩,
 ⟨15,3,12,310058,162,100,25⟩,
 ⟨15,3,12,311353,164,100,25⟩,
 ⟨15,3,12,313991,170,100,26⟩,
 ⟨15,3,14,838279,170,100,26⟩,
 ⟨15,3,14,839405,180,100,27⟩,
 ⟨15,3,14,839799,185,100,28⟩,
 ⟨15,4,12,310496,166,100,25⟩,
 ⟨15,4,12,313112,168,100,26⟩,
 ⟨15,4,12,313991,170,100,26⟩,
 ⟨15,4,14,837399,168,100,26⟩,
 ⟨15,4,14,838279,170,100,26⟩,
 ⟨15,4,14,839162,178,100,27⟩,
 ⟨15,5,12,297109,162,100,25⟩,
 ⟨15,5,12,300274,164,100,25⟩,
 ⟨15,5,12,519928,400,100,60⟩,
 ⟨15,5,13,562418,164,100,25⟩,
 ⟨15,5,14,1044216,400,100,60⟩,
 ⟨15,5,15,1304180,400,100,60⟩,
 ⟨15,6,12,522108,200,100,30⟩,
 ⟨15,6,12,782072,400,100,60⟩,
 ⟨15,7,12,1048576,400,100,60⟩,
 ⟨16,0,16,1161528,200,100,34⟩,
 ⟨16,1,16,1155452,200,100,34⟩,
 ⟨16,2,16,1147274,200,100,34⟩,
 ⟨16,3,16,1140349,200,100,34⟩,
 ⟨16,4,12,83843,174,100,28⟩,
 ⟨16,4,13,341522,162,100,26⟩,
 ⟨16,4,13,345579,172,100,28⟩,
 ⟨16,4,15,865231,162,100,26⟩,
 ⟨16,4,15,867338,164,100,27⟩,
 ⟨16,4,15,869867,172,100,28⟩,
 ⟨16,4,16,1127375,162,100,26⟩,
 ⟨16,4,16,1129482,164,100,27⟩,
 ⟨16,5,13,333092,160,100,26⟩,
 ⟨16,5,13,519928,400,100,64⟩,
 ⟨16,5,15,1044216,400,100,64⟩,
 ⟨16,5,16,1304180,400,100,64⟩,
 ⟨16,6,13,782072,400,100,64⟩,
 ⟨16,6,15,1306360,400,100,64⟩,
 ⟨16,6,16,1119524,160,100,26⟩,
 ⟨16,6,16,1568504,400,100,64⟩,
 ⟨16,7,13,1048576,400,100,64⟩,
 ⟨16,7,15,1572864,400,100,64⟩,
 ⟨17,0,17,1205896,200,100,34⟩,
 ⟨17,1,17,1195731,200,100,34⟩,
 ⟨17,2,17,1188825,200,100,34⟩,
 ⟨17,3,17,1176389,200,100,34⟩,
 ⟨17,4,17,1170294,200,100,34⟩,
 ⟨17,5,14,519928,400,100,68⟩,
 ⟨17,5,17,1304180,400,100,68⟩,
 ⟨17,6,14,782072,400,100,68⟩,
 ⟨17,7,14,1048576,400,100,68⟩]

theorem direct(u:Allow)(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=u.b)(hs:topSlope H=u.b+u.v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':u.b≤17)
  (hu':u∈book):
  u.q*u.G+u.p*132162*u.b≤u.q*(∑i,(u.M-μ i))+u.p*altitude (131071+h) H+u.q*u.depth*(1091-h):=by
 simp only[book,List.mem_cons,List.not_mem_nil,or_false] at hu'
 rcases hu' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uc
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ud
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ue
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uf
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ug
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uh
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ui
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_160
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uj
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uk
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ul
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Um
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Un
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uo
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_162
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Up
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uq
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ur
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Us
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_168
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ut
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uu
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uv
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uw
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_5_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ux
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_7_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uy
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uz
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UA
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UB
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UC
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UD
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UE
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UF
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UG
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UH
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UI
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UJ
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UK
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_16_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UL
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_16_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_7_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_7_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UM
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UN
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UO
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UP
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UQ
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_5_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_5_17_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_6_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_7_14_4
   omega

def allowed(b v M G p q depth:ℕ):Bool:=decide (Allow.mk b v M G p q depth∈book)

theorem allow_sound{M G p q depth:ℕ}
  (g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hallow:allowed b v M G p q depth=true):
  q*G+p*132162*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1091-h):=
 direct ⟨b,v,M,G,p,q,depth⟩ g hh hu ht hm hb hs hp hb' (of_decide_eq_true hallow)

end UpperSeven
end Triple
end
end Aster71.Contact
end
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
def grantScalarUpper(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩


end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
/-- The left endpoint moves with the minimum available height N. -/
theorem upperSevenTiltLine(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..


end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
def Window.upperQuote7(x:Window)(b:ℕ):=
 (100*x.ceiling7+x.rate7*132162*b-x.rate7*x.upper)/100

def Window.upperSevenGuard(x:Window)(pass:SevenRule)(T:Stipend)(b u g a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+1060))+j+131071*(a-b)≤m*178305 ∧
  (if 100≤x.order then
   u=7∧b≤17∧pass b g (x.order%100) x.ceiling7 x.rate7 100 x.depth7=true ∧
   262144*x.rebate≤x.wage*x.upperQuote7 b∧x.wage*x.depth7≤262144*x.decay
  else
   262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
   x.wage*T.depthAt x.order≤262144*x.decay))

def Window.upperSevenFund(x:Window)(h:ℕ):=
 grantScalarUpper x.order x.wage x.rebate x.decay h
def Window.upperSevenBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay
variable{pass:SevenRule}


def Window.upperSevenBasic(x:Window)(pass:SevenRule)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.upperSevenGuard pass T b u g a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.upperSevenBound 1060) c (max x.lower ((131071+1060)*b)) 1060 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.upperSevenBound 1060) c x.upper 1060 && edge x.charge c x.upper 1091 &&
 sevenVaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate



end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
variable{tailZ tailP tailL:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
end Aster71.Swell
end
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
def Sheet.upperSingleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.upperSingleTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.upperSevenBasic Aster71.Contact.Triple.UpperSeven.allowed (k.tallFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def UpperSingleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.upperSingleCheck k g x=true

def upperSingleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.upperSingleCheck k g x && upperSingleScan k g (x.upper+1) j rest


theorem UpperSingleCovered.join(ha:UpperSingleCovered k g i j)(hb:UpperSingleCovered k g j l):UpperSingleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
theorem JetTrace.upperSevenFurther(τ:JetTrace ρ fam D S)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
end
end Aster71.Swell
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
def Sheet.doubleTest(s:Sheet)(k:Info):=
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.upperSingleQuadPage k (Affine.lane k.lane) s.fast &&
 s.quadPrice k s.fast 5 6 &&
 (if k.r=3 then s.quadPrice k s.fast 5 7 else true)

def Sheet.doubleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.doubleTest k && decide (k.u=7∧s.cut=0) &&
 x.doubleQuad (k.tallFund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c

def DoubleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.doubleCheck k g x=true

def doubleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.doubleCheck k g x && doubleScan k g (x.upper+1) j rest


theorem DoubleCovered.join(ha:DoubleCovered k g i j)(hb:DoubleCovered k g j l):DoubleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
def SinglyRuled(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):Prop:=
 ∀(L:Type) [Field L] [Algebra E L] (φ:MvPolynomial Coord E →ₐ[E] L),
  Banner.principal φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) →
  Fractions φ.toRingHom →
  ∃(table:MidConcrete k fam (fieldJet E ρ fam)) (η:Derivation ℤ L L),
   Follows φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) table.d η ∧
   ¬ Plane.Multiplicity φ η 2

end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
def Widespread(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):Prop:=
 ∀(L:Type) [Field L] [Algebra E L] (φ:MvPolynomial Coord E →ₐ[E] L),
  Banner.principal φ (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) →
  Fractions φ.toRingHom →

  ∃(table:MidConcrete k fam (fieldJet E ρ fam)) (h:Polynomial L) (a w l n c:ℕ),
   h≠0∧h∈Banner.roof φ l a w (n+1)∧w≤a∧a≤l∧l<18000000 ∧
   H.totalDegree*a<2130706433∧n≤w∧Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)*n<12*(c+1)∧l/180≤c∧a≤38*(l/180+1)∧(H.totalDegree=18→a≤37*(l/180+1))∧w≤15*(l/180+1) ∧
   BadLedger φ table.d (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) (fieldJet E ρ fam) (Raw.hits fam (fieldJet E ρ fam) H)
    (fun z=>lifted E (ρ z)) h c

open Gauge Pool

theorem BadLedger.fail{d₀:Derivation ℤ E E}{P:MvPolynomial Coord E}{I₀:Finset K}
  {j₀:K→ Coord→E}{ζ:K→E}{a:ℕ}
  (hb:BadLedger φ d₀ P j₀ I₀ ζ y a):
  ∃η:Derivation ℤ Φ Φ,Follows φ P d₀ η∧ ¬ Guarded E η y a:=by
 obtain⟨η,μ,v,B,hη,_,hm,_,hbad⟩:=hb
 obtain⟨z,hz⟩:=Finset.card_pos.mp (Nat.lt_trans (by decide) hm)
 obtain⟨f,hf,h₁,h₂,h₃,_⟩:=(hbad z hz).2
 exact⟨η,hη,fun H=>h₃ (H f hf h₁ h₂)⟩

theorem Widespread.singlyRuled(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H):
  SinglyRuled ρ fam E H:=by
 intro L hL hAL φ hφ hf
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 obtain⟨table,h,a,w,l,n,c,h₀,hr,_,_,_,ha,_,hu,_,_,_,_,hb⟩:=hw L φ hφ hf
 obtain⟨η,hη,hbad⟩:=hb.fail
 refine⟨table,η,hη,fun hm=>hbad ?_⟩
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hsmall:(toE H).totalDegree<2130706433:=
  hh.full.degree.le.trans_lt (hh.full.small.trans_lt (by decide))
 rw[←hh.full.degree] at ha
 exact Plane.guarded hφ hf hsep hη hsmall ha hm hu h₀ hr

end Aster71.Swell
end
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
namespace Aster71.Swell.SingleAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{θ x y z x' y' z' R R':ℚ}


def cutTest(c m n t x y z r:ℕ):=
 decide (1059*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/1059):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:1059*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]

structure Offer(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:1059*k<y
 cap:y≤1059*l
 gain:Cut (Affine.fuel σ b u) (1059*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (1059*Affine.both σ b u a w l*47234) y (y-1059*k) y (y/1059)
 bend:Cut (Affine.fuel σ b u) (1059*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (1059*Affine.both σ b u a w l*hazard u) y (y-1059*k) e (y/1059)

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
 have hY:blend θ (y/1059) (y'/1059)=blend θ y y'/1059:=by unfold blend;ring
 have hD:blend θ (y-1059*x) (y'-1059*x')=blend θ y y'-1059*blend θ x x':=by unfold blend;ring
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

end Aster71.Swell.SingleAffine
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.SingleAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}

variable{μ τ κ y:ℚ}

def nodeTest(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (1059*k<y∧y≤1059*l) &&
  cutTest (Affine.fuel σ b u) (1059*(m+n)) n (1059*m*47234) y (y-1059*k) y y &&
  cutTest (Affine.fuel σ b u) (1059*(m+n)) n (1059*m*hazard u) y (y-1059*k) e y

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
  (hc:Cut c (1059*(m+n)) n (1059*m*47234) y (y-1059*k) y (y/1059))
  (hd:Cut c (1059*(m+n)) n (1059*m*t) y (y-1059*k) e (y/1059)):
  Affine.Slash c m n k (1059/max 47234 ((t:ℚ)*y/e)) (y/1059):=by
 unfold Cut at hc hd
 have hpay:(((1059*(m+n):ℕ):ℚ))/(y*(y/1059))=((m:ℚ)+n)/((y/1059)*(y/1059)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Affine.Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/1059-k=(y-1059*k)/1059:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-1059*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-1059*k=0
   · simp[hz]
   · push_cast
     field_simp

theorem Offer.slope(he:0<e)(h:Offer σ b u a w l e k y):
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧1059=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.Slash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,1059/κ,y/1059,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]

end Aster71.Swell.SingleAffine
end
end

noncomputable section
namespace Aster71.Swell.SingleAffine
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

end Aster71.Swell.SingleAffine
end
end TiltOffer

section TiltTurn
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.SingleAffine
variable{σ:Affine.Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}

-- Split the discrete collision charge into two convex terms.
def Turn(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*1059*t/((38*y+78*1059*x)*z)+(1059/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Turn c m n t x y z R)(h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*1059*x) (38*y'+78*1059*x') =
   38*blend θ y y'+78*1059*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*1059*x by positivity)
  (show 0<38*y'+78*1059*x' by positivity) hz hz' (show(0:ℚ)≤20*1059*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(1059/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound(hi:0< i)(he:0<e)(hj:1059*i<j)
  (h:cutTest c (1059*(m+n)) n (39*1059*t*j) j (j-1059*i) ((38*j+40*1059*i)*e) j=true):
  Turn c m n t i (j-1059*i) e (j/1059):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*1059*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(1059:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((1059:ℚ)*(m+n))/(j*(j/1059))=((m:ℚ)+n)/((j/1059)*(j/1059)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-1059*i)+78*1059*i=38*j+40*1059*i by ring]
 field_simp
<;>ring

structure OfferF(σ:Affine.Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:1059*k<y
 cap:y≤1059*l
 gain:Cut (Affine.fuel σ b u) (1059*(Affine.both σ b u a w l+Affine.drift σ b u l)) (Affine.drift σ b u l)
  (39*1059*Affine.both σ b u a w l*47234) y (y-1059*k) (38*y+40*1059*k) (y/1059)
 bend:Turn (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l)
  (Affine.both σ b u a w l*hazard u) k (y-1059*k) e (y/1059)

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
 have hY:blend θ (y/1059) (y'/1059)=blend θ y y'/1059:=by unfold blend;ring
 have hD:blend θ (y-1059*x) (y'-1059*x')=blend θ y y'-1059*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*1059*x) (38*y'+40*1059*x')=
     38*blend θ y y'+40*1059*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*1059*x by positivity) (show 0<38*y'+40*1059*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr


def nodeTestF(σ:Affine.Scheme)(b u a w l e k y:ℕ):=
 let m:=Affine.both σ b u a w l
 let n:=Affine.drift σ b u l
 decide (0<k∧1059*k<y∧y≤1059*l) &&
  cutTest (Affine.fuel σ b u) (1059*(m+n)) n (39*1059*m*47234) y (y-1059*k) (38*y+40*1059*k) y &&
  cutTest (Affine.fuel σ b u) (1059*(m+n)) n (39*1059*(m*hazard u)*y) y (y-1059*k) ((38*y+40*1059*k)*e) y

theorem node_soundF(he:0<e)(h:nodeTestF σ b u a w l e k j=true):
  OfferF σ b u a w l e k j:=by
 simp only[nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*1059*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

theorem slashF (hk:(0:ℚ)<k) (hp:1059*k<y) (he:0<e)
  (hc:Cut c (1059*(m+n)) n (39*1059*m*47234) y (y-1059*k) (38*y+40*1059*k) (y/1059))
  (hd:Turn c m n (m*t) (k:ℚ) (y-1059*k) e (y/1059)) :
  Affine.AuctionSlash c m n k (1059/max 47234 ((t:ℚ)*y/e)) (y/1059):=by
 unfold Cut at hc
 have hpay:(((1059*(m+n):ℕ):ℚ))/(y*(y/1059))=((m:ℚ)+n)/((y/1059)*(y/1059)):=by
  push_cast
  ring
 rw [hpay] at hc
 unfold Turn at hd
 unfold Affine.AuctionSlash
 have hh:0<y:=by linarith
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/1059-k=(y-1059*k)/1059:=by ring
 have hsmall:(1059:ℚ)/max 47234 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47234:ℚ)≤ max 47234 ((t:ℚ)*y/e):=le_max_left ..
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only [hm]
 rw [show (38:ℚ)*(y-1059*k)+78*1059*k=38*y+40*1059*k by ring] at hd
 have ht:(k:ℚ)<y/1059:=by linarith only [hp]
 have hh':=Gauge.singleWidth_le hsmall ht.le
 have hw:0<Gauge.singleWidth (y/1059) k:=by unfold Gauge.singleWidth; positivity
 have hc':((m:ℚ)+n)/((y/1059)*(y/1059))+n/(y/1059)+
   m/((1059/max 47234 ((t:ℚ)*y/e))*Gauge.singleWidth (y/1059) k*(y/1059-k))<c:=by
  rw [Gauge.singleWidth,hR,max_def]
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
  ∃κ μ τ:ℚ,47234≤κ∧0<μ∧k<τ∧τ≤l∧1059=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Affine.AuctionSlash (Affine.fuel σ b u) (Affine.both σ b u a w l) (Affine.drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47234 ((hazard u:ℚ)*y/e)
 have hk:47234≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,1059/κ,y/1059,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]


end Aster71.Swell.SingleAffine
end

noncomputable section
namespace Aster71.Swell.SingleAffine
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

end Aster71.Swell.SingleAffine
end
end TiltTurn

noncomputable section
namespace Aster71.Swell.SingleAffine
open Finset Banner
open scoped Classical
section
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

end
section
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

def pageMix(σ:Affine.Scheme)(b u a w l e i x:ℕ)(xs:List Node):=
 decide (floorCash u≤Affine.fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix σ b u a w l e i x xs

theorem page_basic(h:pageMix σ b u a w l e i x xs=true):
  Affine.Basics σ b u a w l e∧chainMix σ b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end
end Aster71.Swell.SingleAffine
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Step14
open Swell Finset Bevel
open scoped Classical
set_option maxHeartbeats 3200000
def Sheet.singleQuadPage(s:Sheet)(k:Info)(σ:Affine.Scheme)(n:Nodes):=
 SingleAffine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.singleQuadBase(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let z:=s.z
 let p:=s.p
 let R:=s.R
 decide (FourthMotion.zone a w z p R∧FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
 s.quadVisit k g s.fast 6 6 &&
 (if k.u=7∧k.r=3 then s.quadVisit k g s.fast 6 7 else true) &&
 (if k.quick then
  s.singleQuadPage k (k.prefix g true false) s.fast && s.singleQuadPage k (k.prefix g true true) s.fast &&
  s.singleQuadPage k (k.prefix g false false) s.slow && s.quadVisit k g s.slow 5 6
  else s.singleQuadPage k (Affine.lane k.lane) s.fast)

def Sheet.singleQuadSeven(s:Sheet)(k:Info):=
 decide (k.u=7∧k.r=3∧9≤k.b∧k.b≤17) &&
 decide (FourthMotion.zone s.a s.w s.z s.p s.R ∧
  FourthMotion.zone (s.a-k.b) (s.w-k.u) (s.z-2) (s.p-k.r) (s.R-4)) &&
 s.singleQuadPage k (Affine.lane k.lane) s.fast &&
 s.singleQuadPage k (k.seven true) s.slow &&
 s.singleQuadPage k (k.seven false) s.fast &&
 s.quadPrice k s.fast 6 6 &&
 s.quadPrice k s.fast 5 7 &&
 s.quadPrice k s.slow 6 7

def Sheet.singleQuad(s:Sheet)(k:Info)(g:ℕ):=
 if k.u=7∧0<s.slow.origin then s.singleQuadSeven k else s.singleQuadBase k g

def Sheet.singleLinearPage(s:Sheet)(k:Info):=
 SingleAffine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.singleLine(s:Sheet)(k:Info)(g:ℕ):=
 decide (k.u=6∧k.b≤s.a∧6≤s.w∧g≤6) && s.singleLinearPage k &&
  if s.cut=0 then s.bare k else s.paired k g

def Sheet.singleSimple(s:Sheet)(k:Info)(g:ℕ):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 SingleAffine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 if k.u=5∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-5≤ s.a-k.b-(s.w-5) ∧
   2*(s.cut+g-5)≤ s.w-5∧5≤ s.cut+g) &&
  s.fast.test (SlopeTrim.FiveOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 5 s.c
 else if k.u=7∧0<s.cut then
  decide (s.cut≤ s.a-s.w∧2*s.cut≤ s.w∧s.cut+g-7≤ s.a-k.b-(s.w-7) ∧
   2*(s.cut+g-7)≤ s.w-7∧7≤ s.cut+g) &&
  s.fast.test (SlopeTrim.TailOrder.plan s.a s.w k.b s.cut g) s.w
   (simpleIndex k.lane k.b k.u) 6 s.c
 else
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 3) s.w (simpleIndex k.lane k.b k.u) 3 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 4) s.w (simpleIndex k.lane k.b k.u) 4 s.c &&
  s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w (simpleIndex k.lane k.b k.u) 5 s.c &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w (simpleIndex k.lane k.b k.u) 6 s.c else true)

def Sheet.singleTest(s:Sheet)(k:Info)(g:ℕ):=
 if k.family=2 then s.singleQuad k g else if k.family=1 then s.singleLine k g else s.singleSimple k g

end Aster71.Step14
end
set_option maxHeartbeats 2600000

namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.singleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.singleTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.sevenBasic Aster71.Contact.Triple.Seven.allowed (k.jetFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def SingleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.singleCheck k g x=true

def singleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.singleCheck k g x && singleScan k g (x.upper+1) j rest

theorem singleScanned{xs:List (Sheet×Window)}(hx:singleScan k g i j xs=true):
  SingleCovered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[singleScan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[singleScan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)

theorem SingleCovered.join(ha:SingleCovered k g i j)(hb:SingleCovered k g j l):SingleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

theorem Sheet.singleTerms(hc:s.singleCheck k g x=true):
  s.singleTest k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (x.sevenBasic Aster71.Contact.Triple.Seven.allowed (k.jetFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[singleCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def SingleAffine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (SingleAffine.Offer (Affine.lane χ) b u a w l e k y∨SingleAffine.OfferF (Affine.lane χ) b u a w l e k y)

def SingleAffine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (SingleAffine.Offer (Affine.lane χ) b u a 0 l e k y∨SingleAffine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem SingleAffine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:SingleAffine.lineChain χ b u a w l e 0 i xs=true):
  SingleAffine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=SingleAffine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)





theorem rejectSSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:SingleAffine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆




end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell.SingleAffine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Affine.Scheme}
open Plane
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem rejectWide{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (page:Affine.Basics σ b u₁ a w l e)(hRule:r₂=2∨r₂=3)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:Affine.budget σ b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Affine.Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (page:Affine.Basics σ b u₁ a w l e)
  (hs:Mixed σ b u₁ a w l e u₁ n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (Affine.selectSeven hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (Affine.auctionSelectSevenF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hW h₇ page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell.SingleAffine
end
noncomputable section
namespace Aster71.Swell
section
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
variable{tailZ tailP tailL:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
theorem selectSTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr


theorem selectSFTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=mid_steadyRegular hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr


theorem rejectSTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:SingleAffine.SimpleOffer χ b u₁ z₀ l e 6 n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000
theorem JetTrace.sevenFurther(τ:JetTrace ρ fam D S)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000
theorem n4Ty(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:mid_cost 250219999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSpare14 hb ht))

theorem JetTraceCore.n4Ts{gap p:ℕ}(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hnomix:Raw.index H=7→pderiv 2 (pderiv 3 (toE H))=0)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.singleCheck (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.singleTerms hc
 let f:=data14 H r 0 gap p
 change sheet.singleSimple f j=true at htest
 rw[Aster71.Step14.Sheet.singleSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.sevenBasic Aster71.Contact.Triple.Seven.allowed (f.jetFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.sevenBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.sevenLicensed hguard hr hdue (by
  intro h7 hb7 hal
  have hmix':=hnomix h7
  rw[pderiv_map,pderiv_map] at hmix'
  have hm₀:pderiv 2 (pderiv 3 H)=0:=by
   by_contra hne
   exact(base_ne (E:=E) hne) hmix'
  exact Aster71.Contact.Triple.Seven.allow_sound τ.oddSamples τ.tight h7 ht hm₀ rfl hs hμ hb7 hal)
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:mid_cost 250219999999999998<(hits fam jets H).card:=by
    have h:mid_cost (Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H))<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact n4Ty g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.seven_weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (SingleAffine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 by_cases hcut7:f.u=7∧0<sheet.cut
 · rw[if_pos hcut7,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=7:=hcut7.1
   have htail:weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)=3:=
    SlopeTrim.TailOrder.width ((base_index _).trans hi) hh.full.derivative (hnomix hi) ht'
   have hZ:Clipped.endWeight (toE H)≤7:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤7:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=7:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw7:7≤ sheet.w:=hi.ge.trans hu
   have hw7':sheet.w-7≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.TailOrder.direct hw₁ hy₂ hY₂ hw7' hy₃ hY₃ hw7 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS htail
   have charge:=Nodes.bound hand (by decide:0<6) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     SlopeTrim.TailOrder.scale (weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) 6 t≤ sheet.c:=by
    unfold A
    rw[hz,hp,htail]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.seven_weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.TailOrder.ord_bound
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) 6)
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hqu:6≤Raw.index H:=by omega
   exact rejectSTailSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hroof htail page (SingleAffine.simpleOffer he hqu hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
 rw[if_neg hcut7] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.seven_full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact rejectSSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (SingleAffine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end
end
end Aster71.Swell
end
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive PlainSingleReady14(b u g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.SingleCovered ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.SingleCovered ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:Aster71.Step14.SingleCovered ⟨b,u,3,0,2,0⟩ g i j)
 | spare (hu:u=7) (hl:14≤b) (hr:b≤15)
   (h₁:Aster71.Step14.SingleCovered ⟨b,u,3,0,1,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→ Aster71.Step14.SingleCovered ⟨b,u,3,0,0,d⟩ g i j)

theorem JetTraceCore.n4Oj(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hnomix:Raw.index H=7→pderiv 2 (pderiv 3 (toE H))=0)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:PlainSingleReady14 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:MidMeans ρ fam E H (data14 H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
   (cv:Aster71.Step14.SingleCovered (data14 H 3 0 gap p) v i j):False:=by
  obtain⟨sheet,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.n4Ts g hh hd hgate hcase ht hnomix hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (MidMeans.standard hh rfl) (Or.inl rfl) (by omega) cv
 | spare hu hb ht₀ h₁=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact n4Ty g hh hu hb ht₀ hv ht (hnomix hu)
 | pair h₁ h₂=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=topSlope H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':Contact.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>Contact.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[slope_eq] at ht'
   rw[Contact.ord_eq] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (MidMeans.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end Aster71.Swell
end
end
