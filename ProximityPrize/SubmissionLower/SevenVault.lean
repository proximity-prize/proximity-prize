import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.JetFund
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
