import ProximityPrize.SubmissionLower.DoubleMomentPoles
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC(hF:F∈cell k a w z q₀):LC F∈shelf k 0 a w z q₀:=by
 refine in_shelf.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _
theorem rack_xC(hP:P∈shelf k l a w z q₀):P*LV∈shelf k (l+1) a w z q₀:=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i
theorem rack_lineC(hP:P∈shelf k l a w z q₀)(A B:Polynomial k):
  P*line A B∈shelf k (l+1) a w z q₀:=by
 have h₁:=shelf_const A (rack_xC hP)
 have h₂:=shelf_const B hP
 rw[Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:shelf k l a w z q₀≤ shelf k (l+1) a w z q₀:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)
theorem rack_line_powC(hP:P∈shelf k l a w z q₀)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈shelf k (l+i) a w z q₀:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_lineC ih A B
theorem polar_rackC(hP:P∈shelf k l a w z q₀)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈shelf k l a w z q₀:=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx
theorem stable_axis(A:Axis k)(P:Labels k)(hp:P∈shelf k l a w z q₀):
  A.swap l P∈shelf k l a w z q₀:=
 polar_rackC hp _ _ _ _
theorem linear_lowerC(a w z q₀ d n:ℕ):
  n*count a w z q₀≤Hinge.space a w z q₀ d n+d*degree a w z q₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega
theorem linear_exactC(hn:d*a≤n)(w z q₀:ℕ):
  n*count a w z q₀=Hinge.space a w z q₀ d n+d*degree a w z q₀:=by
 rw[count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Hinge.inside.mp hx).1).trans hn)).symm
theorem stretchC(hh:H∈cell k c u 2 r₀)(hc:c≤a)(hu:u≤w)(hz:2≤z)(hr:r₀≤q₀)
  (hP:P∈shelf k l (a-c) (w-u) (z-2) (q₀-r₀)):LC H*P∈shelf k l a w z q₀:=by
 have hx:=shelf_product hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx
def store(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w z q₀ r₀ d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π
theorem in_store:P∈store pin msg μ H D π l a w z q₀ r₀ d n↔
  P∈Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
   ∃S∈shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S∈atPole D a:=by
 unfold store
 exact in_curtail (M:=Labels k) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
  (LinearMap.mulLeft k (LC H)) π P
theorem store_le:store pin msg μ H D π l a w z q₀ r₀ d n≤Banner.palette l (stock k a w z q₀ d n):=
 fun _ hp=>palette_mono le_rfl reserve_leC (in_store.mp hp).1
theorem store_sub:store pin msg μ H D π l a w z q₀ r₀ d n≤archive pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=in_store.mp hp
 refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
 intro F hF
 exact⟨stock_full hF.1,hF.2⟩
instance store_finite:Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub
theorem store_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:2≤z)(hr:r₀≤q₀)
  (ht:H∈cell k H.totalDegree (Raw.index H) 2 r₀)
  (hp:∀P∈shelf k l a w z q₀,π P∈shelf k l a w z q₀)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserveC pin msg μ H a w z q₀ d n)+
    finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
   finrank k (poleImg D l a w z q₀ a)+finrank k (store pin msg μ H D π l a w z q₀ r₀ d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D a)
  (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
  (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (all_finite hD l a w z q₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
 have h₄:=h₃ (fun P hP=>stretchC ht ha hw hz hr hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅
end Aster71.DoubleCut
end
end
end DoubleStore
section DoubleCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC(l a w z q₀ r₀ b u n L h:ℕ):=
 (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
  h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)
def debitC(l a w z q₀ r₀ b u n h δ c:ℕ):=
 (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀
theorem residual_columnsC{L:ℕ}(hn:L+131071*(a-b)≤n)(w z q₀ h:ℕ):
  (n+h*a)*count (a-b) w z q₀ =
   Hinge.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem archive_surplusC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)
  (ht:H∈cell k H.totalDegree (Raw.index H) 2 r₀)
  (hp:∀P∈shelf k l a w z q₀,π P∈shelf k l a w z q₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-2) (q₀-r₀) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
 have h₅:=reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
  (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
  (poles a w z q₀) (poles (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end Aster71.DoubleCut
end
end
end DoubleCash
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.DoubleCut
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def topPair{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=
 weightedTotalDegree tag F
theorem pair_mul(hf:F≠0)(hg:G≠0):topPair (F*G)=topPair F+topPair G:=by
 let L:=FractionRing (Polynomial k)
 let φ:=MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
 have he (T:Form k):topPair (φ T)=topPair T:=by
  unfold topPair weightedTotalDegree φ
  rw[base_support]
 rw[←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
 exact congrArg₂ Nat.add (he F) (he G)
theorem joint_box:F∈cell k a w z q₀↔
  F.totalDegree≤a∧Raw.index F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀:=by
 rw[caps,Clipped.clipped_box,topPair,weightedTotalDegree,Finset.sup_le_iff]
 tauto
def multipleC(H:Form k)(a w z q₀ r₀ d n:ℕ):=
 (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance multiple_finiteC:Module.Finite k (multipleC H a w z q₀ r₀ d n):=by
 unfold multipleC
 infer_instance
theorem multiple_dimC(H:Form k)(a w z q₀ r₀ d n:ℕ):
  finrank k (multipleC H a w z q₀ r₀ d n) ≤
   Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H):=by
 rw[←stock_dim k]
 exact Submodule.finrank_map_le ..
theorem factor_physicalC(ht:Clipped.endWeight H=2)(hp:topPair H=r₀)(hF:F∈stock k a w z q₀ d n)(hd:H∣F):
  F∈multipleC H a w z q₀ r₀ d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(stock_iff hn).mp hF
 rw[joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,ht,pair_mul h₁ h₂,hp] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩
variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:Clipped.endWeight H=2)(hp₀:topPair H=r₀)(hv:V≤Banner.palette l (stock k a w z q₀ d n))
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*Hinge.space (a-H.totalDegree)
   (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤Banner.palette l (multipleC H a w z q₀ r₀ d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop hp₀ (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:Clipped.endWeight H=2)(hp₀:topPair H=r₀)(hv:V≤Banner.palette l (stock k a w z q₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H)
   (z-2) (q₀-r₀) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl stock_full)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hv hs)))
end Aster71.DoubleCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleStrip
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rate(r₀:ℕ)(i:Coord):=if r₀=2 then 2*tag i else Banner.scale i
def mark(r₀:ℕ)(x:Shape):=Finsupp.weight (rate r₀) x
def spanIndex(r₀:ℕ)(F:MvPolynomial Coord E):=weightedTotalDegree (rate r₀) F
theorem mark_eq(r₀:ℕ)(x:Shape):
  mark r₀ x=2*x 2+(if r₀=2 then 2 else 3)*x 3:=by
 by_cases he:r₀=2
 · rw[mark,Finsupp.weight_eq_sum]
   simp[Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
 · have hr:rate r₀=Banner.scale:=by funext i;simp[rate,he]
   simpa only[mark,hr,he,ite_false,Banner.tail] using Banner.tail_eq x
def stripC(a w z q₀ r₀ r:ℕ):=(Hinge.pool a w z q₀).filter (fun x=>mark r₀ x<r)
def tailBoxC(E:Type)[Field E](a w z q₀ r₀ r:ℕ):=
 restrictSupport E (↑(stripC a w z q₀ r₀ r):Set Shape)
theorem strip_memC:x∈stripC a w z q₀ r₀ r↔x.degree≤a∧ord x≤w∧x 3≤z∧x 2+x 3≤q₀∧mark r₀ x<r:=by
 rw[stripC,mem_filter,Hinge.inside,ord_eq]
 omega
theorem tail_memC:F∈tailBoxC E a w z q₀ r₀ r↔ ∀x∈F.support,x∈stripC a w z q₀ r₀ r:=
 mem_restrictSupport_iff E
theorem tail_monoC(a w z q₀ r₀:ℕ):Monotone (tailBoxC E a w z q₀ r₀):=by
 intro r s hrs F hF
 refine tail_memC.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,hj,ht⟩:=strip_memC.mp (tail_memC.mp hF x hx)
 exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩
theorem tail_iffC(hn:F≠0):F∈tailBoxC E a w z q₀ r₀ r↔
  F.totalDegree≤a∧idx F≤w∧Clipped.endWeight F≤z∧topPair F≤q₀∧spanIndex r₀ F<r:=by
 rw[tail_memC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight (rate r₀) y)
   refine⟨Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
   · exact Finset.sup_le fun x hx=>(tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
   rw[spanIndex,weightedTotalDegree,hg]
   exact(strip_memC.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,hz,hq,hr⟩ x hx
 exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
  (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
  (highest (rate r₀) F _ hx).trans_lt hr⟩
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z q₀ r₀ r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_sizeC(E:Type)[Field E](a w z q₀ r₀ r:ℕ):
  finrank E (tailBoxC E a w z q₀ r₀ r)=(stripC a w z q₀ r₀ r).card:=by
 rw[tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.DoubleCut
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTailC(H:MvPolynomial Coord E)(a w z q₀ r₀ r:ℕ):=
 tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)
def tailViewC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀ r:ℕ):=
 (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z q₀ r₀ r):=by
 unfold tailViewC
 infer_instance
theorem tail_productC(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀):
  H*F∈tailBoxC E a w z q₀ r₀ r↔F∈residualTailC H a w z q₀ r₀ r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
  idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 simp only[idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
 omega
theorem tail_kernelC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)
  (r:ℕ):tailBoxC E a w z q₀ r₀ r⊓LinearMap.ker φ.toLinearMap =
   (residualTailC H a w z q₀ r₀ r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBoxC E a w z q₀ r₀ r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_productC hh hb hu ht hz hq hv).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_productC hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sumC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)
  (r:ℕ):finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
   (stripC a w z q₀ r₀ r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
  residualTailC,tail_sizeC,tail_sizeC] at hg
 exact hg
end
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z q₀ r₀:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rowC(a w z q₀ r₀ q t:ℕ):=(Hinge.pool a w z q₀).filter (fun x=>mark r₀ x+q=t)
theorem row_splitC(a w z q₀ r₀ q t:ℕ):
  (stripC a w z q₀ r₀ (t+1-q)).card=(stripC a w z q₀ r₀ (t-q)).card+(rowC a w z q₀ r₀ q t).card:=by
 have he:stripC a w z q₀ r₀ (t+1-q)=stripC a w z q₀ r₀ (t-q) ∪ rowC a w z q₀ r₀ q t:=by
  ext x
  by_cases hx:x∈Hinge.pool a w z q₀<;>simp[rowC,stripC,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  Monotone (tailViewC φ a w z q₀ r₀):=
 fun _ _ hrs=>Submodule.map_mono (tail_monoC a w z q₀ r₀ hrs)
theorem view_startC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z q₀ r₀:ℕ):
  tailViewC φ a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def incrementC(a w z q₀ r₀ b u q t:ℕ):=(rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card
theorem view_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)(t:ℕ):
  finrank E (tailViewC φ a w z q₀ r₀ (t+1))=finrank E (tailViewC φ a w z q₀ r₀ t)+
   incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
  (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sumC hp hh hb hu ht hz hq hv t
 have h₂:=tail_rank_sumC hp hh hb hu ht hz hq hv (t+1)
 have he:=row_splitC a w z q₀ r₀ 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_splitC,he] at h₂
 unfold incrementC
 omega
def roofC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀ t:ℕ):=
 Banner.palette l (tailViewC φ a w z q₀ r₀ t)
theorem roof_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):
  Monotone (roofC φ l a w z q₀ r₀):=fun _ _ ht=>palette_mono le_rfl (view_monoC φ a w z q₀ r₀ ht)
theorem roof_startC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z q₀ r₀:ℕ):roofC φ l a w z q₀ r₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roofC,view_startC] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finiteC:Module.Finite E (roofC φ l a w z q₀ r₀ t):=palette_finite
theorem roof_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Clipped.endWeight H=2)(hz:2≤z)(hq:topPair H=r₀)(hv:r₀≤q₀)(l t:ℕ):
  finrank E (roofC φ l a w z q₀ r₀ (t+1))=finrank E (roofC φ l a w z q₀ r₀ t)+
   (l+1)*incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t:=by
 rw[roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv t).1,mul_add]
end
end Aster71.DoubleCut
end
end
end DoubleStrip
section DoubleInterpolation
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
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
theorem base_top(H:Form k):Clipped.endWeight (toE H)=Clipped.endWeight H:=by
 unfold Clipped.endWeight weightedTotalDegree
 rw[base_support]
theorem base_pair(H:Form k):topPair (toE H)=topPair H:=by
 unfold topPair weightedTotalDegree
 rw[base_support]
theorem span_width(ht:Clipped.endWeight H=2)(hu:Raw.index H=6)(hq:topPair H=r₀):
  spanIndex r₀ (toE H)=2*r₀:=by
 have h₁:Clipped.endWeight (toE H)=2:=(base_top H).trans ht
 have h₂:topPair (toE H)=r₀:=(base_pair H).trans hq
 have h₃:idx (toE H)=6:=(base_index H).trans hu
 have hm:∀x∈(toE H).support,x 2+x 3≤r₀:=by
  intro x hx
  rw[←tag_eq]
  exact(highest tag _ _ hx).trans h₂.le
 have hu':∀x∈(toE H).support,2*x 2+3*x 3≤6:=by
  intro x hx
  have he:ord x≤6:=(highest Fin.val _ _ hx).trans h₃.le
  rw[ord_eq] at he
  omega
 have he:2≤r₀:=by
  rw[←h₁]
  exact Finset.sup_le fun x hx=>by rw[Clipped.tag_eq];have:=hm x hx;omega
 apply le_antisymm
 · refine Finset.sup_le fun x hx=> ?_
   change mark r₀ x≤_
   rw[mark_eq];have:=hm x hx;have:=hu' x hx;split<;>omega
 have hz:topPair (toE H)≤ spanIndex r₀ (toE H)/2:=by
  refine Finset.sup_le fun x hx=> ?_
  rw[tag_eq]
  have hx':mark r₀ x≤ spanIndex r₀ (toE H):=highest _ _ _ hx
  rw[mark_eq] at hx'
  split at hx'<;>omega
 omega
theorem project_capC(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈shelf k l a w z q₀):
  Banner.project k φ P∈roofC φ l a w z q₀ r₀ (w+1):=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_memC.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,hz,hq⟩:=Hinge.inside.mp (member.mp (hf i) _ hx)
 refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
 rw[mark_eq];rw[ord_eq] at hw;split<;>omega
structure Funded(b u L h l a w z q₀ r₀ m e δ c:ℕ):Prop where
 meter:MeterC b u a w z q₀ r₀ m e δ
 labels:a≤l
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)
  (hp:∀P∈shelf k l a w z q₀,π P∈shelf k l a w z q₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ r₀ m e δ c)
  (ht: ∑t∈range (w+1),
   incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (spanIndex r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roofC φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
 have h₁:=archive_surplusC hh hD hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
 have hr (t:ℕ):=roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((base_top H).trans hZ) hM.meter.cap ((base_pair H).trans hQ) hM.meter.joint l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) hZ hQ store_le
  (roof_startC φ l a w z q₀ r₀) (roof_monoC φ l a w z q₀ r₀)
  (fun _=>roof_finiteC) (fun t _=>hr t)
  (fun P hP=>project_capC φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.DoubleCut
end
end
end DoubleInterpolation
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleRowThree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Biv
def markAt(r c d:ℕ):=2*c+(if r=2 then 2 else 3)*d
def plate(w z p r t:ℕ):=(sheets w).filter fun x=>
 x.2.2.1≤z∧x.2.1+x.2.2.1≤p∧markAt r x.2.1 x.2.2.1=t
theorem plate_mem:(b,c,d,s)∈plate w z p r t↔
  b+2*c+3*d+s=w∧d≤z∧c+d≤p∧markAt r c d=t:=by
 rw[plate,mem_filter,sheet_mem]
def weight(a w z p r t:ℕ):= ∑x∈plate w z p r t,(a+1-prefixDegree x)
theorem row_eq(a w z p r q t:ℕ):
  (rowC a w z p r q t).card=if q≤t then weight a w z p r (t-q) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧mark r x+q=t then 1 else 0
   have he:(rowC a w z p r q t).card= ∑x∈Contact.entries a w w,f x:=by
    have he:rowC a w z p r q t=(Contact.entries a w w).filter
      (fun x=>x 3≤z∧x 2+x 3≤p∧mark r x+q=t):=by
     ext x
     simp only[rowC,mem_filter,Hinge.inside,entry,ord_eq]
     omega
    rw[he];simp[f]
   rw[he,weight,plate,sum_filter]
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   have hw (i:ℕ):mark r (vec i b c d)=markAt r c d:=by rw[mark_eq];rfl
   simp only[f,hw]
   change (∑_∈range (a+1-(b+c+d)),if d≤z∧c+d≤p∧markAt r c d+q=t then 1 else 0) =
    if d≤z∧c+d≤p∧markAt r c d=t-q then a+1-(b+c+d) else 0
   simp[show(markAt r c d+q=t)=(markAt r c d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem descending{k:ℕ}{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
theorem ascending(m k:ℕ):
  ∑i∈range m,(k+1+2*i)=m*(k+m):=by
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
  mul_comm 2 (∑i∈range m,i),sum_range_id_mul_two]
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.succ_sub_one];ring
def start(p t:ℕ):=max (t%2) (t-2*p)
def length(z p t:ℕ):=(min z (t/3)+2-start p t)/2
def last3(p t i:ℕ):=start p t+2*i
def prev3(p t i:ℕ):=(t-3*last3 p t i)/2
def plot3(w p t:ℕ)(x:ℕ×ℕ):Cell:=
 (x.2,prev3 p t x.1,last3 p t x.1,w-t-x.2)
theorem start_parity(p t:ℕ):(start p t)%2=t%2:=by
 unfold start;omega
theorem three_data(hi:i<length z p t):
  last3 p t i≤z∧prev3 p t i+last3 p t i≤p∧2*prev3 p t i+3*last3 p t i=t:=by
 unfold length at hi
 have hh:t≤start p t+2*p:=by unfold start;omega
 have:=start_parity p t
 unfold prev3 last3
 omega
theorem three_back(hd:d≤z)(hp:c+d≤p)(ht:2*c+3*d=t):
  (d-start p t)/2<length z p t∧last3 p t ((d-start p t)/2)=d ∧
  prev3 p t ((d-start p t)/2)=c:=by
 have hs:start p t≤d:=by unfold start;omega
 have:=start_parity p t
 unfold length prev3 last3
 omega
theorem three_sum(a w z p t:ℕ):
  weight a w z p 3 t =
   ∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i)):=by
 symm
 rw[←sum_product',weight]
 refine sum_bij' (fun x _=>plot3 w p t x) (fun y _=>((y.2.2.1-start p t)/2,y.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[plot3,plate_mem]
   have he:=three_data hij.1
   exact⟨by simp only;omega,he⟩
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   exact mem_product.mpr ⟨mem_range.mpr (three_back hz hp ht).1,mem_range.mpr (by omega)⟩
 · rintro ⟨i,j⟩ _
   simp only[plot3,last3,Prod.mk.injEq,and_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   obtain⟨he,hz,hp,ht⟩:=h
   change 2*c+3*d=t at ht
   obtain⟨_,hh,hg⟩:=three_back hz hp ht
   simp only[plot3,hh,hg,Prod.mk.injEq,true_and];omega
def vol3(a w z p t:ℕ):=
 (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w)/2
theorem three_closed(ha:w≤a)(z p t:ℕ):
  weight a w z p 3 t=vol3 a w z p t:=by
 rw[three_sum]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*(2*a+1+start p t-w+1+2*i):=by
  intro i hi
  refine descending fun j hj=> ?_
  have h:=three_data hi
  have he:last3 p t i=start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*length z p t*(2*a+1+start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,ascending,
   mul_assoc,show 2*a+1+start p t-w+length z p t=2*a+1+start p t+length z p t-w by omega]
 rw[vol3,←he,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.DoubleCut
end
end
end DoubleRowThree
section DoubleRowTwo
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Hinge (pool inside charge space)
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Biv
def choices(w z t:ℕ):=min (w-t) (min z (t/2))+1
def plot2(w t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t/2-x.1,x.1,w-t-x.1-x.2)
theorem two_sum(ht:t≤w)(he:t%2=0)(hp:t≤2*p)(a z:ℕ):
  weight a w z p 2 t =
   ∑i∈range (choices w z t),∑j∈range (w-t-i+1),(a+1-(j+t/2)):=by
 symm
 rw[sum_sigma',weight]
 refine sum_bij' (fun x _=>plot2 w t x) (fun y _=>⟨y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,choices] at hij
   rw[plot2,plate_mem]
   simp only[markAt,ite_true];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   simp only[markAt,ite_true] at h
   simp only[mem_sigma,mem_range,choices];omega
 · rintro ⟨i,j⟩ _
   rfl
 · rintro ⟨b,c,d,s⟩ h
   rw[plate_mem] at h
   simp only[markAt,ite_true] at h
   simp only[plot2,Prod.mk.injEq,true_and];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,choices] at hij
   change a+1-(j+t/2)=a+1-(j+(t/2-i)+i)
   omega
def integrated(m t n:ℤ):=
 n*(6*t*m+9*t+7+3*n*m-n^2-3*n*t-3*m^2)
def vol2(a w z p t:ℕ):=
 if t≤w∧t%2=0∧t≤2*p then
  (integrated (w-t:ℕ) (a-t/2:ℕ) (choices w z t)/6).toNat
 else 0
theorem fiber2(ha:w≤a)(ht:t≤w)(he:t%2=0)(hi:i≤w-t):
  2*∑j∈range (w-t-i+1),(a+1-(j+t/2)) =
   (w-t-i+1)*(2*(a-t/2)+2-(w-t-i)):=by
 refine descending fun j hj=> ?_
 omega
theorem families(ha:w≤a)(ht:t≤w)(he:t%2=0)(hn:n≤w-t+1):
  6*((∑i∈range n,∑j∈range (w-t-i+1),(a+1-(j+t/2)):ℕ):ℤ) =
   integrated (w-t:ℕ) (a-t/2:ℕ) n:=by
 induction n with
 | zero=>simp[integrated]
 | succ n ih=>
  have hg:(2:ℤ)*((∑j∈range (w-t-n+1),(a+1-(j+t/2)):ℕ):ℤ) =
    ((w-t-n:ℕ)+1:ℤ)*(2*(a-t/2:ℕ)+2-(w-t-n:ℕ):ℤ):=by
   have h:=congrArg (fun y:ℕ=>(y:ℤ)) (fiber2 ha ht he (i:=n) (by omega))
   rw[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega:w-t-n≤2*(a-t/2)+2),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
   exact h
  rw[Nat.cast_sub (show n≤w-t by omega)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold integrated
  linear_combination 3*hg
theorem two_closed(ha:w≤a)(z p t:ℕ):
  weight a w z p 2 t=vol2 a w z p t:=by
 unfold vol2
 split
 · rename_i h
   obtain⟨ht,he,hp⟩:=h
   rw[two_sum ht he hp,←families ha ht he (n:=choices w z t) (by unfold choices;omega)]
   omega
 · rename_i h
   refine sum_eq_zero fun x hx=> ?_
   obtain⟨b,c,d,s⟩:=x
   rw[plate_mem] at hx
   simp only[markAt,ite_true] at hx
   omega
def volume(a w z p r q t:ℕ):=
 if q≤t then if r=2 then vol2 a w z p (t-q) else vol3 a w z p (t-q) else 0
theorem volume_eq(ha:w≤a)(hr:r=2∨r=3)(z p q t:ℕ):
  (rowC a w z p r q t).card=volume a w z p r q t:=by
 rw[row_eq,volume]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,two_closed ha]
 · rw[if_neg (by decide:¬ (3:ℕ)=2),three_closed ha]
end Aster71.DoubleCut
end
end
end DoubleRowTwo
end
