import ProximityPrize.SubmissionLower.PackedStep14
import ProximityPrize.SubmissionLower.JetVanish
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionLower.Windows107
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.SquareBudget
open Finset
open scoped Classical
variable{K I:Type} [Fintype I][DecidableEq I]
set_option maxHeartbeats 1400000
private theorem sides(x y:ℕ):2*x*y≤x^2+y^2:=by
 rcases le_total x y with h|h
 · obtain⟨c,rfl⟩:=Nat.exists_eq_add_of_le h
   nlinarith
 · obtain⟨c,rfl⟩:=Nat.exists_eq_add_of_le h
   nlinarith

theorem point{w h:ℕ}(q p:ℕ)(hw:w≤h):
  2*h*q*(w*p)≤h^2*(p^2-(p-q)^2)+q^2*w^2:=by
 rcases le_total p q with hp|hp
 · rw[Nat.sub_eq_zero_of_le hp,zero_pow (by decide:(2:ℕ)≠0),Nat.sub_zero]
   nlinarith only[sides (h*p) (q*w)]
 obtain⟨c,rfl⟩:=Nat.exists_eq_add_of_le hp
 rw[Nat.add_sub_cancel_left]
 have he:(q+c)^2-c^2=q^2+2*q*c:=by
  rw[show(q+c)^2=q^2+2*q*c+c^2 by ring,Nat.add_sub_cancel]
 rw[he]
 have hl:=Nat.mul_le_mul_left (2*h*q*c) hw
 nlinarith only[hl,sides (h*q) (q*w)]

/-- At most h witnesses can use each site. Clip the quadratic penalty to
    its supporting line once the deficit exceeds q. -/
theorem shortfall(q:ℕ)(Z₀:Finset K)(J:K→Finset I)(p:I→ℕ)
  {L A d h:ℕ}(hc:Z₀.card=h)(hp:0<h)
  (hJ:∀z∈Z₀,(J z).card=A)
  (hpair:∀z∈Z₀, ∀w∈Z₀,z≠w→(J z ∩ J w).card≤d)
  (hpay:∀z∈Z₀,L≤ ∑i∈J z,p i):
  2*h*q*L-q^2*(A+(h-1)*d)≤h * ∑i,((p i)^2-(p i-q)^2):=by
 let W₀ (i:I):= ∑z∈Z₀,if i∈J z then (1:ℕ) else 0
 have he (f:I→ℕ):(∑i,W₀ i*f i)= ∑z∈Z₀, ∑i∈J z,f i:=by
  simp only[W₀,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw[Finset.sum_comm]
  apply sum_congr rfl
  intro z hz
  rw[←sum_filter,filter_mem_eq_inter,univ_inter]
 have wt:h*L≤ ∑i,W₀ i*p i:=by
  rw[he]
  have hs:=sum_le_sum hpay
  rwa[sum_const,nsmul_eq_mul,hc] at hs
 have sub (z:K) (hz:z∈Z₀):
   (∑i∈J z,W₀ i)≤A+(h-1)*d:=by
  have h₁: ∑i∈J z,W₀ i= ∑w∈Z₀,(J z ∩ J w).card:=by
   unfold W₀
   rw[Finset.sum_comm]
   refine sum_congr rfl fun w hw=> ?_
   rw[←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw[h₁,←add_sum_erase _ _ hz,inter_self,hJ z hz]
  apply Nat.add_le_add_left
  have h₂:=sum_le_sum (s:=Z₀.erase z) (g:=fun _=>d)
   (f:=fun w=>(J z ∩ J w).card) (fun w hw=>
    hpair z hz w (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm)
  rwa[sum_const,nsmul_eq_mul,card_erase_of_mem hz,hc] at h₂
 have sq:(∑i,(W₀ i)^2)≤h*(A+(h-1)*d):=by
  simp_rw [pow_two]
  rw[he]
  have hs:=sum_le_sum sub
  rwa[sum_const,nsmul_eq_mul,hc] at hs
 have hw (i:I):W₀ i≤h:=by
  have ht:(∑z∈Z₀,if i∈J z then (1:ℕ) else 0)≤ ∑_z∈Z₀,(1:ℕ):=
   sum_le_sum fun z _=>by split<;>decide
  rw[sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,hc] at ht
  exact ht
 have hsum:=sum_le_sum (s:=univ) fun i _=>point q (p i) (hw i)
 rw[sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at hsum
 apply Nat.sub_le_iff_le_add.mpr
 apply Nat.le_of_mul_le_mul_left _ hp
 calc
  h*(2*h*q*L)=2*h*q*(h*L):=by ring
  _≤2*h*q*∑i,W₀ i*p i:=Nat.mul_le_mul_left _ wt
  _≤h^2*(∑i,((p i)^2-(p i-q)^2))+q^2*(∑i,(W₀ i)^2):=hsum
  _≤h^2*(∑i,((p i)^2-(p i-q)^2))+q^2*(h*(A+(h-1)*d)):=
   Nat.add_le_add_left (Nat.mul_le_mul_left _ sq) _
  _=h*(h*(∑i,((p i)^2-(p i-q)^2))+q^2*(A+(h-1)*d)):=by ring

def debit(code j:ℕ):=
 let p:=code/1000-8*j
 p^2-(p-code%1000)^2

def refund(code L:ℕ):=
 2*1000000*(code%1000)*(code/1000*178305-8*L)-(code%1000)^2*(178305+999999*132162)

end Aster71.SquareBudget
end
noncomputable section
namespace Aster71.Swell
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}
 {H:Form k}{D:Polynomial k}{S:Axis k}{μ:I→ℕ}
 {E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
def SufficientOutside(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):=
  1000000≤(fam.labels.filter fun z=>eval (fieldJet E ρ fam z)
   (MvPolynomial.map (algebraMap (Polynomial k) E) H)≠0).card

theorem JetTrace.square_floor(τ:JetTrace ρ fam D S)(code:ℕ)
  (hs:SufficientOutside ρ fam E H)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  SquareBudget.refund code (altitude (131071+D.natDegree) H) ≤
   1000000 * ∑i,SquareBudget.debit code (μ i):=by
 unfold SquareBudget.refund SquareBudget.debit
 unfold SufficientOutside at hs
 obtain⟨Z₀,hsub,hc⟩:=exists_subset_card_eq hs
 have hz (z:K) (hz:z∈Z₀):z∈fam.labels:=(mem_filter.mp (hsub hz)).1
 let P (z:K):=if h:z∈fam.labels then Classical.choose (chosen ρ fam h) else ∅
 have good (z:K) (hm:z∈Z₀):
   (P z).card=178305∧ ∀i∈P z,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
  dsimp only[P]
  rw[dif_pos (hz z hm)]
  exact Classical.choose_spec (chosen ρ fam (hz z hm))
 have hf (z:K) (hm:z∈Z₀):
   ((fam.g z).map ρ).natDegree≤131071+D.natDegree:=
  (Polynomial.natDegree_map_le ..).trans (τ.fits z (hz z hm))
 refine SquareBudget.shortfall (code%1000) (A:=178305) (h:=1000000)
  (L:=(code/1000)*178305-8*altitude (131071+D.natDegree) H) (d:=132162)
  Z₀ P (fun i=>code/1000-8*μ i) hc (by decide)
  (fun z h=>(good z h).1) ?_ ?_
 · intro z h z' h' hne
   have hne':(fam.g z).map ρ≠(fam.g z').map ρ:=
    fun he=>fam.distinct (hz z h) (hz z' h') hne ((Polynomial.map_injective _ ρ.injective) he)
   have hx:(P z ∩ P z').card≤((fam.g z).map ρ-(fam.g z').map ρ).natDegree:=by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
     (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
    intro i hi
    rw[Polynomial.eval_sub,(good z h).2 i (mem_inter.mp hi).1,
     (good z' h').2 i (mem_inter.mp hi).2,sub_self]
   have hr:=hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z h) (hf z' h')))
   refine hr.trans ?_
   have:=τ.tight
   omega
 intro z h
 have hn:eval (state ((fam.g z).map ρ)) H≠0:=
  fun he=>(mem_filter.mp (hsub h)).2 (read_zero.mpr he)
 have hr:=(roots_bound (J:=P z) (μ:=μ) (grid_inj ρ) hn
  (fun i hi=>read_order ((good z h).2 i hi) (hp i).divides)).trans (read_degree (hf z h) H)
 have hx:=sum_shortfall (P z) μ 8 (code/1000)
 simp only[(good z h).1] at hx
 exact Nat.sub_le_iff_le_add.mpr (hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hr) _))

end Aster71.Swell
end
namespace Aster71
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
def Vault.deficit(M j:ℕ):=SquareBudget.debit M j

def Vault.squared{ι:Type} [Fintype ι](v:Vault)(μ:ι→ℕ):=
 262144*v.refund≤v.wage*∑i,Vault.deficit v.order (μ i)
end Aster71
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
structure SquareSlide(χ:Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀

 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 localFee:∀j≤b+u, ∃U θ,L₀≤U∧payAt m e ξ j≤θ∧θ≤m ∧
  bill a w z q₀ U θ+χ.wage*Vault.deficit χ.order j≤δ+χ.refund +
   bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (θ-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_square[CharP k 2130706433](h:SquareSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:χ.squared μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 have fee:=h.localFee
 choose U θ hu hθ ht₀ hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (θ i)
 let T (i:ι):=Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (θ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   χ.wage*Vault.deficit χ.order (μ i)≤δ+χ.refund:=by
  have hv:=payAt_le h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=h.high
  have hcut:stock k a w z q₀ L₀ d n≤frame k a w z q₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hu i)⟩
  have hh':=modTest_boundC (H:=H) hh
   h.size h.width h.cap h.joint (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i≤u by have:=ht₀ i;omega)
   (stock k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold Vault.squared at bal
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
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
theorem archive_square(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:SquareSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.squared μ)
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
 have h₅:=reserve_square hM bal ht hh hf hc (131071+h) (n+h*a)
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
section
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
structure SquarePlan(χ:Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:SquareSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable[Fintype ι][CharP k 2130706433]

end
section
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
theorem square_fleet_le{spanMax:ℕ}(hc:∀P∈V,ρ P∈cap (spanMax+1))(H:Form k)(l a d n r:ℕ):
  fleet E ρ (Banner.layer V H l a w d n r)≤cap (spanMax+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨P,hP,rfl⟩
 exact hc P hP.1

theorem square_fleet_limit{spanMax:ℕ}(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤spanMax,finrank E (cap (t+1))=finrank E (cap t)+fees t)
  (hv:∀P∈V,ρ P∈cap (spanMax+1))
  (hr:∀t≤spanMax,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)))(r:ℕ):
  layerLimit E ρ (Banner.layer V H l a w d n r) (due spanMax fees bdr r):=by
 intro t p hp hi
 let U:=fleet E ρ (Banner.layer V H l a w d n r)
 have he:=square_fleet_le (w:=w) hv H l a d n r
 have hU:Module.Finite E U:=by
  have:=hf (spanMax+1)
  exact Submodule.finiteDimensional_of_le he
 have hx:Submodule.span E (Set.range fun i=>ρ (p i))≤U:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hp i)
 have ht:=Submodule.finrank_mono hx
 rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
 have hb:=slice_bound (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
  (fun i hi hs=>(hr i hi).mono_left (slower hs))
 rw[inf_eq_left.mpr he] at hb
 exact ht.trans hb

theorem square_sieve{spanMax:ℕ} [Module.Finite k V](hz:faithful H E ρ)(htop:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)(hv:V≤Banner.palette l (stock k a w z q₀ L₀ d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤spanMax,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (spanMax+1))
  (hg: ∑t∈range (spanMax+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤spanMax,∃y∈fleet E ρ (Banner.layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤spanMax,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈Banner.layer V H l a w d n (bdr spanMax),LC H∣P:=
  fun P hP=>zero_factor hz (hx spanMax le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr spanMax),due spanMax (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl stock_full)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due spanMax (fun t=>(l+1)*fees t) bdr) (m:=bdr spanMax) hz
  (fun r _=>square_fleet_limit (w:=w) (spanMax:=spanMax) (fees:=fun t=>(l+1)*fees t) h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))



end
end
end
end Aster71.Bevel
end
noncomputable section
namespace Aster71.SlopeTrim
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
variable{spanMax:ℕ}
set_option maxHeartbeats 880000
set_option maxRecDepth 24000
theorem square_project(hP:P∈shelf k l a w z q₀ L₀)(hL:L₀≤Lmax)
  (hw:∀x:Shape,ord x≤w→Finsupp.weight ω x≤spanMax):
  Banner.project k φ P∈roof φ l AB ω (spanMax+1):=by
 obtain⟨hd,hf⟩:=in_shelf.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.base_support] at hx
 have h:=Bevel.tile.mp (Bevel.member.mp (hf i) _ hx)
 exact mem_strip.mpr ⟨h.1,h.2.1,(Clipped.tag_eq x).le.trans h.2.2.1,
  (DoubleCut.tag_eq x).le.trans h.2.2.2.1,
  (Bevel.slope_eq x).le.trans (h.2.2.2.2.trans hL),
  Nat.lt_succ_of_le (hw x h.2.1)⟩

theorem weighted_square(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hsl:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,ord x≤w→Finsupp.weight ω x≤spanMax)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.squared μ)
  (hφ:principal φ (toE H))
  (hM:SquarePlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (spanMax+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤spanMax,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=archive_square hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope]
  exact⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hS.trans (hM.meter.sloped.trans hL)⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=square_sieve (spanMax:=spanMax) (project_faithful hφ hh) hz₀ hp₀ hsl store_le
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>square_project (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{Hmax:ℕ}
theorem squareDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

/-- The left endpoint moves with the minimum available height N. -/
theorem square_line(hn:N≤h)(hh:h≤Hmax)(hline:OnLine p q N h Hmax)
  (hi:i≤(131071+N)*b∨(131071+Hmax)*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i ((131071+Hmax)*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤(131071+Hmax) by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤(131071+Hmax) by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem square_from(hMax:Hmax≤1091)(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨(131071+Hmax)*b≤ i)(hj:max i ((131071+Hmax)*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+Hmax)*b)) Hmax)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j Hmax)
  (hh:h≤Hmax)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:=OnLine.fixed p q δ
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=squareDown hs hn (hh₀.trans hr) (hh.trans hMax)
 have hy:=squareDown hs hn le_rfl (hh.trans hMax)
 have hA:=moveWithHeight hp (square_line hn hh hq hi) hq hx₀
  (squareDown hs le_rfl hleft (hn.trans (hh.trans hMax))) hx
  (squareDown hs (hn.trans hh) hj hMax) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (squareDown hs le_rfl le_rfl (hn.trans (hh.trans hMax))) hy
  (squareDown hs (hn.trans hh) le_rfl hMax) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (squareDown hs hn hr (hh.trans hMax)) hy hA hB

end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
section
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def square_anchor(u w z t θ j:ℕ):=
 if w=z then θ else
 max θ (max (max ((4*w+2)/3) ((3*w+1-z)/2))
  (max ((4*(w-u)+2)/3+j) ((3*(w-u)+1-(z-t))/2+j)))


namespace SquareRapid
open Contact Swell Biv
section
variable (lineCost : ℕ → ℕ → ℕ → ℕ → ℕ)
local infixl:65 " +ₕ " => Nat.add
local infixl:65 " -ₕ " => Nat.sub
local infixl:70 " *ₕ " => Nat.mul
local infixl:70 " /ₕ " => Nat.div
local infixl:70 " %ₕ " => Nat.mod
private def valN {A : Sort _} (x:ℕ) (f:ℕ→A) : A := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem valN_eq {A : Sort _} (x:ℕ) (f:ℕ→A) : valN x f = f x := rfl


private def qextra(Y₀ X₀ d:ℕ):=
 ((X₀ /ₕ 2 +ₕ 1) *ₕ (X₀ /ₕ 2 +ₕ 2) /ₕ 2) *ₕ ((X₀ +ₕ 1) *ₕ (Y₀ /ₕ 2 +ₕ 1)) *ₕ ((d +ₕ 2) /ₕ 3 +ₕ 1)

private def qshock(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 qextra Y₀ (m' +ₕ w' +ₕ Y₁ -ₕ (a' +ₕ 4 *ₕ z')) (m' +ₕ w' +ₕ a +ₕ 4 *ₕ z -ₕ (m +ₕ w +ₕ a' +ₕ 4 *ₕ z'))

private def qbulkTest(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 if w≤z then
  decide (w≤a∧w -ₕ u≤a -ₕ b∧w≤2 *ₕ p +ₕ 1∧w -ₕ u≤2 *ₕ (p -ₕ r₀) +ₕ 1∧w -ₕ u≤z -ₕ t₀ ∧
   costFast a w m≤δ +ₕ costFast (a -ₕ b) (w -ₕ u) (m -ₕ j))
 else if w≤2 *ₕ p +ₕ 1 then
  decide (w -ₕ u≤2 *ₕ (p -ₕ r₀) +ₕ 1) && Trim.testStepAt t₀ a w z b u m 0 δ j
 else if t₀=2∧u=6 then
  decide (t₀=2∧u=6∧3 *ₕ z≤w∧3 *ₕ (z -ₕ 2)≤w -ₕ 6) && Hinge.approvedN a w z p b r₀ m δ j
 else decide (3 *ₕ z≤w∧3 *ₕ (z -ₕ t₀)≤w -ₕ u) && Hinge.pairApprovedN a w z p b u t₀ r₀ m δ j

private def qrebateTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 valN (lineCost (a -ₕ b) (w -ₕ u) Y₁ (m -ₕ j) +ₕ qshock a w z Y₀ m (a -ₕ b) (w -ₕ u) (z -ₕ t₀) Y₁ (m -ₕ j)) fun out=>
 valN (lineCost a w Y₀ m +ₕ δ) fun income=>
 decide (out≤ income) && qbulkTest b u a w z p t₀ r₀ m j (income -ₕ out)

private def qFlatstep(b u a w Y₀ Y₁ m j δ:ℕ):=
 valN (lineCost (a -ₕ b) (w -ₕ u) Y₁ (m -ₕ j)) fun out=>
 valN (lineCost a w Y₀ m +ₕ δ) fun income=>
 decide (out≤ income) && Flat.bulkTest b u a w m j (income -ₕ out)

private def qFlattestOrder(b u a w y l t j δ:ℕ):=
 valN (Flat.localTrim b u a w y t) fun z=>
 valN (z +ₕ l -ₕ (b +ₕ u)) fun v=>
 decide (b +ₕ u≤l +ₕ z∧Flat.easy a w z t∧Flat.easy (a -ₕ b) (w -ₕ u) v (t -ₕ j)) &&
  qFlatstep lineCost b u a w z v t j δ

private def qadjust(b u a w _z p _t₀ r₀ L₁ y t j:ℕ):=
 min (min y (a -ₕ b -ₕ t))
  (min ((a +ₕ 4 *ₕ p -ₕ t -ₕ w) /ₕ 3) ((a -ₕ b +ₕ 4 *ₕ (p -ₕ r₀) -ₕ (t -ₕ j) -ₕ (w -ₕ u)) /ₕ 3))

private def qadjustedTest(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 valN (qadjust b u a w z p t₀ r₀ L₁ (a +ₕ w -ₕ L₀) t j) fun trim=>
 valN (a +ₕ w -ₕ trim) fun U=>
 valN (a -ₕ b +ₕ (w -ₕ u) -ₕ (U -ₕ L₁)) fun v=>
 decide (L₀≤U∧U -ₕ L₁≤a -ₕ b +ₕ (w -ₕ u)∧v≤trim) &&
  checksFit a w z p trim t && checksFit (a -ₕ b) (w -ₕ u) (z -ₕ t₀) (p -ₕ r₀) v (t -ₕ j) &&
  qrebateTest lineCost b u a w z p t₀ r₀ trim v t j c

private def qmeterAt(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if z=w∧p=w∧t₀=u∧r₀=u then
  qFlattestOrder lineCost b u a w (a +ₕ w -ₕ L₀) L₁ t j c
 else qadjustedTest lineCost b u a w z p t₀ r₀ L₀ L₁ t j c

private def qfeeAt(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a +ₕ w≤L₀ then
  decide (a -ₕ b +ₕ (w -ₕ u)≤L₀ -ₕ L₁) && qbulkTest b u a w z p t₀ r₀ t j c
 else qmeterAt lineCost b u a w z p t₀ r₀ L₀ L₁ t j c

private def qlocalTrim(a w z p R y m b:ℕ):=
 valN (min y (min (a -ₕ m -ₕ b) ((a +ₕ 4 *ₕ p -ₕ m -ₕ w) /ₕ 3))) fun t=>
 if R=0 then t else min t (min ((a +ₕ 3 *ₕ R -ₕ m -ₕ w) /ₕ 2) ((2 *ₕ a +ₕ 6 *ₕ R -ₕ 2 *ₕ m -ₕ 2 *ₕ w -ₕ 2 *ₕ z) /ₕ 3))

private def qtrimAt(b u a w z p R t r s g y m j:ℕ):=
 if z=w∧p=w then y else
 min (qlocalTrim a w z p R y m b)
  (qlocalTrim (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) (R -ₕ s) (y +ₕ g -ₕ u) (m -ₕ j) 0 +ₕ u -ₕ g)


def test(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b +ₕ g≤a +ₕ w -ₕ y) &&
 hotTest (a -ₕ b) (w -ₕ u) (z -ₕ t) (p -ₕ r) m &&
 Tests.check (fun j=>
  valN (square_anchor u w z t (payAt m e 0 j) j) fun θ=>
  valN (a +ₕ w -ₕ qtrimAt b u a w z p 0 t r 0 g y θ j) fun U=>
  decide (payAt m e 0 j≤θ∧θ≤m∧a +ₕ w -ₕ y≤U∧B *ₕ Vault.deficit M j≤δ +ₕ C) &&
  qfeeAt lineCost b u a w z p t r U (b +ₕ g) θ j (δ +ₕ C -ₕ B *ₕ Vault.deficit M j)) (b +ₕ u +ₕ 1)
end
end SquareRapid

private def squareCheckSpec(b u a w z p t r g y m e δ M B C:ℕ):=
 decide (b≤a∧u≤w∧t≤z∧r≤p∧b+g≤a+w-y) &&
 hotTest (a-b) (w-u) (z-t) (p-r) m &&
 Tests.check (fun j=>
  let θ:=square_anchor u w z t (payAt m e 0 j) j
  let U:=a+w-trimAt b u a w z p 0 t r 0 g y θ j
  decide (payAt m e 0 j≤θ∧θ≤m∧a+w-y≤U∧B*Vault.deficit M j≤δ+C) &&
  feeAt b u a w z p t r U (b+g) θ j (δ+C-B*Vault.deficit M j)) (b+u+1)

def squareCheck := SquareRapid.test Rapid.line

private theorem squareCheck_eq : squareCheck = squareCheckSpec := by
  unfold squareCheck
  rw [Aster71.Step14.FastWindows.lineCost_eq]
  rfl

theorem squareCheck_sound(h₀:squareCheck b u a w z p t r G y m e δ M B C=true)
  (L h:ℕ):
  SquareSlide ⟨M,B,C⟩ 0 b u a w z p (a+w-y) t r (b+G) m e δ L h:=by
 simp only[squareCheck_eq,squareCheckSpec,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hθ,hm,hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,_,hU.trans hu,hθ,hm,?_⟩
 dsimp only
 omega
end
section
open Contact Swell Biv
variable{a b c d e g h l p r t u w z L N Hmax:ℕ}
def Window.squareFund(x:Window):Vault:=⟨x.order,x.wage,x.rebate⟩
def Window.squareGuard(x:Window)(N Hmax b a d:ℕ):=
 decide (d≤x.stride∧(x.lower≤(131071+N)*b∨(131071+Hmax)*b≤x.lower) ∧
  max x.lower ((131071+Hmax)*b)≤x.upper ∧
  x.stride*(x.upper+178305-(131071+N))+x.upper+131071*(a-b)≤x.level*178305 ∧
  1000000*(262144*x.rebate)≤x.wage*SquareBudget.refund x.order x.upper)

theorem Window.squareLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.squareGuard N Hmax b a d=true)(hl:L≤x.upper)
  (ht:x.rebate=0∨SquareBudget.refund x.order L ≤
   1000000 * ∑i,SquareBudget.debit x.order (μ i)):
  x.squareFund.squared μ:=by
 simp only[squareFund,Vault.squared,Vault.deficit]
 rcases ht with he | ht
 · simp[he]
 simp only[squareGuard,decide_eq_true_eq] at hx
 have hm:SquareBudget.refund x.order x.upper≤SquareBudget.refund x.order L:=by
  unfold SquareBudget.refund
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _
   (Nat.sub_le_sub_left (Nat.mul_le_mul_left 8 hl) _)) _
 have he:=hx.2.2.2.2.trans (Nat.mul_le_mul_left x.wage (hm.trans ht))
 rw[mul_left_comm x.wage] at he
 exact Nat.le_of_mul_le_mul_left he (by decide)
def Window.square(x:Window)(N Hmax:ℕ)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.squareGuard N Hmax b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge x.charge c (max x.lower ((131071+N)*b)) N && edge x.charge c (max x.lower ((131071+Hmax)*b)) Hmax &&
 edge x.charge c x.upper N && edge x.charge c x.upper Hmax &&
 squareCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.square_sound{x:Window}
  (hx:x.square N Hmax b u g a w z p t r l d c=true)
  (hMax:Hmax≤1091)(hn:N≤h)(hh:h≤Hmax)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.squareGuard N Hmax b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  SquarePlan x.squareFund 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride x.charge c:=by
 simp only[square,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[squareGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+N) x.upper x.level x.stride:=⟨by omega,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+N) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+N)*b∨(131071+Hmax)*b≤x.lower:=hi
 have hleft:=corner_soundB hM hN hF hG h₀
 exact⟨he,Tilt.squareDown ha hn hr (hh.trans hMax),squareCheck_sound hm _ _,hL,hL₀,hL₁,hw,
  Tilt.square_from hMax hn ha hi' hj hleft
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end
end Aster71.Bevel
end
