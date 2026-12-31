import ProximityPrize.SubmissionLower.SquareCompact
import ProximityPrize.SubmissionLower.SquareWindow
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.SquareWideBridge
import ProximityPrize.SubmissionLower.EntryRiseLeaf16
import ProximityPrize.SubmissionLower.WideLast14B20
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
section
open Contact Swell Biv Finset
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
structure WideMeter(b u a w z q₀ L₀ t₀ r₀ L₁ m e A U Y₀ M r p q δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
 two:2*U≤A
 narrow:2*Y₀≤U
 localFee:∀j≤b+u, ∃B θ,L₀≤B∧m-e*j≤θ∧θ≤ m ∧
  p*bill a w z q₀ B θ+q*cropCost A U Y₀ (M-r*j) ≤
   δ+p*bill (a-b) (w-u) (z-t₀) (q₀-r₀) (B-L₁) (θ-j)

def wideMeterTest(b u a w z q₀ t₀ r₀ G y m e A U Y₀ M r p q δ:ℕ):=
 let L₀:=a+w-y
 let L₁:=b+G
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤q₀∧L₁≤L₀∧2*U≤A∧2*Y₀≤U∧0<p) &&
 hotTest (a-b) (w-u) (z-t₀) (q₀-r₀) m &&
 Tests.check (fun j=>
  let θ:=square_anchor u w z t₀ (m-e*j) j
  let B:=a+w-trimAt b u a w z q₀ 0 t₀ r₀ 0 G y θ j
  let R:=q*cropCost A U Y₀ (M-r*j)
  decide (m-e*j≤θ∧θ≤m∧L₀≤B∧R≤δ) &&
  feeAt b u a w z q₀ t₀ r₀ B L₁ θ j ((δ-R)/p)) (b+u+1)

variable{b u a w z q₀ L₀ t₀ r₀ L₁ m e A U Y₀ M r p q δ:ℕ}

theorem wideMeterTest_sound{G y:ℕ}
  (hx:wideMeterTest b u a w z q₀ t₀ r₀ G y m e A U Y₀ M r p q δ=true):
  WideMeter b u a w z q₀ (a+w-y) t₀ r₀ (b+G) m e A U Y₀ M r p q δ:=by
 simp only[wideMeterTest,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨ha,hw,hz,hq,hL,hA,hY,_⟩,hhot⟩,hrows⟩:=hx
 refine⟨ha,hw,hz,hq,hL,hotTest_sound hhot,hA,hY,?_⟩
 intro j hj
 have hx:=Tests.checked hrows (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨hθ,hm,hlo,hr⟩,hfee⟩:=hx
 obtain⟨V,hV,hbill⟩:=feeAt_sound ha hw hfee
 let θ:=square_anchor u w z t₀ (m-e*j) j
 let R:=q*cropCost A U Y₀ (M-r*j)
 refine⟨V,θ,hlo.trans hV,hθ,hm,?_⟩
 change R≤δ at hr
 have hu:p*((δ-R)/p)≤δ-R:=by
  simpa only[Nat.mul_comm p] using Nat.div_mul_le_self (δ-R) p
 have hcap:=(Nat.add_le_add_right hu R).trans_eq (Nat.sub_add_cancel hr)
 have hsum:=Nat.add_le_add_right (Nat.mul_le_mul_left p hbill) R
 rw[Nat.mul_add,Nat.add_right_comm] at hsum
 exact hsum.trans (Nat.add_le_add_right hcap _)

structure JointShape(b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ₀ c:ℕ):Prop where
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ₀ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

def Window.jointSquare(x:Window)(N Hmax b u G a w z q₀ t₀ r₀ l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+G
 let edge:=cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l x.level x.stride
 x.squareGuard N Hmax b a d &&
 decide (x.rebate=0∧a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 edge x.charge c (max x.lower ((131071+N)*b)) N &&
 edge x.charge c (max x.lower ((131071+Hmax)*b)) Hmax &&
 edge x.charge c x.upper N && edge x.charge c x.upper Hmax

theorem Window.jointSquare_sound{x:Window}{N Hmax G l d c h L:ℕ}
  (hx:x.jointSquare N Hmax b u G a w z q₀ t₀ r₀ l d c=true)
  (hMax:Hmax≤1091)(hn:N≤h)(hh:h≤Hmax)(hl:x.lower≤L)(hr:L≤x.upper)
  (hd:(131071+h)*b≤L):
  x.rebate=0∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  JointShape b u L h l a w z q₀ (a+w-x.trim) t₀ r₀ (b+G)
   x.level x.stride x.charge c:=by
 simp only[Window.jointSquare,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨hx,hr₀,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩:=hx
 simp only[Window.squareGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+N) x.upper x.level x.stride:=
  ⟨by omega,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride
   (show L+178305-(131071+h)≤x.upper+178305-(131071+N) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 exact⟨hr₀,he,Tilt.squareDown ha hn hr (hh.trans hMax),hL,hL₀,hL₁,hw,
  Tilt.square_from hMax hn ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

end
section
open Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry
open Koala73.Loom Koala73.Pivot7101 Layers Raw Census Banner
open scoped Classical Pointwise
variable{k ι:Type} [Field k][CharP k 2130706433][Fintype ι]
 {H R:Form k}{pin msg:ι→k}{μ:ι→ℕ}
 {a w z q₀ L₀ t₀ r₀ L₁ m e A U Y₀ M r p q δ:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
theorem WideMeter.reserve_joint
  (h:WideMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e A U Y₀ M r p q δ)
  (hbox:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hH:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  p*volume a w z q₀ L₀ d n+q*(∑i,cropCost A U Y₀ (M-r*μ i)) ≤
   262144*δ+p*finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 choose B θ hlo hθ hhi hfee using fun i=>h.localFee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H)
  (z-t₀) (q₀-r₀) (B i-L₁) (θ i)
 let T (i:ι):=Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i-L₁) (θ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 let V:=stock k a w z q₀ L₀ d n
 let W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n
 have hdim:=simultaneous (V:=V) (W:=W) (P:=T) f (by
  intro F hF htest
  refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
  obtain⟨G,_,hg⟩:=modTest_zeroC.mp (htest i)
  exact⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
 change finrank k (stock k a w z q₀ L₀ d n)≤_ at hdim
 rw[stock_dim] at hdim
 obtain⟨n₀,hn₀,hbal⟩:=h.high
 have hrow (i:ι):p*finrank k (V.map (f i))+q*cropCost A U Y₀ (M-r*μ i)≤δ:=by
  have hV:V≤frame k a w z q₀ (B i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hlo i)⟩
  have hu:=modTest_boundC (H:=H) hbox h.size h.width h.cap h.joint
   (h.sloped.trans (hlo i)) (hp i) hbal ((Nat.sub_le _ _).trans ((hhi i).trans hn₀)) V hV
  have hh:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hu) (q*cropCost A U Y₀ (M-r*μ i))).trans
   (hfee i)
  rw[Nat.mul_add,Nat.add_right_comm] at hh
  exact Nat.le_of_add_le_add_right hh
 have hsum:p*(∑i,finrank k (V.map (f i)))+q*(∑i,cropCost A U Y₀ (M-r*μ i))≤262144*δ:=by
  rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=>hrow i
 calc
  _≤p*((∑i,finrank k (V.map (f i)))+finrank k W)+q*(∑i,cropCost A U Y₀ (M-r*μ i)):=
   Nat.add_le_add_right (Nat.mul_le_mul_left p hdim) _
  _=(p*(∑i,finrank k (V.map (f i)))+q*(∑i,cropCost A U Y₀ (M-r*μ i)))+
    p*finrank k W:=by rw[Nat.mul_add,Nat.add_right_comm]
  _≤_:=Nat.add_le_add_right hsum _

variable{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}{l δ₀ c:ℕ}

theorem WideMeter.archive_joint
  (h:WideMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e A U Y₀ M r p q δ)
  (shape:JointShape H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ₀ c)
  (hh:Atom R H)(hD:0<D.natDegree)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hrank:let d:=131071+D.natDegree
   let n:=limitAt d (altitude d H) m e+D.natDegree*a
   volume a w z q₀ L₀ d n ≤
    262144*δ₀+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n)):
  let d:=131071+D.natDegree
  let n:=limitAt d (altitude d H) m e+D.natDegree*a
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   d (n-altitude d H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ d n):=by
 let h₀:=D.natDegree
 let L:=altitude (131071+h₀) H
 let n:=limitAt (131071+h₀) L m e
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h₀) (n+h₀*a)
 have h₂:=residual_columnsC shape.whole (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h₀
 have h₃:=exact_rank hD (show a≤a from le_rfl) shape.labels shape.root w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) shape.labels shape.rest (w-u) (z-t₀) (q₀-r₀)
 have h₆:=store_rank hh hD h.size h.width h.cap h.joint h.sloped ht hp pin msg
  (fun i=>m-e*μ i) (131071+h₀) (n+h₀*a)
 exact Banner.paid (l+1) a n L h₀ δ₀ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ hrank h₆ shape.extra

end
end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
section
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Census Contact Step14 Tests Koala73.Protocol Plane
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
def SeedWideEnough(b u χ:ℕ):Prop:=
 0<Affine.squareFuel (Affine.squareLane χ) b u ∧
  13700000000000*(vertical u)^2*b≤1000000*(Affine.squareFuel (Affine.squareLane χ) b u+18)

instance {b u χ:ℕ}:Decidable (SeedWideEnough b u χ):=by
 unfold SeedWideEnough
 infer_instance

private theorem floor_cash_pos(u:ℕ):0<floorCash u:=by
 unfold floorCash
 split<;>decide

theorem WideEnough.toSeed{b u χ:ℕ}(h:WideEnough b u χ):SeedWideEnough b u χ:=
 ⟨(floor_cash_pos u).trans_le h.1,h.2⟩

def SquareCard.seedGood(s:SquareCard)(b u:ℕ):=
 decide (0<Affine.squareFuel (Affine.squareLane s.money) b u ∧
  b*s.a<2130706433∧s.l<18000000∧0<s.e∧b≤s.a∧u≤s.w) &&
 SquareAffine.lineChain s.money b u s.a s.w s.l s.e 0 s.xs.origin s.xs.rest &&
 DegreeSums.goodMode s.mode s.a s.w s.z b u s.t s.y s.g s.c s.xs


namespace Affine

variable{σ:Scheme}{b u:ℕ}

theorem squareFuel_le_pos(hx:0<squareFuel σ b u):
  1000000*((squareFuel σ b u:ℚ)+18)+Layers.discard b u≤σ.1.2.1:=by
 have h:720*(1000000*(squareFuel σ b u+18))+Tests.fee b u b u≤720*σ.1.2.1:=by
  unfold squareFuel at *
  omega
 have h':720*(1000000*((squareFuel σ b u:ℚ)+18))+(Tests.fee b u b u:ℚ)≤720*(σ.1.2.1:ℚ):=by
  exact_mod_cast h
 rw[fee_eq] at h'
 unfold Layers.discard
 linarith only[h']

variable{E k₀:Type} [Field E][Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
 {family:Family}{J:K→ Coord→E}{I₀:Finset K}{H:MvPolynomial Coord E}

theorem square_clear_positive(h:Full family J H b u I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (σ.1.2.1)<I₀.card)(hx:0<squareFuel σ b u):
  1000000*((squareFuel σ b u:ℚ)+18)<1000/1003*((clearSet H J I₀).card:ℚ):=by
 have hs:=h.mid_singular g.toMidSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ)+
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have hm:=mid_discard_dom h.low h.small
 linarith only[hs,hc,hm,squareFuel_le_pos hx,mid_budget_lt hn]

end Affine

end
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
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
theorem wide_select_clear(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hcash:1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18) <
   1000/1003*((clearSet H J I₀).card:ℚ))
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=wide_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=wide_bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le hcash hsum

theorem wide_auction_clear(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hcash:1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18) <
   1000/1003*((clearSet H J I₀).card:ℚ))
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:SquareReach φ H a w l n h)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:n≤k)
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=wide_regular hh g hn hgate hp hr hφ hf
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 obtain⟨⟨s₀,hs₀⟩,hG⟩:=hroof
 have hguard:Guarded E δ h k:=fun f hf' he hgt=>
  hG g.d δ hφ hf hsep hd hb hsmall f hf' he (hu.trans_lt hgt)
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=wide_bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hs₀ (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le hcash hsum

theorem wide_reject_clear(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:13700000000000*(vertical u₁)^2*b<(clearSet H J I₀).card)(hgate:1<(clearSet H J I₀).card)
  (hcash:1000000*((Affine.squareFuel (Affine.squareLane χ) b u₁:ℚ)+18) <
   1000/1003*((clearSet H J I₀).card:ℚ))
  (hp:WideSpan b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)(ρ:K→+*k₀)
  (h₀:h≠0)(hroof:SquareReach φ H a w l k h)
  (hsmall:b*a<2130706433)(hl:l<18000000)(hpos:0<e)
  {xs:Step14.Nodes}(hk₀:k≤u₁*w/(6*radius u₁))
  (chain:SquareAffine.lineChain χ b u₁ a w l e 0 xs.origin xs.rest=true)
  (hd:d≤1042)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤march k 0 xs.origin xs.rest→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨s,y,hu,hy,ho|ho⟩:=SquareAffine.line_march hpos hk₀ chain
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   refine(hcost.wideToll hp hl hμ hk).not_gt
    (wide_select_clear hh g hn hgate hcash hp hr hφ hf ρ h₀ hroof hsmall hl hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
   have hs:0<s:=by exact_mod_cast ho.step
   refine(hcost.wideToll hp hl hμ hs hk).not_gt
    (wide_auction_clear hh g hn hgate hcash hp hr hφ hf ρ h₀ hroof hsmall hl hμ hs hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<(march k 0 xs.origin xs.rest:ℚ)+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end Aster71.Swell
end
noncomputable section
namespace Aster71.SlopeTrim
set_option backward.isDefEq.respectTransparency false
open Contact Bevel Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
private theorem joint_projection
  {k E Φ ι:Type} [Field k][CharP k 2130706433][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {H R:Form k}{D:Polynomial k}{pin msg:ι→k}{μ:ι→ℕ}
  {π:Labels k →ₗ[k] Labels k}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
  {a w z q₀ L₀ t₀ r₀ L₁ Lmax l d n c spanMax:ℕ}
  {ω:Fin 4→ℕ}{bdr:ℕ→ℕ}
  (hh:Atom R H)
  (hφ:principal φ (MvPolynomial.map (algebraMap (Polynomial k) E) H))
  (hZ:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)
  (hQ:topPair H=r₀∨w-Raw.index H≤q₀-r₀)
  (hS:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hL:L₀≤Lmax)
  (hω:∀x:Shape,ord x≤w→Finsupp.weight ω x≤spanMax)
  (hf:FrameBounds.allows ⟨a,w,z,q₀,Lmax⟩ (MvPolynomial.map (algebraMap (Polynomial k) E) H))
  (hpay: ∑t∈range (spanMax+1),
   increment ⟨a,w,z,q₀,Lmax⟩ (FrameBounds.residual ⟨a,w,z,q₀,Lmax⟩
    (MvPolynomial.map (algebraMap (Polynomial k) E) H)) ω
    (weightedTotalDegree ω (MvPolynomial.map (algebraMap (Polynomial k) E) H)) t*bdr t≤c)
  (hrank:(l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
   (z-t₀) (q₀-r₀) (L₀-L₁) d (n-altitude d H) <
   finrank k (store pin msg μ H D π l a w z q₀ L₀ t₀ r₀ L₁ d n)):
  ∃t≤spanMax,∃f∈towerSpace φ pin msg μ H D π l a w d n (bdr t),
   f∈roof φ l ⟨a,w,z,q₀,Lmax⟩ ω (t+1)∧f≠0:=by
 let AB:FrameBounds:=⟨a,w,z,q₀,Lmax⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf l t (ω:=ω)
 obtain⟨t,ht,f,hy,hs,hn⟩:=square_sieve (spanMax:=spanMax) (project_faithful hφ hh)
  hZ hQ hS store_le (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>square_project (palette_mono le_rfl stock_le (store_le hP)) hL hω) hpay hrank
 refine⟨t,ht,f,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
noncomputable section
namespace Aster71.Contact.MidSeed
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Banner Biv Swell
open Bevel Step14 SlopeTrim
open scoped Classical Pointwise
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
def WideJoined(b u χ A U G T L h:ℕ):Prop:=
 ∃(s:SquareCard) (x:Window) (M r p q δ Y₀:ℕ),
  s.seedGood b u=true∧s.money≤χ∧s.mode=0∧s.y=x.trim ∧
  (s.g=G∨s.g=u∧s.y=0)∧(s.t=T∨s.t=u∧s.z=s.w) ∧
  x.lower≤L∧L≤x.upper ∧
  x.jointSquare 981 1042 b u s.g s.a s.w s.z s.w s.t u s.l s.e s.c=true ∧
  wideMeterTest b u s.a s.w s.z s.w s.t u s.g s.y x.level x.stride A U Y₀ M r p q δ=true ∧
  0<r∧M*178305≤217*178305+(r-1)*L∧0<p ∧
  262144*δ+q*(132125*cropDegree A U Y₀) ≤
   p*(262144*x.charge)+q*((M*178305-r*(L+73*b))*cropCount A U Y₀)

theorem WideJoined.of_window{b u χ A U G T L h:ℕ}(s:SquareCard)(x:Window)
  (M r p q δ Y₀:ℕ)
  (hg:s.seedGood b u=true)(hfee:s.money≤χ)(hmode:s.mode=0)(hy:s.y=x.trim)
  (hG:s.g=G∨s.g=u∧s.y=0)(hT:s.t=T∨s.t=u∧s.z=s.w)
  (hlo:x.lower≤L)(hhi:L≤x.upper)
  (hs:x.jointSquare 981 1042 b u s.g s.a s.w s.z s.w s.t u s.l s.e s.c=true)
  (hm:wideMeterTest b u s.a s.w s.z s.w s.t u s.g s.y x.level x.stride A U Y₀ M r p q δ=true)
  (hr:0<r)(hM:M*178305≤217*178305+(r-1)*x.lower)(hp:0<p)
  (hq:262144*δ+q*(132125*cropDegree A U Y₀) ≤
   p*(262144*x.charge)+q*((M*178305-r*(x.upper+73*b))*cropCount A U Y₀)):
  WideJoined b u χ A U G T L h:=by
 have hmass:=hM.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (r-1) hlo) _)
 have hcash:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (Nat.add_le_add_right hhi (73*b))) (M*178305)
 refine⟨s,x,M,r,p,q,δ,Y₀,hg,hfee,hmode,hy,hG,hT,hlo,hhi,hs,hm,hr,hmass,hp,?_⟩
 exact hq.trans (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hcash)) _)

structure WidePlan(b u n A U:ℕ):Prop where
 reduced:A+b≤292∧U+u≤128
 band:WideSpan b u
 tall:MidGrid.Quote (117768^2) b u 292 128 n
 care:∃χ,mid_cost χ≤n∧SeedWideEnough b u χ ∧
  ∀G T L h,G≤u→1≤T→3*T≤u→981≤h→h≤1042 →
   (131071+h)*b≤L→ L≤(b+u)*178305 →
   ∃A' U',A'≤A∧U'≤U∧WideJoined b u χ A' U' G T L h

private theorem settle_left{p q v cost shift charge quota space bound:ℕ}
  (hp:0<p)(h₁:p*v+q*cost≤charge+p*space)
  (h₂:charge+q*shift≤p*quota+q*bound)(h₃:bound≤cost+shift):v≤quota+space:=by
 have h:=Nat.mul_le_mul_left q h₃
 rw[Nat.mul_add] at h
 apply Nat.le_of_mul_le_mul_left _ hp
 rw[Nat.mul_add]
 omega

local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{H R:Form k}{D:Polynomial k}{S:Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

private theorem wide_altitude{h:ℕ}(hh:981≤h):
  altitude 132125 H≤altitude (131071+h) H+73*H.totalDegree:=by
 apply altitude_iff.mpr
 intro i hi
 have he:=Raw.ceiling (131071+h) H i hi
 have hdeg:Finsupp.degree i≤H.totalDegree:=le_totalDegree hi
 have hb:=Nat.mul_le_mul_left 73 hdeg
 have hmul:132125*Finsupp.degree i ≤
   (131071+h)*Finsupp.degree i+73*Finsupp.degree i:=by
  rw[←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
 change (H.coeff i).natDegree+(131071+h)*Finsupp.degree i≤_ at he
 change (H.coeff i).natDegree+132125*Finsupp.degree i≤_
 omega

theorem WideJoined.seed{χ A U G T:ℕ}
  (joined:WideJoined H.totalDegree (Raw.index H) χ A U G T
   (altitude (131071+D.natDegree) H) D.natDegree)
  (τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (site:WideSite fam jets R H)(hprice:mid_cost χ<(hits fam jets H).card)
  (hlo:981≤D.natDegree)(hhi:D.natDegree≤1042)
  (hg:Bevel.topSlope H=H.totalDegree+G)(hg₀:G≤Raw.index H)
  (ht:Clipped.endWeight H=T)(ht₀:3*T≤Raw.index H):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 let d:=131071+D.natDegree
 let L:=altitude d H
 have hd:d≤132125:=by dsimp[d];omega
 have fit:Fits fam 132125:=fun z hz=>(τ.fits z hz).trans hd
 have hmono:L≤altitude 132125 H:=altitude_mono hd H
 obtain⟨s,x,M,r,p,q,δ,Y₀,hs,hfee,hmode,htrim,hslope,hend,hi,hj,hwin,hm,hr,hM,hp,hsum⟩:=joined
 have hmoney:=lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left 1003 hfee)) hprice
 obtain⟨_,hstep,had,hshape⟩:=Window.jointSquare_sound hwin (by decide) hlo hhi hi hj
  (altitude_degree _ site.prime.ne_zero)
 rw[←htrim] at hshape
 have meter:=wideMeterTest_sound hm
 rw[SquareCard.seedGood,DegreeSums.goodMode_eq,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
 obtain⟨⟨⟨hfuel,hsmall,hl,he,hb,hw⟩,hchain⟩,hcheck⟩:=hs
 have hclear:=Affine.square_clear_positive (σ:=Affine.squareLane s.money) site.full g hmoney hfuel
 have hS:Bevel.topSlope H≤H.totalDegree+s.g:=by
  rcases hslope with hs|⟨hs,_⟩<;>omega
 have hsl:Bevel.topSlope H=H.totalDegree+s.g ∨
   s.a-H.totalDegree+(s.w-Raw.index H)≤s.a+s.w-s.y-(H.totalDegree+s.g):=by
  rcases hslope with hs|⟨hs,hy⟩
  · exact Or.inl (by omega)
  exact Or.inr (by omega)
 have hZ:Clipped.endWeight H≤s.t:=by
  rcases hend with h|⟨h,_⟩<;>omega
 have hz₀:Clipped.endWeight H=s.t∨s.w-Raw.index H≤s.z-s.t:=by
  rcases hend with h|⟨h,hz⟩
  · exact Or.inl (ht.trans h.symm)
  exact Or.inr (by rw[h,hz])
 have hQ:Bevel.topPair H≤Raw.index H:=(Bevel.index_caps H).2
 have hbox:H∈Bevel.frame k H.totalDegree (Raw.index H) s.t (Raw.index H) (H.totalDegree+s.g):=
  joint_box.mpr ⟨le_rfl,le_rfl,hZ,hQ,hS⟩
 choose μ hμ using fun i=>precision_exists site.toAtom (grid ρ i) (word ρ fam i)
 let cap:=limitAt d L x.level x.stride+D.natDegree*s.a
 let cost:= ∑i,cropCost A U Y₀ (M-r*μ i)
 have hweight:=meter.reserve_joint hbox site.toAtom hμ IRSProfile.card_index d cap
 have hright:cost+132125*cropDegree A U Y₀ <
   (M*178305-r*altitude 132125 H)*cropCount A U Y₀:=by
  by_contra! hcost
  have hshift:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (wide_altitude (H:=H) hlo)) (M*178305)
  have hcap':=(Nat.mul_le_mul_right (cropCount A U Y₀) hshift).trans hcost
  have hleft:=settle_left hp hweight hsum hcap'
  have harchive:=meter.archive_joint (D:=D) (π:=S.swap s.l)
   (pin:=grid ρ) (msg:=word ρ fam) (μ:=μ) hshape site.toAtom τ.positive hbox
   (fun P hP=>Bevel.stable_axis S P hP) hleft
  have hA:FrameBounds.allows ⟨s.a,s.w,s.z,s.w,s.a+s.w-s.y⟩ (toE H):=by
   unfold FrameBounds.allows
   dsimp only
   rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope]
   exact⟨meter.size,meter.width,hZ.trans meter.cap,hQ.trans meter.joint,hS.trans meter.sloped⟩
  have hcheck':modeCheck s.mode s.a s.w s.z H.totalDegree (Raw.index H) s.t s.y G s.c s.xs=true:=by
   rcases hslope with hEq|⟨hEq,hy⟩
   · simpa only[hEq] using hcheck
   have hzero:modeCheck 0 s.a s.w s.z H.totalDegree (Raw.index H) s.t 0
     (Raw.index H) s.c s.xs=true:=by
    simpa only[hmode,hEq,hy] using hcheck
   simpa only[hmode,hy] using modeCheck_zero hg₀ hzero
  have hmode':modeHyp s.mode (Raw.index H) s.t s.w s.z (toE H):=by
   unfold modeHyp
   rw[if_pos hmode,Clipped.base_top]
   refine⟨?_,fun h=>False.elim ?_⟩
   · rcases hend with hl'|⟨hl',hz⟩
     · exact Or.inr (ht.trans hl'.symm)
     exact Or.inl ⟨hl',hz,by omega⟩
   have hu:6≤Raw.index H:=site.band.2.2.1
   omega
  obtain⟨Φ,hΦ,hAlg,ψ,hψ,hff⟩:=field site.full.prime
  obtain⟨ω,Kmax,K₀,hω,hK,hcharge,hreach⟩:=modeReady hcheck' hψ
   (base_ne site.prime.ne_zero) hA (base_degree H) (base_index H)
   ((SlopeTrim.base_pair H).le.trans hQ) ((SlopeTrim.base_slope H).trans hg)
   site.full.derivative (Plane.partial_width site.full.derivative)
   ((Banner.width_bound _).trans site.full.index.le) hmode'
  obtain⟨i,hi,P,hP,hroof,hP₀⟩:=SlopeTrim.joint_projection
   (D:=D) (π:=S.swap s.l) (d:=d) (n:=cap) (μ:=fun i=>x.level-x.stride*μ i)
   (pin:=grid ρ) (msg:=word ρ fam)
   (bdr:=fun j=>march (K₀ j) 0 s.xs.origin s.xs.rest)
   site.toAtom hψ hz₀ (Or.inr le_rfl) hsl le_rfl hω hA hcharge harchive
  have hk:=hK i hi
  rw[base_index] at hk
  exact wide_reject_clear (a:=s.a) (w:=s.w) (l:=s.l) (xs:=s.xs) site.full g
   site.strong site.plural hclear site.band site.short hψ hff ρ
   hP₀ (hreach i hi P hP₀ hroof) hsmall hl he hk hchain hhi hstep
   (fun z hz j k h₁ h₂=>τ.wide_further site.band.2.2.2 hμ hψ had hP hz h₁ h₂)
 obtain⟨F,hF,hF₀,hcontact⟩:=
  split_crop (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i=>M-r*μ i) meter.two meter.narrow hright
 have hM':=hM.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (r-1) hmono) _)
 exact⟨F,assemble fit site.prime.ne_zero hr hM' hμ hF hF₀ hcontact⟩

theorem WidePlan.seed{n A U:ℕ}(plan:WidePlan H.totalDegree (Raw.index H) n A U)
  (τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (hh:Rich fam jets R H n)(hshort:ShortEq k (toE H))
  (hlo:981≤D.natDegree)(hhi:D.natDegree≤1042):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 let d:=131071+D.natDegree
 have hd:d≤132125:=by dsimp[d];omega
 have fit:Fits fam 132125:=fun z hz=>(τ.fits z hz).trans hd
 by_cases htall:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exfalso
   exact(not_lt_of_ge (Nat.cast_le.mpr hh.large.le:(n:ℚ)≤(hits fam jets H).card))
    ((MidPair.tall_cost hh.toAtom hh.full g fit htall).trans_lt plan.tall.basic)
 have htop:=(altitude_mono hd H).trans (le_of_lt (lt_of_not_ge htall))
 obtain⟨χ,hχ,he,hcover⟩:=plan.care
 have hinc:=hχ.trans_lt hh.large
 have hclear:=Affine.square_clear_positive (σ:=Affine.squareLane χ) hh.full g hinc he.1
 have hcash:1000000*(Affine.squareFuel (Affine.squareLane χ) H.totalDegree (Raw.index H)+18) <
   (clearSet (toE H) jets (hits fam jets H)).card:=by exact_mod_cast mid_restore hclear
 have hplural:1<(clearSet (toE H) jets (hits fam jets H)).card:=by omega
 have site:WideSite fam jets R H:=⟨hh.toAtom,hh.full,hshort,plan.band,he.2.trans_lt hcash,hplural⟩
 obtain⟨hs₀,hs₁⟩:=Bevel.slope_range H
 have hs:Bevel.topSlope H-H.totalDegree≤Raw.index H:=by omega
 have hcut:Clipped.endWeight H≤Raw.index H/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have ho:Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw[Clipped.tag_eq]
  rw[Contact.ord_eq] at ho
  omega
 have ht₀:Clipped.endWeight H≠0:=by
  rw[←Clipped.base_top (E:=E),Clipped.endWeight_eq]
  exact fun h=>hh.full.derivative (pderiv_eq_zero_of_degreeOf_eq_zero h)
 have ht₁:3*Clipped.endWeight H≤Raw.index H:=by omega
 obtain⟨A',U',hA,hU,card⟩:=hcover _ _ _ _ hs (by omega) ht₁ hlo hhi
  (altitude_degree _ hh.prime.ne_zero) htop
 obtain⟨F,hF⟩:=card.seed τ g site hinc hlo hhi (Nat.add_sub_of_le hs₀).symm hs rfl ht₁
 exact⟨F,hF.nonzero,hF.degree.trans hA,hF.width.trans hU,hF.height,hF.hits⟩

end Aster71.Contact.MidSeed
end
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

namespace Aster71.Contact.MidSeed.WideSchedule
open Bevel Swell
structure Row where
  card : SquareCard
  window : Bevel.Window
  order : ℕ
  slope : ℕ
  left : ℕ
  right : ℕ
  bill : ℕ
  crop : ℕ

def Row.test (b u χ A U i : ℕ) (x : Row) : Bool :=
  let s := x.card
  let w := x.window
  let M := x.order
  let r := x.slope
  let p := x.left
  let q := x.right
  let δ := x.bill
  let trimRight := x.crop
  decide (s.money ≤ χ ∧ s.mode = 0 ∧ s.y = w.trim ∧ s.y = 0 ∧
    s.g = u ∧ s.t = u ∧ s.z = s.w ∧ w.lower = i ∧
    0 < r ∧ M*178305 ≤ 217*178305+(r-1)*w.lower ∧ 0 < p ∧
    262144*δ+q*(132125*cropDegree A U trimRight) ≤
      p*(262144*w.charge)+q*((M*178305-r*(w.upper+73*b))*cropCount A U trimRight)) &&
  s.seedGood b u &&
  w.jointSquare 981 1042 b u s.g s.a s.w s.z s.w s.t u s.l s.e s.c &&
  wideMeterTest b u s.a s.w s.z s.w s.t u s.g s.y w.level w.stride A U trimRight M r p q δ

variable {b u χ A U i j k G T L h : ℕ}

theorem Row.sound {x : Row} (hx : x.test b u χ A U i = true)
    (hl : i ≤ L) (hr : L ≤ x.window.upper) :
    WideJoined b u χ A U G T L h := by
  simp only [Row.test,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨hfee,hmode,htrim,hy,hg,ht,hz,hi,hr₀,hM,hp,hpay⟩,hcard⟩,hwindow⟩,hmeter⟩ := hx
  exact WideJoined.of_window x.card x.window x.order x.slope x.left x.right x.bill x.crop
    hcard hfee hmode htrim (Or.inr ⟨hg,hy⟩) (Or.inr ⟨ht,hz⟩)
    (hi.trans_le hl) hr hwindow hmeter hr₀ hM hp hpay

def tests (b u χ A U j : ℕ) : ℕ → List Row → Bool
  | i, [] => decide (j ≤ i)
  | i, x::xs => x.test b u χ A U i && tests b u χ A U j (x.window.upper+1) xs

def Band (b u χ A U i j : ℕ) : Prop :=
  ∀ G T L h, i ≤ L → L < j → WideJoined b u χ A U G T L h

theorem band_of {xs : List Row} (hx : tests b u χ A U j i xs = true) :
    Band b u χ A U i j := by
  intro G T L h hl hr
  induction xs generalizing i with
  | nil =>
    simp only [tests,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    simp only [tests,Bool.and_eq_true] at hx
    by_cases hy : L ≤ x.window.upper
    · exact x.sound hx.1 hl hy
    · exact ih hx.2 (by omega)


-- The n points after the initial step at one use the nearest integers to
-- 10^12 * (i/n)^(29/20). The complete row still passes Row.test.
private def fractions (n : ℕ) : List ℕ :=
  if n=3 then [203317228327,555479037573,1000000000000] else
  if n=6 then [74418461433,203317228327,366021423986,555479037573,767692315206,1000000000000] else
  if n=10 then [35481338923,96937874666,174512210378,264842078395,366021423986,476781409344,596200255786,723569881541,858324755921,1000000000000] else
  if n=16 then [17948411797,49036506119,88277869733,133971682817,185153758103,241182247673,301590865196,366021423986,434187847532,505854974515,580825157189,658929319071,740020730543,823970525855,910664382089,1000000000000] else
  if n=27 then [8404706304,22962334316,41337895335,62734946129,86701986538,112938458313,141226013462,171396923834,203317228327,236876807903,271983110015,308556961183,346529652301,385840839379,426436988403,468270195683,511297274815,555479037573,600779718907,647166510975,694609181051,743079754874,792552251740,843002460955,894407751739,946746910405,1000000000000] else
  if n=48 then [3649221339,9969966511,17948411797,27238751225,37644948912,49036506119,61318618800,74418461433,88277869733,102849031354,118091761102,133971682817,150458963839,167527403540,185153758103,203317228327,221999063201,241182247673,260851252993,280991834395,301590865196,322636199314,344116556240,366021423986,388340976544,411066003186,434187847532,457698354691,481589825176,505854974515,530486897669,555479037573,580825157189,606519314588,632555840655,658929319071,685634568286,712666625227,740020730543,767692315206,795676988294,823970525855,852568860710,881468073097,910664382089,940154137678,969933813482,1000000000000] else
  if n=80 then [1739880893,4753494684,8557469072,12986930198,17948411797,23379694497,29235577491,35481338923,42089247145,49036506119,56303956290,63875207746,71736036827,79873951564,88277869733,96937874666,105845026226,114991211954,124369028031,133971682817,143792917754,153826941814,164068376663,174512210378,185153758103,195988628333,207012693866,218222066604,229613075573,241182247673,252926290709,264842078395,276926637027,289177133604,301590865196,314165249405,326897815762,339786197968,352828126852,366021423986,379363995861,392853828575,406488982972,420267590183,434187847532,448248014763,462446410562,476781409344,491251438275,505854974515,520590542655,535456712337,550452096029,565575346961,580825157189,596200255786,611699407151,627321409421,643065092983,658929319071,674912978456,691014990200,707234300491,723569881541,740020730543,756585868693,773264340253,790055211671,806957570751,823970525855,841093205156,858324755921,875664343835,893111152353,910664382089,928323250228,946086989968,963954849991,981926093953,1000000000000] else
  if n=128 then [880127405,2404578932,4328838299,6569503244,9079293392,11826734764,14788962306,17948411797,21291055042,24805360553,28481636374,32311591586,36288031081,40404635733,44655799544,49036506119,53542233044,58168876593,62912691505,67770242197,72738362746,77814123731,82994804495,88277869733,93660949586,99141822590,104718400980,110388717940,116150916492,122003239750,127944022341,133971682817,140084716916,146281691549,152561239428,158922054231,165362886262,171882538514,178479863117,185153758103,191903164458,198727063442,205624474122,212594451121,219636082548,226748488084,233930817229,241182247673,248501983789,255889255241,263343315688,270863441573,278448931008,286099102723,293813295088,301590865196,309431188015,317333655575,325297676222,333322673906,341408087517,349553370257,357757989051,366021423986,374343167790,382722725326,391159613132,399653358965,408203501387,416809589358,425471181859,434187847532,442959164334,451784719213,460664107793,469596934086,478582810199,487621356076,496712199232,505854974515,515049323865,524294896097,533591346680,542938337537,552335536845,561782618849,571279263682,580825157189,590419990765,600063461193,609755270490,619495125763,629282739065,639117827262,649000111898,658929319071,668905179316,678927427478,688995802611,699110047861,709269910366,719475141153,729725495040,740020730543,750360609788,760744898416,771173365504,781645783483,792161928055,802721578118,813324515695,823970525855,834659396651,845390919048,856164886857,866981096678,877839347829,888739442296,899681184669,910664382089,921688844193,932754383059,943860813160,955007951311,966195616618,977423630438,988691816327,1000000000000] else
  []

private def meshNodes (last : ℕ) : List ℕ → ℕ → List Node
  | [], _ => []
  | s::ss,v => ⟨(last*s+500000000000)/1000000000000,v%2147483648⟩ ::
      meshNodes last ss (v >>> 31)

-- Low fields: mesh length, a, w, l, e, c, origin, lower, upper, level,
-- charge, order, slope, crop, and a weight flag. The remaining fields
-- store optional left/right/bill weights, then 31-bit node heights.
def meshRow (u χ v : ℕ) : Row :=
  let n := v%256
  let a := (v >>> 8)%2^21
  let w := (v >>> 29)%2^19
  let l := (v >>> 48)%2^21
  let e := (v >>> 69)%2^13
  let c := (v >>> 82)%2^87
  let origin := (v >>> 169)%2^28
  let lo := (v >>> 197)%2^23
  let hi := (v >>> 220)%2^23
  let level := (v >>> 243)%2^20
  let charge := (v >>> 263)%2^76
  let order := (v >>> 339)%2^10
  let slope := (v >>> 349)%2^5
  let crop := (v >>> 354)%2^6
  let simple := (v >>> 360)%2=0
  let left := if simple then 1 else (v >>> 361)%2^6
  let right := if simple then 0 else (v >>> 367)%2^55
  let bill := if simple then charge else (v >>> 422)%2^81
  let h := if simple then v >>> 361 else v >>> 503
  ⟨⟨a,w,w,l,e,c,u,u,0,0,χ,⟨origin,⟨1,h%2147483648⟩ ::
      meshNodes (u*w/6) (fractions n) (h >>> 31)⟩⟩,
    ⟨lo,hi,0,level,e,charge,0,0,0,0⟩,order,slope,left,right,bill,crop⟩

theorem mesh_band {xs : List ℕ}
    (hx : tests b u χ A U j i (xs.map (meshRow u χ)) = true) :
    Band b u χ A U i j :=
  band_of hx

theorem Band.append (h₁ : Band b u χ A U i j) (h₂ : Band b u χ A U j k) :
    Band b u χ A U i k := by
  intro G T L h hl hr
  rcases lt_or_ge L j with hh | hh
  · exact h₁ G T L h hl hh
  · exact h₂ G T L h hh hr

theorem plan_of {n : ℕ}
    (band : Band b u χ A U (132052*b) ((b+u)*178305+1))
    (limits : (A+b ≤ 292 ∧ U+u ≤ 128) ∧ WideSpan b u ∧
      MidGrid.Quote (117768^2) b u 292 128 n ∧ mid_cost χ ≤ n ∧ SeedWideEnough b u χ) :
    WidePlan b u n A U := by
  obtain ⟨hbound,hspan,htall,hcost,hcash⟩ := limits
  refine ⟨hbound,hspan,htall,χ,hcost,hcash,?_⟩
  intro G T L h _ _ _ hlo _ hl hr
  have hb := Nat.mul_le_mul_right b (show 132052 ≤ 131071+h by omega)
  exact ⟨A,U,le_rfl,le_rfl,band G T L h (hb.trans hl) (by omega)⟩

end Aster71.Contact.MidSeed.WideSchedule
