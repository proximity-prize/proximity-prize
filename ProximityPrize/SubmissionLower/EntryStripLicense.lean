import ProximityPrize.SubmissionLower.EntryAutoPort
import ProximityPrize.SubmissionLower.EntryReachFinal
import ProximityPrize.SubmissionLower.EntryDualCut
import ProximityPrize.SubmissionLower.EntrySeedApply
import ProximityPrize.SubmissionLower.EntryStripAccess
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
section
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {B:Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w q r t:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}{e:J→ℕ}
 {l:ℕ}{f ε κ:ℚ}
namespace ReachTested
variable(h:ReachTested B H b u l S y e f κ)
include h

theorem residual_cluster[Infinite E](hm:ReachMargin B b u l a w S.card f κ ε)
  (hp:DoubleCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε+(0:ℕ)*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_cluster hV.cap hp hH j i
 by_cases h₀:residual D H V j 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end ReachTested

end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ σ₁ σ₂:ℚ}
namespace Supply
variable(h:Supply T y a w N P σ)
include h
theorem reach_cluster_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ReachTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ReachMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a r 0 L)),
   partAt H D (h.spaces j) (j+1) 0 i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a r 0 L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t 0 ε) (density f S.card) S e i (j+1):=by
 rw[Nat.cast_sum]
 refine sum_le_sum fun i _=> ?_
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 rcases hp with hp|hp
 · exact hd.residual_bound hm hp (h.proper j hj) hS hD i
 · exact hd.residual_cluster hm hp (h.proper j hj) hS hD i

theorem reach_cluster_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ReachTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ReachMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.matched H D r L:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a r 0 L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.reach_cluster_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r 0 L) hn
 exact h₀.trans h₁

end Supply
end
section
variable{s κ ε τ f σ ρ₀:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem ReachGate.cluster_bill{L₀:ℕ}(h:ReachGate a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ReachGauge B b u l s)
  (ht:ReachTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):hh.Billed H D b u r t σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.reach_cluster_bill hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact⟨L₀,hl₀,hb₀,lt_of_le_of_lt (add_le_add le_rfl h₁) h₂⟩

theorem ReachLicensed.cluster_bill(h:ReachLicensed a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ReachGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (190000/(l:ℚ))):hh.Billed H D b u r t σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ReachTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.cluster_bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
variable{mode:ℕ}
structure PortReach(mode a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ReachvRate u:ℚ)≤ s
 second:6040≤ s
 pos:0<ReachcostH b u s
 cap:ReachcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ReachvRate u
 margin:190000*ReachcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:PortValid mode a (ReachcostH b u s) (ReachcostM b u s b u) (ReachcostM b u s r t)
  (ReachcostM b u s (a+3) (w+3)+ε+z*ReachcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace PortReach

theorem blend(h₁:PortReach mode a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:PortReach mode a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  PortReach mode a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=ReachcostH_blend hs hb he u
 have hk:=Reachself_blend hs hb he u
 have hm:=ReachcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  PortValid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (ReachcostM_blend hs hb he ..) (Reachcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:PortReach mode a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ReachGauge B b u l s:=by
 exact Reachgauge hu hb h.first h.second hl hl' he

theorem fit(hg:ReachGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  ReachMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end PortReach
def PortReachLicensed(mode a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧ReachGauge B b u l s∧PortReach mode a w b u r t z n m L₀ s f κ ε τ σ
theorem PortReachLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:PortReach mode a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:PortReach mode a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  PortReachLicensed mode a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=reach_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=PortReach.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{mode a b u m n l j r t z s d c A B f κ h k p q ε L₀:ℕ}{D:Window}{x:ℚ}
def portReachI(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ:=1):=
 let k:=Reachmv b u s b u
 let c:=Reachmv b u s r t
 let y:=Reachmv b u s 144503 63003
 0<b∧0<u ∧
  33*ReachvRate u≤ s∧6040≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ReachvRate u ∧
  190000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  portValidI mode (occI 144500 63000 b u r t 0) (Reachhv b u s) k c (y+ε) (720*n) f κ
   (depthBound 144500 r 0 L₀) m B j

instance:Decidable (portReachI mode b u r t n m L₀ s f κ ε p q B j):=by
 unfold portReachI;dsimp only;infer_instance

theorem portReachI.sound(hg:portReachI mode b u r t n m L₀ s f κ ε p q B j):
  PortReach mode 144500 63000 b u r t 0 n m L₀ s f κ ε ((p:ℚ)/q) B:=by
 obtain⟨hb,hu,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Reachhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Reachmv_eq hs]
   exact_mod_cast hk
 · rw[←Reachmv_eq hs]
   exact reachMargin hg'.2.2.2.1 hq he
 rw[←Reachhv_eq hs,←Reachmv_eq hs,←Reachmv_eq hs,←Reachmv_eq hs,density_eq,
  ←occI_eq hb hu (show 0*b≤144500 by simp) (show 0*u≤63000 by simp) r t]
 simpa only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] using
  hg'.sound

def portReachWindowI(mode:ℕ)(D:Window)(u r t n f B:ℕ):=
 let κ:=max (Reachmv D.lo u D.left D.lo u) (Reachmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ReachvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  portReachI mode D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first ∧
  portReachI mode D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last

instance:Decidable (portReachWindowI mode D u r t n f B):=by
 unfold portReachWindowI;dsimp only;infer_instance

theorem portReachWindowI.sound(h:portReachWindowI mode D u r t n f B)
  (hu:3≤u)(hl:D.lo≤b)(Reachhv:b≤D.hi):
  PortReachLicensed mode 144500 63000 b u r t 0 n f B:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact PortReachLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Reachhv

end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
section
variable{mode b₀ r₀ t₀ ε₀:ℕ}{σ σ':ℚ}
theorem port_reach{f:ℚ}(h:PortReachLicensed mode 144500 63000 b u r t 0 n f σ)
  (hm:mode≤1)
  (hs:σ+(if mode=0 then 0 else (occupancy 144500 63000 b u r t 0 144500:ℚ))≤σ'):
  ReachLicensed 144500 63000 b u r t 0 n f σ':=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,hp⟩:=h
 exact⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,
  hp.first,hp.second,hp.pos,hp.cap,hp.horizontal,hp.vertical,hp.margin,
  PortValid.convert hp.valid hm hs,hp.size⟩
def ExtPortCost(b u r t n:ℕ)(σ:ℚ):Prop:=
 PortCost 1 b u r t n σ ∨
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
  PortReachLicensed 1 144500 63000 b u r t 0 n 6112100000 σ

def ExtCost(b u r t n:ℕ)(σ:ℚ):Prop:=
 DualCost b u r t n σ ∨
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
  ReachLicensed 144500 63000 b u r t 0 n 6112100000 σ

theorem ExtPortCost.convert(h:ExtPortCost b u r t n σ):
  ExtCost b u r t n (σ+(occupancy 144500 63000 b u r t 0 144500:ℚ)):=by
 rcases h with h|⟨h₁,h₂⟩
 · exact Or.inl (h.convert Dp le_rfl)
 exact Or.inr ⟨h₁,port_reach h₂ Dp le_rfl⟩

def Port.extValid(D:Port)(u r t n B:ℕ):Prop:=
 if D.kind=3 then coupledLight D.win.lo u 0 0 0 ∧
  portReachWindowI 1 D.win u r t n 6112100000 B
 else D.valid 1 u r t n B

variable{D₁:Port}{B:ℕ}
instance:Decidable (D₁.extValid u r t n B):=by
 unfold Port.extValid
 infer_instance

theorem Port.extSound(h:D₁.extValid u r t n B)(hu:3≤u)
  (hl:D₁.win.lo≤b)(hv:b≤D₁.win.hi):ExtPortCost b u r t n B:=by
 unfold Port.extValid at h
 split at h
 · exact Or.inr ⟨h.1.sound hl,h.2.sound hu hl hv⟩
 exact Or.inl (Port.sound h hu hl hv)

def ExtPortCost0(b u r t n:ℕ)(σ:ℚ):Prop:=
 PortCost 0 b u r t n σ ∨
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
  PortReachLicensed 0 144500 63000 b u r t 0 n 6112100000 σ

theorem ExtPortCost0.convert(h:ExtPortCost0 b u r t n σ):ExtCost b u r t n σ:=by
 rcases h with h|⟨h₁,h₂⟩
 · exact Or.inl (h.convert Dp (by simp))
 exact Or.inr ⟨h₁,port_reach h₂ Dp (by simp)⟩

def Port.extValid0(D:Port)(u r t n B:ℕ):Prop:=
 if D.kind=3 then coupledLight D.win.lo u 0 0 0 ∧
  portReachWindowI 0 D.win u r t n 6112100000 B
 else D.valid 0 u r t n B

instance:Decidable (D₁.extValid0 u r t n B):=by
 unfold Port.extValid0
 infer_instance

theorem Port.extSound0(h:D₁.extValid0 u r t n B)(hu:3≤u)
  (hl:D₁.win.lo≤b)(hv:b≤D₁.win.hi):ExtPortCost0 b u r t n B:=by
 unfold Port.extValid0 at h
 split at h
 · exact Or.inr ⟨h.1.sound hl,h.2.sound hu hl hv⟩
 exact Or.inl (Port.sound h hu hl hv)

end
section
variable{R D₀:MvPolynomial Coord E}
variable{σ σ₁ σ₂:ℚ}
structure ReadyFactor(k:Type) [Field k] (f:Family)
  {E:Type} [Field E][Algebra (Polynomial k) E](y:K→ Coord→E)
  (R:MvPolynomial Coord E)(b u:ℕ)(T:Finset K):Prop where
 incidence:Incidence f y R b u T
 active:3∈R.vars
 degree:b≤292
 weight:u≤128
 box:PolyBox k 1100000000 R
 access:Accessible (Ideal.span {R})

theorem ReadyFactor.low(a:ReadyFactor k f jets R b u T):3≤u:=
 a.incidence.mem_index a.active

theorem ReadyFactor.dual_empty(a:ReadyFactor k f jets R b u T)
  (g:MidConcrete k f jets):ThinClear g R T b u:=by
 intro B l σ hg P ht
 have hs:Speeds B l 296 123:=hg.speed
 have hsub:incident P T jets⊆f.labels:=incident_sub.trans a.incidence.inside
 rcases ht.charge with ⟨h,he⟩|⟨h,_,⟨Q,hQ,hq,htan⟩,he⟩
 · have h₀:Trace B P (incident P T jets) jets l 296 123 190000:=by
    refine⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun h'=>h.excess ?_⟩
    exact cap_mono h' (fun _=>le_rfl)
     (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (coeff_nonneg h.dim_eq.le))
   exact Frob.Curve.curve_exit g.supply hsub h₀ hs Dp Dp he
 exact Frob.speed_exit g.supply hsub h Dp hs Dp Dp
  he hq htan Frob.Bands.residue_estimate





theorem ReadyFactor.reach_empty(a:ReadyFactor k f jets R b u T)
  (g:MidConcrete k f jets):ReachClear g R T b u:=by
 intro B l σ hg P ht
 have hs:Speeds B l 302 127:=hg.speed
 have hsub:incident P T jets⊆f.labels:=incident_sub.trans a.incidence.inside
 rcases ht.charge with ⟨hc,ht⟩|⟨hc,_,ht⟩
 · exact Frob.Curve.curve_exit g.supply hsub hc hs Dp Dp ht
 exact Frob.surface_exit g.supply hsub hc Dp hs Dp Dp ht


theorem ReadyFactor.bill(a:ReadyFactor k f jets R b u T)
  (g:MidConcrete k f jets)
  (hp:DoubleCap D₀ r t)(hD:∀x∈T,eval (jets x) D₀≠0)
  (hn:0<n)(h₁:n≤T.card)
  (hcst:ExtCost b u r t n σ):
  g.supply.Billed R D₀ b u r t σ:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.access
 obtain⟨S,hS',hs⟩:=exists_subset_card_eq h₁
 have hS:=hS'
 have hv:∀x∈S,eval (jets x) D₀≠0:=fun x hx=>hD x (hS' hx)
 have hh:∀x∈S,eval (jets x) R=0:=fun x hx=>h.vanishes x (hS hx)
 have hS₀:=card_pos.mp (hs.symm ▸ hn:0<S.card)
 rcases hcst with hcst|⟨cheap,h₀⟩
 swap
 · have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
    Dp cheap
   refine h₀.cluster_bill g.supply (Or.inr hp) h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l s hg e ho hw
   obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
   have ht:ReachClear g R T b u:=a.reach_empty g
   have hi:=a.active
   have hb:=a.degree
   have hR:=a.box
   have hj:=g.jets_at h.inside
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hspeed:Speeds B l 302 127:=hg.speed
   have hmodel:=h.toTypeCap.model hg.toRoom
   have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
   have hmax:=g.rates.bounds.2.2.1
   have hc:=g.rates.bounds.2.2.2.1
   have hl:=hg.scale
   refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
   · exact(hj.reach_surface hspeed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
      ((Nat.mul_le_mul_left _ (by decide:126≤127)).trans (hspeed.vertical.trans hg.flat.le)) hg.enlarged (ht hg) hmodel.law hi hb a.weight h.prime hR le_rfl
      ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩).sub hS
   · exact(hj.reach_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS
 rcases hcst with h₀|⟨cheap,bound⟩
 · refine h₀.cluster_bill g.supply (Or.inr hp) h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   exact hb.mid_scene g.rates Dp hj ho hw (by positivity)
    (hb.mid_ordinary g.rates Dp hj)
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  Dp cheap
 rcases bound with h₀|⟨hu,h₀⟩
 · refine h₀.cluster_bill g.supply (Or.inr hp) h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
   refine hb.mid_scene g.rates Dp hj ho hw (by positivity) ?_
   exact hb.broad_solid g.rates g.properties hj a.box le_rfl
    ⟨V,hV,hdeg.trans Dp,hsf,hv⟩
 refine h₀.cluster_bill g.supply (Or.inr hp) h.toTypeCap a.active hd ha (by positivity)
  (hS.trans h.inside) hs hS₀ hv hh ?_
 intro B l s hg e ho hw
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
 have ht:ThinClear g R T b u:=a.dual_empty g
 have hi:=a.active
 have hb:=a.degree
 have hR:=a.box
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 296 123:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.thin_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hg.enlarged (ht hg) hmodel.law hi hb (by omega) h.prime hR le_rfl
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS






def NarrowClaim(b u r t n m:ℕ):Prop:=
 ∃l v σ σ',l≤b∧v≤u∧PortCost 1 b u 0 0 n σ∧ExtPortCost r t l v m σ' ∧
  (occupancy 144500 63000 r t l v 0 144500:ℚ)+σ+σ'≤ midLongSum


end
end Aster71.Contact.Entry
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.MidSeed
open MvPolynomial Finset Koala73.Geometry Koala73.Loom ProximityPrize.Benchmark
open Koala73.Protocol Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{H F D:Form k}{A U:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
theorem Residual.more(s:Residual ρ fam E H F A U)(g:MidConcrete k fam jets)
  (hH₀:H≠0)(hDH:H∣D)(hD:D∣H*F)(W:Trial)
  (hl:A-(D.totalDegree-H.totalDegree)+W.price (U-(Raw.index D-Raw.index H)) <
   (Raw.rest fam jets D).card):
  ∃G,G∣F∧Excess fam jets (H*F) D G W:=by
 obtain⟨Q,rfl⟩:=hDH
 obtain⟨J,hJ⟩:=hD
 have hF:F=Q*J:=mul_left_cancel₀ hH₀ (by simpa only[mul_assoc] using hJ)
 have hQ₀:Q≠0:=left_ne_zero_of_mul (hF ▸ s.nonzero)
 have hJ₀:J≠0:=right_ne_zero_of_mul (hF ▸ s.nonzero)
 have hd:=s.degree
 rw[hF,totalDegree_mul_of_isDomain hQ₀ hJ₀] at hd
 have hu:=s.width
 rw[hF,index_mul hQ₀ hJ₀] at hu
 rw[totalDegree_mul_of_isDomain hH₀ hQ₀,index_mul hH₀ hQ₀] at hl
 have hmass:J.totalDegree≤A-((H.totalDegree+Q.totalDegree)-H.totalDegree):=by omega
 have hw:Raw.index J≤U-((Raw.index H+Raw.index Q)-Raw.index H):=by omega
 have hx:locus jets (Raw.rest fam jets (H*Q)) J=Raw.rest fam jets (H*Q):=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hq⟩:=mem_filter.mp hz
  have hf:=s.hits z hz
  rw[hJ,map_mul,map_mul] at hf
  exact(mul_eq_zero.mp hf).resolve_left hq
 by_contra! none
 have hg:∀G,Atom J G →
   (locus jets (Raw.rest fam jets (H*Q)) G).card≤W.price (Raw.index G):=by
  intro G atom
  apply le_of_not_gt
  intro large
  have hgf:G∣F:=by
   rw[hF]
   exact atom.divides.trans (dvd_mul_left ..)
  have hgd:(H*Q)*G∣H*F:=by
   rw[hJ]
   exact mul_dvd_mul_left _ atom.divides
  exact none G hgf ⟨⟨atom.prime,hgf.trans (dvd_mul_left ..),atom.positive⟩,hgd,large⟩
 have hb:=Raw.spread (T:=Raw.rest fam jets (H*Q)) W hJ₀
  (g.jets.values.mono (filter_subset _ _)) hg
 rw[hx] at hb
 exact hl.not_ge (hb.trans (Nat.add_le_add hmass (W.price_mono hw)))

end Aster71.Contact.MidSeed
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests JointSeed.Ordinary
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def mixture(p q b u:ℕ):ℕ:=b+(p*b+q*u)*1000000000000

theorem mixture_mono(hb:b≤A)(hu:u≤U):mixture p q b u≤ mixture p q A U:=by
 unfold mixture
 gcongr

private theorem mixed_spread {y:K→ Coord→E} (hn:F≠0)
  (hj:Set.InjOn (fun z => y z 0) (T:Set K))
  (h : ∀ H,Atom F H→(locus y T H).card≤ mixture p q H.totalDegree (Raw.index H)) :
  (locus y T F).card≤ mixture p q F.totalDegree (Raw.index F):=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => exact False.elim (hn rfl)
 | h₂ F hF => simp [locus_unit hF]
 | h₃ F H hF hp ih =>
  have h₀:(locus y T H).card≤ mixture p q H.totalDegree (Raw.index H):=by
   rcases Nat.eq_zero_or_pos (Raw.index H) with he|he
   · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
   exact h H ⟨hp,dvd_mul_right ..,he⟩
  have h₁:=ih hF (fun G hG =>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,index_mul hp.ne_zero hF]
  refine (card_union_le ..).trans ((Nat.add_le_add h₀ h₁).trans_eq ?_)
  unfold mixture
  ring

structure Selected(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E)(T:Finset K)(G H:Form k)
  (A U p q:ℕ):Prop extends Atom G H where
 inc:Incidence f y (MvPolynomial.map (algebraMap (Polynomial k) E) H)
  H.totalDegree (Raw.index H) (locus y T H)
 degree:H.totalDegree≤A
 weight:Raw.index H≤U
 box:PolyBox k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H)
 pay:mixture p q H.totalDegree (Raw.index H)<(locus y T H).card
 access:3∈(MvPolynomial.map (algebraMap (Polynomial k) E) H).vars →
  Accessible (Ideal.span {MvPolynomial.map (algebraMap (Polynomial k) E) H})

/-- Independently charge degree and index. Descent is needed only for an active
    equation that is reducible over the separable closure. -/
theorem mixed_select(g:MidConcrete k f jets)(hT:T⊆f.labels)(h₀:F≠0)
  (hb:F.totalDegree≤A)(hw:Raw.index F≤U)(hA:A≤292)
  (hh:altitude d F≤1100000000)
  (hpay:mixture p q A U<(locus jets T F).card):
  ∃G H:Form k,Selected k f jets T G H A U p q:=by
 have aux:∀i:ℕ, ∀F:Form k,F≠0→F.totalDegree≤A→Raw.index F≤ i →
   i≤U→altitude 0 F≤1100000000 →
   mixture p q F.totalDegree (Raw.index F)<(locus jets T F).card →
   ∃G H:Form k,Selected k f jets T G H A U p q:=by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih=>
   intro R hn hdeg hw hi hh hm
   by_contra none
   refine hm.not_ge (mixed_spread hn (g.jets.values.mono hT) ?_)
   intro H a
   by_contra! h
   have hb':=(degree_factor hn a.divides).trans hdeg
   have hw':=(index_factor hn a.divides).trans hw
   have hx:PolyBox k 1100000000 (toE H):=
    polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
   have ht:Incidence f jets (toE H) H.totalDegree (Raw.index H) (locus jets T H):=
    ⟨a.typeCap,(filter_subset _ _).trans hT,card_pos.mp ((Nat.zero_le _).trans_lt h),
     fun z hz=>(mem_filter.mp hz).2⟩
   apply none
   refine⟨R,H,a,ht,hb',hw'.trans hi,hx,h,?_⟩
   intro ha
   by_contra hna
   obtain⟨J,hJ,hbJ,huJ,hJ₀,hvan⟩:=trace_down ht.toTypeCap (hb'.trans hA) ha hx hna
   have hp:=a.positive
   have hsub:locus jets T H⊆locus jets T J:=
    fun z hz=>mem_filter.mpr ⟨(mem_filter.mp hz).1,hvan _ (mem_filter.mp hz).2⟩
   exact none (ih (Raw.index J) (by omega) J hJ (by omega) le_rfl (by omega) hJ₀
    ((mixture_mono (by omega) (by omega)).trans_lt (h.trans_le (card_le_card hsub))))
 exact aux U F h₀ hb hw le_rfl ((altitude_mono (Nat.zero_le _) _).trans hh)
  ((mixture_mono hb hw).trans_lt hpay)

theorem _root_.Aster71.Contact.MidSeed.Residual.selected
  (s:MidSeed.Residual ρ f E D F A U)(g:MidConcrete k f jets)
  (hD:D≠0)(hA:A≤292)
  (hpay:(hits f jets D).card+mixture p q A U<f.labels.card):
  ∃G H:Form k,Selected k f jets (Raw.rest f jets D) G H A U p q:=by
 have h₀:=s.nonzero
 have hheight:=s.height
 rw[altitude_mul hD h₀] at hheight
 refine mixed_select g (filter_subset _ _) h₀ s.degree s.width hA
  (show altitude 132125 F≤1100000000 by omega) ?_
 have eq:locus jets (Raw.rest f jets D) F=Raw.rest f jets D:=
  filter_true_of_mem (fun z hz=>s.on_complement (mem_filter.mp hz).1 (mem_filter.mp hz).2)
 rw[eq]
 have:=sum_rest f jets D
 omega

def NarrowDual(b u r t n m:ℕ):Prop:=
 ∃l σ σ',l≤b∧PortCost 1 b u 0 0 n σ∧ExtPortCost0 r t l u m σ'∧σ+σ'≤ midLongSum


end Aster71.Contact.Entry
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ σ₀ σ₁:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests JointSeed.Ordinary
def Bundle{f:Family}{y:K→ Coord→E}(g:MidConcrete k f y)
  (D:Form k)(σ:ℚ):Prop:=
 ∃(S:Finset (Form k)) (L:Form k→ℕ),D= ∏H∈S,H ∧
  (∀H∈S,TypeCap (toE H) H.totalDegree (Raw.index H)) ∧
  (∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)) ∧
  (∀H∈S,0<L H)∧(∀H∈S,L H≤H.totalDegree) ∧
  (↑(∑H∈S,g.supply.matched (toE H) 1 0 (L H)):ℚ)≤σ

variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Bundle.empty:Bundle (k:=k) (E:=E) g 1 0:=by
 exact⟨∅,fun _=>0,by simp⟩

theorem Bundle.nonzero(w:Bundle (k:=k) (E:=E) g D σ):D≠0:=by
 obtain⟨S,L,rfl,ht,_⟩:=w
 exact Finset.prod_ne_zero_iff.mpr fun H hH=>fun he=>
  (ht H hH).prime.ne_zero (by rw[he,map_zero])

theorem Bundle.append(w:Bundle (k:=k) (E:=E) g D σ)
  (p:ReadyFactor k f jets (toE H) H.totalDegree (Raw.index H) T)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hn:0<n)(hh:n≤T.card)(hc:ExtPortCost H.totalDegree (Raw.index H) 0 0 n σ₀):
  Bundle (k:=k) (E:=E) g (D*H) (σ+σ₀):=by
 obtain⟨S,L,rfl,ht,ho,hl,hu,hw⟩:=w
 have hco:∀G∈S,IsRelPrime (toE G) (toE H):=by
  intro G hG
  exact(p.incidence.coprime hD).of_dvd_left (map_dvd toE (Finset.dvd_prod_of_mem id hG))
 have hnew:H∉S:=fun hm=>
  p.incidence.prime.not_unit ((hco H hm).isUnit_of_dvd (dvd_refl _))
 obtain⟨M,hM,hb,hm⟩:=p.bill g
  (show DoubleCap (1:MvPolynomial Coord E) 0 0 from ⟨one_ne_zero,Nat.zero_le _,Nat.zero_le _⟩)
  (by simp) hn hh hc.convert
 have hcost:(g.supply.matched (toE H) 1 0 M:ℚ)≤σ₀:=by linarith only[hm]
 let L' (G:Form k):=if G=H then M else L G
 have hL:∀G∈S,L' G=L G:=fun G hg=>
  if_neg fun eq:G=H=>hnew (eq ▸ hg)
 refine⟨insert H S,L',by rw[prod_insert hnew,mul_comm],?_,?_,?_,?_,?_⟩
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;exact p.incidence.toTypeCap
   exact ht G hG
 · intro G hg J hj hne
   rcases mem_insert.mp hg with he|hG
   · subst G
     exact(hco _ ((mem_insert.mp hj).resolve_left (Ne.symm hne))).symm
   rcases mem_insert.mp hj with he|hJ
   · subst J;exact hco _ hG
   exact ho _ hG _ hJ hne
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;simpa[L'] using hM
   rw[hL _ hG];exact hl _ hG
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;simpa[L'] using hb
   rw[hL _ hG];exact hu _ hG
 rw[sum_insert hnew,show L' H=M from if_pos rfl,Nat.cast_add]
 have heq:(∑G∈S,g.supply.matched (toE G) 1 0 (L' G)) =
   ∑G∈S,g.supply.matched (toE G) 1 0 (L G):=
  sum_congr rfl (fun G hg=>by rw[hL _ hg])
 rw[heq,add_comm]
 exact add_le_add hw hcost

theorem Bundle.deny(w:Bundle (k:=k) (E:=E) g D σ)
  (p:ReadyFactor k f jets R b u T)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hn:0<n)(hh:n≤T.card)(hc:ExtPortCost0 b u r t n σ₀)
  (hprice:σ+σ₀≤ midLongSum):False:=by
 have hd:DoubleCap (toE D) r t:=by
  refine⟨(map_ne_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective ..))).mpr w.nonzero,?_,?_⟩
  · rw[base_degree];exact hr
  · rw[base_index];exact ht
 obtain⟨M,hM,hb,hm⟩:=p.bill g hd hD hn hh hc.convert
 obtain⟨S,L,he,ht,ho,hl,hu,hw⟩:=w
 have he':toE D= ∏H∈S,toE H:=by rw[he,map_prod]
 let h:=g.supply
 have ha:(∑j∈range 144500,finrank E (h.spaces j)) ≤
   occupancy 144500 63000 b u r t 0 144500 +
   h.matched R (toE D) r M + ∑H∈S,h.matched (toE H) 1 0 (L H):=by
  unfold occupancy Supply.matched
  rw[sum_comm (s:=S),←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun j hj=>(h.proper j (mem_range.mp hj)).rank_cluster
   hd p.incidence.toTypeCap hM hb he' ht ho hl hu
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 exact(hh'.trans_lt (add_lt_add_of_lt_of_le hm hw)).not_ge
  ((add_comm _ _).le.trans hprice)

theorem _root_.Aster71.Contact.MidSeed.Residual.after
  (s:MidSeed.Residual ρ f E H F A U)(hd:H∣D)
  (g:MidConcrete k f jets)(hh:H≠0)(hA:A≤292)
  (hpay:(hits f jets D).card+mixture p q A U<f.labels.card):
  ∃G J:Form k,Selected k f jets (Raw.rest f jets D) G J A U p q:=by
 have h₀:=s.nonzero
 have hheight:=s.height
 rw[altitude_mul hh h₀] at hheight
 refine mixed_select g (filter_subset _ _) h₀ s.degree s.width hA
  (show altitude 132125 F≤1100000000 by omega) ?_
 have eq:locus jets (Raw.rest f jets D) F=Raw.rest f jets D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hm⟩:=mem_filter.mp hz
  refine s.on_complement hz ?_
  obtain⟨K,rfl⟩:=hd
  rw[map_mul,map_mul] at hm
  exact left_ne_zero_of_mul hm
 rw[eq]
 have:=sum_rest f jets D
 omega

end Aster71.Contact.Entry
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry
section
open Finset Census Aster71.Tests Aster71.Layers
variable{b h l r a c u t n m z:ℕ}
set_option maxHeartbeats 2400000
namespace Auto

def extgate(l h u n code i j:ℕ):Port:=
 if code=9 then
  let s:=6040
  let v:=127
  let k:=Reachmv h u s h u
  let y:=Reachmv h u s 144503 63003
  let f:=6112100000
  let p:=max (144503*20*v) (63003*s)
  let e:=Quote.root (190000*y*p*min (6*(720*n)+3*k*f) (12*(720*n)+k*f)) (f*(s*v*6*f))
  ⟨3,⟨l,h,s,s,e,i,j⟩⟩
 else gate l h u n code i j

def extprice(P:Port)(u n:ℕ):=
 if P.kind=3 then
  let D:=P.win
  let K:=Reachmv D.hi u 6040 D.hi u
  let stop:=fun b=>
   Quote.center (Reachhv b u 6040) (Reachmv b u 6040 b u) 0
    (Reachmv b u 6040 144503 63003+D.eps) (720*n) 6112100000 K (144500/D.lo+1)
  max (stop D.lo) (stop D.hi)
 else price P 1 u 0 0 n

def extdual(l h u a c t n m z:ℕ):=
 let P:=extgate l h u n (z%10) 1 1
 let Q:=extgate a c t m (z/10%10) (z/100%512) (z/51200)
 let v:=extprice P u n
 0<n∧0<m∧v≤coupledBudget∧P.extValid u 0 0 n v ∧
  Q.extValid0 t l u m (coupledBudget-v)

instance:Decidable (extdual l h u a c t n m z):=by unfold extdual;dsimp only;infer_instance




end Auto
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
set_option maxHeartbeats 2400000
section
namespace Auto
variable{b h l r a c u t n d price code:ℕ}

def payBudget(price:ℕ):=price*coupledBudget/1000000

def payVolume(l u a c d:ℕ):=(a*l+c*u-d)*1000000000000

def bill(l h u n code:ℕ):=extgate l h u n (code%10) (code/10%512) (code/5120)

def Pay(mode l h u r t price a c d code:ℕ):=
 let n:=payVolume l u a c d
 let P:=bill l h u n code
 3≤u∧0<n∧price≤1000000 ∧
 if mode=0 then P.extValid0 u r t n (payBudget price)
 else P.extValid u r t n (payBudget price)

instance {mode:ℕ}:Decidable (Pay mode l h u r t price a c d code):=by
 unfold Pay;dsimp only;infer_instance

theorem bill_lo(l h u n code:ℕ):(bill l h u n code).win.lo=l:=by
 unfold bill extgate;split<;>rfl

theorem bill_hi(l h u n code:ℕ):(bill l h u n code).win.hi=h:=by
 unfold bill extgate;split<;>rfl

theorem pay_bound(price:ℕ):
  (payBudget price:ℚ)*1000000≤price*midLongSum:=by
 have h:payBudget price*1000000≤price*coupledBudget:=
  Nat.div_mul_le_self _ _
 exact(show(payBudget price:ℚ)*1000000≤(price:ℚ)*coupledBudget from
  by exact_mod_cast h).trans (mul_le_mul_of_nonneg_left coupledBudget_lt.le (Nat.cast_nonneg _))

theorem pay_volume_le{N:ℕ}(hl:l≤b)
  (hn:(a*b+c*u)*1000000000000<N+d*1000000000000):
  payVolume l u a c d≤N:=by
 unfold payVolume
 rw[Nat.sub_mul]
 exact Nat.sub_le_iff_le_add.mpr
  ((Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left a hl) le_rfl)).trans hn.le)

theorem Pay.extra(hc:Pay 1 l h u 0 0 price a c d code)(hl:l≤b)(hh:b≤h):
  ∃σ₀:ℚ,ExtPortCost b u 0 0 (payVolume l u a c d) σ₀ ∧
   σ₀*1000000≤price*midLongSum:=by
 obtain⟨hu,_,_,hp⟩:=hc
 rw[if_neg (by decide:¬(1:ℕ)=0)] at hp
 exact⟨_,Port.extSound hp hu
  (by rw[bill_lo];exact hl) (by rw[bill_hi];exact hh),pay_bound _⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Pay.deny(hc:Pay 0 l h u r t price a c d code)
  (w:Bundle (k:=k) (E:=E) g D σ)(p:ReadyFactor k f jets R b u T)
  (hl:l≤b)(hh:b≤h)(hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(a*b+c*u)*1000000000000<T.card+d*1000000000000):False:=by
 obtain⟨hu,hv,hm,hp⟩:=hc
 rw[if_pos rfl] at hp
 apply w.deny p hr ht hD hv (pay_volume_le hl hn)
  (Port.extSound0 hp hu (by rw[bill_lo];exact hl) (by rw[bill_hi];exact hh))
 rw[Nat.cast_sub hm,Nat.cast_ofNat,sub_mul] at hz
 linarith only[hz,pay_bound price]

end Auto
end
section
namespace Auto
variable{mode b h l r a c u t N d price code i z:ℕ}

def scanKind(z:ℕ):=
 let k:=z/512%16
 if k<10 then k else z/8192%2097152

def scanNext(z:ℕ):=if z/512%16<10 then z/8192 else z/17179869184

def scan(mode h u r t price a c d:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  decide (Pay mode l (z%512) u r t price a c d (scanKind z)) &&
   (decide (h≤z%512) || scan mode h u r t price a c d i (z%512+1) (scanNext z))

def Range(mode l h u r t price a c d z:ℕ):Prop:=
 scan mode h u r t price a c d 292 l z=true

instance:Decidable (Range mode l h u r t price a c d z):=by
 unfold Range;infer_instance

theorem scan_at(hc:scan mode h u r t price a c d i l z=true)(hl:l≤b)(hh:b≤h):
  ∃j k code,j≤b∧b≤k∧Pay mode j k u r t price a c d code:=by
 induction i generalizing l z with
 | zero=>rw[scan] at hc;contradiction
 | succ i ih=>
  rw[scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  rcases le_or_gt b (z%512) with he|he
  · exact⟨_,_,_,hl,he,hc.1⟩
  exact ih (hc.2.resolve_left (not_le.mpr (he.trans_le hh))) he

theorem Range.at_degree(hc:Range mode l h u r t price a c d z)(hl:l≤b)(hh:b≤h):
  ∃j k code,j≤b∧b≤k∧Pay mode j k u r t price a c d code:=
 scan_at hc hl hh

theorem Range.extra(hc:Range 1 l h u 0 0 price a c d z)(hl:l≤b)(hh:b≤h)
  (hn:(a*b+c*u)*1000000000000<N+d*1000000000000):
  ∃(n:ℕ) (σ₀:ℚ),0<n∧n≤N∧ExtPortCost b u 0 0 n σ₀ ∧
   σ₀*1000000≤price*midLongSum:=by
 obtain⟨j,k,q,hj,hk,hp⟩:=hc.at_degree hl hh
 obtain⟨τ,h₁,h₂⟩:=hp.extra hj hk
 exact⟨_,_,hp.2.1,pay_volume_le hj hn,h₁,h₂⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Range.deny(hc:Range 0 l h u r t price a c d z)
  (w:Bundle (k:=k) (E:=E) g D σ)(p:ReadyFactor k f jets R b u T)
  (hl:l≤b)(hh:b≤h)(hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(a*b+c*u)*1000000000000<T.card+d*1000000000000):False:=by
 obtain⟨j,k,q,hj,hk,hp⟩:=hc.at_degree hl hh
 exact hp.deny w p hj hk hr ht hD hz hn

end Auto
end
section
namespace Auto
variable{b A U r t u l price p q shift N:ℕ}{zs:List ℕ}

def stripScan(A U r t price p q shift:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (min (min U 128) (3*A)< i)
 | i,z::xs=>
  decide (Range 0 ((i+2)/3) (min A 292) i r t price p q (q*shift) z) &&
  stripScan A U r t price p q shift (i+1) xs

def Strip(A U r t price p q l shift:ℕ)(zs:List ℕ):Prop:=
 stripScan A U r t price p q shift l zs=true

instance:Decidable (Strip A U r t price p q l shift zs):=by
 unfold Strip;infer_instance

theorem Strip.at_index(h:Strip A U r t price p q l shift zs)
  (hl:l≤u)(hu:u≤ min (min U 128) (3*A)):
  ∃z,Range 0 ((u+2)/3) (min A 292) u r t price p q (q*shift) z:=by
 unfold Strip at h
 induction zs generalizing l with
 | nil=>
  rw[stripScan,decide_eq_true_eq] at h
  exact False.elim ((not_le.mpr h) (hl.trans hu))
 | cons z xs ih=>
  rw[stripScan,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases hl.eq_or_lt with he|he
  · subst u;exact⟨z,h.1⟩
  exact ih h.2 he

theorem shift_bound
  (hn:(p*b+q*(u-shift))*1000000000000<N):
  (p*b+q*u)*1000000000000<N+(q*shift)*1000000000000:=by
 have hh:q*u≤q*(u-shift)+q*shift:=by
  rw[←Nat.mul_add]
  exact Nat.mul_le_mul_left q (by omega)
 have hx:=Nat.mul_le_mul_right 1000000000000 (Nat.add_le_add (le_refl (p*b)) hh)
 rw[←Nat.add_assoc,Nat.add_mul _ (q*shift)] at hx
 exact lt_of_le_of_lt hx (Nat.add_lt_add_right hn _)

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Strip.deny(hc:Strip A U r t price p q l shift zs)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u≤U)(hl:l≤u)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-shift))*1000000000000<T.card):False:=by
 have h:=ready.incidence.index_le
 obtain⟨z,hz'⟩:=hc.at_index hl
  (le_min (le_min hu ready.weight) (h.trans (Nat.mul_le_mul_left 3 hb)))
 exact hz'.deny w ready (by omega) (le_min hb ready.degree) hr ht hD hz (shift_bound hn)

end Auto
end
end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Contact.Entry.Auto
open Census Aster71.Tests Aster71.Layers
variable{b A U r t u l h price p q j shift z N:ℕ}
set_option maxHeartbeats 2600000
def ActiveLimit(b u j p q:ℕ):Prop:=
 j≠0→ ∀m:ℕ,b≤ m→u-j+1≤ m→m≤593 →
  (↑((p*b+q*(u-j))*1000000000000:ℕ):ℚ) <
   mid_projectedCost m (u-j:ℕ) (2*(m-1)) (2*(u-j)-1)

def cheapWall(m w s v n:ℕ):=
 7729500000*(2*m*v^2+4*w*v*s)≤4*n+7729500000*(3*w*v^2)

instance {m w s v n:ℕ}:Decidable (cheapWall m w s v n):=by
 unfold cheapWall;infer_instance

private theorem cheapWall.bound{m w s v n:ℕ}(h:cheapWall m w s v n):
  mid_projectedCost m w s v≤(n:ℚ):=by
 unfold cheapWall at h
 have hc:7729500000*(2*(m:ℚ)*v^2+4*w*v*s) ≤
   4*(n:ℚ)+7729500000*(3*w*v^2):=by exact_mod_cast h
 unfold mid_projectedCost mid_planeFee
 push_cast
 linarith only[hc]

def exempt(U p q u l h j:ℕ):=
 U<u-j ∨
  let w:=u-j
  let m:=max h (w+1)
  m≤593∧cheapWall m w (2*(m-1)) (2*w-1) ((p*l+q*w)*1000000000000)

instance:Decidable (exempt U p q u l h j):=by
 unfold exempt;dsimp only;infer_instance

private theorem exempt.impossible(h₀:exempt U p q u l h j)(hl:l≤b)(hh:b≤h)
  (hu:u-j≤U)(hj:j≠0)(ha:ActiveLimit b u j p q):False:=by
 obtain⟨hm,hc⟩:=h₀.resolve_left (not_lt.mpr hu)
 have hz:=ha hj _ (hh.trans (le_max_left ..)) (le_max_right ..) hm
 have hp:(p*l+q*(u-j))*1000000000000≤(p*b+q*(u-j))*1000000000000:=
  Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ hl) le_rfl)
 exact hz.not_ge (hc.bound.trans (Nat.cast_le.mpr hp))

def Phase(U r t price p q u l h shift z:ℕ):=
 (shift=3→U<u) ∧
 (shift%3<1→exempt U p q u l h 1) ∧
 (shift%3<2→exempt U p q u l h 2) ∧
 (shift≠3→ Pay 0 l h u r t price p q (q*(shift%3)) z)

instance:Decidable (Phase U r t price p q u l h shift z):=by
 unfold Phase;infer_instance

theorem Phase.active(h₀:Phase U r t price p q u l h shift z)
  (hl:l≤b)(hh:b≤h)(hu:u-j≤U)(hj:j≤2)
  (ha:ActiveLimit b u j p q)(hn:(p*b+q*(u-j))*1000000000000<N):
  Pay 0 l h u r t price p q (q*(shift%3)) z ∧
  (p*b+q*u)*1000000000000<N+q*(shift%3)*1000000000000:=by
 obtain⟨he,h₁,h₂,hc⟩:=h₀
 have hs:j≤ shift%3:=by
  by_contra! hn
  rcases (show j=1∨j=2 by omega) with rfl|rfl
  · exact(h₁ hn).impossible hl hh hu (by decide) ha
  exact(h₂ hn).impossible hl hh hu (by decide) ha
 have hne:shift≠3:=by
  intro hk
  have hlt:=he hk
  subst shift
  omega
 refine⟨hc hne,shift_bound ?_⟩
 exact lt_of_le_of_lt (Nat.mul_le_mul_right _
  (Nat.add_le_add le_rfl (Nat.mul_le_mul_left q (Nat.sub_le_sub_left hs u)))) hn

end Aster71.Contact.Entry.Auto
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
set_option maxHeartbeats 2600000
namespace Auto
variable{b A U r t u l h i price p q j z:ℕ}{zs:List ℕ}

def phaseScan(A U r t price p q u:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  decide (Phase U r t price p q u l (z%512) (z/512%4) (scanKind (z/4))) &&
   (decide (A≤z%512) || phaseScan A U r t price p q u i (z%512+1) (scanNext (z/4)))

theorem phase_at(hc:phaseScan A U r t price p q u i l z=true)
  (hl:l≤b)(hh:b≤A):
  ∃j k shift code,j≤b∧b≤k∧Phase U r t price p q u j k shift code:=by
 induction i generalizing l z with
 | zero=>rw[phaseScan] at hc;contradiction
 | succ i ih=>
  rw[phaseScan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  rcases le_or_gt b (z%512) with he|he
  · exact⟨_,_,_,_,hl,he,hc.1⟩
  exact ih (hc.2.resolve_left (not_le.mpr (he.trans_le hh))) he

def across(A U r t price p q:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (min (min (U+2) 128) (3*A)< i)
 | i,z::xs=>
  phaseScan (min A 292) U r t price p q i 292 ((i+2)/3) z &&
  across A U r t price p q (i+1) xs

def StripAll(A U r t price p q l:ℕ)(zs:List ℕ):Prop:=
 across A U r t price p q l zs=true

instance:Decidable (StripAll A U r t price p q l zs):=by
 unfold StripAll;infer_instance

theorem StripAll.at_index(h:StripAll A U r t price p q l zs)
  (hl:l≤u)(hu:u≤ min (min (U+2) 128) (3*A)):
  ∃z,phaseScan (min A 292) U r t price p q u 292 ((u+2)/3) z=true:=by
 unfold StripAll at h
 induction zs generalizing l with
 | nil=>
  rw[across,decide_eq_true_eq] at h
  exact False.elim ((not_le.mpr h) (hl.trans hu))
 | cons z xs ih=>
  rw[across,Bool.and_eq_true] at h
  rcases hl.eq_or_lt with he|he
  · subst u;exact⟨z,h.1⟩
  exact ih h.2 he

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem StripAll.deny(hc:StripAll A U r t price p q l zs)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u-j≤U)(hl:l≤u)(hj:j≤2)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-j))*1000000000000<T.card)
  (ha:ActiveLimit b u j p q):False:=by
 have h:=ready.incidence.index_le
 obtain⟨z,hz'⟩:=hc.at_index hl
  (le_min (le_min (by omega) ready.weight) (h.trans (Nat.mul_le_mul_left 3 hb)))
 obtain⟨a,c,m,code,ho,hc,hp⟩:=
  phase_at hz' (b:=b) (by omega) (le_min hb ready.degree)
 obtain⟨hp,hv⟩:=hp.active ho hc hu hj ha hn
 exact hp.deny w ready ho hc hr ht hD hz hv

end Auto
end Aster71.Contact.Entry
end
set_option maxHeartbeats 2600000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
namespace Auto
variable{b A U r t u l price p q j A' U' r' t' l' price' p' q':ℕ}
 {zs:List ℕ}

def cheaper(A l p q p' q':ℕ):=
  (p'≤p∧p'+3*q'≤p+3*q) ∨
  (q'≤q∧p'*A+q'*(l-2)≤p*A+q*(l-2))

instance:Decidable (cheaper A l p q p' q'):=by unfold cheaper;infer_instance

theorem cheaper.point(hc:cheaper A l p q p' q')(hb:b≤A)(hi:u≤3*b)
  (hl:l≤u)(hj:j≤2):
  p'*b+q'*(u-j)≤p*b+q*(u-j):=by
 rcases hc with ⟨hp,he⟩|⟨hq,he⟩
 · rcases le_total q' q with h|h
   · exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ h)
   have hw:u-j≤3*b:=(Nat.sub_le ..).trans hi
   nlinarith only[Nat.mul_le_mul_right b he,hw,h]
 rcases le_total p' p with h|h
 · exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ hq)
 have hw:l-2≤u-j:=by omega
 nlinarith only[he,hb,h,hq,hw]

def supportsStrip(A U r t price p q l A' U' r' t' price' p' q' l':ℕ):=
 A≤A'∧U≤U'∧r'≤r∧t'≤t∧price'≤price∧l'≤l ∧
  cheaper A l p q p' q'

instance:Decidable (supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'):=by
 unfold supportsStrip;infer_instance

def StripLicense(A U r t price p q l:ℕ):Prop:=
 ∃A' U' r' t' price' p' q' l' zs,
  StripAll A' U' r' t' price' p' q' l' zs ∧
  supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'

theorem StripAll.license(hc:StripAll A' U' r' t' price' p' q' l' zs)
  (hs:supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'):
  StripLicense A U r t price p q l:=
 ⟨_,_,_,_,_,_,_,_,_,hc,hs⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem StripLicense.deny(hc:StripLicense A U r t price p q l)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u-j≤U)(hl:l≤u)(hj:j≤2)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-j))*1000000000000<T.card)
  (ha:ActiveLimit b u j p q):False:=by
 obtain⟨A',U',r',t',price',p',q',l',zs,hs,ha',hu',hr',ht',hx,hl',hcmp⟩:=hc
 have hvol:=Nat.mul_le_mul_right 1000000000000 (hcmp.point hb ready.incidence.index_le hl hj)
 have hz':σ*1000000≤(↑(1000000-price':ℕ))*midLongSum:=
  hz.trans (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (Nat.sub_le_sub_left hx 1000000))
   ((Nat.cast_nonneg _).trans coupledBudget_lt.le))
 refine hs.deny w ready (hb.trans ha') (hu.trans hu') (hl'.trans hl) hj
  (hr'.trans hr) (ht'.trans ht) hD hz' (lt_of_le_of_lt hvol hn) ?_
 intro hj m hb hm hm'
 exact lt_of_le_of_lt (Nat.cast_le.mpr hvol) (ha hj m hb hm hm')

end Auto
end Aster71.Contact.Entry
end
end
