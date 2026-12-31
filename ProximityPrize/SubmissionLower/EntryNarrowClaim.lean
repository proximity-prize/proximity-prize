import ProximityPrize.SubmissionLower.EntryZipShared
import ProximityPrize.SubmissionLower.EntryReachFinal
import ProximityPrize.SubmissionLower.EntryDualCut
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
