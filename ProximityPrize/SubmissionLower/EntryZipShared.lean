import ProximityPrize.SubmissionLower.EntryDualCut
import ProximityPrize.SubmissionLower.EntrySharedRank
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryThinTable
import ProximityPrize.SubmissionLower.EntryTiltShared
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Layers
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def PortValid(mode a:ℕ)(h k c z d:ℚ)(N m:ℕ)(A κ σ:ℚ):Prop:=
 if mode=2 then Valid h (k+c) 0 z d (depthBound a 0 0 1) m 0 κ σ
 else Valid h k c z d N m (if mode=0 then A else 0) κ σ

theorem PortValid.blend{mode a N m:ℕ}
  {h k c z d κ σ p q h₁ h₂ k₁ k₂ c₁ c₂ z₁ z₂ A A₁ A₂:ℚ}
  (h₀:PortValid mode a h₁ k₁ c₁ z₁ d N m A₁ κ σ)
  (h₃:PortValid mode a h₂ k₂ c₂ z₂ d N m A₂ κ σ)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hh:0<h)(ha:0<h₁)(hb:0<h₂)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)
  (ec:c=p*c₁+q*c₂)(ez:z=p*z₁+q*z₂)
  (eA:A≤p*A₁+q*A₂):
  PortValid mode a h k c z d N m A κ σ:=by
 by_cases hz:mode=2
 · simp only[PortValid,hz,if_true] at h₀ h₃ ⊢
   refine Valid.blend h₀ h₃ hp hq hs hh ha hb eh ?_ ?_ ez ?_
   · rw[ek,ec];ring
   · ring
   simp
 simp only[PortValid,hz,if_false] at h₀ h₃ ⊢
 refine Valid.blend h₀ h₃ hp hq hs hh ha hb eh ek ec ez ?_
 by_cases hv:mode=0
 · simp only[hv,if_true]
   exact eA
 simp[hv]

end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
variable{mode:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
structure PortThin(mode a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ThinvRate u:ℚ)≤ s
 second:5920≤ s
 pos:0<ThincostH b u s
 cap:ThincostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ThinvRate u
 margin:194000*ThincostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:PortValid mode a (ThincostH b u s) (ThincostM b u s b u) (ThincostM b u s r t)
  (ThincostM b u s (a+3) (w+3)+ε+z*ThincostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace PortThin

theorem blend(h₁:PortThin mode a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:PortThin mode a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  PortThin mode a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=ThincostH_blend hs hb he u
 have hk:=Thinself_blend hs hb he u
 have hm:=ThincostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  PortValid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (ThincostM_blend hs hb he ..) (Thincenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:PortThin mode a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ThinGauge B b u l s:=by
 exact Thingauge hu hb h.first h.second hl hl' he

theorem fit(hg:ThinGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  ThinMargin B b u l a w n f κ ε:=by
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

end PortThin
def PortThinLicensed(mode a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧ThinGauge B b u l s∧PortThin mode a w b u r t z n m L₀ s f κ ε τ σ
theorem PortThinLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:PortThin mode a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:PortThin mode a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  PortThinLicensed mode a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=thin_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=PortThin.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
section
structure PortSmall(mode a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(vRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<costH b u s
 cap:costM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*vRate u
 margin:117768*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:PortValid mode a (costH b u s) (costM b u s b u) (costM b u s r t)
  (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace PortSmall

theorem blend(h₁:PortSmall mode a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:PortSmall mode a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  PortSmall mode a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=costH_blend hs hb he u
 have hk:=self_blend hs hb he u
 have hm:=costM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  PortValid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring

variable(h:PortSmall mode a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem deep_gate{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,DeepGauge B b u l s:=by
 apply deep_gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]

theorem deep_fit(hg:DeepGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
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

end PortSmall
def PortSmallLicensed(mode a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧DeepGauge B b u l s∧PortSmall mode a w b u r t z n m L₀ s f κ ε τ σ

theorem PortSmallLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:PortSmall mode a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:PortSmall mode a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  PortSmallLicensed mode a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=coupled_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=PortSmall.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.deep_gate hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{mode a b u m n l j r t z s d c A B f κ h k p q ε L₀:ℕ}{D:Window}{x:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
def portPay(A a κ d f B:ℕ):=(B-A-a-2)*d/(κ*f)

theorem portPay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤B)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*portPay A a κ d f B/((d:ℚ)/f)<(B:ℚ):=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:portPay A a κ d f B*(κ*f)≤(B-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(portPay A a κ d f B:ℚ)*(κ*f)≤((B-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*portPay A a κ d f B/((d:ℚ)/f)≤((B-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((B-A-a-2:ℕ):ℚ)=(B:ℚ):=by
  exact_mod_cast (show A+a+2+(B-A-a-2)=B by omega)
 linarith only[ha',hx.2,ht']


def portCenteredI(A h k c z d f κ n B:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤B∧premiumOK b (premI h z g n) (portPay A b κ d f B) q d

instance:Decidable (portCenteredI A h k c z d f κ n B):=by
 unfold portCenteredI;dsimp only;infer_instance

theorem portCenteredI.sound(hg:portCenteredI A h k c z d f κ n B)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ B:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (portPay_ok hd hf ha hb κ)


def portSplitI(A h k c z d f κ n m l B:ℕ):=
 let b:=rawI h z (k+c) f (c*f+d) n
 let t:=portPay A b κ d f B
 0<c∧2≤ m∧A+b+2≤B ∧
  check (fun i=>decide (insideI b h k c z d f n t (i+2))) (m-2)=true ∧
  (m≤l→ outsideI h k c z d f n t m)

instance:Decidable (portSplitI A h k c z d f κ n m l B):=by
 unfold portSplitI;dsimp only;infer_instance

theorem portSplitI.sound(hg:portSplitI A h k c z d f κ n m l B)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n l A κ B:=by
 obtain⟨hc,hm,ha,hi,ho⟩:=hg
 have hb:=rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 refine(split_bound (by positivity:(0:ℚ)<c) hr (by positivity:(0:ℚ)<h) hm
  (Nat.cast_nonneg (portPay A (rawI h z (k+c) f (c*f+d) n) κ d f B))
  ?_ ?_).valid hr (portPay_ok hd hf ha hb κ)
 · intro e he he'
   obtain⟨i,rfl⟩:∃i,e=i+2:=⟨e-2,by omega⟩
   exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
 exact fun hm'=>(ho hm').sound hh hk hf hm

def portEndpointI(A h k c z d f κ n m B j:ℕ):=
 if j≤2 then portCenteredI A h k c z d f κ n B
 else portSplitI A h k c z d f κ n (j-2) m B

instance:Decidable (portEndpointI A h k c z d f κ n m B j):=by
 unfold portEndpointI;infer_instance

theorem portEndpointI.sound(hc:portEndpointI A h k c z d f κ n m B j)
  (hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n m A κ B:=by
 unfold portEndpointI at hc
 split at hc
 · exact hc.sound hh hk hd hf m
 exact hc.sound hh hk hd hf

def portValidI(mode A h k c z d f κ n m B j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if mode=2 then portEndpointI 0 h (k+c) 0 z d f κ (depthBound 144500 0 0 1) m B j
   else portEndpointI (if mode=0 then A else 0) h k c z d f κ n m B j)

instance:Decidable (portValidI mode A h k c z d f κ n m B j):=by
 unfold portValidI;infer_instance

theorem portValidI.sound(h₀:portValidI mode A h k c z d f κ n m B j):
  PortValid mode 144500 h k c z ((d:ℚ)/f) n m A κ B:=by
 obtain⟨hh,hk,hd,hf,hg⟩:=h₀
 unfold PortValid
 by_cases ht:mode=2
 · rw[if_pos ht] at hg ⊢
   rw[←Nat.cast_add]
   intro J
   exact hg.sound hh (show 0<k+c by omega) hd hf
 rw[if_neg ht] at hg ⊢
 by_cases hz:mode=0
 · rw[if_pos hz] at hg ⊢
   exact hg.sound hh hk hd hf
 rw[if_neg hz] at hg ⊢
 exact hg.sound hh hk hd hf


def portSmallI(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ:=1):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  portValidI mode (occI 144500 63000 b u r t 0) (hv b u s) k c (y+ε) (720*n) f κ
   (depthBound 144500 r 0 L₀) m B j

instance:Decidable (portSmallI mode b u r t n m L₀ s f κ ε p q B j):=by
 unfold portSmallI;dsimp only;infer_instance

theorem portSmallI.sound(hg:portSmallI mode b u r t n m L₀ s f κ ε p q B j):
  PortSmall mode 144500 63000 b u r t 0 n m L₀ s f κ ε ((p:ℚ)/q) B:=by
 obtain⟨hb,hu,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu (show 0*b≤144500 by simp) (show 0*u≤63000 by simp) r t]
 simpa only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] using
  hg'.sound

def portSmallWindowI(mode:ℕ)(D:Window)(u r t n f B:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  portSmallI mode D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first ∧
  portSmallI mode D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last

instance:Decidable (portSmallWindowI mode D u r t n f B):=by
 unfold portSmallWindowI;dsimp only;infer_instance

theorem portSmallWindowI.sound(h:portSmallWindowI mode D u r t n f B)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  PortSmallLicensed mode 144500 63000 b u r t 0 n f B:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact PortSmallLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv


def portThinI(mode b u r t n m L₀ s f κ ε p q B:ℕ)(j:ℕ:=1):=
 let k:=Thinmv b u s b u
 let c:=Thinmv b u s r t
 let y:=Thinmv b u s 144503 63003
 0<b∧0<u ∧
  33*ThinvRate u≤ s∧5920≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ThinvRate u ∧
  194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  portValidI mode (occI 144500 63000 b u r t 0) (Thinhv b u s) k c (y+ε) (720*n) f κ
   (depthBound 144500 r 0 L₀) m B j

instance:Decidable (portThinI mode b u r t n m L₀ s f κ ε p q B j):=by
 unfold portThinI;dsimp only;infer_instance

theorem portThinI.sound(hg:portThinI mode b u r t n m L₀ s f κ ε p q B j):
  PortThin mode 144500 63000 b u r t 0 n m L₀ s f κ ε ((p:ℚ)/q) B:=by
 obtain⟨hb,hu,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Thinhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Thinmv_eq hs]
   exact_mod_cast hk
 · rw[←Thinmv_eq hs]
   exact thinMargin hg'.2.2.2.1 hq he
 rw[←Thinhv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,density_eq,
  ←occI_eq hb hu (show 0*b≤144500 by simp) (show 0*u≤63000 by simp) r t]
 simpa only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] using
  hg'.sound

def portThinWindowI(mode:ℕ)(D:Window)(u r t n f B:ℕ):=
 let κ:=max (Thinmv D.lo u D.left D.lo u) (Thinmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ThinvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  portThinI mode D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first ∧
  portThinI mode D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last

instance:Decidable (portThinWindowI mode D u r t n f B):=by
 unfold portThinWindowI;dsimp only;infer_instance

theorem portThinWindowI.sound(h:portThinWindowI mode D u r t n f B)
  (hu:3≤u)(hl:D.lo≤b)(Thinhv:b≤D.hi):
  PortThinLicensed mode 144500 63000 b u r t 0 n f B:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact PortThinLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Thinhv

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
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem PortValid.convert{mode a h k c z d N m A κ σ σ'}
  (hp:Layers.PortValid mode a h k c z d N m A κ σ)
  (hm:mode≤1)(hs:σ+(if mode=0 then 0 else A)≤σ'):
  Valid h k c z d N m A κ σ':=by
 have h₂:mode≠2:=by omega
 unfold Layers.PortValid at hp
 rw[if_neg h₂] at hp
 intro J S w hS hw hB
 have he:=hp S w hS hw hB
 by_cases hi:mode=0
 · rw[if_pos hi] at he
   rw[if_pos hi,add_zero] at hs
   exact he.trans_le hs
 rw[if_neg hi,zero_add] at he
 rw[if_neg hi] at hs
 linarith only[he,hs]

theorem port_small{f:ℚ}(h:PortSmallLicensed mode 144500 63000 b u r t 0 n f σ)
  (hm:mode≤1)
  (hs:σ+(if mode=0 then 0 else (occupancy 144500 63000 b u r t 0 144500:ℚ))≤σ'):
  DeepLicensed 144500 63000 b u r t 0 n f σ':=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,hp⟩:=h
 exact⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,
  hp.first,hp.second,hp.pos,hp.cap,hp.horizontal,hp.vertical,hp.margin,
  PortValid.convert hp.valid hm hs,hp.size⟩

theorem port_thin{f:ℚ}(h:PortThinLicensed mode 144500 63000 b u r t 0 n f σ)
  (hm:mode≤1)
  (hs:σ+(if mode=0 then 0 else (occupancy 144500 63000 b u r t 0 144500:ℚ))≤σ'):
  ThinLicensed 144500 63000 b u r t 0 n f σ':=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,hp⟩:=h
 exact⟨B,l,m,L₀,s,κ,ε,τ,hb,hL,hl,he,ht,hg,
  hp.first,hp.second,hp.pos,hp.cap,hp.horizontal,hp.vertical,hp.margin,
  PortValid.convert hp.valid hm hs,hp.size⟩
def PortCost(mode b u r t n:ℕ)(σ:ℚ):Prop:=
 PortSmallLicensed mode 144500 63000 b u r t 0 n (117768^2) σ ∨
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
   (PortSmallLicensed mode 144500 63000 b u r t 0 n 7729500000 σ ∨
    u≤102∧PortThinLicensed mode 144500 63000 b u r t 0 n 6160000000 σ)


theorem PortCost.convert(h:PortCost mode b u r t n σ)(hm:mode≤1)
  (hs:σ+(if mode=0 then 0 else (occupancy 144500 63000 b u r t 0 144500:ℚ))≤σ'):
  DualCost b u r t n σ':=by
 rcases h with h|⟨h₀,h|⟨hu,h⟩⟩
 · exact Or.inl (port_small h hm hs)
 · exact Or.inr ⟨h₀,Or.inl (port_small h hm hs)⟩
 · exact Or.inr ⟨h₀,Or.inr ⟨hu,port_thin h hm hs⟩⟩

structure Port where
 kind:ℕ
 win:Window

def Port.valid(D:Port)(mode u r t n B:ℕ):Prop:=
 if D.kind=0 then portSmallWindowI mode D.win u r t n (117768^2) B
 else coupledLight D.win.lo u 0 0 0 ∧
  if D.kind=1 then portSmallWindowI mode D.win u r t n 7729500000 B
  else u≤102∧portThinWindowI mode D.win u r t n 6160000000 B

variable{D₁:Port}{B:ℕ}
instance:Decidable (D₁.valid mode u r t n B):=by
 unfold Port.valid
 infer_instance

theorem Port.sound(h:D₁.valid mode u r t n B)
  (hu:3≤u)(hl:D₁.win.lo≤b)(hv:b≤D₁.win.hi):
  PortCost mode b u r t n B:=by
 unfold Port.valid at h
 split at h
 · exact Or.inl (h.sound hu hl hv)
 refine Or.inr ⟨h.1.sound hl, ?_⟩
 obtain⟨_,h⟩:=h
 split at h
 · exact Or.inl (h.sound hu hl hv)
 exact Or.inr ⟨h.1,h.2.sound hu hl hv⟩


def portChain(mode u r t maxB:ℕ)(n B:ℕ→ℕ):ℕ→ List Port→Bool
 | i,[]=>decide (maxB< i)
 | i,D::R=>decide (D.win.lo≤ i) && decide (D.valid mode u r t (n D.win.lo) (B D.win.lo)) &&
  portChain mode u r t maxB n B (D.win.hi+1) R

theorem portChain.sound{n B:ℕ→ℕ}{maxB:ℕ}{R:List Port}
  (h:portChain mode u r t maxB n B i R=true)
  (hu:3≤u)(hl:i≤b)(hb:b≤ maxB):
  ∃j≤b,PortCost mode b u r t (n j) (B j):=by
 induction R generalizing i with
 | nil=>simp only[portChain,decide_eq_true_eq] at h;omega
 | cons D R ih=>
  simp only[portChain,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases hv:b≤D.win.hi
  · exact⟨_,h.1.1.trans hl,Port.sound h.1.2 hu (h.1.1.trans hl) hv⟩
  exact ih h.2 (by omega)

end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def clusterCost:ℕ:=2560000000000000000
def clusterFee:ℚ:=clusterCost

def memberTable:ℕ→ List (List Port)→Bool
 | i,[]=>decide (9< i)
 | i,p::ps=>portChain 1 i 0 0 160 (fun _=>1350*i*1000000000000)
   (fun j=>clusterCost*(j+2*i)) ((i+2)/3) p && memberTable (i+1) ps

theorem memberTable.sound{R:List (List Port)}(h:memberTable i R=true)
  (hb:b≤160)(hu:3≤u)(hv:u≤9)(hi:u≤3*b)(hl:i≤u):
  DualCost b u 0 0 (1350*u*1000000000000) (occupancy 144500 63000 b u 0 0 0 144500 +
   ((b+2*u:ℕ):ℚ)*clusterFee):=by
 induction R generalizing i with
 | nil=>simp only[memberTable,decide_eq_true_eq] at h;omega
 | cons p ps ih=>
  simp only[memberTable,Bool.and_eq_true] at h
  by_cases hei:i=u
  · subst i
    obtain⟨j,hj,hc⟩:=portChain.sound h.1 hu (show(u+2)/3≤b by omega) hb
    refine hc.convert (by decide) ?_
    rw[if_neg (by decide:¬ (1:ℕ)=0),add_comm,Nat.cast_mul,mul_comm (↑clusterCost:ℚ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
     (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
  exact ih h.2 (by omega)


def cleanQuota(b u t:ℕ):=
 let R:=min (128-u) (3*(292-b))
 if t≤9 then (264939-1350*R-719*18)*1000000000000
  else min 195000 (264939-2069*R)*1000000000000

def GroupClaim(b u r t:ℕ):Prop:=
 ∃rr tt n,rr≤r∧tt≤t∧0<n∧n≤cleanQuota b u t ∧
  DualCost b u rr tt n (midLongSum-((r+2*t:ℕ):ℚ)*clusterFee)

def groupBands(u low top:ℕ):ℕ→ List (ℕ×List Port)→Bool
 | i,[]=>decide (160< i)
 | i,(s,p)::ps=>portChain 0 u i low (292-i) (fun x=>cleanQuota x u low)
   (fun x=>coupledBudget-clusterCost*(min (292-x) s+2*top)) 132 p &&
  groupBands u low top (s+1) ps

variable{low top:ℕ}

theorem groupBands.sound{R:List (ℕ×List Port)}
  (h:groupBands u low top i R=true)(hb:132≤b)(hu:15≤u)
  (hdeg:b+r≤292)(hr:i≤r)(ht:low≤t)(hv:t≤top)(h₀:top≤18)
  (h₁:low≤9→top≤9):
  GroupClaim b u r t:=by
 induction R generalizing i with
 | nil=>simp only[groupBands,decide_eq_true_eq] at h;omega
 | cons row ps ih=>
  obtain⟨s,p⟩:=row
  simp only[groupBands,Bool.and_eq_true] at h
  by_cases he:r≤ s
  · obtain⟨x,hx,hc⟩:=portChain.sound h.1 (by omega) hb (by omega)
    refine⟨i,low,cleanQuota x u low,hr,ht,?_,?_,hc.convert (by decide) ?_⟩
    · dsimp[cleanQuota]
      split<;>omega
    · dsimp[cleanQuota]
      split_ifs<;>omega
    rw[if_pos rfl,add_zero,le_sub_iff_add_le]
    refine le_trans ?_ coupledBudget_lt.le
    rw[clusterFee,←Nat.cast_mul,←Nat.cast_add]
    apply Nat.cast_le.mpr
    have hsmall:(r+2*t)*clusterCost≤coupledBudget:=by
     unfold clusterCost coupledBudget
     omega
    have hcost:=Nat.mul_le_mul_left clusterCost
     (show r+2*t≤ min (292-x) s+2*top by omega)
    rw[Nat.mul_comm clusterCost (r+2*t)] at hcost
    omega
  exact ih h.2 (by omega)

abbrev GroupList:=List (ℕ×List (ℕ×List Port))
def groupLine(u:ℕ):ℕ→GroupList→Bool
 | low,[]=>decide (18<low)
 | low,(top,row)::rest=>decide (top≤18∧(low≤9→top≤9)) &&
  groupBands u low top ((low+2)/3) row && groupLine u (top+1) rest

theorem groupLine.sound{R:GroupList}(h:groupLine u low R=true)(hb:132≤b)
  (hu:15≤u)(hdeg:b+r≤292)(hi:t≤3*r)(ht:low≤t)(hv:t≤18):
  GroupClaim b u r t:=by
 induction R generalizing low with
 | nil=>simp only[groupLine,decide_eq_true_eq] at h;omega
 | cons p ps ih=>
  obtain⟨top,row⟩:=p
  simp only[groupLine,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases he:t≤top
  · exact groupBands.sound h.1.2 hb hu hdeg (by omega) ht he h.1.1.1 h.1.1.2
  exact ih h.2 (by omega)

def groupGrid(top:ℕ):ℕ→ List GroupList→Bool
 | i,[]=>decide (top< i)
 | i,line::rest=>groupLine i 3 line && groupGrid top (i+1) rest

theorem groupGrid.sound{R:List GroupList}(h:groupGrid top i R=true)(hb:132≤b)
  (hu:15≤u)(hdeg:b+r≤292)(hi:t≤3*r)(ht:3≤t)(hv:t≤18)
  (hl:i≤u)(hw:u≤top):
  GroupClaim b u r t:=by
 induction R generalizing i with
 | nil=>simp only[groupGrid,decide_eq_true_eq] at h;omega
 | cons line rest ih=>
  simp only[groupGrid,Bool.and_eq_true] at h
  by_cases he:u=i
  · subst i
    exact groupLine.sound h.1 hb hu hdeg hi ht hv
  exact ih h.2 (by omega)


-- Consecutive windows start one past their predecessors. Kind 1 uses the
-- regular grid 40·(i−1) and kind 2 uses the constant 5920. A 59-bit record
-- stores the upper endpoint, kind minus one, epsilon and the last two indices
-- in fields of 9, 1, 39, 5 and 5 bits, starting with the low bits.
def groupWindows:ℕ→ℕ→ℕ→ List Port
 | 0,_,_=>[]
 | n+1,i,v=>
  let j:=v%512
  let t:=v/512%2
  let x:=if t=0 then 40*(i-1) else 5920
  let y:=if t=0 then 40*(j-1) else 5920
  ⟨t+1,⟨i,j,x,y,v/1024%549755813888,v/562949953421312%32,
   v/18014398509481984%32⟩⟩ ::
   groupWindows n (j+1) (v/576460752303423488)

def memberRows:List (List Port):=[[⟨0,⟨1,11,400,400,335538598,1,1⟩⟩,⟨0,⟨12,23,440,880,495272724,1,1⟩⟩,⟨0,⟨24,41,920,1600,666655836,1,1⟩⟩,⟨0,⟨42,70,1640,2760,874893767,1,1⟩⟩,⟨1,⟨71,143,2800,5680,2250655857,1,1⟩⟩,⟨1,⟨144,160,5720,6360,2381541811,1,1⟩⟩],[⟨0,⟨2,18,680,680,613381229,1,1⟩⟩,⟨0,⟨19,34,720,1320,849640707,1,1⟩⟩,⟨0,⟨35,54,1360,2120,1074630988,1,1⟩⟩,⟨0,⟨55,81,2160,3200,1319412274,1,1⟩⟩,⟨1,⟨82,154,3240,6120,3270199411,1,1⟩⟩,⟨1,⟨155,160,6160,6360,3333833880,1,1⟩⟩],[⟨0,⟨2,19,720,720,814002939,1,1⟩⟩,⟨0,⟨20,34,760,1320,1094316304,1,1⟩⟩,⟨0,⟨35,49,1360,1920,1317005370,1,1⟩⟩,⟨0,⟨50,65,1960,2560,1519714887,1,1⟩⟩,⟨1,⟨66,110,2600,4360,3550551814,1,1⟩⟩,⟨1,⟨111,160,4400,6360,4291799035,1,1⟩⟩],[⟨0,⟨2,19,720,720,998747406,1,1⟩⟩,⟨0,⟨20,33,760,1280,1320563770,1,1⟩⟩,⟨0,⟨34,44,1320,1720,1527626128,1,1⟩⟩,⟨0,⟨45,54,1760,2120,1694786712,1,1⟩⟩,⟨1,⟨55,85,2160,3360,3814921239,1,1⟩⟩,⟨1,⟨86,127,3400,5040,4676790697,1,1⟩⟩,⟨1,⟨128,160,5080,6360,5260811412,1,1⟩⟩],[⟨0,⟨3,19,720,720,1185214625,1,1⟩⟩,⟨0,⟨20,32,760,1240,1541214222,1,1⟩⟩,⟨0,⟨33,41,1280,1600,1747126946,1,1⟩⟩,⟨0,⟨42,48,1640,1880,1892619629,1,1⟩⟩,⟨0,⟨49,54,1920,2120,2009463679,1,1⟩⟩,⟨1,⟨55,79,2160,3120,4354269165,1,1⟩⟩,⟨1,⟨80,109,3160,4320,5129307415,1,1⟩⟩,⟨1,⟨110,146,4360,5800,5957407737,1,1⟩⟩,⟨1,⟨147,160,5840,6360,6244830093,1,1⟩⟩],[⟨0,⟨3,18,680,680,1336960078,1,1⟩⟩,⟨0,⟨19,31,720,1200,1756271989,1,1⟩⟩,⟨0,⟨32,38,1240,1480,1946749551,1,1⟩⟩,⟨0,⟨39,43,1520,1680,2072830226,1,1⟩⟩,⟨0,⟨44,47,1720,1840,2168834564,1,1⟩⟩,⟨0,⟨48,50,1880,1960,2238369578,1,1⟩⟩,⟨1,⟨51,71,2000,2800,4772759971,1,1⟩⟩,⟨1,⟨72,93,2840,3680,5477264238,1,1⟩⟩,⟨1,⟨94,117,3720,4640,6162492264,1,1⟩⟩,⟨1,⟨118,144,4680,5720,6860882229,1,1⟩⟩,⟨1,⟨145,160,5760,6360,7247260448,1,1⟩⟩],[⟨0,⟨3,13,598,598,1398508761,1,1⟩⟩,⟨0,⟨14,27,520,1040,1996234315,1,1⟩⟩,⟨0,⟨28,35,1080,1360,2124887396,1,1⟩⟩,⟨0,⟨36,39,1400,1520,2244867420,1,1⟩⟩,⟨0,⟨40,42,1560,1640,2331191461,1,1⟩⟩,⟨0,⟨43,44,1680,1720,2387187775,1,1⟩⟩,⟨0,⟨45,45,1760,1760,2414752611,1,1⟩⟩,⟨0,⟨46,46,1800,1800,2442041643,1,1⟩⟩,⟨0,⟨47,47,1840,1840,2469064017,1,1⟩⟩,⟨1,⟨48,65,1880,2560,5188820224,1,1⟩⟩,⟨1,⟨66,82,2600,3240,5843197046,1,1⟩⟩,⟨1,⟨83,99,3280,3920,6438284619,1,1⟩⟩,⟨1,⟨100,116,3960,4600,6989243640,1,1⟩⟩,⟨1,⟨117,134,4640,5320,7535265827,1,1⟩⟩,⟨1,⟨135,158,5360,6280,8216478452,1,1⟩⟩,⟨1,⟨159,160,6320,6360,8271200464,1,1⟩⟩]]

set_option maxHeartbeats 30000000 in
theorem memberReady:memberTable 3 memberRows=true:=by decide+kernel

theorem small_member{b u:ℕ}(hb:b≤160)(hu:3≤u)(hv:u≤9)(hi:u≤3*b):
  DualCost b u 0 0 (1350*u*1000000000000) (occupancy 144500 63000 b u 0 0 0 144500 +
   ((b+2*u:ℕ):ℚ)*clusterFee):=
 memberTable.sound memberReady hb hu hv hi hu

end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ σ₁ σ₂:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def ZipCap(D:MvPolynomial Coord E)(r t:ℕ):=
 ∃R T,TypeCap D R T∧r≤R∧t≤T

theorem terms_mono{a w v c:ℕ}(h:w≤v):terms a w c≤terms a v c:=by
 unfold terms
 refine(sum_le_sum ?_).trans (sum_le_sum_of_subset (range_mono (by omega)))
 intro g _
 refine(sum_le_sum ?_).trans (sum_le_sum_of_subset (range_mono (by omega)))
 intro k _
 exact sum_le_sum_of_subset (range_mono (by omega))

theorem debit_order{a w c c' d d':ℕ}(hc:c≤c')(hd:d≤d'):
  debit a w c' d'≤debit a w c d:=by
 refine(debit_width hc a w d').trans ?_
 rw[debit_eq,debit_eq]
 by_cases he:d'≤w
 · rw[if_pos he,if_pos (hd.trans he)]
   exact terms_mono (by omega)
 rw[if_neg he]
 exact Nat.zero_le _

namespace Supply
def zipTotal(h:Supply T y a w N P σ)(H D:MvPolynomial Coord E):=
 ∑j∈range N, ∑i∈range (min (j+1) (depthBound a 0 0 1)),
  ZipPart H D (h.spaces j) i

theorem combined{x z:ℕ}(h:Supply T y a w N P σ)
  (hp:TypeCap D r t)(hh:TypeCap H b u)(hc:IsRelPrime D H)
  (hx:0<x)(hx':x≤b+r)(hz:z≤u+t)
  (h₁:(h.zipTotal H D:ℚ)<σ₁)(h₂:(h.zipTotal D H:ℚ)<σ₂)
  (hal:occupancy a w x z 0 0 0 N+σ₁+σ₂≤σ):False:=by
 have ha:(∑j∈range N,finrank E (h.spaces j)) ≤
   occupancy a w x z 0 0 0 N+h.zipTotal H D+h.zipTotal D H:=by
  unfold occupancy zipTotal
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun j hj=> ?_
  refine((h.proper j (mem_range.mp hj)).rank_zip hp hh hc
   (show 0<1 by decide) (show 1≤b+r by omega)).trans ?_
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  simp only[roomAt,mul_zero,zero_add]
  exact debit_order (Nat.mul_le_mul_left _ hx') (Nat.mul_le_mul_left _ hz)
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 linarith only[h₁,h₂,hh',hal]
variable(h:Supply T y a w N P σ)
include h
theorem thin_zip_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:ZipCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a 0 0 1)),
   ZipPart H D (h.spaces j) i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a 0 0 1)),
    meanCell (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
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
 obtain⟨R,T₀,hD₀,hR,hT⟩:=hp
 simp only[Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
 refine(hd.residual_zip hm hD₀ (h.proper j hj) hS hD i).trans (cube_mono ?_)
 exact sub_le_sub (sub_le_sub_left
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl
   (charge_mono hd.model.room l b u hR hT)) (by positivity)) _) le_rfl

theorem thin_zip_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:ZipCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.zipTotal H D:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a 0 0 1) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.thin_zip_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a 0 0 1) hn
 exact h₀.trans h₁

theorem coupled_zip_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:ZipCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a 0 0 1)),
   ZipPart H D (h.spaces j) i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a 0 0 1)),
    meanCell (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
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
 obtain⟨R,T₀,hD₀,hR,hT⟩:=hp
 simp only[Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
 refine(hd.residual_zip hm hD₀ (h.proper j hj) hS hD i).trans (cube_mono ?_)
 exact sub_le_sub (sub_le_sub_left
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl
   (charge_mono hd.model.room l b u hR hT)) (by positivity)) _) le_rfl

theorem coupled_zip_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:ZipCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.zipTotal H D:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a 0 0 1) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.coupled_zip_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u+charge B l b u r t) 0
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a 0 0 1) hn
 exact h₀.trans h₁

end Supply
end
section
variable{s κ ε τ f σ ρ₀:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
theorem PortThin.bill{L₀:ℕ}(h:PortThin 2 a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:ZipCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ThinGauge B b u l s)
  (ht:ThinTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):(hh.zipTotal H D:ℚ)<σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.thin_zip_bill hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 rw[zero_add] at h₂
 exact lt_of_le_of_lt h₁ h₂

theorem PortThinLicensed.bill(h:PortThinLicensed 2 a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:ZipCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ThinGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (194000/(l:ℚ))):(hh.zipTotal H D:ℚ)<σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ThinTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
section
theorem PortSmall.deep_bill{L₀:ℕ}(h:PortSmall 2 a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:ZipCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:DeepGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):(hh.zipTotal H D:ℚ)<σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_zip_bill hl₀ hb₀ h.size ht hp hS hD (h.deep_fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 rw[zero_add] at h₂
 exact lt_of_le_of_lt h₁ h₂

theorem PortSmallLicensed.bill(h:PortSmallLicensed 2 a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:ZipCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},DeepBand B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):(hh.zipTotal H D:ℚ)<σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deep_bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end
end Aster71.Layers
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
variable{σ σ₁ σ₂:ℚ}{D₀:MvPolynomial Coord E}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.zip_bill(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hp:ZipCap D₀ r t)
  (hS:T⊆hits f jets H)(hD:∀x∈T,eval (jets x) D₀≠0)
  (hn:0<n)(h₁:n≤T.card)
  (hcst:PortCost 2 H.totalDegree (Raw.index H) r t n σ):
  (g.supply.zipTotal (toE H) D₀:ℚ)<σ:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.strip_access g fit hc
 obtain⟨S,hS',hs⟩:=exists_subset_card_eq h₁
 have hS:=hS'.trans hS
 have hv:∀x∈S,eval (jets x) D₀≠0:=fun x hx=>hD x (hS' hx)
 have hh:∀x∈S,eval (jets x) (toE H)=0:=fun x hx=>h.vanishes x (hS hx)
 have hS₀:=card_pos.mp (hs.symm ▸ hn:0<S.card)
 rcases hcst with h₀|⟨cheap,bound⟩
 · refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   exact hb.mid_scene g.rates (by decide) hj ho hw (by positivity)
    (hb.mid_ordinary g.rates (by decide) hj)
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  (by decide) cheap
 rcases bound with h₀|⟨hu,h₀⟩
 · refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
   refine hb.mid_scene g.rates (by decide) hj ho hw (by positivity) ?_
   exact hb.broad_solid g.rates g.properties hj a.box le_rfl
    ⟨V,hV,hdeg.trans (by decide),hsf,hv⟩
 refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
  (hS.trans h.inside) hs hS₀ hv hh ?_
 intro B l s hg e ho hw
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
 have ht:ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=a.dual_empty g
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
    ⟨V,hV,hdeg.trans (by decide),hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS



theorem Leading.zip_deny{c' b₁ b₂ u₁ u₂:ℕ}
  (a:Leading ρ f E F D c)(h:Leading ρ f E F H c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hc':1035≤c')
  (hn:0<n)(hm:0< m)
  (h₁:n≤(sites f jets H D).card)(h₂:m≤(sites f jets D H).card)
  (hb₁:b₁≤H.totalDegree)(hu₁:u₁≤Raw.index H)
  (hb₂:b₂≤D.totalDegree)(hu₂:u₂≤Raw.index D)
  (ht:IsRelPrime (toE D) (toE H))(hpos:0<b₁+b₂)
  (hc₁:PortCost 2 D.totalDegree (Raw.index D) b₁ u₁ n σ₁)
  (hc₂:PortCost 2 H.totalDegree (Raw.index H) b₂ u₂ m σ₂)
  (hal:occupancy 144500 63000 (b₁+b₂) (u₁+u₂) 0 0 0 144500+σ₂+σ₁≤ midLongSum):
  False:=by
 have h₁':=a.zip_bill g fit hc ⟨_,_,h.incidence.toTypeCap,hb₁,hu₁⟩
  (sites_subset ..) (fun _ hx=>(site_mem.mp hx).1.2) hn h₁ hc₁
 have h₂':=h.zip_bill g fit hc' ⟨_,_,a.incidence.toTypeCap,hb₂,hu₂⟩
  (sites_subset ..) (fun _ hx=>(site_mem.mp hx).1.2) hm h₂ hc₂
 exact g.supply.combined a.incidence.toTypeCap h.incidence.toTypeCap ht hpos
  (Nat.add_le_add hb₁ hb₂) (Nat.add_le_add hu₁ hu₂) h₂' h₁' hal

end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers.Stage
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w r t R U z:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
private theorem debit_add(ha:R≤a)(hw:U≤w):
  debit (a-R) (w-U) b u=debit a w (R+b) (U+u):=by
 unfold debit
 rw[Nat.sub_sub,Nat.sub_sub]
 split_ifs<;>first | rfl | omega

variable(h:Stage T y a w j V)(hD:Prior D T y a w R U z)
include h hD

/-- Dividing by the compulsory power preserves the contact order away from D. -/
theorem prior_stage(hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0):
  Stage S y a w j (extract (D^(j-z)) V):=by
 refine⟨extract_le (pow_ne_zero _ hD.ne) h.cap,?_⟩
 intro G hG x hx
 have he:=((Exact.absent (hd x hx)).pow (j-z)).divide
  (h.contact _ (mem_extract.mp hG) _ (hS hx))
 simpa only[mul_zero,Nat.sub_zero] using he

/-- Each rank inequality for the residual frame lifts to the original frame
    with its two degree parameters shifted by the compulsory power. -/
theorem rank_after_prior{c d cost:ℕ}
  (hk:∀{a' w':ℕ},a'≤a→w'≤w →
   Stage (∅ : Finset J) y a' w' j (extract (D^(j-z)) V) →
   finrank E (extract (D^(j-z)) V)≤debit a' w' c d+cost):
  finrank E V≤debit a w ((j-z)*R+c) ((j-z)*U+d)+cost:=by
 have hn:=pow_ne_zero (j-z) hD.ne
 have he:Envelope (extract (D^(j-z)) V) a w ((j-z)*R) ((j-z)*U):=by
  refine Envelope.of_extraction h.cap hn ?_ ?_
  · rw[pow_degree hD.ne]
    exact Nat.mul_le_mul_left _ hD.degree
  rw[idx_pow hD.ne]
  exact Nat.mul_le_mul_left _ hD.index
 rw[←extract_eq hn (fun G hG=>hD.divides (h.cap hG) (h.contact G hG))]
 by_cases hv:extract (D^(j-z)) V= ⊥
 · rw[hv,finrank_bot]
   exact Nat.zero_le _
 obtain⟨ha,hw⟩:=he.fit hv
 rw[←debit_add ha hw]
 exact hk (Nat.sub_le ..) (Nat.sub_le ..) ⟨he.frame,fun _ _ _ hx=>False.elim (notMem_empty _ hx)⟩



end Aster71.Layers.Stage
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w r t R U z:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}
variable{B:Box (Fin 4)}{l:ℕ}{f ε κ:ℚ}{e:J→ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
/-- Remove the forced power before the two powers chosen by the filtration. -/
theorem envelope_prior_pair(hV:V≤flat.frame E a w)
  (hD:Prior D T y a w R U z)(hp:TypeCap F r t)(hH:TypeCap H b u)
  (j n i:ℕ):
  Envelope (residual F H (extract (D^(j-z)) V) n 0 i) a w
   ((j-z)*R+(n*r+i*b)) ((j-z)*U+(n*t+i*u)):=by
 rw[residual,Nat.sub_zero,extract_mul]
 have hd:=pow_ne_zero (j-z) hD.ne
 have hf:=pow_ne_zero n hp.prime.ne_zero
 have hh:=pow_ne_zero i hH.prime.ne_zero
 refine Envelope.of_extraction hV (mul_ne_zero hd (mul_ne_zero hf hh)) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd (mul_ne_zero hf hh),
     totalDegree_mul_of_isDomain hf hh,pow_degree hD.ne,pow_degree hp.prime.ne_zero,
     pow_degree hH.prime.ne_zero,hH.degree,hp.degree]
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hD.degree) _
 change _≤weightedTotalDegree Fin.val (D^(j-z)*(F^n*H^i))
 rw[weight_mul _ hd (mul_ne_zero hf hh),weight_mul _ hf hh,←idx,←idx,←idx,
  idx_pow hD.ne,idx_pow hp.prime.ne_zero,idx_pow hH.prime.ne_zero,hH.index,hp.index]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hD.index) _

private theorem prior_charge(B:Box (Fin 4))(l:ℕ)
  (ha:(j-z)*R+(n*r+i*b)≤a)(hw:(j-z)*U+(n*t+i*u)≤w):
  charge B l b u (a-((j-z)*R+(n*r+i*b))+3) (w-((j-z)*U+(n*t+i*u))+3) =
   charge B l b u (a+3) (w+3)-i*charge B l b u b u-n*charge B l b u r t -
    ((j-z:ℕ):ℚ)*charge B l b u R U:=by
 have hh:=charge_add B l b u ((j-z)*R+(n*r+i*b)) ((j-z)*U+(n*t+i*u))
   (a-((j-z)*R+(n*r+i*b))+3) (w-((j-z)*U+(n*t+i*u))+3)
 rw[←Nat.add_assoc ((j-z)*R+(n*r+i*b)) _ 3,←Nat.add_assoc ((j-z)*U+(n*t+i*u)) _ 3,
   Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
   charge_add B l b u ((j-z)*R),charge_add B l b u (n*r),
   charge_mul,charge_mul,charge_mul] at hh
 linarith only[hh]

private theorem contact_prior_pair{G:MvPolynomial (Fin 4) E}
  (hV:Stage T y a w j V)(hD:Prior D T y a w R U z)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(hf:∀x∈S,eval (y x) F≠0)
  (he:∀x∈S,Exact (y x) H (e x))
  (hG:G∈residual F H (extract (D^(j-z)) V) n 0 i) (x)(hx:x∈S):
  G∈thick (y x) (j-i*e x):=by
 have hr:=((Exact.absent (hf x hx)).pow n).mul ((he x hx).pow i)
 rw[mul_zero,zero_add] at hr
 rw[residual,Nat.sub_zero] at hG
 exact hr.divide ((hV.prior_stage hD hS hd).contact _ (mem_extract.mp hG) x hx)

namespace CoupledTested
variable(h:CoupledTested B H b u l S y e f κ)
include h

theorem residual_pair_prior[Infinite E](hm:CoupledMargin B b u l a w S.card f κ ε)
  (hD:Prior D T y a w R U z)(hp:TypeCap F r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (hf:∀x∈S,eval (y x) F≠0)(n i:ℕ):
  6*720*(strength B l b u)^2*partAt H F (extract (D^(j-z)) V) n 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε -
    i*charge B l b u b u-n*charge B l b u r t -
    ((j-z:ℕ):ℚ)*charge B l b u R U -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_prior_pair hV.cap hD hp hH j n i
 by_cases h₀:residual F H (extract (D^(j-z)) V) n 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun G hG=>contact_prior_pair hV hD hS hd hf h.orders hG)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[prior_charge B l ha hw]



end CoupledTested

namespace ThinTested
variable(h:ThinTested B H b u l S y e f κ)
include h

theorem residual_pair_prior[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (hD:Prior D T y a w R U z)(hp:TypeCap F r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (hf:∀x∈S,eval (y x) F≠0)(n i:ℕ):
  6*720*(strength B l b u)^2*partAt H F (extract (D^(j-z)) V) n 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε -
    i*charge B l b u b u-n*charge B l b u r t -
    ((j-z:ℕ):ℚ)*charge B l b u R U -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_prior_pair hV.cap hD hp hH j n i
 by_cases h₀:residual F H (extract (D^(j-z)) V) n 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun G hG=>contact_prior_pair hV hD hS hd hf h.orders hG)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[prior_charge B l ha hw]



end ThinTested

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers.Stage
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w r t R U z:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
private theorem rank_once(hV:V≤flat.frame E a w)(hf:F≠0)(hh:H≠0)(n i:ℕ):
  partAt H F V n 0 i+finrank E (residual F H V n 0 (i+1)) =
   finrank E (residual F H V n 0 i):=by
 have hc:residual F H V n 0 i≤flat.frame E a w:=
  extract_le (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hh)) hV
 have _:=Submodule.finiteDimensional_of_le hc
 have he:=extract_step (V:=residual F H V n 0 i) hh
 rw[show extract H (residual F H V n 0 i)=residual F H V n 0 (i+1) by
   rw[residual,residual,extract_mul,mul_assoc,pow_succ]] at he
 exact he

private theorem rank_block(hV:V≤flat.frame E a w)(hf:F≠0)(hh:H≠0)
  {p:ℕ}(hπ:0<p)(j n:ℕ):
  finrank E (residual H F V (n+1) 0 (min j (p*(n+1)))) +
   (∑k∈range (min j (p*(n+1))),partAt F H V (k/p+1) 0 k) =
  finrank E (residual H F V (n+1) 0 (min j (p*n))) +
   (∑k∈range (min j (p*n)),partAt F H V (k/p+1) 0 k):=by
 suffices aux:∀m,min j (p*n)≤ m→m≤ min j (p*(n+1)) →
   finrank E (residual H F V (n+1) 0 m) +
    (∑k∈range m,partAt F H V (k/p+1) 0 k) =
   finrank E (residual H F V (n+1) 0 (min j (p*n))) +
    (∑k∈range (min j (p*n)),partAt F H V (k/p+1) 0 k) from
  aux _ (min_le_min le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ n))) le_rfl
 intro m hm
 induction m,hm using Nat.le_induction with
 | base=>exact fun _=>rfl
 | succ m hm ih=>
  intro hm'
  have hlo:n≤ m/p:=(Nat.le_div_iff_mul_le hπ).mpr (by rw[mul_comm];omega)
  have hhi:m/p<n+1:=(Nat.div_lt_iff_lt_mul hπ).mpr (by rw[mul_comm];omega)
  have he:=rank_once hV hh hf (n+1) m
  have hi:=ih (by omega)
  rw[sum_range_succ,show m/p=n by omega]
  omega

private theorem residual_swap(F H:MvPolynomial (Fin 4) E)(V:Submodule E (MvPolynomial (Fin 4) E))
  (n i:ℕ):residual F H V n 0 i=residual H F V i 0 n:=by
 rw[residual,residual,Nat.sub_zero,Nat.sub_zero,mul_comm]

/-- Remove one H and then up to p copies of F, stopping each side at j. -/
theorem rank_uneven(h:Stage T y a w j V)(hp:TypeCap F r t)(hH:TypeCap H b u)
  {p:ℕ}(hπ:0<p):
  finrank E V≤debit a w (j*(b+r)) (j*(u+t)) +
   (∑i∈range j,partAt H F V (min j (p*i)) 0 i) +
   ∑i∈range j,partAt F H V (i/p+1) 0 i:=by
 have aux (n:ℕ):
   finrank E V=finrank E (residual F H V (min j (p*n)) 0 n) +
    (∑i∈range n,partAt H F V (min j (p*i)) 0 i) +
    ∑i∈range (min j (p*n)),partAt F H V (i/p+1) 0 i:=by
  induction n with
  | zero=>
   have hr:residual F H V (min j (p*0)) 0 0=V:=by
    rw[Nat.mul_zero,min_eq_right (Nat.zero_le j),residual,Nat.sub_zero,
      _root_.pow_zero F,_root_.pow_zero H,one_mul,extract_one]
   rw[hr,Nat.mul_zero,min_eq_right (Nat.zero_le j),range_zero,sum_empty,sum_empty,
     add_zero,add_zero]
  | succ n ih=>
   have h₁:=rank_once h.cap hp.prime.ne_zero hH.prime.ne_zero (min j (p*n)) n
   have h₂:=rank_block h.cap hp.prime.ne_zero hH.prime.ne_zero hπ j n
   rw[←residual_swap F H V (min j (p*(n+1))) (n+1),
    ←residual_swap F H V (min j (p*n)) (n+1)] at h₂
   rw[sum_range_succ]
   omega
 have hh:=aux j
 have hj:j≤p*j:=by simpa using Nat.mul_le_mul_right j (show 1≤p from hπ)
 rw[min_eq_left hj] at hh
 have he:=(envelope_double h.cap hp hH j j).rank
 rw[Nat.sub_zero,add_comm (j*r),add_comm (j*t),←Nat.mul_add,←Nat.mul_add] at he
 exact hh.le.trans (Nat.add_le_add_right (Nat.add_le_add_right he _) _)


end Aster71.Layers.Stage
end
noncomputable section
namespace Aster71.Layers.Supply
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F:MvPolynomial Coord E}{B:Box Coord}
 {b u r t a w N j p l r₀ t₀:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}
 {f κ ε σ σ₁ σ₂:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
def unevenX(h:Supply T y a w N P σ)(H F:MvPolynomial Coord E)(p:ℕ):=
 ∑j∈range N, ∑i∈range (j+1),
  partAt H F (h.spaces j) (min (j+1) (p*i)) 0 i

def unevenY(h:Supply T y a w N P σ)(H F:MvPolynomial Coord E)(p:ℕ):=
 ∑j∈range N, ∑i∈range (j+1),
  partAt F H (h.spaces j) (i/p+1) 0 i

theorem uneven{x z:ℕ}(h:Supply T y a w N P σ)(hπ:0<p)
  (hH:TypeCap H b u)(hp:TypeCap F r t)(hx':x≤b+r)(hz:z≤u+t)
  (h₁:(h.unevenX H F p:ℚ)<σ₁)(h₂:(h.unevenY H F p:ℚ)<σ₂)
  (hal:occupancy a w x z 0 0 0 N+σ₁+σ₂≤σ):False:=by
 have ha:(∑j∈range N,finrank E (h.spaces j)) ≤
   occupancy a w x z 0 0 0 N+h.unevenX H F p+h.unevenY H F p:=by
  unfold occupancy unevenX unevenY
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun j hj=> ?_
  refine((h.proper j (mem_range.mp hj)).rank_uneven hp hH hπ).trans ?_
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  simp only[roomAt,mul_zero,zero_add]
  exact debit_order (Nat.mul_le_mul_left _ hx') (Nat.mul_le_mul_left _ hz)
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 linarith only[h₁,h₂,hh',hal]

theorem uneven_aggregate(hn:N≤144500)(q:ℕ→ℕ→ℕ)(g:ℕ→ℕ→ℚ)
  (hg:∀i j,0≤g i j)
  (hb:∀j,j<N→ ∀i,(q j i:ℚ)≤g i (j+1)):
  ((∑j∈range N, ∑i∈range (j+1),q j i:ℕ):ℚ) ≤
   ∑i∈range 144500, ∑j∈range 144500,g i (i+j+1):=by
 rw[Nat.cast_sum]
 refine le_trans ?_ (triangle_trim g hg N 144500 hn)
 refine sum_le_sum fun j hj=> ?_
 have hj':=mem_range.mp hj
 rw[min_eq_left (show j+1≤144500 by omega),Nat.cast_sum]
 exact sum_le_sum fun i _=>hb j hj' i

theorem uneven_density(f:ℚ)(e:J→ℕ)(hS₀:S.Nonempty)(i j:ℕ):
  density f S.card*meanDebt S e i j =
   (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ):=by
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 unfold density meanDebt debt
 rw[←Nat.cast_sum]
 field_simp

private theorem uneven_cell[Infinite E](h:Supply T y a w N P σ)
  (hd:ThinTested B H b u l S y e f κ)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS:S⊆T)(hS₀:S.Nonempty)(hf:∀x∈S,eval (y x) F≠0)
  (hp:TypeCap F r t)(hR:r₀≤r)(hT:t₀≤t)
  (hh:0<strength B l b u)(hj:j<N)(n i:ℕ):
  (partAt H F (h.spaces j) n 0 i:ℚ) ≤
   scaled (strength B l b u) (charge B l b u (a+3) (w+3)+ε -
    i*charge B l b u b u-n*charge B l b u r₀ t₀ -
    density f S.card*meanDebt S e i (j+1)):=by
 have he:=hd.residual_pair_prior hm (Prior.none _ _ _ _ (j+1)) hp (h.proper j hj) hS
  (fun _ _=>by simp) hf n i
 simp only[one_pow,extract_one,Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero] at he
 rw[scaled,uneven_density f e hS₀,le_div_iff₀ (by positivity),mul_comm]
 refine he.trans (cube_mono (sub_le_sub ?_ le_rfl))
 exact sub_le_sub_left (mul_le_mul_of_nonneg_left
  (charge_mono hd.model.room l b u hR hT) (by positivity)) _

theorem uneven_primary[Infinite E](h:Supply T y a w N P σ)
  (hπ:0<p)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS:S⊆T)(hS₀:S.Nonempty)(hf:∀x∈S,eval (y x) F≠0)
  (hp:TypeCap F r t)(hR:r₀≤r)(hT:t₀≤t)
  (hh:0<strength B l b u):
  (h.unevenX H F p:ℚ) ≤
   tiltBill (strength B l b u) (charge B l b u b u) (charge B l b u r₀ t₀)
    (charge B l b u (a+3) (w+3)+ε) (density f S.card) p 144500 S e:=by
 refine uneven_aggregate hn
  (fun j i=>partAt H F (h.spaces j) (min (j+1) (p*i)) 0 i)
  (tiltCell (strength B l b u) (charge B l b u b u) (charge B l b u r₀ t₀)
   (charge B l b u (a+3) (w+3)+ε) (density f S.card) p S e)
  (fun _ _=>scaled_pos ..) ?_
 intro j hj i
 exact uneven_cell h hd hm hS hS₀ hf hp hR hT hh hj _ _

private theorem uneven_step(i p:ℕ)(hp:0<p)(k c:ℚ)(hc:0≤c):
  (i:ℚ)*(k+c/p)≤ i*k+((i/p+1:ℕ):ℚ)*c:=by
 have h₁:(i:ℚ)/p≤((i/p+1:ℕ):ℚ):=by
  rw[div_le_iff₀ (by positivity)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i/p))).le
 rw[mul_add,show(i:ℚ)*(c/p)=(i:ℚ)/p*c by ring]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hc)

theorem uneven_secondary[Infinite E](h:Supply T y a w N P σ)
  (hπ:0<p)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS:S⊆T)(hS₀:S.Nonempty)(hf:∀x∈S,eval (y x) F≠0)
  (hp:TypeCap F r t)(hR:r₀≤r)(hT:t₀≤t)
  (hh:0<strength B l b u):
  (h.unevenY F H p:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u+charge B l b u r₀ t₀/p) 0
    (charge B l b u (a+3) (w+3)+ε) (density f S.card) 144500 S e:=by
 refine uneven_aggregate hn
  (fun j i=>partAt H F (h.spaces j) (i/p+1) 0 i)
  (meanCell (strength B l b u) (charge B l b u b u+charge B l b u r₀ t₀/p) 0
   (charge B l b u (a+3) (w+3)+ε) (density f S.card) S e)
  (fun _ _=>scaled_pos ..) ?_
 intro j hj i
 apply(uneven_cell h hd hm hS hS₀ hf hp hR hT hh hj (i/p+1) i).trans
 unfold meanCell scaled
 rw[mul_zero,sub_zero]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply cube_mono
 refine sub_le_sub ?_ le_rfl
 linarith only[uneven_step i p hπ (charge B l b u b u) _
  (charge_nonneg hd.model.room l b u r₀ t₀)]

end Aster71.Layers.Supply
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{J:Type}{S O:Finset J}{e e':J→ℕ}{i j l₀ γ p n:ℕ}{f κ κ':ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
private theorem twice_extra_scaled(l n:ℕ):2*l*n≤(n-1)*n+l*(l+1):=by
 cases n with
 | zero=>simp
 | succ n=>
  rw[Nat.succ_sub_one]
  rcases le_or_gt (n+1) l with h|h
  · obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
    nlinarith
  obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show l≤n by omega)
  nlinarith

private theorem sum_twice_extra_scaled(l:ℕ)(e:J→ℕ)(O:Finset J):
  2*l*(∑x∈O,e x)≤(∑x∈O,(e x-1)*e x)+O.card*(l*(l+1)):=by
 have hi:=sum_le_sum (s:=O) (fun x _=>twice_extra_scaled l (e x))
 rwa[←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hi

private theorem average_scaled
  (h₁:((∑x∈O,(e x-1)*e x:ℕ):ℚ)≤f/720*κ)
  (h₂:((∑x∈O,(e' x-1)*e' x:ℕ):ℚ)≤f/720*κ')
  (hl:0<l₀)(hg:l₀≤γ)(hκ:(κ+(p:ℚ)*κ')*f≤(l₀:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(l₀+1))*720*O.card):
  (∑x∈O,(e x+p*e' x))≤O.card*(γ+1):=by
 rw[sum_add_distrib,←mul_sum]
 have hc:(∑x∈O,(e x-1)*e x)+p*(∑x∈O,(e' x-1)*e' x) +
   (1+p)*(O.card*(l₀*(l₀+1)))≤2*l₀*(O.card*(γ+1)):=by
  apply(Nat.cast_le (α:=ℚ)).mp
  push_cast
  have hp:=mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℚ) p)
  push_cast at h₁ hp
  linarith only[h₁,hp,hκ]
 apply le_of_mul_le_mul_left _ (show 0<2*l₀ by omega)
 linarith only[sum_twice_extra_scaled l₀ e O,Nat.mul_le_mul_left p (sum_twice_extra_scaled l₀ e' O),hc]

private theorem mass_scaled(he:∀x∈O,0<e x)
  (hs:(∑x∈O,(e x+p*e' x))≤O.card*(γ+1))(i j:ℕ)(hn:n≤p*i):
  O.card*(j-i-i*γ)≤ ∑x∈O,(j-(n*e' x+i*e x))*e x:=by
 let w:J→ℕ:=fun x=>(j-(n*e' x+i*e x))*e x
 have hx (x:J) (ho:x∈O):j≤w x+i*(e x+p*e' x):=by
  have h:=Nat.le_mul_of_pos_right (j-(n*e' x+i*e x)) (he x ho)
  unfold w
  rw[mul_add,←mul_assoc i p,mul_comm i p]
  have hx':=Nat.mul_le_mul_right (e' x) hn
  omega
 have ha:=sum_le_sum hx
 rw[sum_const,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 have hb:=ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left i hs) _)
 change O.card*(j-i-i*γ)≤ ∑x∈O,w x
 rw[Nat.sub_sub,Nat.mul_sub]
 apply Nat.sub_le_iff_le_add.mpr
 convert hb using 2
 ring

private theorem scaled_credit [DecidableEq J] (hf:0<f)
  (he : ∀ x∈O,0<e x) (hd:Disjoint S O)
  (hs:(∑ x∈O,(e x+p*e' x))≤O.card*(γ+1))
  (j i:ℕ) (hn:n≤p*i) :
  (720/f)*((∑ x∈S,(j-i*e x)*e x:ℕ):ℚ)+((720/f)*O.card)*((j-i-i*γ:ℕ):ℚ) ≤
   (720/f)*((∑ x∈S ∪ O,(if x∈O then j-(n*e' x+i*e x) else j-i*e x)*e x:ℕ):ℚ):=by
 rw [sum_union hd,Nat.cast_add,mul_add]
 have h₁:=sum_congr (s₁:=S) (s₂:=S) rfl
  (fun x hx => congrArg (· * e x) (if_neg (show x∉O from disjoint_left.mp hd hx) :
   (if x∈O then j-(n*e' x+i*e x) else j-i*e x)=j-i*e x))
 have h₂:=sum_congr (s₁:=O) (s₂:=O) rfl
  (fun x hx => congrArg (· * e x) (if_pos hx :
   (if x∈O then j-(n*e' x+i*e x) else j-i*e x)=j-(n*e' x+i*e x)))
 rw [h₁,h₂,mul_assoc]
 apply add_le_add_right
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast mass_scaled he hs i j hn)
  (div_nonneg (by norm_num) hf.le)

variable{E:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {B B':Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {a w b u r t l l':ℕ}{T S':Finset J}{y:J→Fin 4→E}{ε:ℚ}

private theorem Stage.scaled_contact[DecidableEq J](h:Stage T y a w j V)(hS:S ∪ O⊆T)
  (hd:∀x∈S,eval (y x) D≠0)
  (he:∀x∈S ∪ O,Exact (y x) H (e x))(he':∀x∈O,Exact (y x) D (e' x))
  (hF:F∈residual D H V n 0 i) (x)(hx:x∈S ∪ O):
  F∈thick (y x) (if x∈O then j-(n*e' x+i*e x) else j-i*e x):=by
 split
 next ho=>
  have hr:=((he' x ho).pow n).mul ((he x hx).pow i)
  rw[residual,Nat.sub_zero] at hF
  exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))
 next ho=>
  have hs:=(mem_union.mp hx).resolve_right ho
  have hr:=((Exact.absent (hd x hs)).pow n).mul ((he x hx).pow i)
  rw[mul_zero,zero_add] at hr
  rw[residual,Nat.sub_zero] at hF
  exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))

namespace ThinTested

private theorem scaled_cap(h:ThinTested B H b u l S y e f κ):TypeCap H b u:=by
 have h₁:=h.model.degree
 have h₂:=h.model.index
 rw[h.model.room.first,one_weight] at h₁
 rw[h.model.room.second] at h₂
 exact⟨h.model.prime,h₁,h₂⟩

private theorem scaled_singular[DecidableEq J](h:ThinTested B H b u l (S ∪ O) y e f κ):
  ((∑x∈O,(e x-1)*e x:ℕ):ℚ)≤f/720*κ:=by
 refine le_trans (Nat.cast_le.mpr ?_) h.singular
 exact sum_le_sum_of_subset_of_nonneg (show O⊆S ∪ O from fun _ hx=>mem_union_right _ hx) (fun _ _ _=>Nat.zero_le _)

theorem residual_scaled[Infinite E][DecidableEq J]
  (h:ThinTested B H b u l (S ∪ O) y e f κ)
  (h':ThinTested B' D r t l' (S' ∪ O) y e' f κ')
  (hm:ThinMargin B b u l a w (S ∪ O).card f κ ε)
  (hV:Stage T y a w j V)
  (hS:S ∪ O⊆T)(hd:∀x∈S,eval (y x) D≠0)
  (hdis:Disjoint S O){l₀ γ:ℕ}
  (hl:0<l₀)(hg:l₀≤γ)(p n:ℕ)(hκ:(κ+(p:ℚ)*κ')*f≤(l₀:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(l₀+1))*720*O.card)(i:ℕ)(hn:n≤p*i):
  6*720*(strength B l b u)^2*partAt H D V n 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε -
    i*charge B l b u b u-n*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)-density f O.card*((j-i-i*γ:ℕ):ℚ)):=by
 have hh:=envelope_double hV.cap h'.scaled_cap h.scaled_cap n i
 rw[partAt]
 by_cases h₀:residual D H V n 0 i= ⊥
 · rw[h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>if x∈O then j-(n*e' x+i*e x) else j-i*e x)
  (fun F hF x hx=>hV.scaled_contact (e':=e') hS hd h.orders
   (fun x ho=>h'.orders x (mem_union_right _ ho)) hF _ hx)
 have hav:=average_scaled h.scaled_singular h'.scaled_singular hl hg hκ
 have hc:=scaled_credit h.price (fun x ho=>h.positive x (mem_union_right _ ho)) hdis hav j i hn
 refine h₁.trans (cube_mono ?_)
 obtain⟨ha,hw⟩:=hh.fit h₀
 have ht:=charge_balance h.model.room l ha hw
 rw[Nat.cast_zero,zero_mul,add_zero] at ht
 unfold density
 linarith only[ht,hc]

end ThinTested
end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers.Supply
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E][DecidableEq J]
 {H F:MvPolynomial Coord E}{B B':Box Coord}
 {b u r t a w N p l r₀ t₀ l' l₀ γ:ℕ}
 {T S S' O:Finset J}{y:J→ Coord→E}{e e':J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}
 {f κ κ' ε σ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
theorem uneven_shared[Infinite E](h:Supply T y a w N P σ)
  (hπ:0<p)(hn:N≤144500)
  (hd:ThinTested B H b u l (S ∪ O) y e f κ)
  (hd':ThinTested B' F r t l' (S' ∪ O) y e' f κ')
  (hm:ThinMargin B b u l a w (S ∪ O).card f κ ε)
  (hS:S ∪ O⊆T)(hS₀:S.Nonempty)(hf:∀x∈S,eval (y x) F≠0)
  (hdis:Disjoint S O)(hl:0<l₀)(hg:l₀≤γ)
  (hκ:(κ+(p:ℚ)*κ')*f≤(l₀:ℚ)*(2*(γ:ℚ)+2-((p:ℚ)+1)*(l₀+1))*720*O.card)
  (hR:r₀≤r)(hT:t₀≤t)(hh:0<strength B l b u):
  (h.unevenX H F p:ℚ) ≤
   tiltSharedBill (strength B l b u) (charge B l b u b u) (charge B l b u r₀ t₀)
    (charge B l b u (a+3) (w+3)+ε) (density f S.card) (density f O.card) γ p 144500 S e:=by
 refine uneven_aggregate hn
  (fun j i=>partAt H F (h.spaces j) (min (j+1) (p*i)) 0 i)
  (tiltSharedCell (strength B l b u) (charge B l b u b u) (charge B l b u r₀ t₀)
   (charge B l b u (a+3) (w+3)+ε) (density f S.card) (density f O.card) γ p S e)
  (fun _ _=>scaled_pos ..) ?_
 intro j hj i
 have he:=hd.residual_scaled hd' hm (h.proper j hj) hS hf hdis hl hg p
  (min (j+1) (p*i)) hκ i (min_le_right ..)
 rw[tiltSharedCell,scaled,uneven_density f e hS₀,le_div_iff₀ (by positivity),mul_comm]
 have ht:j+1-i-i*γ=j+1-i*(γ+1):=by rw[Nat.sub_sub,Nat.mul_succ,add_comm i]
 rw[ht] at he
 refine he.trans (cube_mono ?_)
 have hc:=mul_le_mul_of_nonneg_left (charge_mono hd.model.room l b u hR hT)
  (Nat.cast_nonneg (α:=ℚ) (min (j+1) (p*i)))
 linarith only[hc]

end Aster71.Layers.Supply
end
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Layers.Supply
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E][DecidableEq J]
 {H F:MvPolynomial Coord E}{B B':Box Coord}
 {b u r t a w N p l r₀ t₀ l' l₀ γ:ℕ}
 {T S S' O:Finset J}{y:J→ Coord→E}{e e':J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}
 {f κ κ' ε σ:ℚ}
theorem zip_le_uneven(h:Supply T y a w N P σ)(H F:MvPolynomial Coord E):
  h.zipTotal H F≤h.unevenX H F 1:=by
 unfold zipTotal unevenX
 refine sum_le_sum fun j _=> ?_
 refine(sum_le_sum_of_subset (range_mono (min_le_left (j+1) (depthBound a 0 0 1)))).trans ?_
 refine sum_le_sum fun i hi=> ?_
 rw[one_mul,min_eq_right (mem_range.mp hi).le,partAt,residual,Nat.sub_zero,←mul_pow]
 exact le_rfl


end Aster71.Layers.Supply
end
