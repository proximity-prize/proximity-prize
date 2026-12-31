import ProximityPrize.SubmissionLower.QuadLoomFluxWakeWr
import ProximityPrize.SubmissionLower.TwinJetJoin17
import ProximityPrize.SubmissionLower.QuadRecastSource
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadTensorPair
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {R:Type} [CommRing R]
theorem Hub.face_quint {p h z:R[X]} (e:h*C (z.coeff 5)=z*C (h.coeff 5)) :
    Hub (Pole.face (p*h) (p*z) 0) (p*h) (h.coeff 5) := by
  intro i
  fin_cases i
  · exact ⟨_,rfl⟩
  · exact ⟨z.coeff 5, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  · exact ⟨-z.coeff 5, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  exact ⟨0,by simp [Pole.face,Pole.slab]⟩


open Pole
variable {q:Frame (Frozen k)[X]} {a m p c h z:(Frozen k)[X][X]}

theorem Mobile.solve_quint [CharP k 2130706433]
    (hq:Mobile q) (hb:q.push B=face (p*h) (p*z) 0) (hpair:Pairing (flat B))
    (hh:h.natDegree=5) (hz:z.natDegree≤5) :
    send k h*(send k z).derivative-send k z*(send k h).derivative≠0 := by
  intro he
  have hv := Wake.wr_high (show (send k h).natDegree=5 by rw [send_degree,hh])
    (show (send k z).natDegree≤5 by rw [send_degree];exact hz) he
  have hm : h*C (z.coeff 5)=z*C (h.coeff 5) := by
    apply send_i (k:=k)
    simpa [send,Polynomial.map_mul,coeff_map] using hv
  have h₁ : Hub (q.push B) (p*h) (h.coeff 5) := hb.symm ▸ Hub.face_quint hm
  simp only [push,act,along] at h₁
  have h₂ := h₁.flip'.roll'.flip'.roll'
  have h₃ : h.coeff 5≠0 := by
    have hx : h.coeff h.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))
    rwa [hh] at hx
  exact h₂.pair (mul_ne_zero (mul_ne_zero h₃ hq.right) hq.left) hpair


end Frame
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Wake


theorem shared [IsDomain R] [NeZero (2:R)] [NeZero (3:R)]
    {a m e h z ay my ey hy zy α γ:R} {g r s:Row R}
    (he:e≠0) (hw:h*zy-z*hy≠0) (hz:z≠0)
    (hg:g=Pole.face ay my ey) (hs:s=Pole.face hy zy 0)
    (hr:0=r 3+α*(0-z)+γ*z)
    (ht:∀v,test (Pole.face a m e) (Pole.face h z 0) (D0 g r s v)=0) : α=γ ∧ r 3=0 := by
  have hh:Pole.bar a m e h z s≠0:=by
    rw [hs]
    simpa [Pole.bar,Pole.face,Pole.slab] using mul_ne_zero he hw
  have hv:=Pole.steady he hz (by rw [hg];rfl) (by rw [hs];rfl) hh (ht 0) (ht 1)
  refine ⟨?_,hv⟩
  apply mul_right_cancel₀ hz
  linear_combination hr + hv

theorem emit [IsDomain R] [NeZero (2:R)] [NeZero (3:R)]
    {h z a m e hx zx ax mx ex hy zy ay my ey D l b c α β δ:R}
    {f g r s:Row R}
    (he:e≠0) (hw:h*zy-z*hy≠0) (hz:z≠0) (ha:α≠0)
    (h1:D*α=l) (h2:D*β=b) (h3:D*δ=c) (hf₀:ax=f 0)
    (hf₁:mx=f 1+α*a+β*m) (hf₂:ex-mx=f 2+α*a+δ*(e-m))
    (hf₃:0=f 3+α*(e-m)+α*m)
    (hr₀:hx=r 0) (hr₁:zx=r 1+α*h+β*z) (hr₂:0-zx=r 2+α*h+δ*(0-z))
    (hr₃:r 3=0)
    (hg:g=Pole.face ay my ey) (hs:s=Pole.face hy zy 0)
    (ht:Equation (Pole.face a m e) (Pole.face h z 0) f g r s) :
    echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0 := by
  have hh:Pole.bar a m e h z s≠0:=by
    rw [hs]
    simpa [Pole.bar,Pole.face,Pole.slab] using mul_ne_zero he hw
  have hf:f 3= -α*e:=by linear_combination -hf₃
  exact echo_from h1 h2 h3 hf₀ hf₁ hf₂ hr₀ hr₁ hr₂ hg hs
    (Pole.meets_of_eq he hz (by rw [hg];rfl) hr₃ (by rw [hs];rfl) hh ha hf ht)

end Wake
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}


def dl (q:Frame J) := q.m-q.s*q.l
def dr (q:Frame J) := q.f-q.t*q.n
def wrL (q:Frame J) := q.l.derivative*q.m-q.m.derivative*q.l
def wrR (q:Frame J) := q.n.derivative*q.f-q.f.derivative*q.n
def st (q:Frame J) := q.dl*q.dr
def leftKick (q:Frame J) := q.wrL*q.dr
def leftRow (q:Frame J) := (q.m.derivative-q.s*q.l.derivative)*q.dr
def rightRow (q:Frame J) := (q.f.derivative-q.t*q.n.derivative)*q.dl
def rise (u:J) := send k (C u)

theorem rise_i : Function.Injective (rise (k:=k)) :=
  (send_i (k:=k)).comp C_injective

theorem Swift.scale {α β δ:(Polynomial K)} (v:Swift (k:=k) q α β α δ) :
    q.wrL*q.dr=q.wrR*q.dl ∧
    rise (k:=k) q.dl*α=rise q.wrL ∧
    rise (k:=k) q.st*α=rise q.leftKick ∧
    rise (k:=k) q.st*β=rise q.leftRow ∧
    rise (k:=k) q.st*δ=rise q.rightRow := by
  have hl:=v.l
  have hm:=v.m
  have hn:=v.n
  have hf:=v.f
  simp only [dx,wheel_C,one_mul,along] at hl hm hn hf
  have h₁:rise (k:=k) q.dl*α=rise q.wrL := by
    simp only [rise,dl,wrL,map_sub,map_mul,hl,hm]
    ring
  have h₂:rise (k:=k) q.dr*α=rise q.wrR := by
    simp only [rise,dr,wrR,map_sub,map_mul,hn,hf]
    ring
  refine ⟨?_,h₁,?_,?_,?_⟩
  · apply rise_i (k:=k)
    simp only [rise,map_mul]
    unfold rise at h₁ h₂
    rw [←h₁,←h₂]
    ring
  · simp only [rise,st,leftKick,map_mul]
    unfold rise at h₁
    rw [←h₁]
    ring
  · simp only [rise,st,dl,leftRow,map_mul,map_sub,hl,hm]
    ring
  simp only [rise,st,dr,rightRow,map_mul,map_sub,hn,hf]
  ring

end Frame
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}


def Report (q:Frame J) (h z a m e:J[X]) :=
  echo h z a m e (Dc h) (Dc z) (Dc a) (Dc m) (Dc e)
    h.derivative z.derivative a.derivative m.derivative e.derivative
      (C q.st) (C q.leftKick) (C q.leftRow) (C q.rightRow)=0

def Alive (q:Frame J) :=
   ∃α β δ:(Polynomial K), Swift (k:=k) q α β α δ ∧ α≠0

theorem Alive.wr (v:Alive (k:=k) q) (hm:Mobile q) :
    q.wrL≠0 ∧ q.wrL*q.dr=q.wrR*q.dl := by
  obtain ⟨α,β,δ,hv,hn⟩:=v
  refine ⟨?_,hv.scale.1⟩
  have hl:q.dl≠0:=hm.left
  have hh:rise (k:=k) q.dl≠0:=by
    exact fun hx=>hl (rise_i (k:=k) (show rise q.dl=rise (k:=k) 0 by
      rw [hx];simp [rise]))
  have he:=mul_ne_zero hh hn
  rw [hv.scale.2.1] at he
  intro h
  exact he (by simp [h,rise])


end Frame
end
end
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter Cramer Flux
open scoped Classical
variable {k : Type} [Field k]
variable {A B F G P Q: Form k}
section
variable {D : Type} [CommRing D]
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
def rowsAt (M : Fin 4 → D) (a b c d e f g h:D) : Fin 4 → D :=
  ![ray M a b e f,ray M c d e f,ray M a b g h,ray M c d g h]

private def gap (M : Fin 4→D) := M 0*M 3-M 1*M 2

private theorem gap_rows (M : Fin 4→D) (a b c d e f g h:D) :
    gap (rowsAt M a b c d e f g h) = (a*d-b*c)*(e*h-f*g)*gap M := by
  simp [gap,rowsAt,ray]
  ring

private theorem gap_gem (M N: Fin 4 → D) :
    gem M N = (gap (M+N)-gap M-gap N)^2-4*gap M*gap N := by
  simp [gap,gem]
  ring

theorem gem_rowsAt (M N:Fin 4 → D) (a b c d e f g h:D) :
    gem (rowsAt M a b c d e f g h) (rowsAt N a b c d e f g h) =
      ((a*d-b*c)*(e*h-f*g))^2 * gem M N := by
  have he : rowsAt M a b c d e f g h + rowsAt N a b c d e f g h =
      rowsAt (M+N) a b c d e f g h := by
    funext i
    fin_cases i <;> simp [rowsAt,ray] <;> ring
  rw [gap_gem,he,gap_rows,gap_rows,gap_rows,gap_gem]
  ring

def dull (W:Fin 4 → Fin 4 → D) (M:Fin 4 → D) : Prop :=
  ∀ s t:D, horizontal W s t M=0 ∧ vertical W s t M=0

private theorem off_diag (M N:Fin 4 → D) (h:M 1+M 2=0) (h':N 1+N 2=0)
    (hM:M 3=0) (hN:N 3=0) : gem M N=0 := by
  unfold gem
  rw [eq_neg_of_add_eq_zero_left h,eq_neg_of_add_eq_zero_left h',hM,hN]
  ring

theorem dull.cross {W:Fin 4 → Fin 4 → D} {M N:Fin 4 → D} (hm:dull W M)
    (hn:dull W N) (s t:D) :
    ((spinM W s-s*spinL W s)*(spinF W t-t*spinN W t))^2 * gem M N=0 := by
  have hh:=gem_rowsAt M N 1 s (spinL W s) (spinM W s) 1 t (spinN W t) (spinF W t)
  rw [one_mul,one_mul] at hh
  rw [←hh]
  exact off_diag _ _ (hm s t).1 (hn s t).1 (hm s t).2 (hn s t).2

private theorem fixed_gap {a b:k} (hh:a≠0 ∨ b≠0) (M:Fin 4→k)
    (h₁:a*M 0+b*M 2=0) (h₂:a*M 1+b*M 3=0) :
    gap M=0 := by
  unfold gap
  rcases hh with h|h
  · apply mul_left_cancel₀ h
    linear_combination M 3*h₁-M 2*h₂
  · apply mul_left_cancel₀ h
    linear_combination M 0*h₂-M 1*h₁

theorem fixed_gem {a b:k} (hh:a≠0 ∨ b≠0) (M N:Fin 4→k)
    (h₁:a*M 0+b*M 2=0) (h₂:a*M 1+b*M 3=0)
    (h₃:a*N 0+b*N 2=0) (h₄:a*N 1+b*N 3=0) : gem M N=0 := by
  have hs : gap (M+N)=0 := fixed_gap hh _
    (by simp only [Pi.add_apply];linear_combination h₁+h₃)
    (by simp only [Pi.add_apply];linear_combination h₂+h₄)
  rw [gap_gem,hs,fixed_gap hh M h₁ h₂,fixed_gap hh N h₃ h₄]
  ring

def flipFrame (M:Fin 4→k) : Fin 4→k := ![M 0,M 2,M 1,M 3]
theorem gem_swap (M N:Fin 4→k) : gem (flipFrame M) (flipFrame N) = gem M N := by
  simp [gem,flipFrame];ring


end
section
variable {W : Fin 4 → Fin 4 → k} {M N:Fin 4→k}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem spin_flat (ht : (2:k)≠0) (a b c:k)
    (h : ∀x:k,(c-a*x)-x*(a+b*x)=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h₀ : c=0 := by simpa using h 0
  have ha : a=0 := by
    apply mul_left_cancel₀ ht
    apply mul_left_cancel₀ ht
    linear_combination h (-1)-h 1
  have hb : b=0 := by simpa [ha,h₀] using h 1
  exact ⟨ha,hb,h₀⟩

private theorem first_still (ht : (2:k)≠0) (h : ∀x,spinM W x-x*spinL W x=0) :
    ∀x,spinL W x=0 ∧ spinM W x=0 := by
  obtain ⟨ha,hb,hc⟩:=spin_flat ht (W 0 3+W 1 2) (2*W 1 3) (-(2*W 0 2)) h
  intro x
  simp [spinL,spinM,ha,hb,hc]

private theorem last_still (ht : (2:k)≠0) (h : ∀x,spinF W x-x*spinN W x=0) :
    ∀x,spinN W x=0 ∧ spinF W x=0 := by
  have h₁ : ∀x, (2*W 0 1-(W 1 2-W 0 3)*x)-x*((W 1 2-W 0 3)+(-(2*W 2 3))*x)=0 := by
    intro x
    specialize h x
    unfold spinN spinF at h
    linear_combination h
  obtain ⟨ha,hb,hc⟩:=spin_flat ht (W 1 2-W 0 3) (-(2*W 2 3)) (2*W 0 1) h₁
  have hh : W 0 3-W 1 2=0 := by linear_combination -ha
  intro x
  simp [spinN,spinF,ha,neg_eq_zero.mp hb,hc,hh]

private theorem no_spin (ht : (2:k)≠0)
    (hn : ∃ i j, W i j ≠ 0) (hs : ∀i j,W i j= -W j i)
    (hl : ∀x,spinL W x=0 ∧ spinM W x=0) (hr : ∀x,spinN W x=0 ∧ spinF W x=0) : False := by
  obtain ⟨h₀,h₁⟩:=hl 0
  obtain ⟨h₂,h₃⟩:=hr 0
  have h₄:=(hl 1).1
  have h₅:=(hr 1).1
  simp only [spinL,spinM,spinN,spinF] at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : W 0 1=0 := by apply mul_left_cancel₀ ht;linear_combination h₃
  have hb : W 0 2=0 := by apply mul_left_cancel₀ ht;linear_combination -h₁
  have hc : W 0 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₀-h₂
  have hd : W 1 2=0 := by apply mul_left_cancel₀ ht;linear_combination h₀+h₂
  have he : W 1 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₄-h₀
  have hf : W 2 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₂-h₅
  have hg (i) : W i i=0 := by apply mul_left_cancel₀ ht;linear_combination hs i i
  obtain ⟨i,j,h⟩:=hn
  apply h
  fin_cases i <;> fin_cases j <;> first | exact hg _ | assumption | (rw [hs];simp [ha,hb,hc,hd,he,hf])

theorem dull.blank (ht : (2:k)≠0) (hw : ∃ i j, W i j ≠ 0) (hs : ∀i j,W i j= -W j i)
    (hm:dull W M) (hn:dull W N) : gem M N=0 := by
  by_contra hg
  have he (s t:k) : (spinM W s-s*spinL W s)*(spinF W t-t*spinN W t)=0 := by
    exact eq_zero_of_pow_eq_zero (show _^2=0 from (mul_eq_zero.mp (hm.cross hn s t)).resolve_right hg)
  apply no_spin ht hw hs
  · apply first_still ht
    intro s
    by_contra h
    have hr:=last_still ht (fun t=>(mul_eq_zero.mp (he s t)).resolve_left h)
    have via {D:Fin 4 → k} (hd:dull W D) :
        spinL W s*D 0+spinM W s*D 1=0 ∧ spinL W s*D 2+spinM W s*D 3=0 := by
      have h₁:=(hd s 0).1
      have h₂:=(hd s 1).1
      simp only [horizontal,ray,(hr 0).1,(hr 0).2,(hr 1).1,(hr 1).2] at h₁ h₂
      exact ⟨by linear_combination h₁,by linear_combination h₂-h₁⟩
    have hv : spinL W s≠0 ∨ spinM W s≠0 := by
      by_contra! h₀
      simp [h₀] at h
    exact hg ((gem_swap M N).symm.trans
      (fixed_gem hv _ _ (via hm).1 (via hm).2 (via hn).1 (via hn).2))
  · apply last_still ht
    intro t
    by_contra h
    have hl:=first_still ht (fun s=>(mul_eq_zero.mp (he s t)).resolve_right h)
    have via {D:Fin 4 → k} (hd:dull W D) :
        spinN W t*D 0+spinF W t*D 2=0 ∧ spinN W t*D 1+spinF W t*D 3=0 := by
      have h₁:=(hd 0 t).1
      have h₂:=(hd 1 t).1
      simp only [horizontal,ray,(hl 0).1,(hl 0).2,(hl 1).1,(hl 1).2] at h₁ h₂
      exact ⟨by linear_combination h₁,by linear_combination h₂-h₁⟩
    have hv : spinN W t≠0 ∨ spinF W t≠0 := by
      by_contra! h₀
      simp [h₀] at h
    exact hg (fixed_gem hv M N (via hm).1 (via hm).2 (via hn).1 (via hn).2)


end
section
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
def steel (F:Form k) (x y:k) : Fin 4 → k :=
  let v := fun a b:k=> MvPolynomial.eval ![x,y,a,b] F
  ![v 0 0,v 1 0-v 0 0,v 0 1-v 0 0,v 1 1-v 1 0-v 0 1+v 0 0]

private theorem melt {M : Fin 4→k} {W : Fin 4→Fin 4→k}
    (h : let ι:=algebraMap (Salt k) (Frozen k)
         horizontal (send (Aster71.Plane.Cramer.incl k) W) (ι (mx 0)) (ι (mx 1)) (Aster71.Plane.Cramer.incl k ∘ M)=0 ∧
         vertical (send (Aster71.Plane.Cramer.incl k) W) (ι (mx 0)) (ι (mx 1)) (Aster71.Plane.Cramer.incl k ∘ M)=0) :
    dull W M := by
  let P := send (mc : k →+* Salt k) W
  let L := (mc : k →+* Salt k) ∘ M
  let ι:=algebraMap (Salt k) (Frozen k)
  have hi : Function.Injective ι:=IsFractionRing.injective _ _
  have hx : horizontal P (mx 0) (mx 1) L = 0 := by
    apply hi
    rw [send_h,map_zero]
    exact h.1
  have hy : vertical P (mx 0) (mx 1) L = 0 := by
    apply hi
    rw [send_v,map_zero]
    exact h.2
  intro s t
  let u := MvPolynomial.eval ![s,t]
  have hh:=congrArg u hx
  have hv:=congrArg u hy
  rw [send_h,map_zero] at hh
  rw [send_v,map_zero] at hv
  have hp : send u P=W := by funext i j;simp [u,P,send]
  have hl : u ∘ L=M := by funext i;simp [u,L]
  rw [hp,hl] at hh hv
  simpa [u] using And.intro hh hv

private def ice (x y:k) : (R k)[X] →+* Frozen k :=
  (evalRingHom (Aster71.Plane.Cramer.incl k x)).comp (evalRingHom (C (Aster71.Plane.Cramer.incl k y)))

private theorem steel_plane (F:Form k) (a b x y:k) :
    ice x y (liftPlane (Flux.plane a b F)) =
      Aster71.Plane.Cramer.incl k (MvPolynomial.eval ![x,y,a,b] F) := by
  suffices (ice x y).comp ((mapRingHom (spreadMap k)).comp (Flux.plane a b)) =
      (Aster71.Plane.Cramer.incl k).comp (MvPolynomial.eval ![x,y,a,b]) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro z;simp [Flux.plane,ice,spreadMap]
  · intro i;fin_cases i <;>simp [Flux.plane,ice,spreadMap]

private theorem steel_tile (F:Form k) (x y:k) (a b c d:R k) :
    ice x y (tile F a b c d) = ray (Aster71.Plane.Cramer.incl k ∘ steel F x y)
      (a.eval (Aster71.Plane.Cramer.incl k x)) (b.eval (Aster71.Plane.Cramer.incl k x)) (c.eval (Aster71.Plane.Cramer.incl k x)) (d.eval (Aster71.Plane.Cramer.incl k x)) := by
  have hc (p:R k) : ice x y (C p) = p.eval (Aster71.Plane.Cramer.incl k x) := by simp [ice]
  have ha (p q:k[X][X]) : liftPlane (p+q) = liftPlane p+liftPlane q := Polynomial.map_add ..
  have hs (p q:k[X][X]) : liftPlane (p-q) = liftPlane p-liftPlane q := Polynomial.map_sub ..
  simp only [tile,ha,hs,map_add,map_sub,map_mul,hc,eval_mul,steel_plane,steel,ray,
    Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  simp

def iced (W:Fin 4→Fin 4→k[X]) (F:Form k) : Prop :=
  let P := send (spreadMap k) W
  let a:=spinL P (atom k 0)
  let b:=spinM P (atom k 0)
  let c:=spinN P (atom k 1)
  let d:=spinF P (atom k 1)
  Flux.step F a b c d = 0 ∧ tile F a b c d=0

theorem iced.steel_dull {W:Fin 4→Fin 4→k[X]} (h:iced W F) (x y:k) :
    dull (send (evalRingHom x) W) (steel F x y) := by
  obtain ⟨hx,hy⟩:=h
  have hh:=congrArg (ice x y) hx
  have hv:=congrArg (ice x y) hy
  have hs (p:k[X]) : (spreadMap k p).eval (Aster71.Plane.Cramer.incl k x) = Aster71.Plane.Cramer.incl k (p.eval x) := by
    rw [spreadMap,coe_mapRingHom,eval_map,eval₂_at_apply]
  apply melt
  simp only [Flux.step,map_add,map_zero,steel_tile,spinL,spinM,spinN,spinF,send,eval_add,
    eval_sub,eval_neg,eval_mul,eval_one,hs,atom,eval_C] at hh hv
  simpa [horizontal,vertical,spinL,spinM,spinN,spinF,send] using And.intro hh hv

theorem Operates.freeze {W:Fin 4→Fin 4→k[X]} (h:Operates A B W) (he:energy A W=0) :
    iced W A ∧ iced W B := by
  refine ⟨⟨he,?_⟩,⟨?_,?_⟩⟩
  · apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.2
  · apply Polynomial.ext
    intro i
    rw [Flux.step,coeff_add,tile_coeff,tile_coeff,coeff_zero]
    exact (h i).1
  · apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.1

end
section
open MvPolynomial (degreeOf)
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
private theorem vary_s (h:degreeOf 2 F≤1) (x y s t:k) :
    MvPolynomial.eval ![x,y,s,t] F =
      MvPolynomial.eval ![x,y,0,t] F +
      s*(MvPolynomial.eval ![x,y,1,t] F-MvPolynomial.eval ![x,y,0,t] F) := by
  rw [MvPolynomial.as_sum F,map_sum,map_sum,map_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi=>?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h) with he|he <;>
    simp [MvPolynomial.eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,he] <;> ring

private theorem vary_t (h:degreeOf 3 F≤1) (x y s t:k) :
    MvPolynomial.eval ![x,y,s,t] F =
      MvPolynomial.eval ![x,y,s,0] F +
      t*(MvPolynomial.eval ![x,y,s,1] F-MvPolynomial.eval ![x,y,s,0] F) := by
  rw [MvPolynomial.as_sum F,map_sum,map_sum,map_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi=>?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((MvPolynomial.monomial_le_degreeOf 3 hi).trans h) with he|he <;>
    simp [MvPolynomial.eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,he] <;> ring

theorem steel_at (h:degreeOf 2 F≤1 ∧ degreeOf 3 F≤1) (x y s t:k) :
    MvPolynomial.eval ![x,y,s,t] F = ray (steel F x y) 1 s 1 t := by
  rw [vary_s h.1,vary_t h.2 x y 0 t,vary_t h.2 x y 1 t]
  simp [steel,ray]
  ring

theorem rawGrid_eq (hF:degreeOf 2 F≤1 ∧ degreeOf 3 F≤1)
    (hG:degreeOf 2 G≤1 ∧ degreeOf 3 G≤1) (x y s t p q:k) :
    rawGrid F G x y s t p q =
      ((t-s)*(q-p))^2 * gem (steel F x y) (steel G x y) := by
  have hb (H:Form k) (h:degreeOf 2 H≤1 ∧ degreeOf 3 H≤1) :
      deck s t p q (fun i j=>MvPolynomial.eval ![x,y,i,j] H) = rowsAt (steel H x y) 1 s 1 t 1 p 1 q := by
    funext i
    fin_cases i
    · exact steel_at h _ _ s p
    · exact steel_at h _ _ t p
    · exact steel_at h _ _ s q
    · exact steel_at h _ _ t q
  rw [rawGrid,hb F hF,hb G hG,gem_rowsAt,one_mul,one_mul,mul_one,mul_one]

variable {w:ℕ} {W:Fin 4→Fin 4→k[X]}
private theorem anti_w (h:Plucker B W w) (i j:Fin 4) : W i j= -W j i := by
  obtain ⟨u,v,f,hf,hq⟩:=h.source
  apply mul_left_cancel₀ hf
  rw [mul_neg,←hq,←hq,blade,blade]
  ring

theorem chill [CharP k 2130706433] (ht:Plucker B W w) (ho:Operates A B W)
    (he:energy A W=0)
    (ha:degreeOf 2 A≤1 ∧ degreeOf 3 A≤1) (hb:degreeOf 2 B≤1 ∧ degreeOf 3 B≤1)
    (x y s t p q:k) (h : ∃ i j,(W i j).eval x≠0) : rawGrid A B x y s t p q=0 := by
  have h₂ : (2:k)≠0 := by
    have hu := (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
    simpa using hu
  have hs (i j) : send (evalRingHom x) W i j= -send (evalRingHom x) W j i := by
    rw [send,send,anti_w ht i j,map_neg]
  obtain ⟨h₁,h₃⟩:=ho.freeze he
  rw [rawGrid_eq ha hb,dull.blank h₂ h hs (h₁.steel_dull x y) (h₃.steel_dull x y),mul_zero]

end
section
def meltAt (y s t:k) : Form k →+* k[X] :=
  MvPolynomial.eval₂Hom C ![«X»,C y,C s,C t]

private theorem melt_val (F:Form k) (x y s t:k) :
    (meltAt y s t F).eval x = MvPolynomial.eval ![x,y,s,t] F := by
  suffices (evalRingHom x).comp (meltAt y s t) =
      MvPolynomial.eval ![x,y,s,t] from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a;simp [meltAt]
  · intro i;fin_cases i <;>simp [meltAt]

private def stamps (y s t p q:k) (F:Form k) :=
  deck s t p q (fun i j=>meltAt y i j F)

private theorem stamp_value (x y s t p q:k) :
    (gem (stamps y s t p q F) (stamps y s t p q G)).eval x =
      rawGrid F G x y s t p q := by
  change evalRingHom x _=_
  rw [gem_map,rawGrid]
  congr 1 <;> funext i <;> fin_cases i <;> exact melt_val ..

variable {w : ℕ} {W:Fin 4→Fin 4→k[X]}
private theorem stamp_zero [Infinite k] [CharP k 2130706433] (ht:Plucker B W w)
    (ho:Operates A B W) (he:energy A W=0)
    (ha:degreeOf 2 A≤1 ∧ degreeOf 3 A≤1) (hb:degreeOf 2 B≤1 ∧ degreeOf 3 B≤1)
    (y s t p q:k) : gem (stamps y s t p q A) (stamps y s t p q B)=0 := by
  obtain ⟨i,j,h₀,_⟩:=ht.peak
  apply mul_left_cancel₀ h₀
  apply Polynomial.funext
  intro x
  rw [eval_mul,stamp_value,mul_zero,eval_zero]
  by_cases hx:(W i j).eval x=0
  · rw [hx,zero_mul]
  rw [chill ht ho he ha hb x y s t p q ⟨i,j,hx⟩,mul_zero]

private theorem gem_dvd {U V «Z» : k[X]} {F G A B : Fin 4 → k[X]}
    (hf:∀i, «Z»∣U*F i-V*A i) (hg:∀i,«Z»∣U*G i-V*B i)
    (h:gem A B=0) : «Z»∣gem F G * (U*U)^2 := by
  let φ:=Ideal.Quotient.mk (Ideal.span ({«Z»}:Set k[X]))
  have via {P Q:Fin 4→k[X]} (hp:∀i,«Z»∣U*P i-V*Q i) :
      (fun i=>φ U*(φ ∘ P) i)=(fun i=>φ V*(φ ∘ Q) i) := by
    funext i
    have hz : φ (U*P i-V*Q i)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hp i))
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at hz
    exact hz
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  rw [mul_comm,map_mul,map_pow,map_mul,gem_map,←gem_smul,via hf,via hg,gem_smul,←gem_map,h,map_zero,mul_zero]

private theorem stamp_dvd {U V «Z»:k[X]} (y:k)
    (hp:∀i j,«Z»∣U*meltAt y i j P-V*meltAt y i j A)
    (hq:∀i j,«Z»∣U*meltAt y i j Q-V*meltAt y i j B)
    (s t p q:k) (h:gem (stamps y s t p q A) (stamps y s t p q B)=0) :
    «Z»∣gem (stamps y s t p q P) (stamps y s t p q Q)*(U*U)^2 := by
  refine gem_dvd (V:=V) ?_ ?_ h
  · intro i
    fin_cases i
    · exact hp s p
    · exact hp t p
    · exact hp s q
    · exact hp t q
  · intro i
    fin_cases i
    · exact hq s p
    · exact hq t p
    · exact hq s q
    · exact hq t q

theorem thaw [Infinite k] [CharP k 2130706433] (ht:Plucker B W w) (ho:Operates A B W)
    (ha:degreeOf 2 A≤1 ∧ degreeOf 3 A≤1) (hb:degreeOf 2 B≤1 ∧ degreeOf 3 B≤1)
    {ξ y:k} {U V:k[X]} (hu:U≠0) (hd:U.natDegree≤1057296)
    (hp:∀i j,(«X»-C ξ)^537785567∣U*meltAt y i j P-V*meltAt y i j A)
    (hq:∀i j,(«X»-C ξ)^537785567∣U*meltAt y i j Q-V*meltAt y i j B)
    (h:∃s t p q:k,rawGrid P Q ξ y s t p q ≠0) : energy A W≠0 := by
  intro he
  obtain ⟨s,t,p,q,hg⟩:=h
  have hv:=stamp_dvd y hp hq s t p q (stamp_zero ht ho he ha hb y s t p q)
  let L:=gem (stamps y s t p q P) (stamps y s t p q Q)
  have hL : L.eval ξ≠0 := by rw [show L =gem _ _ from rfl,stamp_value];exact hg
  have hne : L≠0 := fun e=>hL (by rw [e,eval_zero])
  have hn := pow_ne_zero 2 (mul_ne_zero hu hu)
  have hU := mul_ne_zero hne hn
  have h₁ := (le_rootMultiplicity_iff hU).mpr hv
  rw [rootMultiplicity_mul hU,rootMultiplicity_eq_zero (show ¬L.IsRoot ξ from hL),zero_add] at h₁
  have h₂:=natDegree_le_of_dvd ((le_rootMultiplicity_iff hn).mp h₁) hn
  rw [natDegree_pow,natDegree_X_sub_C,natDegree_pow,natDegree_mul hu hu] at h₂
  omega

end
end
section
variable {R S:Type} [CommRing R] [CommRing S]
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem melt_value (F:Form k) (x y s t:k) :
    (meltAt y s t F).eval x = MvPolynomial.eval ![x,y,s,t] F := by
  suffices (evalRingHom x).comp (meltAt y s t) =
      MvPolynomial.eval ![x,y,s,t] from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a;simp [meltAt]
  · intro i;fin_cases i <;>simp [meltAt]

private def cardsAt (y s t p q:k) (F:Form k) :=
  deck s t p q (fun i j=>meltAt y i j F)


def plate (F:Form k) :=
  Flux.plane 0 0 F*Flux.plane 1 1 F - Flux.plane 0 1 F*Flux.plane 1 0 F

theorem steel_det (F:Form k) (x y:k) :
    gdet (steel F x y) = ((plate F).eval (C y)).eval x := by
  have hv (s t:k) : (Flux.plane s t F).eval (C y)=meltAt y s t F := by
    suffices (evalRingHom (C y)).comp (Flux.plane s t)=meltAt y s t from DFunLike.congr_fun this F
    apply MvPolynomial.ringHom_ext
    · intro a;simp [Flux.plane,meltAt]
    · intro i;fin_cases i <;>simp [Flux.plane,meltAt]
  rw [plate,eval_sub,eval_mul,eval_mul,hv,hv,hv,hv,eval_sub,eval_mul,eval_mul]
  simp only [melt_value]
  simp [gdet,steel]
  ring

private theorem cardValue (F:Form k) (x y s t p q:k) :
    (gdet (cardsAt y s t p q F)).eval x =
      gdet (deck s t p q (fun i j=>MvPolynomial.eval ![x,y,i,j] F)) := by
  change evalRingHom x _=_
  rw [gdet_map]
  congr 1
  funext i;fin_cases i <;>exact melt_value ..

private theorem shape_det (F:Form k) (h:degreeOf 2 F≤1 ∧ degreeOf 3 F≤1)
    (x y s t p q:k) :
    (gdet (cardsAt y s t p q F)).eval x =
    ((t-s)*(q-p))*((plate F).eval (C y)).eval x := by
  rw [cardValue,←steel_det]
  simp [gdet,deck,steel_at h,ray]
  ring

private theorem cards_dvd {U V «Z»:k[X]} {P Q:Fin 4→k[X]} (hp:∀i,«Z»∣U*P i-V*Q i) (h:gdet Q=0) :
    «Z»∣gdet P * U^2 := by
  let φ:=Ideal.Quotient.mk (Ideal.span ({«Z»}:Set k[X]))
  have via : (fun i=>φ U*(φ ∘ P) i)=(fun i=>φ V*(φ ∘ Q) i) := by
    funext i
    have hz : φ (U*P i-V*Q i)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hp i))
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at hz
    exact hz
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  rw [mul_comm,map_mul,map_pow,gdet_map,←gdet_smul,via,gdet_smul,←gdet_map,h,map_zero,mul_zero]

theorem unfreeze [Infinite k] (hb:degreeOf 2 B≤1 ∧ degreeOf 3 B≤1)
    {ξ y s t p q:k} {U V:k[X]} (hu:U≠0) (hd:U.natDegree≤1057296)
    (hq:∀i j,(«X»-C ξ)^537785567∣U*meltAt y i j Q-V*meltAt y i j B)
    (h:gdet (deck s t p q (fun i j=>MvPolynomial.eval ![ξ,y,i,j] Q))≠0) :
    (plate B).eval (C y) ≠ 0 := by
  intro he
  have hv : («X»-C ξ)^537785567∣gdet (cardsAt y s t p q Q)*U^2 := by
    refine cards_dvd (Q:=cardsAt y s t p q B) (V:=V) ?_ ?_
    · intro i
      fin_cases i
      · exact hq s p
      · exact hq t p
      · exact hq s q
      · exact hq t q
    · apply Polynomial.funext
      intro x
      rw [shape_det _ hb,he,eval_zero,mul_zero]
  let L:=gdet (cardsAt y s t p q Q)
  have hL : L.eval ξ≠0 := by rw [show L =gdet _ from rfl,cardValue];exact h
  have hne : L≠0 := fun e=>hL (by rw [e,eval_zero])
  have hn := pow_ne_zero 2 hu
  have hU := mul_ne_zero hne hn
  have h₁ := (le_rootMultiplicity_iff hU).mpr hv
  rw [rootMultiplicity_mul hU,rootMultiplicity_eq_zero (show ¬L.IsRoot ξ from hL),zero_add] at h₁
  have h₂:=natDegree_le_of_dvd ((le_rootMultiplicity_iff hn).mp h₁) hn
  rw [natDegree_pow,natDegree_X_sub_C,natDegree_pow] at h₂
  omega

end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
variable {W:Fin 4→Fin 4→k} {M:Fin 4→k}
private theorem spin_base (ht : (2:k)≠0) (a b c:k)
    (h : ∀x:k,(c-a*x)-x*(a+b*x)=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h₀ : c=0 := by simpa using h 0
  have ha : a=0 := by
    apply mul_left_cancel₀ ht
    apply mul_left_cancel₀ ht
    linear_combination h (-1)-h 1
  have hb : b=0 := by simpa [ha,h₀] using h 1
  exact ⟨ha,hb,h₀⟩

private theorem left_still (ht : (2:k)≠0) (h : ∀x,spinM W x-x*spinL W x=0) :
    ∀x,spinL W x=0 ∧ spinM W x=0 := by
  obtain ⟨ha,hb,hc⟩:=spin_base ht (W 0 3+W 1 2) (2*W 1 3) (-(2*W 0 2)) h
  intro x
  simp [spinL,spinM,ha,hb,hc]

private theorem right_still (ht : (2:k)≠0) (h : ∀x,spinF W x-x*spinN W x=0) :
    ∀x,spinN W x=0 ∧ spinF W x=0 := by
  have h₁ : ∀x, (2*W 0 1-(W 1 2-W 0 3)*x)-x*((W 1 2-W 0 3)+(-(2*W 2 3))*x)=0 := by
    intro x
    specialize h x
    unfold spinN spinF at h
    linear_combination h
  obtain ⟨ha,hb,hc⟩:=spin_base ht (W 1 2-W 0 3) (-(2*W 2 3)) (2*W 0 1) h₁
  have hh : W 0 3-W 1 2=0 := by linear_combination -ha
  intro x
  simp [spinN,spinF,ha,neg_eq_zero.mp hb,hc,hh]

private theorem bad_spin (ht : (2:k)≠0)
    (hn : ∃ i j, W i j ≠ 0) (hs : ∀i j,W i j= -W j i)
    (hl : ∀x,spinL W x=0 ∧ spinM W x=0) (hr : ∀x,spinN W x=0 ∧ spinF W x=0) : False := by
  obtain ⟨h₀,h₁⟩:=hl 0
  obtain ⟨h₂,h₃⟩:=hr 0
  have h₄:=(hl 1).1
  have h₅:=(hr 1).1
  simp only [spinL,spinM,spinN,spinF] at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : W 0 1=0 := by apply mul_left_cancel₀ ht;linear_combination h₃
  have hb : W 0 2=0 := by apply mul_left_cancel₀ ht;linear_combination -h₁
  have hc : W 0 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₀-h₂
  have hd : W 1 2=0 := by apply mul_left_cancel₀ ht;linear_combination h₀+h₂
  have he : W 1 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₄-h₀
  have hf : W 2 3=0 := by apply mul_left_cancel₀ ht;linear_combination h₂-h₅
  have hg (i) : W i i=0 := by apply mul_left_cancel₀ ht;linear_combination hs i i
  obtain ⟨i,j,h⟩:=hn
  apply h
  fin_cases i <;> fin_cases j <;> first | exact hg _ | assumption | (rw [hs];simp [ha,hb,hc,hd,he,hf])


private theorem sole (ht:(2:k)≠0) (hn : ∃ i j,W i j ≠ 0) (hs : ∀i j,W i j= -W j i)
    (h:dull W M) (hg:gdet M≠0) : (∃s, spinM W s-s*spinL W s≠0) ∧ (∃t,spinF W t-t*spinN W t≠0) := by
  unfold gdet at hg
  constructor
  · by_contra! hz
    have hl:=left_still ht hz
    apply bad_spin ht hn hs hl
    intro t
    have h₁:=(h 0 t).1
    have h₂:=(h 1 t).1
    simp only [horizontal,ray,(hl 0).1,(hl 0).2,(hl 1).1,(hl 1).2] at h₁ h₂
    constructor
    · apply mul_left_cancel₀ hg
      linear_combination (M 3+M 2)*h₁-M 2*h₂
    · apply mul_left_cancel₀ hg
      linear_combination M 0*h₂-(M 0+M 1)*h₁
  · by_contra! hz
    have hr:=right_still ht hz
    apply bad_spin ht hn hs _ hr
    intro s
    have h₁:=(h s 0).1
    have h₂:=(h s 1).1
    simp only [horizontal,ray,(hr 0).1,(hr 0).2,(hr 1).1,(hr 1).2] at h₁ h₂
    constructor
    · apply mul_left_cancel₀ hg
      linear_combination (M 3+M 1)*h₁-M 1*h₂
    · apply mul_left_cancel₀ hg
      linear_combination M 0*h₂-(M 0+M 2)*h₁
end

variable {w:ℕ} {W:Fin 4→Fin 4→k[X]}
private theorem anti_spin (h:Plucker B W w) (i j:Fin 4) : W i j= -W j i := by
  obtain ⟨u,v,f,hf,hq⟩:=h.source
  apply mul_left_cancel₀ hf
  rw [mul_neg,←hq,←hq,blade,blade]
  ring



def deltaL {D:Type} [CommRing D] (W:Fin 4→Fin 4→D) (s:D) := spinM W s-s*spinL W s
def deltaR {D:Type} [CommRing D] (W:Fin 4→Fin 4→D) (t:D) := spinF W t-t*spinN W t

theorem Operates.fixed [Infinite k] [CharP k 2130706433] (ho:Operates A B W)
    (hp:Plucker B W w) (hd:plate B≠0) :
    ∃ s t:k,deltaL W (C s)≠0 ∧ deltaR W (C t)≠0 := by
  obtain ⟨y,hy⟩ : ∃ y:k,(plate B).eval (C y)≠0 := by
    by_contra! h
    apply hd
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (C_injective (R:=k))).mono
    rintro _ ⟨a,rfl⟩
    exact (h a).trans eval_zero.symm
  obtain ⟨i,j,hn,_⟩:=hp.peak
  obtain ⟨x,hx⟩ : ∃ x:k,((W i j)*(plate B).eval (C y)).eval x≠0 := by
    by_contra! h
    exact mul_ne_zero hn hy (Polynomial.funext fun x => by rw [h,eval_zero])
  rw [eval_mul,mul_ne_zero_iff,←steel_det] at hx
  have h₂ : (2:k)≠0 := by
    have hu := (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
    simpa using hu
  have hs (i j) : send (evalRingHom x) W i j= -send (evalRingHom x) W j i := by
    rw [send,send,anti_spin hp i j,map_neg]
  have hb:iced W B := by
    constructor
    · apply Polynomial.ext
      intro i
      rw [Flux.step,coeff_add,tile_coeff,tile_coeff,coeff_zero]
      exact (ho i).1
    · apply Polynomial.ext
      intro i
      rw [tile_coeff,coeff_zero]
      exact (ho i).2.1
  obtain ⟨⟨s,hs'⟩,t,ht⟩:=sole h₂ ⟨i,j,hx.1⟩ hs (hb.steel_dull x y) hx.2
  refine ⟨s,t,fun e=>hs' ?_,fun e=>ht ?_⟩
  · simpa [send,deltaL,spinM,spinL] using congrArg (evalRingHom x) e
  · simpa [send,deltaR,spinN,spinF] using congrArg (evalRingHom x) e

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
section
open QuadTaylor.Singular.Fine.Arrow.Cross Cramer.Flux
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}


def arms (W:Fin 4→Fin 4→k[X]) : Frame J :=
  let frameZ := QuadTaylor.Singular.Fine.Arrow.Cross.send (spreadMap k) W
  ⟨atom k 0,atom k 1,spinL frameZ (atom k 0),spinM frameZ (atom k 0),
    spinN frameZ (atom k 1),spinF frameZ (atom k 1)⟩

theorem pane_plane (F:Four k) (s t:k) : pane F s t=Flux.plane s t F := by
  suffices planeAt (RingHom.id k) s t=Flux.plane s t from DFunLike.congr_fun this F
  refine MvPolynomial.ringHom_ext (fun c=>?_) (fun i=>?_)
  · simp [planeAt,Flux.plane]
  fin_cases i <;>simp [planeAt,Flux.plane]

theorem panel_flat (F:Four k) (i:ℕ) (r:Fin 4) :
    (flat F r).coeff i=spreadMap k (Flux.panel F i r) := by
  fin_cases r <;>simp only [Flux.panel,flat,plain,corners,pane_plane,fixedPlane,
    Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,coeff_map] <;>rfl

theorem panel_pair (hp:Plucker B W w) : Pairing (flat B) := by
  obtain ⟨r,s,hn,_⟩ := hp.peak
  obtain ⟨i,j,u,hu,h₁⟩ := hp.source
  refine ⟨r,s,i,j,fun he=>?_⟩
  have h₀ := sub_eq_zero.mpr he
  rw [panel_flat,panel_flat,panel_flat,panel_flat,_root_.mul_comm (spreadMap k (Flux.panel B j r)),
    ←map_mul,←map_mul,←map_sub] at h₀
  change spreadMap k (blade B i j r s)=0 at h₀
  rw [h₁] at h₀
  exact mul_ne_zero hu hn ((Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective)
    (show spreadMap k (u*W r s)=spreadMap k 0 by rw [h₀,map_zero]))

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

open QuadTaylor.Singular.Fine.Arrow
local notation "sP" => (Salt k)[X]

def generic (k:Type) [Field k] : k[X]→+*(Salt k)[X] := mapRingHom MvPolynomial.C
def raw (k:Type) [Field k] (i:Fin 2) : (Salt k)[X] := C (MvPolynomial.X i)

theorem push_raw {L:Type} [Field L] (ψ:Salt k→+*L) (P:k[X]) :
    mapRingHom ψ (generic k P)=P.map (ψ.comp MvPolynomial.C) :=
  Polynomial.map_map _ _ _

theorem raw_ne (P:sP) (s:k) (h:P.map (MvPolynomial.eval (fun _=>s))≠0) :
    P.map (algebraMap (Salt k) (Frozen k))≠0 := by
  intro he
  have h₀ : P=0 :=
    Polynomial.map_injective _ (IsFractionRing.injective (Salt k) (Frozen k))
      (he.trans (Polynomial.map_zero _).symm)
  exact h (by rw [h₀,Polynomial.map_zero])

theorem generic_delta (W:Fin 4→Fin 4→k[X]) (s t:k) (hs:deltaL W (C s)≠0)
    (ht:deltaR W (C t)≠0) : Mobile (arms W) := by
  let γ:=algebraMap (Salt k) (Frozen k)
  let frameZ:=Cross.send (generic k) W
  have hv : ∀i j,mapRingHom γ (frameZ i j)=spreadMap k (W i j) := by
    intro i j
    exact push_raw γ (W i j)
  have hu (x:k) (i j:Fin 4) :
      mapRingHom (MvPolynomial.eval (fun _:Fin 2=>x)) (frameZ i j)=W i j := by
    rw [show frameZ i j=generic k (W i j) from rfl,push_raw]
    have hh : (MvPolynomial.eval (fun _:Fin 2=>x)).comp MvPolynomial.C=RingHom.id k :=
      RingHom.ext fun a=>by simp
    rw [hh,Polynomial.map_id]
  have ho (i:Fin 2) : mapRingHom γ (raw k i)=atom k i := by simp [raw,atom,γ]
  have he (x:k) (i:Fin 2) :
      mapRingHom (MvPolynomial.eval (fun _:Fin 2=>x)) (raw k i)=C x := by simp [raw]
  refine ⟨?_,?_,by simp [arms,atom],by simp [arms,atom]⟩
  · have h₀ : mapRingHom (MvPolynomial.eval (fun _:Fin 2=>s)) (deltaL frameZ (raw k 0))≠0 := by
      simpa only [deltaL,spinM,spinL,map_sub,map_mul,map_neg,map_add,map_ofNat,hu,he] using hs
    have h₁ : mapRingHom γ (deltaL frameZ (raw k 0))≠0 := raw_ne _ s h₀
    simpa only [arms,deltaL,spinM,spinL,map_sub,map_mul,map_neg,map_add,map_ofNat,hv,ho,
      Cross.send] using h₁
  have h₀ : mapRingHom (MvPolynomial.eval (fun _:Fin 2=>t)) (deltaR frameZ (raw k 1))≠0 := by
    simpa only [deltaR,spinF,spinN,map_sub,map_mul,map_neg,map_add,map_ofNat,hu,he] using ht
  have h₁ : mapRingHom γ (deltaR frameZ (raw k 1))≠0 := raw_ne _ t h₀
  simpa only [arms,deltaR,spinF,spinN,map_sub,map_mul,map_neg,map_add,map_ofNat,hv,ho,
    Cross.send] using h₁
end Frame
end
end
section
set_option maxHeartbeats 280000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0


variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open QuadTaylor.Singular.Fine.Arrow.Cross QuadTaylor.Singular.Fine.Arrow
open Cramer.Flux Koala29.Contact.Syl

theorem tag_quad [NeZero (2:k)] (i:Fin 2) (a b c:k)
    (h:Aster71.Plane.Cramer.incl k a-(algebraMap (Salt k) (Frozen k) (MvPolynomial.X i))*Aster71.Plane.Cramer.incl k b-(algebraMap (Salt k) (Frozen k) (MvPolynomial.X i))*(Aster71.Plane.Cramer.incl k b+(algebraMap (Salt k) (Frozen k) (MvPolynomial.X i))*Aster71.Plane.Cramer.incl k c)=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  let g:=algebraMap (Salt k) (Frozen k)
  let x:Salt k:=MvPolynomial.X i
  have h₀:MvPolynomial.C a-x*MvPolynomial.C b-x*(MvPolynomial.C b+x*MvPolynomial.C c)=0 := by
    apply IsFractionRing.injective (Salt k) (Frozen k)
    simp only [map_sub,map_mul,map_add,map_zero]
    exact h
  have he (v:k):a-v*b-v*(b+v*c)=0 := by
    simpa [x] using congrArg (MvPolynomial.eval (fun _:Fin 2=>v)) h₀
  have ha:a=0:=by simpa using he 0
  have hb:2*(2*b)=0:=by linear_combination he (-1)-he 1
  have h₁:=(mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (NeZero.ne 2))).resolve_left (NeZero.ne 2)
  exact ⟨ha,h₁,by simpa [ha,h₁] using he 1⟩

theorem tag_pair [NeZero (2:k)] (i:Fin 2) (a b c:k[X]) (x:k) (m:ℕ)
    (h:(Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m ∣
      spreadMap k a-atom k i*spreadMap k b-atom k i*(spreadMap k b+atom k i*spreadMap k c)) :
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m ∣ spreadMap k b+atom k i*spreadMap k c ∧
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m ∣ spreadMap k a-atom k i*spreadMap k b := by
  have hx:= (xd_taylor _ _ _).mpr h
  have hv (p:k[X]) : taylor (Aster71.Plane.Cramer.incl k x) (spreadMap k p)=(taylor x p).map (Aster71.Plane.Cramer.incl k) :=
    (map_taylor _ _ _).symm
  have h₁ (j:ℕ) (hj:j < m) :
      (taylor x a).coeff j=0 ∧ (taylor x b).coeff j=0 ∧ (taylor x c).coeff j=0 := by
    have hh:=X_pow_dvd_iff.mp hx j hj
    simp only [map_sub,taylor_mul,map_add,atom,taylor_C,hv,coeff_sub,coeff_add,coeff_C_mul,coeff_map] at hh
    exact tag_quad i _ _ _ hh
  constructor <;> rw [←xd_taylor,X_pow_dvd_iff] <;> intro j hj
  all_goals
    obtain ⟨ha,hb,hc⟩:=h₁ j hj
    simp only [map_sub,taylor_mul,map_add,atom,taylor_C,hv,coeff_sub,coeff_add,coeff_C_mul,
      coeff_map,ha,hb,hc,map_zero,mul_zero,sub_zero,add_zero]

end Frame
end
section
set_option maxHeartbeats 180000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Cramer.Flux QuadTaylor.Singular.Fine.Arrow.Cross QuadTaylor.Singular.Fine.Arrow
open Koala29.Contact.Syl

theorem double_factor {T:Type} [Field T] {L M V:T[X]} (hL:V∣L) (hM:V∣M) :
    V^2∣L.derivative*M-M.derivative*L := by
  obtain ⟨f,rfl⟩:=hL
  obtain ⟨g,rfl⟩:=hM
  refine ⟨f.derivative*g-g.derivative*f,?_⟩
  simp only [Polynomial.derivative_mul]
  ring

variable {W:Fin 4→Fin 4→k[X]}
theorem divide_left [NeZero (2:k)] (x:k) (m:ℕ)
    (h:(Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m∣(arms W).dl) :
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^(2*m)∣(arms W).wrL := by
  have hm:=tag_pair 0 (-(2*W 0 2)) (W 0 3+W 1 2) (2*W 1 3) x m
  simp only [map_neg,map_mul,map_add,map_ofNat] at hm
  rw [mul_comm 2 m,pow_mul]
  unfold wrL
  apply double_factor
  · simpa [arms,spinL,Cross.send,mul_comm] using (hm (by simpa [dl,arms,spinM,spinL,Cross.send,mul_comm] using h)).1
  simpa [arms,spinM,Cross.send,mul_comm] using (hm (by simpa [dl,arms,spinM,spinL,Cross.send,mul_comm] using h)).2

theorem divide_right [NeZero (2:k)] (x:k) (m:ℕ)
    (h:(Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m∣(arms W).dr) :
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^(2*m)∣(arms W).wrR := by
  have hm:=tag_pair 1 (2*W 0 1) (W 1 2-W 0 3) (-(2*W 2 3)) x m
  simp only [map_neg,map_mul,map_sub,map_ofNat] at hm
  have hu:(Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m∣(arms W).n ∧
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^m∣(arms W).f := by
    have hn : (arms W).n=spreadMap k (W 1 2)-spreadMap k (W 0 3)+atom k 1*(-(2*spreadMap k (W 2 3))) := by
      simp only [arms,spinN,Cross.send];ring
    have hf : (arms W).f=2*spreadMap k (W 0 1)-atom k 1*(spreadMap k (W 1 2)-spreadMap k (W 0 3)) := by
      simp only [arms,spinF,Cross.send];ring
    rw [hn,hf]
    rw [dr,hf,hn] at h
    exact hm h
  rw [mul_comm 2 m,pow_mul]
  exact double_factor hu.1 hu.2

theorem share_right {T:Type} [Field T] {g f L R:T[X]} (x:T)
    (hg: g≠0) (he:L*g=R*f)
    (hr:∀m:ℕ,(Polynomial.X-C x)^m∣g → (Polynomial.X-C x)^(2*m)∣R)
    (hl:L.eval x≠0) : g.eval x≠0 := by
  intro hz
  let p:=Polynomial.X-C x
  let m:=g.rootMultiplicity x
  have hd:p^m∣g:=pow_rootMultiplicity_dvd _ _
  have hm:0< m:=rootMultiplicity_pos hg |>.mpr hz
  have hd':p^(m+1)∣L*g := by
    rw [he]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans (hr m hd)) _
  have hprime:Prime p:=prime_X_sub_C x
  have hl':¬p∣L:=fun h=>hl ((dvd_iff_isRoot).mp h)
  have hp := (hprime.pow_dvd_of_dvd_mul_left (m+1) hl' hd')
  have hne: m+1≤ m:= (le_rootMultiplicity_iff hg).mpr hp
  omega

end Frame
end
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
section
open Cubic.Grid.Arc Polynomial.Bivariate Koala29.Contact.Syl
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

def arc (a b:ℕ) (u v:K) : (Polynomial K)[X] →+* (Polynomial K) :=
  eval₂RingHom ((evalRingHom (C u * Polynomial.X^a)).comp (mapRingHom C)) (C v*Polynomial.X^b)

def dot (i j:ℕ) (c:K) : (Polynomial K)[X] := C (C c*Polynomial.X^i)*Polynomial.X^j

theorem arc_dot :
    arc a b u v (dot i j c)=Polynomial.X^(i*a+j*b)*C (c*u^i*v^j) := by
  simp only [dot,map_mul,map_pow]
  have h₁ (p:(Polynomial K)) : arc a b u v (C p)=p.comp (C u*Polynomial.X^a) := by
    simp [arc,comp,eval_map]
  have h₂:arc a b u v Polynomial.X=C v*Polynomial.X^b := by simp [arc]
  rw [h₁,h₁,h₂,C_comp,X_comp,mul_pow,mul_pow,←pow_mul,←pow_mul,
    mul_comm a,mul_comm b,pow_add]
  ring

theorem arc_dot_tip (h:i*a+j*b=n) : Tip (arc a b u v (dot i j c)) n (c*u^i*v^j) := by
  rw [arc_dot,h]
  exact ⟨_,rfl,eval_C⟩

def Low (P:(Polynomial K)[X]) (a b n:ℕ) := ∀i j:ℕ, i*a+j*b<n → (P.coeff j).coeff i=0

theorem Low.arc_dvd (h:Low P a b n) (u v:K) : Polynomial.X^n∣arc a b u v P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Finset.dvd_sum (fun j _ => ?_)
  have hh:= (P.coeff j).as_sum_range_C_mul_X_pow
  rw [hh,map_sum,Finset.sum_mul,map_sum]
  refine Finset.dvd_sum (fun i _ => ?_)
  change Polynomial.X^n∣arc a b u v (dot i j _)
  rw [arc_dot]
  rcases le_or_gt n (i*a+j*b) with h₀|h₀
  · exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X h₀) _
  simp [h i j h₀]

theorem Low.tip (h:Low P a b (n+1)) (u v:K) : Tip (arc a b u v P) n 0 := by
  obtain ⟨w,hw⟩:=Tip.dvd_iff.mpr (h.arc_dvd u v)
  exact hw.loosen n (Nat.lt_succ_self _)

theorem dx_coeff (P:(Polynomial K)[X]) (j:ℕ) : (Dc P).coeff j=derivative (P.coeff j) := by
  simp only [wheel,one_mul,zero_mul,add_zero]
  ext t
  rw [transposed,coeff_derivative,show (t:(Polynomial K))+1=C ((t:K)+1) by simp,coeff_mul_C,transposed,coeff_derivative]

theorem Low.dx (h:Low P a b n) : Low (Dc P) a b (n-a) := by
  intro i j hij
  rw [dx_coeff,coeff_derivative,h (i+1) j (by rw [Nat.succ_mul];omega),zero_mul]

theorem Low.dy (h:Low P a b n) : Low (derivative P) a b (n-b) := by
  intro i j hij
  rw [coeff_derivative,show (j:(Polynomial K))+1=C ((j:K)+1) by simp,coeff_mul_C,h i (j+1) (by rw [Nat.succ_mul];omega),zero_mul]

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}


structure Ray (P:(Polynomial K)[X]) (a b:ℕ) (u v:K) (n:ℕ) (r x y:K) : Prop where
  base : Tip (arc a b u v P) n r
  dx : Tip (arc a b u v (Dc P)) (n-a) x
  dy : Tip (arc a b u v P.derivative) (n-b) y

theorem Low.ray (h:Low P a b (n+1)) (ha:a≤n) (hb:b≤n) (u v:K) : Ray P a b u v n 0 0 0 := by
  have hx:=h.dx
  have hy:=h.dy
  rw [show n+1-a=n-a+1 by omega] at hx
  rw [show n+1-b=n-b+1 by omega] at hy
  exact ⟨h.tip ..,hx.tip ..,hy.tip ..⟩

theorem Ray.add {r x y p q s:K} (h:Ray P a b u v n r x y) (t:Ray Q a b u v n p q s) :
    Ray (P+Q) a b u v n (r+p) (x+q) (y+s) := by
  constructor
  · rw [map_add];exact h.base.add t.base
  · rw [wheel_add,map_add];exact h.dx.add t.dx
  rw [map_add,map_add];exact h.dy.add t.dy

theorem dot_coeff (i j p q:ℕ) (c:K) : ((dot p q c).coeff j).coeff i =
    if i=p ∧ j=q then c else 0 := by
  simp only [dot,C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply]
  split_ifs <;> simp_all [coeff_monomial,Finsupp.single_apply,eq_comm]

theorem dx_dot (p q:ℕ) (c:K) :
    Dc (dot p q c)=dot (p-1) q (c*p) := by
  apply Polynomial.ext; intro i
  have hk (r:(Polynomial K)) : (C r*Polynomial.X^q).coeff i=if q=i then r else 0 := by
    rw [C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply]
  rw [dx_coeff,dot,dot,hk,hk]
  split_ifs
  · simp only [Polynomial.derivative_mul,derivative_C,Polynomial.derivative_pow,derivative_X,zero_mul,zero_add,map_mul,map_natCast]
    ring
  simp

theorem dy_dot (p q:ℕ) (c:K) :
    (dot p q c).derivative=dot p (q-1) (c*q) := by
  simp only [dot,Polynomial.derivative_mul,derivative_C,Polynomial.derivative_pow,derivative_X,zero_mul,zero_add,map_mul,map_natCast]
  ring

theorem ray_dot (u v:K) (h:i*a+j*b=n) :
    Ray (dot i j c) a b u v n (c*u^i*v^j) (c*i*u^(i-1)*v^j) (c*j*u^i*v^(j-1)) := by
  refine ⟨arc_dot_tip h,?_,?_⟩
  · rw [dx_dot]
    cases i with
    | zero=>simp only [Nat.cast_zero,mul_zero,zero_mul,dot,map_zero];exact Tip.zero_const _
    | succ i=>apply arc_dot_tip;rw [Nat.succ_mul] at h;rw [Nat.add_sub_cancel];omega
  rw [dy_dot]
  cases j with
  | zero=>simp only [Nat.cast_zero,mul_zero,zero_mul,dot,map_zero];exact Tip.zero_const _
  | succ j=>apply arc_dot_tip;rw [Nat.succ_mul] at h;rw [Nat.add_sub_cancel];omega

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

theorem ray_pair {p q:ℕ} (u v:K) (ha:a≤n) (hb:b≤n)
    (h₁:i*a+j*b=n) (h₂:p*a+q*b=n) (hnt:i≠p)
    (h:∀r s:ℕ, r*a+s*b≤n → (P.coeff s).coeff r≠0 → (r=i ∧ s=j) ∨ (r=p ∧ s=q)) :
    let d:=(P.coeff j).coeff i
    let f:=(P.coeff q).coeff p
    Ray P a b u v n
      (d*u^i*v^j+f*u^p*v^q)
      (d*i*u^(i-1)*v^j+f*p*u^(p-1)*v^q)
      (d*j*u^i*v^(j-1)+f*q*u^p*v^(q-1)) := by
  let d:=(P.coeff j).coeff i
  let f:=(P.coeff q).coeff p
  have h₃:Low (P-(dot i j d+dot p q f)) a b (n+1) := by
    intro r s ht
    simp only [coeff_sub,coeff_add,dot_coeff]
    split_ifs with h₄ h₅ h₆
    · exact (hnt (h₄.1.symm.trans h₅.1)).elim
    · simp [h₄.1,h₄.2,d]
    · simp [h₆.1,h₆.2,f]
    have he:(P.coeff s).coeff r=0 := by
      by_contra hh
      exact h₆ ((h r s (by omega) hh).resolve_left h₄)
    simp [he]
  have hv:=(h₃.ray ha hb u v).add ((ray_dot (c:=d) u v h₁).add (ray_dot (c:=f) u v h₂))
  simpa only [sub_add_cancel,zero_add] using hv

theorem ray_one (u v:K) (ha:a≤n) (hb:b≤n)
    (h₁:i*a+j*b=n)
    (h:∀r s:ℕ, r*a+s*b≤n → (P.coeff s).coeff r≠0 → r=i ∧ s=j) :
    let d:=(P.coeff j).coeff i
    Ray P a b u v n (d*u^i*v^j) (d*i*u^(i-1)*v^j) (d*j*u^i*v^(j-1)) := by
  let d:=(P.coeff j).coeff i
  have h₃:Low (P-dot i j d) a b (n+1) := by
    intro r s ht
    simp only [coeff_sub,dot_coeff]
    split_ifs with h₄
    · simp [h₄.1,h₄.2,d]
    have he:(P.coeff s).coeff r=0 := by
      by_contra hh
      exact h₄ (h r s (by omega) hh)
    simp [he]
  have hv:=(h₃.ray ha hb u v).add (ray_dot (c:=d) u v h₁)
  simpa only [sub_add_cancel,zero_add] using hv

theorem at_site {r:ℕ} (h:Koala29.Contact.Syl.ordinary P r) {i j:ℕ} (hc:(P.coeff j).coeff i≠0) : r ≤ i+j := by
  by_contra hu
  exact hc ((X_pow_dvd_iff.mp (h j)) i (by omega))

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}


def crown (h:(Polynomial K)[X]) (n:ℕ) : K := (h.coeff n).coeff 0
def heel (h:(Polynomial K)[X]) (n:ℕ) : K := (h.coeff (n-2)).coeff 1

structure Heavy (h:(Polynomial K)[X]) (n:ℕ) : Prop where
  init : Koala29.Contact.Syl.ordinary h (n-1)
  edge : ∀j < n,(h.coeff j).coeff 0=0

structure Double (h A:(Polynomial K)[X]) (n:ℕ) : Prop extends Heavy h n where
  ord : Koala29.Contact.Syl.ordinary A (n-1)
  top : ∀i j:ℕ, i+j=n-1 → 0<j → (A.coeff j).coeff i=(h.coeff (j-1)).coeff (i+1)

structure Site (n:ℕ) (h z A m e D l B C₀:(Polynomial K)[X]) : Prop where
  zone : 4≤n
  first : Double h A n
  second : Double z m n
  height : Koala29.Contact.Syl.ordinary e n
  speed : crown D 0≠0
  rate : crown l 0≠0
  law : echo h z A m e (Dc h) (Dc z) (Dc A) (Dc m) (Dc e)
     (derivative h) (derivative z) (derivative A) (derivative m) (derivative e) D l B C₀=0

theorem Site.at_arc (γ:Site n h z A m e D l B C₀) (a b:ℕ) (u v:K) :
    let f:=arc a b u v
    echo (f h) (f z) (f A) (f m) (f e) (f (Dc h)) (f (Dc z)) (f (Dc A)) (f (Dc m)) (f (Dc e))
      (f h.derivative) (f z.derivative) (f A.derivative) (f m.derivative) (f e.derivative)
      (f D) (f l) (f B) (f C₀)=0 := by
  simpa only [echo_map,map_zero] using congrArg (arc a b u v) γ.law

theorem arc_origin (ha:0<a) (hb:0<b) (P:(Polynomial K)[X]) (u v:K) :
    Tip (arc a b u v P) 0 (crown P 0) := by
  have hl:Low (P-dot 0 0 (crown P 0)) a b 1 := by
    intro i j h
    have hi:i=0 := by nlinarith
    have hj:j=0 := by nlinarith
    simp [hi,hj,dot_coeff,crown]
  have ht:=(hl.tip u v).add (arc_dot_tip (u:=u) (v:=v) (n:=0)
     (c:=crown P 0) (i:=0) (j:=0) (a:=a) (b:=b) (by simp))
  rw [←map_add,sub_add_cancel] at ht
  simpa using ht

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

theorem Heavy.tip (hp:Heavy P n) (hn:2≤n) (t:K) :
    Ray P 2 1 t 1 n (crown P n+heel P n*t) (heel P n)
      ((n:K)*crown P n+(n-2:K)*heel P n*t) := by
  have h₀:∀r s:ℕ, r*2+s*1≤n → (P.coeff s).coeff r≠0 →
      r=0 ∧ s=n ∨ r=1 ∧ s=n-2 := by
    intro r s hs he
    have hh:=at_site hp.init he
    by_cases hv:r=0
    · subst r
      exact Or.inl ⟨rfl,le_antisymm (by omega) (le_of_not_gt (fun h=>he (hp.edge _ h)))⟩
    omega
  have hh:=ray_pair (a:=2) (b:=1) t 1 hn (by omega)
    (by omega) (by omega) Dp h₀
  simp only [crown,heel] at *
  simp only [pow_zero,one_pow,pow_one,mul_one,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,
    zero_add,Nat.cast_sub hn,Nat.cast_ofNat] at hh
  convert hh using 1 <;> ring

theorem first_tip (hp:Koala29.Contact.Syl.ordinary P n) (hn:2≤n) (t:K) :
    Ray P 2 1 t 1 n (crown P n) 0 ((n:K)*crown P n) := by
  have h₀:∀r s:ℕ, r*2+s*1≤n → (P.coeff s).coeff r≠0 → r=0 ∧ s=n := by
    intro r s hs he
    have hh:=at_site hp he
    omega
  have hh:=ray_one (a:=2) (b:=1) t 1 hn (by omega) (by omega) h₀
  simp only [pow_zero,one_pow,pow_one,mul_one,Nat.cast_zero,mul_zero,zero_mul] at hh
  unfold crown
  convert hh using 1 <;> ring

theorem Double.tip (hp:Double h A n) (hn:4≤n) (t:K) :
    Ray A 2 1 t 1 (n-1) (heel h n) 0 ((n-1:K)*heel h n) := by
  have hx:=first_tip hp.ord (by omega) t
  have hy:crown A (n-1)=heel h n:= by
    rw [crown,hp.top _ _ (by omega) (by omega),heel,show n-1-1=n-2 by omega]
  rw [hy,Nat.cast_sub (by omega),Nat.cast_one] at hx
  exact hx

end Wake
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

theorem trace1 {n:ℕ} (hn:4≤n)
    {h z a m e hx zx ax mx ex hy zy ay my ey D l b c:(Polynomial K)}
    {h₀ a₀ t z₀ m₀ e₀ D₀ l₀ b₀ c₀:K}
    (hph:Tip h (n) (h₀+a₀*t))
    (hpz:Tip z (n) (z₀+m₀*t))
    (hpa:Tip a (n-1) a₀)
    (hpm:Tip m (n-1) m₀)
    (hpe:Tip e (n) e₀)
    (hphx:Tip hx (n-2) a₀)
    (hpzx:Tip zx (n-2) m₀)
    (hpax:Tip ax (n-3) 0)
    (hpmx:Tip mx (n-3) 0)
    (hpex:Tip ex (n-2) 0)
    (hphy:Tip hy (n-1) ((n:K)*h₀+(n-2:K)*a₀*t))
    (hpzy:Tip zy (n-1) ((n:K)*z₀+(n-2:K)*m₀*t))
    (hpay:Tip ay (n-2) ((n-1:K)*a₀))
    (hpmy:Tip my (n-2) ((n-1:K)*m₀))
    (hpey:Tip ey (n-1) ((n:K)*e₀))
    (hpD:Tip D 0 D₀)
    (hpl:Tip l 0 l₀)
    (hpb:Tip b 0 b₀)
    (hpc:Tip c 0 c₀)
    (ht:echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0) :
    9*(z₀+m₀*t)*(D₀*(a₀*z₀-m₀*h₀)*e₀)^2=0 := by
  have hpj := ((hpa.mul_at hpz (2*n-1) (by omega)).sub (hpm.mul_at hph (2*n-1) (by omega)))
  have hpu := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hph (n) (by omega)).add ((hpb.sub hpc).mul_at hpz (n) (by omega)))
  have hpv := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hpa (n-1) (by omega)).add ((hpb.sub hpc).mul_at hpm (n-1) (by omega)))
  have hpr := (((hpj.mul_at ((Tip.zero_const (K:=K) (n)).sub hpu) (3*n-1) (by omega)).loosen (3*n-2) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpzx (n-2) (by omega)).sub ((hpl.mul_at hph (n) (by omega)).loosen (n-2) (by omega))).sub ((hpb.mul_at hpz (n) (by omega)).loosen (n-2) (by omega))) (2*n-2) (by omega)).sub (hpz.mul_at (hpD.mul_at hphx (n-2) (by omega)) (2*n-2) (by omega))) (3*n-2) (by omega)))
  have hpf := ((hpj.mul_at (((hpD.mul_at hpex (n-2) (by omega)).sub (hpv.loosen (n-2) (by omega))).sub ((hpc.mul_at hpe (n) (by omega)).loosen (n-2) (by omega))) (3*n-3) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpmx (n-3) (by omega)).sub ((hpl.mul_at hpa (n-1) (by omega)).loosen (n-3) (by omega))).sub ((hpb.mul_at hpm (n-1) (by omega)).loosen (n-3) (by omega))) (2*n-3) (by omega)).sub (hpz.mul_at (hpD.mul_at hpax (n-3) (by omega)) (2*n-3) (by omega))) (3*n-3) (by omega)))
  have hpg := (hpD.mul_at ((hpj.mul_at hpey (3*n-2) (by omega)).add (hpe.mul_at ((hph.mul_at hpmy (2*n-2) (by omega)).sub (hpz.mul_at hpay (2*n-2) (by omega))) (3*n-2) (by omega))) (3*n-2) (by omega))
  have hps := (hpe.mul_at ((hph.mul_at hpzy (2*n-1) (by omega)).sub (hpz.mul_at hphy (2*n-1) (by omega))) (3*n-1) (by omega))
  have hpx := ((hpz.mul_at hpf (4*n-3) (by omega)).add ((((hpj.add ((hpe.mul_at hph (2*n) (by omega)).loosen (2*n-1) (by omega))).mul_at hpj (4*n-2) (by omega)).mul_at hpl (4*n-2) (by omega)).loosen (4*n-3) (by omega)))
  have hpall := ((((hpD.mul_at (Tip.nine (K:=K)) 0 (by omega)).mul_at hpx (4*n-3) (by omega)).mul_at hps (7*n-4) (by omega)).add ((hpz.mul_at (hpg.sub ((Tip.two (K:=K)).mul_at hpr (3*n-2) (by omega))) (4*n-2) (by omega)).mul_at (((Tip.two (K:=K)).mul_at hpg (3*n-2) (by omega)).sub hpr) (7*n-4) (by omega)))
  have hm:=hpall.zero ht
  linear_combination hm

end Wake
end
section
namespace Wake

theorem trace2 {n:ℕ} (hn:4≤n)
    {h z a m e hx zx ax mx ex hy zy ay my ey D l b c:(Polynomial K)}
    {h₀ a₀ t z₀ m₀ e₀ f₀ D₀ l₀ b₀ c₀:K}
    (hph:Tip h (n) (h₀+a₀*t))
    (hpz:Tip z (n) (z₀+m₀*t))
    (hpa:Tip a (n-1) a₀)
    (hpm:Tip m (n-1) m₀)
    (hpe:Tip e (n+1) (e₀+f₀*t))
    (hphx:Tip hx (n-2) a₀)
    (hpzx:Tip zx (n-2) m₀)
    (hpax:Tip ax (n-3) 0)
    (hpmx:Tip mx (n-3) 0)
    (hpex:Tip ex (n-1) f₀)
    (hphy:Tip hy (n-1) ((n:K)*h₀+(n-2:K)*a₀*t))
    (hpzy:Tip zy (n-1) ((n:K)*z₀+(n-2:K)*m₀*t))
    (hpay:Tip ay (n-2) ((n-1:K)*a₀))
    (hpmy:Tip my (n-2) ((n-1:K)*m₀))
    (hpey:Tip ey (n) ((n+1:K)*e₀+(n-1:K)*f₀*t))
    (hpD:Tip D 0 D₀)
    (hpl:Tip l 0 l₀)
    (hpb:Tip b 0 b₀)
    (hpc:Tip c 0 c₀)
    (ht:echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0) :
    (a₀*z₀-m₀*h₀)^2*pulse z₀ m₀ (2*l₀*h₀+(b₀-c₀)*z₀) (2*l₀*a₀+(b₀-c₀)*m₀) (D₀*e₀) (D₀*f₀) t=0 := by
  have hpj := ((hpa.mul_at hpz (2*n-1) (by omega)).sub (hpm.mul_at hph (2*n-1) (by omega)))
  have hpu := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hph (n) (by omega)).add ((hpb.sub hpc).mul_at hpz (n) (by omega)))
  have hpv := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hpa (n-1) (by omega)).add ((hpb.sub hpc).mul_at hpm (n-1) (by omega)))
  have hpr := ((hpj.mul_at ((Tip.zero_const (K:=K) (n)).sub hpu) (3*n-1) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpzx (n-2) (by omega)).sub ((hpl.mul_at hph (n) (by omega)).loosen (n-2) (by omega))).sub ((hpb.mul_at hpz (n) (by omega)).loosen (n-2) (by omega))) (2*n-2) (by omega)).sub (hpz.mul_at (hpD.mul_at hphx (n-2) (by omega)) (2*n-2) (by omega))) (3*n-1) (by omega)))
  have hpf := ((hpj.mul_at (((hpD.mul_at hpex (n-1) (by omega)).sub hpv).sub ((hpc.mul_at hpe (n+1) (by omega)).loosen (n-1) (by omega))) (3*n-2) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpmx (n-3) (by omega)).sub ((hpl.mul_at hpa (n-1) (by omega)).loosen (n-3) (by omega))).sub ((hpb.mul_at hpm (n-1) (by omega)).loosen (n-3) (by omega))) (2*n-3) (by omega)).sub (hpz.mul_at (hpD.mul_at hpax (n-3) (by omega)) (2*n-3) (by omega))) (3*n-2) (by omega)))
  have hpg := (hpD.mul_at ((hpj.mul_at hpey (3*n-1) (by omega)).add (hpe.mul_at ((hph.mul_at hpmy (2*n-2) (by omega)).sub (hpz.mul_at hpay (2*n-2) (by omega))) (3*n-1) (by omega))) (3*n-1) (by omega))
  have hps := (hpe.mul_at ((hph.mul_at hpzy (2*n-1) (by omega)).sub (hpz.mul_at hphy (2*n-1) (by omega))) (3*n) (by omega))
  have hpx := ((hpz.mul_at hpf (4*n-2) (by omega)).add (((hpj.add ((hpe.mul_at hph (2*n+1) (by omega)).loosen (2*n-1) (by omega))).mul_at hpj (4*n-2) (by omega)).mul_at hpl (4*n-2) (by omega)))
  have hpall := ((((hpD.mul_at (Tip.nine (K:=K)) 0 (by omega)).mul_at hpx (4*n-2) (by omega)).mul_at hps (7*n-2) (by omega)).add ((hpz.mul_at (hpg.sub ((Tip.two (K:=K)).mul_at hpr (3*n-1) (by omega))) (4*n-1) (by omega)).mul_at (((Tip.two (K:=K)).mul_at hpg (3*n-1) (by omega)).sub hpr) (7*n-2) (by omega)))
  have hm:=hpall.zero ht
  unfold pulse
  linear_combination hm

end Wake
end
end
section
open Cubic.Grid.Arc Polynomial.Bivariate Koala29.Contact.Syl
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

variable [CharP K 2130706433]
def skew (h z:(Polynomial K)[X]) (n:ℕ) := heel h n*crown z n-heel z n*crown h n
def kick (α β h z:K) := 2*α*h+β*z

theorem Site.opening (γ:Site n h z A m e D l B C₀) (hd:skew h z n≠0) : crown e n=0 := by
  obtain ⟨t,ht⟩ : ∃ t:K, crown z n + heel z n*t≠0 := by
    by_cases hz:crown z n=0
    · have hm:heel z n≠0:= fun hh=>hd (by simp [skew,hz,hh])
      exact ⟨1,by simpa [hz] using hm⟩
    exact ⟨0,by simpa using hz⟩
  have hn:=γ.zone
  have h₁:=γ.first.toHeavy.tip (by omega) t
  have h₂:=γ.second.toHeavy.tip (by omega) t
  have h₃:=γ.first.tip hn t
  have h₄:=γ.second.tip hn t
  have h₅:=first_tip γ.height (by omega) t
  have h₀:=trace1 hn h₁.base h₂.base h₃.base h₄.base h₅.base
    h₁.dx h₂.dx (h₃.dx.change (by omega)) (h₄.dx.change (by omega)) (h₅.dx.change (by omega))
    h₁.dy h₂.dy (h₃.dy.change (by omega)) (h₄.dy.change (by omega)) (h₅.dy.change (by omega))
    (arc_origin Dp Dp D t 1) (arc_origin Dp Dp l t 1)
    (arc_origin Dp Dp B t 1) (arc_origin Dp Dp C₀ t 1)
    (γ.at_arc 2 1 t 1)
  have h9:(9:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 9).not.mpr Dp
  by_contra ha
  exact (mul_ne_zero (mul_ne_zero h9 ht) (pow_ne_zero _
    (mul_ne_zero (mul_ne_zero γ.speed hd) ha))) h₀

theorem Site.round (γ:Site n h z A m e D l B C₀) (hd:skew h z n≠0) (t:K) :
    pulse (crown z n) (heel z n)
      (kick (crown l 0) (crown B 0-crown C₀ 0) (crown h n) (crown z n))
      (kick (crown l 0) (crown B 0-crown C₀ 0) (heel h n) (heel z n))
      (crown D 0*crown e (n+1)) (crown D 0*heel e (n+1)) t=0 := by
  have he:Heavy e (n+1) := by
    refine ⟨by simpa using γ.height,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h₀|h₀
    · exact h₀.symm ▸ γ.opening hd
    by_contra hh
    have hv:=at_site γ.height hh
    omega
  have hn:=γ.zone
  have h₁:=γ.first.toHeavy.tip (by omega) t
  have h₂:=γ.second.toHeavy.tip (by omega) t
  have h₃:=γ.first.tip hn t
  have h₄:=γ.second.tip hn t
  have h₅:=he.tip (by omega) t
  rw [Nat.cast_add_one,show (n:K)+1-2=n-1 by ring] at h₅
  have h₀:=trace2 hn h₁.base h₂.base h₃.base h₄.base h₅.base
    h₁.dx h₂.dx (h₃.dx.change (by omega)) (h₄.dx.change (by omega)) (h₅.dx.change (m:=n-1) (by omega))
    h₁.dy h₂.dy (h₃.dy.change (by omega)) (h₄.dy.change (by omega)) (h₅.dy.change (m:=n) (by omega))
    (arc_origin Dp Dp D t 1) (arc_origin Dp Dp l t 1)
    (arc_origin Dp Dp B t 1) (arc_origin Dp Dp C₀ t 1)
    (γ.at_arc 2 1 t 1)
  exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hd)

theorem Site.split (γ:Site n h z A m e D l B C₀) (hd:skew h z n≠0) :
    (heel z n=0 ∧ crown z n≠0 ∧ heel e (n+1)≠0) ∨
    (crown z n=0 ∧ heel z n≠0 ∧ crown e (n+1)≠0) := by
  have h₀:=γ.round hd
  have h₁:
      kick (crown l 0) (crown B 0-crown C₀ 0) (heel h n) (heel z n)*crown z n-
      kick (crown l 0) (crown B 0-crown C₀ 0) (crown h n) (crown z n)*heel z n≠0 := by
    rw [show ∀r s:K,kick r s (heel h n) (heel z n)*crown z n-
      kick r s (crown h n) (crown z n)*heel z n = 2*r*skew h z n from
      fun _ _=>by unfold kick skew;ring]
    have h₂:(2:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 2).not.mpr Dp
    exact mul_ne_zero (mul_ne_zero h₂ γ.rate) hd
  by_cases hm:heel z n=0
  · have hz:crown z n≠0:=fun he=>hd (by simp [skew,hm,he])
    rw [hm] at h₀ h₁
    exact Or.inl ⟨hm,hz,right_ne_zero_of_mul (pulse_m h₀ hz h₁)⟩
  by_cases hz:crown z n=0
  · rw [hz] at h₀ h₁
    exact Or.inr ⟨hz,hm,right_ne_zero_of_mul (pulse_z h₀ hm h₁)⟩
  exact (pulse_impossible h₀ hz hm h₁).elim

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}


def Vivid (P:(Polynomial K)[X]) (a b:ℕ) (u v:K) (n:ℕ) :=
  ∃r x y,Ray P a b u v n r x y ∧ r≠0

def Tilt (P:(Polynomial K)[X]) (a b:ℕ) (u v:K) (n:ℕ) :=
  ∃x y,Ray P a b u v n 0 x y ∧ y≠0

theorem vivid_one (hu:u≠0) (hv:v≠0) (ha:a≤n) (hb:b≤n)
    (h₁:i*a+j*b=n) (hc:(P.coeff j).coeff i≠0)
    (h:∀r s:ℕ, r*a+s*b≤n → (P.coeff s).coeff r≠0 → r=i ∧ s=j) :
    Vivid P a b u v n := by
  refine ⟨_,_,_,ray_one u v ha hb h₁ h,?_⟩
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hu)) (pow_ne_zero _ hv)

variable {w:ℕ}
theorem upper_one (hw:2≤w) (hn:3≤n) (hu:u≠0) (h:Heavy P n)
    (hh:heel P n≠0) : Vivid P (w+1) w u u (n*w-w+1) := by
  have hj:3*w≤n*w:=Nat.mul_le_mul_right _ hn
  refine vivid_one hu hu (by omega) (by omega) (i:=1) (j:=n-2) ?_ hh ?_
  · rw [Nat.sub_mul,one_mul];omega
  intro r s hr hs
  have hx:=at_site h.init hs
  have hv:=Nat.mul_le_mul_right w hx
  rw [Nat.sub_mul,one_mul,Nat.add_mul] at hv
  rw [Nat.mul_add,mul_one] at hr
  by_cases ht:r=0
  · subst r
    have hk:n≤ s:=le_of_not_gt (fun he=>hs (h.edge _ he))
    have hb:=Nat.mul_le_mul_right w hk
    simp only [zero_mul] at hr
    omega
  by_cases hd:n≤r+s
  · have he:=Nat.mul_le_mul_right w hd
    rw [Nat.add_mul] at he
    omega
  omega

theorem upper_two (hw:2≤w) (hn:4≤n) (hu:u≠0) (h:Double P A n)
    (hh:heel P n≠0) : Vivid A (w+1) w u u (n*w-w) := by
  have hj:4*w≤n*w:=Nat.mul_le_mul_right _ hn
  have hc:(A.coeff (n-1)).coeff 0≠0:=by
    rw [h.top _ _ (by omega) (by omega),show n-1-1=n-2 by omega]
    exact hh
  refine vivid_one hu hu (by omega) (by omega) (i:=0) (j:=n-1) ?_ hc ?_
  · rw [Nat.sub_mul,one_mul,zero_mul,zero_add]
  intro r s hr hs
  have hv:=Nat.mul_le_mul_right w (at_site h.ord hs)
  rw [Nat.sub_mul,one_mul,Nat.add_mul] at hv
  rw [Nat.mul_add,mul_one] at hr
  by_cases hd:n≤r+s
  · have he:=Nat.mul_le_mul_right w hd
    rw [Nat.add_mul] at he
    omega
  have hh':=at_site h.ord hs
  omega

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

variable {w:ℕ}
structure Spire (P:(Polynomial K)[X]) (n w:ℕ) : Prop extends Heavy P n where
  small : 2≤w
  cut : w<n
  nz : (P.coeff (n-1-w)).coeff w≠0
  floor : ∀r s:ℕ, r+s=n-1 → (P.coeff s).coeff r≠0 → w≤r

theorem spire_get (hn:4≤n) (h:Heavy P n) (hh:heel P n=0)
    (hx:¬Koala29.Contact.Syl.ordinary P n) : ∃w,Spire P n w := by
  have hv : ∃i,(P.coeff (n-1-i)).coeff i≠0 ∧ i<n := by
    by_contra h₀
    apply hx
    intro j
    rw [X_pow_dvd_iff]
    intro i hi
    by_contra he
    have hj:=at_site h.init he
    have hq:j=n-1-i:=by omega
    exact h₀ ⟨i,hq ▸ he,by omega⟩
  let w:=Nat.find hv
  obtain ⟨hc,hw⟩:=Nat.find_spec hv
  change (P.coeff (n-1-w)).coeff w≠0 at hc
  have hw':2≤w:= by
    by_contra! He
    interval_cases w
    · exact hc (h.edge _ (by omega))
    rw [show n-1-1=n-2 by omega] at hc
    exact hc hh
  refine ⟨w,h,hw',hw,hc,?_⟩
  intro r s h₁ h₂
  have hs:s=n-1-r:=by omega
  exact Nat.find_min' hv (m:=r) ⟨hs ▸ h₂,by omega⟩

theorem Spire.peak (hh:Spire P n w) (hn:4≤n) (hh':Double P A n) (hu:u≠0) :
    Vivid A (w+1) w u u (n*w-1) := by
  have hw:=hh.small
  have hw':=hh.cut
  have hj:4*w≤n*w:=Nat.mul_le_mul_right _ hn
  have hc:(A.coeff (n-w)).coeff (w-1)≠0:= by
    rw [hh'.top _ _ (by omega) (by omega),show w-1+1=w by omega,
      show n-w-1=n-1-w by omega]
    exact hh.nz
  refine vivid_one hu hu (by omega) (by omega) (i:=w-1) (j:=n-w) ?_ hc ?_
  · rw [Nat.mul_add,mul_one,Nat.sub_mul,Nat.sub_mul,one_mul]
    have hk:=Nat.mul_le_mul_right w hw'.le
    have hk':=Nat.mul_le_mul_right w (show 1≤w by omega)
    rw [one_mul] at hk'
    omega
  intro r s hr hs
  have hx:=at_site hh'.ord hs
  rw [Nat.mul_add,mul_one] at hr
  have hv:=Nat.mul_le_mul_right w hx
  rw [Nat.sub_mul,one_mul,Nat.add_mul] at hv
  by_cases hd:n≤r+s
  · have he:=Nat.mul_le_mul_right w hd
    rw [Nat.add_mul] at he
    omega
  have hh₀:0< s:=by omega
  rw [hh'.top r s (by omega) hh₀] at hs
  have hx':=hh.floor (r+1) (s-1) (by omega) hs
  omega

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

variable {w:ℕ}
theorem tilt_pair {p q:ℕ} (ha:a≤n) (hb:b≤n)
    (h₁:i*a+j*b=n) (h₂:p*a+q*b=n) (hnt:i≠p)
    (h:∀r s:ℕ, r*a+s*b≤n → (P.coeff s).coeff r≠0 → (r=i ∧ s=j) ∨ (r=p ∧ s=q))
    (hj:0<j) (hd:(j:K)≠q) (hu:u≠0) (hv:v≠0)
    (h₀:(P.coeff j).coeff i≠0)
    (hh:(P.coeff j).coeff i*u^i*v^j+(P.coeff q).coeff p*u^p*v^q=0) :
    Tilt P a b u v n := by
  have ht:=ray_pair u v ha hb h₁ h₂ hnt h
  dsimp only at ht
  rw [hh] at ht
  refine ⟨_,_,ht,?_⟩
  intro he
  have h₃:v^(j-1)*v=v^j:= by rw [←pow_succ,Nat.sub_add_cancel hj]
  have h₄:(q:K)*(v^(q-1)*v)=(q:K)*v^q:= by
    by_cases hq:q=0
    · simp [hq]
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  apply (mul_ne_zero (sub_ne_zero.mpr hd) (mul_ne_zero
    (mul_ne_zero h₀ (pow_ne_zero i hu)) (pow_ne_zero j hv)))
  linear_combination v*he-(q:K)*hh-
    (P.coeff j).coeff i*j*u^i*h₃-(P.coeff q).coeff p*u^p*h₄

theorem Spire.tilt [CharP K 2130706433]
    (hh:Spire P n w) (hn:4≤n) (hn':n≤5) (hc:crown P n≠0) :
    ∃ t:K,t≠0 ∧ Tilt P (w+1) w t t (n*w) := by
  let z:=(P.coeff n).coeff 0
  let g:=(P.coeff (n-1-w)).coeff w
  let t:K:= -g/z
  have hw:=hh.small
  have hw':=hh.cut
  have hv:4*w≤n*w:=Nat.mul_le_mul_right _ hn
  have ht:t≠0:=div_ne_zero (neg_ne_zero.mpr hh.nz) hc
  refine ⟨t,ht,tilt_pair (a:=w+1) (b:=w) (n:=n*w) (i:=0) (j:=n)
    (p:=w) (q:=n-1-w) (by omega) (by omega) (by simp) ?_ (by omega)
    ?_ (by omega) ?_ ht ht hc ?_⟩
  · rw [Nat.mul_add,mul_one,Nat.sub_mul,Nat.sub_mul,one_mul]
    have hk:=Nat.mul_le_mul_right w (show w≤n-1 by omega)
    rw [Nat.sub_mul,one_mul] at hk
    omega
  · intro r s hr hs
    have hx:=at_site hh.init hs
    have hv':=Nat.mul_le_mul_right w hx
    rw [Nat.sub_mul,one_mul,Nat.add_mul] at hv'
    rw [Nat.mul_add,mul_one] at hr
    by_cases hd:n≤r+s
    · have he:=Nat.mul_le_mul_right w hd
      rw [Nat.add_mul] at he
      have hi:r=0:=by omega
      subst r
      by_cases hj:s>n
      · have hl:=Nat.mul_le_mul_right w hj
        rw [Nat.succ_mul] at hl
        omega
      omega
    have hx':=hh.floor r s (by omega) hs
    omega
  · intro hx
    have hh':((w+1:ℕ):K)=0 := by
      rw [show w+1=n-(n-1-w) by omega,Nat.cast_sub (by omega),hx,sub_self]
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((CharP.cast_eq_zero_iff K 2130706433 _).mp hh')
  change z*t^0*t^n+g*t^w*t^(n-1-w)=0
  rw [pow_zero,mul_one,mul_assoc,←pow_add,show w+(n-1-w)=n-1 by omega,
    show t^n=t*t^(n-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],←mul_assoc]
  have ht':z*t= -g:=mul_div_cancel₀ _ hc
  rw [ht',neg_mul,neg_add_cancel]

end Wake
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Wake

theorem trace3 {n v:ℕ} (hn:4*v≤n) (hv:2≤v)
    {h z a m e hx zx ax mx ex hy zy ay my ey D l b c:(Polynomial K)}
    {h₀ a₀ m₀ e₀ hx₀ zx₀ ax₀ mx₀ ex₀ hy₀ zy₀ ay₀ my₀ ey₀ D₀ l₀ b₀ c₀:K}
    (hph:Tip h (n-v+1) h₀)
    (hpz:Tip z (n) 0)
    (hpa:Tip a (n-v) a₀)
    (hpm:Tip m (n-1) m₀)
    (hpe:Tip e (n+1) e₀)
    (hphx:Tip hx (n-2*v) hx₀)
    (hpzx:Tip zx (n-v-1) zx₀)
    (hpax:Tip ax (n-2*v-1) ax₀)
    (hpmx:Tip mx (n-v-2) mx₀)
    (hpex:Tip ex (n-v) ex₀)
    (hphy:Tip hy (n-2*v+1) hy₀)
    (hpzy:Tip zy (n-v) zy₀)
    (hpay:Tip ay (n-2*v) ay₀)
    (hpmy:Tip my (n-v-1) my₀)
    (hpey:Tip ey (n-v+1) ey₀)
    (hpD:Tip D 0 D₀)
    (hpl:Tip l 0 l₀)
    (hpb:Tip b 0 b₀)
    (hpc:Tip c 0 c₀)
    (ht:echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0) :
    D₀*9*((m₀*h₀)^2*l₀)*(e₀*(h₀*zy₀))=0 := by
  have hpj := ((hpa.mul_at hpz (2*n-v) (by omega)).sub (hpm.mul_at hph (2*n-v) (by omega)))
  have hpu := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hph (n-v+1) (by omega)).add (((hpb.sub hpc).mul_at hpz (n) (by omega)).loosen (n-v+1) (by omega)))
  have hpv := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hpa (n-v) (by omega)).add (((hpb.sub hpc).mul_at hpm (n-1) (by omega)).loosen (n-v) (by omega)))
  have hpr := ((hpj.mul_at ((Tip.zero_const (K:=K) (n-v+1)).sub hpu) (3*n-2*v+1) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpzx (n-v-1) (by omega)).sub ((hpl.mul_at hph (n-v+1) (by omega)).loosen (n-v-1) (by omega))).sub ((hpb.mul_at hpz (n) (by omega)).loosen (n-v-1) (by omega))) (2*n-2*v) (by omega)).sub (hpz.mul_at (hpD.mul_at hphx (n-2*v) (by omega)) (2*n-2*v) (by omega))) (3*n-2*v+1) (by omega)))
  have hpf := ((hpj.mul_at (((hpD.mul_at hpex (n-v) (by omega)).sub hpv).sub ((hpc.mul_at hpe (n+1) (by omega)).loosen (n-v) (by omega))) (3*n-2*v) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpmx (n-v-2) (by omega)).sub ((hpl.mul_at hpa (n-v) (by omega)).loosen (n-v-2) (by omega))).sub ((hpb.mul_at hpm (n-1) (by omega)).loosen (n-v-2) (by omega))) (2*n-2*v-1) (by omega)).sub (hpz.mul_at (hpD.mul_at hpax (n-2*v-1) (by omega)) (2*n-2*v-1) (by omega))) (3*n-2*v) (by omega)))
  have hpg := (hpD.mul_at ((hpj.mul_at hpey (3*n-2*v+1) (by omega)).add (hpe.mul_at ((hph.mul_at hpmy (2*n-2*v) (by omega)).sub (hpz.mul_at hpay (2*n-2*v) (by omega))) (3*n-2*v+1) (by omega))) (3*n-2*v+1) (by omega))
  have hps := (hpe.mul_at ((hph.mul_at hpzy (2*n-2*v+1) (by omega)).sub (hpz.mul_at hphy (2*n-2*v+1) (by omega))) (3*n-2*v+2) (by omega))
  have hpx := ((hpz.mul_at hpf (4*n-2*v) (by omega)).add (((hpj.add ((hpe.mul_at hph (2*n-v+2) (by omega)).loosen (2*n-v) (by omega))).mul_at hpj (4*n-2*v) (by omega)).mul_at hpl (4*n-2*v) (by omega)))
  have hpall := ((((hpD.mul_at (Tip.nine (K:=K)) 0 (by omega)).mul_at hpx (4*n-2*v) (by omega)).mul_at hps (7*n-4*v+2) (by omega)).add ((hpz.mul_at (hpg.sub ((Tip.two (K:=K)).mul_at hpr (3*n-2*v+1) (by omega))) (4*n-2*v+1) (by omega)).mul_at (((Tip.two (K:=K)).mul_at hpg (3*n-2*v+1) (by omega)).sub hpr) (7*n-4*v+2) (by omega)))
  have hm:=hpall.zero ht
  linear_combination hm

end Wake
end
section
open Cubic.Grid.Arc Polynomial.Bivariate Koala29.Contact.Syl
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

variable [CharP K 2130706433]

theorem Site.sharp (γ:Site n h z A m e D l B C₀)
    (hd:skew h z n≠0) (hn':n≤5) (hz:¬Koala29.Contact.Syl.ordinary z n) (hc:crown z n≠0) :
    False := by
  obtain ⟨hm,_,he⟩:=(γ.split hd).resolve_right (fun he=>hc he.1)
  have hn:=γ.zone
  have ha:heel h n≠0:=fun hy=>hd (by simp [skew,hy,hm])
  have hv:Heavy e (n+1):=by
    refine ⟨by simpa using γ.height,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h₀|h₀
    · exact h₀.symm ▸ γ.opening hd
    by_contra hh
    have hh':=at_site γ.height hh
    omega
  obtain ⟨w,hw⟩:=spire_get hn γ.second.toHeavy hm hz
  have hi:=hw.small
  have hk:4*w≤n*w:=Nat.mul_le_mul_right _ hn
  obtain ⟨u,hu,h₂⟩:=hw.tilt hn hn' hc
  obtain ⟨r₁,x₁,y₁,h₁,hr₁⟩:=upper_one hi (by omega) hu γ.first.toHeavy ha
  obtain ⟨x₂,y₂,h₂,hy₂⟩:=h₂
  obtain ⟨r₃,x₃,y₃,h₃,_⟩:=upper_two hi hn hu γ.first ha
  obtain ⟨r₄,x₄,y₄,h₄,hr₄⟩:=hw.peak hn γ.second hu
  obtain ⟨r₅,x₅,y₅,h₅,hr₅⟩:=upper_one hi (by omega) hu hv he
  rw [Nat.succ_mul, Nat.add_sub_cancel] at h₅
  have hl:=trace3 hk hi h₁.base h₂.base h₃.base h₄.base h₅.base
    (h₁.dx.change (by omega)) (h₂.dx.change (by omega)) (h₃.dx.change (by omega))
    (h₄.dx.change (by omega)) (h₅.dx.change (by omega))
    (h₁.dy.change (by omega)) (h₂.dy.change (by omega)) (h₃.dy.change (by omega))
    (h₄.dy.change (by omega)) (h₅.dy.change (by omega))
    (arc_origin (a:=w+1) (b:=w) (by omega) (by omega) D u u) (arc_origin (a:=w+1) (b:=w) (by omega) (by omega) l u u)
    (arc_origin (a:=w+1) (b:=w) (by omega) (by omega) B u u) (arc_origin (a:=w+1) (b:=w) (by omega) (by omega) C₀ u u)
    (γ.at_arc (w+1) w u u)
  have h9:(9:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 9).not.mpr Dp
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero γ.speed h9)
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr₄ hr₁)) γ.rate))
      (mul_ne_zero hr₅ (mul_ne_zero hr₁ hy₂))) hl

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

theorem Heavy.slant (hp:Heavy P n) (hn:3≤n) (t:K) :
    Ray P 3 1 t 1 n (crown P n) 0 ((n:K)*crown P n) := by
  have h₀:∀r s:ℕ,r*3+s*1≤n → (P.coeff s).coeff r≠0 → r=0 ∧ s=n := by
    intro r s hs he
    have hx:=at_site hp.init he
    have hr:r=0:=by omega
    subst r
    have hy:n≤ s:=le_of_not_gt (fun hu=>he (hp.edge _ hu))
    omega
  have hh:=ray_one (a:=3) (b:=1) t 1 hn (by omega) (by omega) h₀
  simp only [pow_zero,one_pow,pow_one,mul_one,Nat.cast_zero,mul_zero,zero_mul] at hh
  unfold crown
  convert hh using 1 <;> ring

theorem vertical (h:Koala29.Contact.Syl.ordinary P n) : Heavy P n := by
  refine ⟨?_,?_⟩
  · intro j;exact (pow_dvd_pow _ (by omega)).trans (h j)
  intro j hj
  exact X_pow_dvd_iff.mp (h j) _ (by omega)

theorem slant_zero [CharP K 2130706433]
    (h:Heavy z n) (hn:4≤n) (hz:crown z n=0) (hm:heel z n≠0) (hs:crown z (n+1)≠0) :
    ∃t:K,Tilt z 3 1 t 1 (n+1) := by
  let t:= -crown z (n+1)/heel z n
  have ht:t≠0:=div_ne_zero (neg_ne_zero.mpr hs) hm
  refine ⟨t,tilt_pair (i:=0) (j:=n+1) (p:=1) (q:=n-2)
    (by omega) (by omega) (by omega) (by omega) Dp ?_ (by omega) ?_ ht one_ne_zero hs ?_⟩
  · intro r s hr hh
    have he:=at_site h.init hh
    by_cases ht':r=0
    · subst r
      have hy:n≤ s:=le_of_not_gt (fun hu=>hh (h.edge _ hu))
      have hv:s≠n:=fun hv=>hh (hv.symm ▸ hz)
      omega
    omega
  · intro he
    have h3:((3:ℕ):K)=0:=by
      rw [show 3=n+1-(n-2) by omega,Nat.cast_sub (by omega),he,sub_self]
    exact (CharP.cast_eq_zero_iff K 2130706433 3).not.mpr Dp h3
  simp only [one_pow,pow_zero,pow_one,mul_one]
  change crown z (n+1)+heel z n*(-crown z (n+1)/heel z n)=0
  rw [mul_div_cancel₀ _ hm,add_neg_cancel]

end Wake
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Wake

theorem trace4 {n:ℕ} (hn:4≤n)
    {h z a m e hx zx ax mx ex hy zy ay my ey D l b c:(Polynomial K)}
    {h₀ a₀ m₀ e₀ hx₀ zx₀ ax₀ mx₀ ex₀ hy₀ zy₀ ay₀ my₀ ey₀ D₀ l₀ b₀ c₀:K}
    (hph:Tip h (n) h₀)
    (hpz:Tip z (n+1) 0)
    (hpa:Tip a (n-2) a₀)
    (hpm:Tip m (n-1) m₀)
    (hpe:Tip e (n+1) e₀)
    (hphx:Tip hx (n-3) hx₀)
    (hpzx:Tip zx (n-2) zx₀)
    (hpax:Tip ax (n-4) ax₀)
    (hpmx:Tip mx (n-4) mx₀)
    (hpex:Tip ex (n-2) ex₀)
    (hphy:Tip hy (n-1) hy₀)
    (hpzy:Tip zy (n) zy₀)
    (hpay:Tip ay (n-3) ay₀)
    (hpmy:Tip my (n-2) my₀)
    (hpey:Tip ey (n) ey₀)
    (hpD:Tip D 0 D₀)
    (hpl:Tip l 0 l₀)
    (hpb:Tip b 0 b₀)
    (hpc:Tip c 0 c₀)
    (ht:echo h z a m e hx zx ax mx ex hy zy ay my ey D l b c=0) :
    D₀*9*((m₀*h₀)^2*l₀)*(e₀*(h₀*zy₀))=0 := by
  have hpj := ((hpa.mul_at hpz (2*n-1) (by omega)).sub (hpm.mul_at hph (2*n-1) (by omega)))
  have hpu := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hph (n) (by omega)).add (((hpb.sub hpc).mul_at hpz (n+1) (by omega)).loosen (n) (by omega)))
  have hpv := ((((Tip.two (K:=K)).mul_at hpl 0 (by omega)).mul_at hpa (n-2) (by omega)).add (((hpb.sub hpc).mul_at hpm (n-1) (by omega)).loosen (n-2) (by omega)))
  have hpr := ((hpj.mul_at ((Tip.zero_const (K:=K) (n)).sub hpu) (3*n-1) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpzx (n-2) (by omega)).sub ((hpl.mul_at hph (n) (by omega)).loosen (n-2) (by omega))).sub ((hpb.mul_at hpz (n+1) (by omega)).loosen (n-2) (by omega))) (2*n-2) (by omega)).sub (hpz.mul_at (hpD.mul_at hphx (n-3) (by omega)) (2*n-2) (by omega))) (3*n-1) (by omega)))
  have hpf := ((hpj.mul_at (((hpD.mul_at hpex (n-2) (by omega)).sub hpv).sub ((hpc.mul_at hpe (n+1) (by omega)).loosen (n-2) (by omega))) (3*n-3) (by omega)).add (hpe.mul_at ((hph.mul_at (((hpD.mul_at hpmx (n-4) (by omega)).sub ((hpl.mul_at hpa (n-2) (by omega)).loosen (n-4) (by omega))).sub ((hpb.mul_at hpm (n-1) (by omega)).loosen (n-4) (by omega))) (2*n-4) (by omega)).sub ((hpz.mul_at (hpD.mul_at hpax (n-4) (by omega)) (2*n-3) (by omega)).loosen (2*n-4) (by omega))) (3*n-3) (by omega)))
  have hpg := (hpD.mul_at ((hpj.mul_at hpey (3*n-1) (by omega)).add (hpe.mul_at ((hph.mul_at hpmy (2*n-2) (by omega)).sub (hpz.mul_at hpay (2*n-2) (by omega))) (3*n-1) (by omega))) (3*n-1) (by omega))
  have hps := (hpe.mul_at ((hph.mul_at hpzy (2*n) (by omega)).sub (hpz.mul_at hphy (2*n) (by omega))) (3*n+1) (by omega))
  have hpx := ((hpz.mul_at hpf (4*n-2) (by omega)).add (((hpj.add ((hpe.mul_at hph (2*n+1) (by omega)).loosen (2*n-1) (by omega))).mul_at hpj (4*n-2) (by omega)).mul_at hpl (4*n-2) (by omega)))
  have hpall := ((((hpD.mul_at (Tip.nine (K:=K)) 0 (by omega)).mul_at hpx (4*n-2) (by omega)).mul_at hps (7*n-1) (by omega)).add ((hpz.mul_at (hpg.sub ((Tip.two (K:=K)).mul_at hpr (3*n-1) (by omega))) (4*n) (by omega)).mul_at (((Tip.two (K:=K)).mul_at hpg (3*n-1) (by omega)).sub hpr) (7*n-1) (by omega)))
  have hm:=hpall.zero ht
  linear_combination hm

end Wake
end
section
open Cubic.Grid.Arc Polynomial.Bivariate Koala29.Contact.Syl
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

variable [CharP K 2130706433]

theorem Site.finish (γ:Site n h z A m e D l B C₀)
    (hd:skew h z n≠0) (hn':n≤5) (hz:¬Koala29.Contact.Syl.ordinary z n) :
    crown z n=0 ∧ crown z (n+1)=0 := by
  have hc:crown z n=0:=by by_contra hx;exact γ.sharp hd hn' hz hx
  refine ⟨hc,?_⟩
  by_contra hs
  obtain ⟨_,hm,he⟩:=(γ.split hd).resolve_left (fun he=>he.2.1 hc)
  have hn:=γ.zone
  have ha:crown h n≠0:=fun hy=>hd (by simp [skew,hy,hc])
  have hv:Heavy e (n+1):=by
    refine ⟨by simpa using γ.height,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h₀|h₀
    · exact h₀.symm ▸ γ.opening hd
    by_contra hh
    have hh':=at_site γ.height hh
    omega
  obtain ⟨t,x₂,y₂,h₂,hy₂⟩:=slant_zero γ.second.toHeavy hn hc hm hs
  have h₁:=γ.first.toHeavy.slant (by omega) t
  have h₃:=(vertical γ.first.ord).slant (by omega) t
  have h₄:=(vertical γ.second.ord).slant (by omega) t
  have h₅:=hv.slant (by omega) t
  have hd':crown m (n-1)=heel z n:=by
    rw [crown,γ.second.top _ _ (by omega) (by omega),show n-1-1=n-2 by omega,heel]
  rw [hd'] at h₄
  have hl:=trace4 hn h₁.base h₂.base (h₃.base.loosen (n-2) (by omega)) h₄.base h₅.base
    (h₁.dx.change (by omega)) (h₂.dx.change (by omega)) (h₃.dx.change (by omega))
    (h₄.dx.change (by omega)) (h₅.dx.change (by omega))
    (h₁.dy.change (by omega)) (h₂.dy.change (by omega)) (h₃.dy.loosen (n-3) (by omega))
    (h₄.dy.change (by omega)) (h₅.dy.change (by omega))
    (arc_origin (a:=3) (b:=1) Dp Dp D t 1)
    (arc_origin (a:=3) (b:=1) Dp Dp l t 1)
    (arc_origin (a:=3) (b:=1) Dp Dp B t 1)
    (arc_origin (a:=3) (b:=1) Dp Dp C₀ t 1)
    (γ.at_arc 3 1 t 1)
  have h9:(9:K)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff K 2130706433 9).not.mpr Dp
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero γ.speed h9)
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hm ha)) γ.rate))
      (mul_ne_zero he (mul_ne_zero ha hy₂))) hl

end Wake
end
section
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {h z m e A D l B C₀:(Polynomial K)[X]}

open Cramer.Tensor
theorem Double.of_gate (hn:2≤n) (ha:Koala29.Contact.Syl.ordinary A (n-1)) (hh:Koala29.Contact.Syl.ordinary h (n-1))
    (hc:Koala29.Contact.Syl.ordinary (C Polynomial.X*A-Polynomial.X*h) (n+1)) : Double h A n := by
  refine ⟨⟨hh,?_⟩,ha,?_⟩
  · intro j hj
    have ht := X_pow_dvd_iff.mp (hc (j+1)) 0 (by omega)
    simpa [coeff_X_mul,coeff_C_mul] using ht
  intro i j hij hj
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have ht:=X_pow_dvd_iff.mp (hc (j+1)) (i+1) (by omega)
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,Nat.add_sub_cancel,sub_eq_zero] at ht
  exact ht

end Wake
end
end
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Cramer.Flux QuadTaylor.Singular.Fine.Arrow.Cross QuadTaylor.Singular.Fine.Arrow Koala29.Contact.Syl
variable {W:Fin 4→Fin 4→k[X]}
theorem Alive.awake [NeZero (2:k)] (hv:Alive (k:=k) (arms W)) (hm:Mobile (arms W)) (x:k)
    (hl:(arms W).wrL.eval (Aster71.Plane.Cramer.incl k x)≠0) :
    (arms W).dl.eval (Aster71.Plane.Cramer.incl k x)≠0 ∧ (arms W).dr.eval (Aster71.Plane.Cramer.incl k x)≠0 := by
  refine ⟨?_,share_right _ hm.right (hv.wr hm).2 (fun m=>divide_right x m) hl⟩
  intro hx
  have hh:(Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^1∣(arms W).dl:= by rw [pow_one,dvd_iff_isRoot]; exact hx
  exact hl ((dvd_iff_isRoot).mp ((dvd_pow_self _ (by decide : 2*1≠0)).trans (divide_left x 1 hh)))

theorem zero_moved {E:Type} [Field E] (x y:E) (p:E[X]) :
    crown (moved x y (C p)) 0= p.eval x := by
  rw [moved_cast,crown,coeff_C_zero,coeff_zero_eq_eval_zero]
  simp [taylor_apply,eval_comp]

end Frame
end
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
theorem touch_turn (a r:k) (F:Aster71.Plane.Cramer.Poly k) :
    δ (Cramer.tube a r F)=Cramer.tube a r (δ F)+tick a*Cramer.tube a r (θ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [Cramer.tube]
  | add P Q hp hq =>
    simp only [map_add] at *
    linear_combination hp+hq
  | mul_X P i hp =>
    have hm:δ (Cramer.tube a r (MvPolynomial.X i))=
        Cramer.tube a r (δ (MvPolynomial.X i))+tick a*Cramer.tube a r (θ (MvPolynomial.X i)):=by
      fin_cases i <;> simp [Cramer.tube,tick,pderiv_X,Pi.single_apply,pderiv_mul,pderiv_pow]
    simp only [map_mul,pderiv_mul,map_add]
    linear_combination Cramer.tube a r (MvPolynomial.X i)*hp+Cramer.tube a r P*hm



theorem time_load (h:tick a^d∣Cramer.tube a r (em V)) :
    tick a^(d+1)∣tick a*Cramer.tube a r (drift (em V))-(d:Aster71.Plane.Cramer.Poly k)*Cramer.tube a r (em V) := by
  simpa only [rateTime,vv_embed,map_zero,mul_zero,sub_zero] using orbit_time h



end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport

theorem clip_some (h:A≠0) : ∃s t:k,clip s t A≠0 := by
  by_contra! hh
  apply h
  apply MvPolynomial.funext
  intro f
  have hx:=congrArg (MvPolynomial.eval f) (hh (f 2) (f 3))
  rwa [clip,eval_slot,Function.update_eq_self,eval_slot,Function.update_eq_self] at hx

theorem clip_transport (hu:Fixed U) (hv:Fixed V) (A:Four k) (s t:k) :
    τ U V (clip s t A) = clip s t (τ U V A) := by
  have hp (i:Fin 4) (hi:i=0 ∨ i=1) : pderiv i (clip s t A)=clip s t (pderiv i A) := by
    rw [clip,part_slot (show i≠2 by omega),part_slot (show i≠3 by omega)]
    rfl
  have ht:clip s t (2:Four k)=2:=by simp [clip,map_ofNat]
  rw [Tag.transport,Tag.transport,hp 0 (.inl rfl),hp 1 (.inr rfl),clip_sub,clip_mul,clip_mul,clip_mul,
      clip_fixed hu,clip_fixed hv,ht]

theorem cleared_relative (ha:Aster71.Plane.Jet.Radius.Cleared (em A)) (hb:Fixed B) (hn:B≠0) : IsRelPrime A B := by
  have hx:em B≠0 := by
    intro he
    have hh:=Cramer.forward_embed B
    rw [he,map_zero] at hh
    exact hn (Polynomial.C_eq_zero.mp hh.symm)
  intro t ht ht'
  have hq:=(ha (em B) (solid_embed hb) hx) (map_dvd (em) ht) (map_dvd (em) ht')
  have hs : Cramer.velocity k (em t) =Polynomial.C t:=Cramer.forward_embed _
  have hh:=hq.map (Cramer.velocity k)
  rw [hs] at hh
  simpa using hh.map (Polynomial.evalRingHom 0)


end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
open MvPolynomial (pderiv pderiv_mul pderiv_X)
variable {V P₀ Q₀:Four k} {d g:ℕ}
local notation "τ" => Tag.transport
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
theorem wheel_polar (U V P:Four k) :
    wheel (2*polar k V) (-polar k U) (polar k P)=polar k (τ U V P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [polar,Tag.transport,wheel_C]
  | add P Q hp hq =>
    rw [map_add,wheel_add,hp,hq]
    simp only [Tag.transport,map_sub,map_mul,map_add]
    ring
  | mul_X P i hp =>
    have hx:wheel (2*polar k V) (-polar k U) (polar k (MvPolynomial.X i)) =
        polar k (τ U V (MvPolynomial.X i)) := by
      fin_cases i <;> simp [polar,Tag.transport,wheel_C,wheel_X,pderiv_X,Pi.single_apply]
      exact (map_neg (polar k) U).symm
    rw [map_mul,wheel_mul,hx,hp]
    simp only [Tag.transport,pderiv_mul,map_sub,map_mul,map_add]
    ring

theorem polar_degree_zero (P:Four k) :
    (Polynomial.Bivariate.swap (polar k P)).natDegree = degreeOf 0 P := by
  let f:=Equiv.swap (0:Fin 4) 1
  have h:Polynomial.Bivariate.swap (polar k P)=polar k (MvPolynomial.rename f P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [polar,Polynomial.Bivariate.swap_C_C]
    | add P Q hp hq => simp only [map_add,hp,hq]
    | mul_X P i hp =>
      rw [map_mul,map_mul,hp,map_mul,map_mul,MvPolynomial.rename_X]
      fin_cases i <;> simp [f,Equiv.swap_apply_def,polar,Polynomial.Bivariate.swap_X,
        Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
  rw [h,polar_natDegree]
  simpa [f] using (MvPolynomial.degreeOf_rename_of_injective f.injective (0:Fin 4) (p:=P))

theorem polar_still [CharP k 2130706433]
    (hp:P₀∣τ U V P₀) (hq:Q₀∣τ U V Q₀)
    (hP:spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k P₀)=0)
    (hQ:spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k Q₀)=0)
    (hr:IsRelPrime P₀ Q₀) (hn:P₀≠0)
    (h₁:degreeOf 1 P₀≤d) (h₂:degreeOf 1 Q₀≤d)
    (h₃:degreeOf 0 P₀≤g) (h₄:degreeOf 0 Q₀≤g)
    (hd:g<2130706433) (hi:d<2130706433) (hj:2*d*g<2130706433) :
    spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k V)=0 ∧
    spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k U)=0 := by
  letI : CharP (Frozen k) 2130706433 :=
    charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective 2130706433
  have h₂k:(2:Frozen k)≠0:=by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (Frozen k) 2130706433 2).mp Dp
  have hs:=wheel_still (A:=2*polar k V) (B:=-polar k U)
    (by rw [wheel_polar];exact map_dvd (polar k) hp)
    (by rw [wheel_polar];exact map_dvd (polar k) hq)
    hP hQ (polar_prime hr) ((map_ne_zero_iff _ (polar_injective k)).mpr hn)
    ((polar_natDegree _).trans_le h₁) ((polar_natDegree _).trans_le h₂)
    ((weighted_transpose _ _).mpr ((polar_degree_zero P₀).trans_le h₃))
    ((weighted_transpose _ _).mpr ((polar_degree_zero Q₀).trans_le h₄)) hd hi hj
  simpa [map_ofNat,h₂k] using hs

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
open Cramer (Frozen incl polar)
local notation "pc" => Polynomial.C
def nailed (a b:k) : Four k→+*Four k :=
  eval₂Hom C ![C a,C b,MvPolynomial.X 2,MvPolynomial.X 3]

theorem nailed_clip (a b s t:k) (A:Four k) :
    nailed a b (clip s t A) = clip s t (nailed a b A) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [nailed,clip,Tag.slot]
  | add P Q hp hq => simp only [map_add,clip] at *; rw [hp,hq]
  | mul_X P i hp =>
    simp only [map_mul,clip] at *
    rw [hp]
    fin_cases i <;> simp [nailed,Tag.slot]

theorem nailed_polar (a b:k) (A:Four k) :
    polar k (nailed a b A)=pc (pc (spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k A))) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [nailed,polar,spotEval]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [nailed,polar,spotEval]

theorem nailed_iff (a b:k) (A:Four k) :
    nailed a b A=0 ↔ spotEval (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k A)=0 := by
  rw [←map_eq_zero_iff (polar k) (Cramer.polar_injective k),nailed_polar,Polynomial.C_eq_zero,
    Polynomial.C_eq_zero]

theorem nailed_ray (a b:k) (A:Four k) :
    MvPolynomial.map (Polynomial.evalRingHom a) (ray a b (em A)) = nailed a b (Tag.slot 2 0 A) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp [nailed,Tag.slot,ray,Cramer.embed]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [nailed,Tag.slot,ray,tick,Cramer.embed]

theorem no_label (h:degreeOf 2 A=0) : Tag.slot 2 0 A=A := by
  rw [A.as_sum,map_sum]
  apply sum_congr rfl
  intro m hm
  have he : m 2=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans h.le)
  rw [Tag.slot,MvPolynomial.eval₂Hom_monomial,monomial_eq]
  congr 1
  rw [Finsupp.prod_pow,Finsupp.prod_pow]
  apply prod_congr rfl
  intro i hi
  by_cases h:i=2
  · subst i;simp [he]
  simp [h]

theorem nailed_tick (h:degreeOf 2 A=0) (a b:k) :
    tick a∣ray a b (em A) ↔ nailed a b A=0 := by
  rw [tick,C_dvd_iff_map_hom_eq_zero (Polynomial.evalRingHom a) _
    (fun p => Polynomial.dvd_iff_isRoot.symm),nailed_ray,no_label h]

end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
variable {a b:k}

theorem wheel_node (hu:Fixed U) (hv:Fixed V)
    (ha:Aster71.Plane.Jet.Radius.Cleared (em A)) (ha':A≠0) (h₀:degreeOf 0 A≤3000000)
    (h₁:degreeOf 1 A≤16) (h₂:degreeOf 2 A=0) (hi:A∣τ U V A)
    (hn:tick a∣ray a b (em A)) :
    tick a∣ray a b (em V) ∧ tick a∣ray a b (em U) := by
  have hx:=(nailed_tick h₂ a b).mp hn
  obtain ⟨s,t,ht⟩:=clip_some ha'
  have hc:clip s t A ∣ τ U V (clip s t A) := by
    rw [clip_transport hu hv]
    exact map_dvd (Tag.slot 2 s) (map_dvd (Tag.slot 3 t) hi)
  have hk:nailed a b (clip s t A)=0 := by rw [nailed_clip,hx];simp [clip]
  obtain ⟨hf,hy,hz⟩:=clip_limit A s t
  rw [nailed_tick hv.1,nailed_tick hu.1,nailed_iff,nailed_iff]
  exact polar_still hi hc ((nailed_iff ..).mp hx) ((nailed_iff ..).mp hk) (cleared_relative ha hf ht)
    ha' h₁ (hz.trans h₁) h₀ (hy.trans h₀) Dp Dp Dp

theorem ordinate (P:Four k) (i j:Fin 4) : degreeOf i (pderiv j P)≤degreeOf i P := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have hu:m+Finsupp.single j 1∈P.support := by
    by_contra hn
    apply mem_support_iff.mp hm
    simp [coeff_pderiv,notMem_support_iff.mp hn]
  have hh:=monomial_le_degreeOf i hu
  simp only [Finsupp.add_apply] at hh
  omega

theorem axis_degree (hk:Tag.Pure K) (A:Four k) (i:Fin 4) (hi:i=0 ∨ i=1) :
    degreeOf i (axis A K)≤degreeOf i A := by
  have hf:degreeOf i K=0:=hi.elim (fun h=>h.symm ▸ hk.1) (fun h=>h.symm ▸ hk.2)
  unfold axis wr
  refine (degreeOf_sub_le ..).trans (max_le ?_ ?_) <;> apply (degreeOf_mul_le ..).trans <;>
    have hu:=ordinate A i 2 <;> have hv:=ordinate K i 2 <;> omega

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube
def plain : Aster71.Plane.Cramer.Poly k→+*Aster71.Plane.Cramer.Poly k := eval₂Hom C ![0,MvPolynomial.X 1,0,MvPolynomial.X 3]
def raised (a:k) : Aster71.Plane.Cramer.Poly k→+*Aster71.Plane.Cramer.Poly k :=
  eval₂Hom C ![0,MvPolynomial.X 1+tick a*MvPolynomial.X 0,0,MvPolynomial.X 3]

theorem plain_contact (a r:k) (P:Aster71.Plane.Cramer.Poly k) : plain (ct a r P)=ray a r P := by
  suffices plain.comp (ct a r)=ray a r from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c;simp [plain,Cramer.tube,ray]
  intro i
  fin_cases i <;> simp [plain,Cramer.tube,ray,tick]

theorem raise_ray (a r:k) (J:Four k) :
    raised a (ray a r (em J))=ct a r (em (Tag.slot 2 0 J)) := by
  induction J using MvPolynomial.induction_on with
  | C c => simp [Cramer.tube,Cramer.embed,Tag.slot,raised,ray]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [Cramer.embed,Tag.slot,ray,Cramer.tube,raised,tick] <;> ring_nf <;> simp

theorem contact_iff (h:degreeOf 2 J=0) (a r:k) (n:ℕ) :
    tick a^n∣ct a r (em J) ↔ tick a^n∣ray a r (em J) := by
  constructor
  · intro hn
    have hh:=map_dvd plain hn
    rwa [map_pow,plain_contact,show plain (tick a)=tick a by simp [plain,tick]] at hh
  intro hn
  have hh:=map_dvd (raised a) hn
  rwa [map_pow,raise_ray,no_label h,show raised a (tick a)=tick a by simp [raised,tick]] at hh

theorem contact_ray (h:degreeOf 2 J=0) (a r:k) (n:ℕ) :
    Touch a r (em J) n ↔ ExactRay a r (em J) n :=
  ⟨fun hr=>⟨(contact_iff h ..).mp hr.low,mt (contact_iff h ..).mpr hr.top⟩,
    fun hr=>⟨(contact_iff h ..).mpr hr.1,mt (contact_iff h ..).mp hr.2⟩⟩

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube

theorem Touch.scale (h:Touch a r F m) (hu:IsUnit H) : Touch a r (H*F) m := by
  constructor
  · rw [map_mul];exact dvd_mul_of_dvd_right h.low _
  rw [map_mul]
  exact fun hh=>h.top ((hu.map (ct a r)).dvd_mul_left.mp hh)

theorem Touch.bump (h:Touch a r F m) (hu:tick a^(m+1)∣ct a r H) : Touch a r (H+F) m := by
  constructor
  · rw [map_add]
    exact dvd_add ((pow_dvd_pow _ (Nat.le_succ _)).trans hu) h.low
  rw [map_add]
  exact fun hh=>h.top ((dvd_add_right hu).mp hh)




end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}
open Panel
variable {J L:Four k}
variable {p:ℕ}
local notation "ct" => Cramer.tube



end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
variable {N H : ℕ} {z : (Polynomial K)} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate
section
variable {S:(Polynomial K)}
open Aster71.Plane.Jet.Radius
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem euler_bound (R:(Polynomial K)) : (Polynomial.X*derivative R).natDegree≤R.natDegree := by
  by_cases h:R.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h,derivative_C,mul_zero,natDegree_zero]
    exact Nat.zero_le _
  have hh:=natDegree_derivative_lt h
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  omega

theorem euler_coeff (R:(Polynomial K)) (j:ℕ) :
    (Polynomial.X*derivative R).coeff j=R.coeff j*j := by
  cases j with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_add_one]

theorem euler_match [CharP K 2130706433] (hr:R≠0) (hs:S≠0)
    (hd:R.natDegree<2130706433) (he:S.natDegree<2130706433)
    (h:R*S.derivative-S*R.derivative=0) : R.natDegree=S.natDegree := by
  have hh:R*(Polynomial.X*S.derivative)=Polynomial.X*R.derivative*S:=by linear_combination Polynomial.X*h
  have hv:=congrArg (fun P:(Polynomial K)=>P.coeff (R.natDegree+S.natDegree)) hh
  simp only [coeff_mul_add_eq_of_natDegree_le le_rfl (euler_bound S),
    coeff_mul_add_eq_of_natDegree_le (euler_bound R) le_rfl,euler_coeff] at hv
  apply sharp_natural (K:=K) hd he
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hr) (leadingCoeff_ne_zero.mpr hs))
  unfold leadingCoeff
  linear_combination -hv

theorem euler_ratio [CharP K 2130706433] (hr:R≠0)
    (hd:R.natDegree<2130706433) (he:S.natDegree<2130706433)
    (h:R*S.derivative-S*R.derivative=0) : ∃a:K,S=C a*R := by
  by_cases hs:S=0
  · exact ⟨0,by simp [hs]⟩
  have heq:=euler_match hr hs hd he h
  let a:=S.leadingCoeff/R.leadingCoeff
  refine ⟨a,sub_eq_zero.mp ?_⟩
  have ha:(S-C a*R).natDegree≤R.natDegree :=by
    refine (natDegree_sub_le ..).trans (max_le heq.ge (natDegree_mul_le.trans ?_))
    simp
  by_contra hn
  have hb:=euler_match hr hn hd (ha.trans_lt hd) (by
    rw [map_sub,derivative_mul,derivative_C];linear_combination h)
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,←hb,coeff_sub,coeff_C_mul,coeff_natDegree,heq,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hr)).symm

end
section
local notation "xx" => Polynomial.X
section
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
section
theorem fiber_clear (P:(Polynomial K)[X]) : C (xx:(Polynomial K))∣P ↔ fiber P=0 := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext i
    rw [fiber_coeff,coeff_zero]
    exact X_dvd_iff.mp (h i)
  intro h i
  rw [X_dvd_iff,←fiber_coeff,h,coeff_zero]

theorem zoom_size (h:zoom P=C (xx:(Polynomial K))^n*Q) : (fiber Q).natDegree≤P.natDegree := by
  by_cases hq:Q=0
  · simp [fiber,hq]
  have hh:=natDegree_comp_le (p:=P) (q:=C (xx:(Polynomial K))*xx)
  rw [←zoom,h,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) hq,natDegree_pow,natDegree_C,
    natDegree_C_mul_X _ (X_ne_zero)] at hh
  exact natDegree_map_le.trans (by simpa using hh)

def mark (P Q:(Polynomial K)[X]) := P*Q.derivative-Q*P.derivative

theorem zoom_mark (P Q:(Polynomial K)[X]) :
    mark (zoom P) (zoom Q)=C (xx:(Polynomial K))*zoom (mark P Q) := by
  simp only [zoom,mark,derivative_comp,derivative_mul,derivative_C,derivative_X,sub_comp,mul_comp]
  ring

theorem zoom_force (hp:zoom P=C (xx:(Polynomial K))^n*G) (hq:zoom Q=C (xx:(Polynomial K))^n*J)
    (h:Koala29.Contact.Syl.ordinary (mark P Q) (n+n)) : C (xx:(Polynomial K)) ∣ mark G J := by
  have he:=zoom_mark P Q
  rw [hp,hq,←map_pow] at he
  have hh:=mul_dvd_mul_left (C (xx:(Polynomial K))) (ordinary_iff.mp h)
  rw [←he,pow_add,←map_pow] at hh
  apply (mul_dvd_mul_iff_left (pow_ne_zero (2:ℕ) (C_ne_zero.mpr (pow_ne_zero n (X_ne_zero (R:=K)))))).mp
  convert hh using 1
  · ring
  simp only [mark,derivative_mul,derivative_C]
  ring

end
section
theorem fiber_match [CharP K 2130706433]
    (hp:ExactAt P n) (hq:Koala29.Contact.Syl.ordinary Q n)
    (hd:P.natDegree<2130706433) (he:Q.natDegree<2130706433)
    (hw:Koala29.Contact.Syl.ordinary (mark P Q) (n+n)) :
    ∃a:K, Koala29.Contact.Syl.ordinary (Q+P*C (C a)) (n+1) := by
  obtain ⟨G,hg⟩:=ordinary_iff.mp hp.low
  obtain ⟨J,hj⟩:=ordinary_iff.mp hq
  have hn:fiber G≠0:=by
    intro hh
    apply hp.high
    rw [ordinary_iff,hg,pow_succ]
    exact mul_dvd_mul_left _ ((fiber_clear G).mpr hh)
  have hm:= (fiber_clear _).mp (zoom_force hg hj hw)
  have h:fiber G*(fiber J).derivative-fiber J*(fiber G).derivative=0:=by
    simpa only [fiber,mark,Polynomial.map_sub,Polynomial.map_mul,derivative_map] using hm
  obtain ⟨a,ha⟩:=euler_ratio hn ((zoom_size hg).trans_lt hd) ((zoom_size hj).trans_lt he) h
  have hh:C (xx:(Polynomial K))∣J+G*C (C (-a)):=by
    rw [fiber_clear]
    unfold fiber at ha ⊢
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,show (evalRingHom (0:K)) (C (-a))=-a from eval_C,ha]
    simp [mul_comm]
  refine ⟨-a,ordinary_iff.mpr ?_⟩
  rw [zoom,add_comp,mul_comp,C_comp,←zoom,←zoom,hj,hg,pow_succ]
  rw [mul_assoc,←mul_add]
  exact mul_dvd_mul_left _ hh

theorem extra_resultant [CharP K 2130706433]
    (hp:ExactAt P n) (hq:Koala29.Contact.Syl.ordinary Q n) (hn:n≤d)
    (hd:P.natDegree≤d) (he:Q.natDegree≤d) (hm:d<2130706433)
    (hw:Koala29.Contact.Syl.ordinary (mark P Q) (n+n)) :
    (xx:(Polynomial K))^(n*(n+1))∣resultant P Q d d := by
  obtain ⟨a,ha⟩:=fiber_match hp hq (hd.trans_lt hm) (he.trans_lt hm) hw
  have hs:=order_resultant (q:=d) hn hp.low ha
  rwa [resultant_add_mul_right _ _ _ _ _ (by simp) hd] at hs

end
section
theorem wheel_coeff (P:(Polynomial K)[X]) (i j:ℕ) :
    ((wheel (C xx) xx P).coeff i).coeff j=(P.coeff i).coeff j*(j+i) := by
  have hy: (xx*derivative P).coeff i=P.coeff i*i := by
    cases i with
    | zero=>simp
    | succ i=>rw [coeff_X_mul,coeff_derivative,Nat.cast_add_one]
  have hx: (swap (derivative (swap P))).coeff i = derivative (P.coeff i) := by
    ext t
    rw [transposed,coeff_derivative,show (t:(Polynomial K))+1=C ((t:K)+1) by simp,coeff_mul_C,transposed,coeff_derivative]
  rw [wheel,coeff_add,coeff_C_mul,hx,hy,coeff_add,euler_coeff]
  simp only [show P.coeff i*i=P.coeff i*C (i:K) by simp,coeff_mul_C]
  ring

theorem wheel_layer (hp:Koala29.Contact.Syl.ordinary P n) :
    Koala29.Contact.Syl.ordinary (wheel (C xx) xx P-C (C (n:K))*P) (n+1) := by
  intro i
  rw [X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub,coeff_C_mul,coeff_sub,coeff_C_mul,wheel_coeff]
  by_cases hij:j+i=n
  · rw [←Nat.cast_add,hij,mul_comm,sub_self]
  rw [X_pow_dvd_iff.mp (hp i) j (by omega),zero_mul,mul_zero,sub_zero]

theorem wheel_orbit (hp:Koala29.Contact.Syl.ordinary P n) (hq:Koala29.Contact.Syl.ordinary Q n) :
    Koala29.Contact.Syl.ordinary (P*wheel (C xx) xx Q-Q*wheel (C xx) xx P) (n+n+1) := by
  have hh:=ordinary_mul hp (wheel_layer hq)
  have hi:=ordinary_mul hq (wheel_layer hp)
  rw [add_assoc]
  rw [show P*wheel (C xx) xx Q-Q*wheel (C xx) xx P=
    P*(wheel (C xx) xx Q-C (C (n:K))*Q)-Q*(wheel (C xx) xx P-C (C (n:K))*P) by ring]
  intro i
  rw [coeff_sub]
  exact dvd_sub (hh i) (hi i)

end
end
section
variable {B:(Polynomial K)[X]}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem transverse_mark (hp:Koala29.Contact.Syl.ordinary P n) (hq:Koala29.Contact.Syl.ordinary Q n)
    (ha:Koala29.Contact.Syl.ordinary A g) (hv:ExactAt (A*xx-B*C xx) d) (hd:d≤g+1)
    (h:P*wheel A B Q=wheel A B P*Q) : Koala29.Contact.Syl.ordinary (mark P Q) (n+n) := by
  have hm:Koala29.Contact.Syl.ordinary ((A*xx-B*C xx)*mark P Q) (g+(n+n+1)) :=by
    convert ordinary_mul ha (wheel_orbit hp hq) using 1
    unfold mark wheel
    unfold wheel at h
    linear_combination -C xx*h
  have hj:=ordinary_tail hv hm
  intro i
  exact (pow_dvd_pow _ (show n+n-i≤g+(n+n+1)-d-i by omega)).trans (hj i)

theorem transverse_resultant [CharP K 2130706433]
    (hp:ExactAt P n) (hq:Koala29.Contact.Syl.ordinary Q n) (hn:n≤H)
    (h₁:P.natDegree≤H) (h₂:Q.natDegree≤H) (hH:H<2130706433)
    (ha:Koala29.Contact.Syl.ordinary A g) (hv:ExactAt (A*xx-B*C xx) d) (hd:d≤g+1)
    (h:P*wheel A B Q=wheel A B P*Q) :
    (xx:(Polynomial K))^(n*(n+1))∣resultant P Q H H :=
  extra_resultant hp hq hn h₁ h₂ hH (transverse_mark hp.low hq ha hv hd h)

end
end
end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
open MvPolynomial (pderiv pderiv_mul pderiv_X)
variable {V P₀ Q₀:Four k} {d g:ℕ}
local notation "τ" => Tag.transport
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
theorem wheel_moved {E:Type} [Field E] (x y:E) (A B R:E[X][X]) :
    wheel (moved x y A) (moved x y B) (moved x y R)=moved x y (wheel A B R) := by
  let h:=moved x y
  have hp:wheel (h A) (h B) (h Polynomial.X)=h B := by
    change wheel _ _ (moved x y Polynomial.X) = _
    rw [moved_def x y Polynomial.X,Polynomial.map_X,taylor_X,wheel_add,wheel_X,wheel_C,derivative_C]
    simp
  have hc (U:E[X]) : wheel (h A) (h B) (h (C U))=h (wheel A B (C U)) := by
    unfold h
    rw [moved_cast,wheel_C,wheel_C,map_mul,moved_cast]
    simp [taylor_apply,derivative_comp]
  induction R using Polynomial.induction_on' with
  | add P Q h₁ h₂ => rw [map_add,wheel_add,wheel_add,map_add,h₁,h₂]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp only [pow_zero,mul_one];exact hc c
    | succ n ih =>
      rw [pow_succ,←mul_assoc,map_mul,wheel_mul,wheel_mul _ _ (C c*Polynomial.X^n),wheel_X,ih,hp]
      simp only [map_add,map_mul,h]

theorem wheel_spot (U V A:Four k) (a b:k) :
    wheel (2*Cubic.Grid.Arc.spot a b V) (-Cubic.Grid.Arc.spot a b U) (Cubic.Grid.Arc.spot a b A)=Cubic.Grid.Arc.spot a b (τ U V A) := by
  simp only [Cubic.Grid.Arc.spot,RingHom.comp_apply]
  rw [←wheel_polar,←wheel_moved,map_mul,map_ofNat,map_neg]

theorem spot_transport (hi:P₀*τ U V Q₀=τ U V P₀*Q₀) (a b:k) :
    Cubic.Grid.Arc.spot a b P₀*wheel (2*Cubic.Grid.Arc.spot a b V) (-Cubic.Grid.Arc.spot a b U) (Cubic.Grid.Arc.spot a b Q₀)=
      wheel (2*Cubic.Grid.Arc.spot a b V) (-Cubic.Grid.Arc.spot a b U) (Cubic.Grid.Arc.spot a b P₀)*Cubic.Grid.Arc.spot a b Q₀ := by
  rw [wheel_spot,wheel_spot,←map_mul,←map_mul,hi]

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Koala29.Contact.Syl
variable {n:ℕ}
theorem Report.locate (hr:Report q h z a m e) (hn:4≤n)
    {x y:Frozen k} (hl:q.dl.eval x≠0) (hh:q.dr.eval x≠0) (hw:q.wrL.eval x≠0)
    (h₁:Double (moved x y h) (moved x y a) n)
    (h₂:Double (moved x y z) (moved x y m) n)
    (he:Koala29.Contact.Syl.ordinary (moved x y e) n) :
    Site n (moved x y h) (moved x y z) (moved x y a) (moved x y m) (moved x y e)
      (moved x y (C q.st)) (moved x y (C q.leftKick))
      (moved x y (C q.leftRow)) (moved x y (C q.rightRow)) := by
  refine ⟨hn,h₁,h₂,he,?_,?_,?_⟩
  · rw [zero_moved,st,eval_mul]; exact mul_ne_zero hl hh
  · rw [zero_moved,leftKick,eval_mul]; exact mul_ne_zero hw hh
  have hs (P:J[X]) : Dc (moved x y P)=moved x y (Dc P) := by
    simpa only [map_zero,map_one] using wheel_moved x y 1 0 P
  simp only [derivative_moved,hs,←echo_map]
  unfold Report at hr
  rw [hr,map_zero]

end Frame
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
variable {N H : ℕ} {z : (Polynomial K)} {a b : K} {c : ℕ → ℕ}
open Polynomial.Bivariate
variable {S:(Polynomial K)}
open Aster71.Plane.Jet.Radius
local notation "xx" => Polynomial.X
variable {F L M B:(Polynomial K)} {m:ℕ}
section
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
def crest (B E M:(Polynomial K)) (d m:ℕ) :=
  let L:=B+2*E*xx
  2*((d:(Polynomial K))+2-(m:(Polynomial K)))*E*E*M+2*E*M*L.derivative-L*(E*M.derivative+M*E.derivative)


theorem crest_bound [CharP K 2130706433] (hb:B.natDegree≤F.natDegree) (hf:F≠0)
    (hc:crest B F M d m=0) :
    (C ((d:K)+4-(m:K))*(F*M)+M*(xx*F.derivative)-F*(xx*M.derivative)).coeff
      (F.natDegree+M.natDegree)=0 := by
  let T:=C ((d:K)+4-(m:K))*(F*M)+M*(xx*F.derivative)-F*(xx*M.derivative)
  have he:T≠0→T.natDegree<F.natDegree+M.natDegree:=by
    intro hn
    have hx:2*xx*F*T=B*(F*(xx*M.derivative)+M*(xx*F.derivative))-2*(F*M)*(xx*B.derivative):=by
      simp only [crest,derivative_add,derivative_mul,derivative_X,
        show derivative (2:(Polynomial K))=0 by rw [←map_ofNat C 2,derivative_C]] at hc
      simp only [T,map_sub,map_add,map_ofNat,map_natCast]
      linear_combination xx*hc
    have hh:(B*(F*(xx*M.derivative)+M*(xx*F.derivative))-2*(F*M)*(xx*B.derivative)).natDegree
        ≤F.natDegree+(F.natDegree+M.natDegree):=by
      have hu:natDegree (F*(xx*M.derivative))≤F.natDegree+M.natDegree:=
        natDegree_mul_le.trans (Nat.add_le_add_left (euler_bound _) _)
      have hv:natDegree (M*(xx*F.derivative))≤F.natDegree+M.natDegree:=
        natDegree_mul_le.trans ((Nat.add_le_add_left (euler_bound _) _).trans_eq (Nat.add_comm ..))
      apply (natDegree_sub_le ..).trans
      apply max_le
      · exact natDegree_mul_le.trans (Nat.add_le_add hb ((natDegree_add_le ..).trans (max_le hu hv)))
      exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add (le_refl _) natDegree_mul_le)) (euler_bound B)).trans (by simp;omega))
    rw [←hx,show 2*xx*F*T=(2:(Polynomial K))*(xx*(F*T)) by ring] at hh
    have h₂:(2:K)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp
    rw [←map_ofNat C 2,natDegree_C_mul h₂,natDegree_X_mul (mul_ne_zero hf hn),natDegree_mul hf hn] at hh
    omega
  by_cases hn:T=0
  · change T.coeff _=0
    rw [hn,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (he hn)


end
section
variable {D E W:(Polynomial K)[X]}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
theorem flank_coeff (h:zoom P=(C xx)^n*Q) (i:ℕ) :
    (fiber Q).coeff i=if i≤n then (P.coeff i).coeff (n-i) else 0 := by
  rw [zoom,←map_pow] at h
  have he:=congrArg (fun W:(Polynomial K)[X]=>(W.coeff i).coeff n) h
  rw [comp_C_mul_X_coeff,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
    ←fiber_coeff,coeff_mul_X_pow'] at he
  exact he.symm

theorem flank_degree (h:zoom P=(C xx)^n*Q) : (fiber Q).natDegree≤n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi=>by rw [flank_coeff h,if_neg hi.not_ge]

theorem flank_exact (h:zoom P=(C xx)^n*Q) (hp:ExactAt P n) : fiber Q≠0 := by
  intro hf
  apply hp.high
  rw [ordinary_iff,h,pow_succ]
  exact mul_dvd_mul_left _ ((fiber_clear Q).mpr hf)

theorem flank_sharp (h:zoom P=(C xx)^n*Q) (hp:Sharp P n) :
    (fiber Q).natDegree=n := by
  have hl:(fiber Q).coeff n≠0 :=by simpa only [flank_coeff h, if_pos le_rfl,Nat.sub_self] using hp.top
  exact (flank_degree h).antisymm (le_natDegree_of_ne_zero hl)

def peak (B E M:(Polynomial K)[X]) (d m:ℕ) :=
  let L:=B+2*E*xx
  2*((d:(Polynomial K)[X])+2-(m:(Polynomial K)[X]))*E*E*M+2*E*M*L.derivative-L*(E*M.derivative+M*E.derivative)

theorem peak_scale (U V:(Polynomial K)) :
    peak (C U*P) (C U*Q) (C V*D) d m=C U*C U*C V*peak P Q D d m := by
  dsimp only [peak]
  rw [show C U*P+2*(C U*Q)*xx=C U*(P+2*Q*xx) by ring,derivative_C_mul,derivative_C_mul,
    derivative_C_mul]
  generalize derivative (P+2*Q*xx)=R₁
  generalize derivative Q=R₂
  generalize derivative D=R₃
  ring

theorem peak_fiber :
    fiber (peak P Q D d m)=crest (fiber P) (fiber Q) (fiber D) d m := by
  simp only [peak,crest, fiber,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    ←derivative_map,Polynomial.map_X,Polynomial.map_natCast,Polynomial.map_ofNat]

theorem peak_cut (h:(C xx)^(d+d+m+1) ∣ peak (C (xx^d)*P) (C (xx^d)*Q)
    (C (xx^m)*D) d m) : crest (fiber P) (fiber Q) (fiber D) d m=0 := by
  rw [peak_scale,←map_mul,←map_mul,←pow_add,←pow_add,map_pow,pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))] at h
  exact peak_fiber.symm.trans ((fiber_clear _).mp h)

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Ridge
open Polynomial Koala29.Contact.Syl
open Aster71.Plane.Jet.Radius
open scoped Classical
variable {K:Type} [Field K] {P Q J L M N S T U:(Polynomial K)[X]}
variable {d m n q i a b j:ℕ} {A B F R:(Polynomial K)}
local notation "xx" => Polynomial.X
local notation "xc" => Polynomial.C Polynomial.X
set_option maxHeartbeats 830000
set_option maxRecDepth 9000
section
def wedge {R:Type} [CommRing R] (a b j:ℕ) (A B F:R[X]) :=
  ((xx*A.derivative)*B)*F-A*(xx*B.derivative)*F+
    C ((a:R)-b)*(A*B*F)+ C (j:R)*(A*B*(xx*F.derivative))

theorem edge_degree [CharP K 2130706433]
    (ha:A≠0) (hb:B≠0) (hf:F≠0)
    (h:xx^i*wedge a b j A B F=R*A*B)
    (hr:R=0 ∨ R.natDegree<F.natDegree+i)
    (hn:A.natDegree+a+j*F.natDegree<2130706433)
    (hm:B.natDegree+b<2130706433) :
    A.natDegree+a+j*F.natDegree=B.natDegree+b := by
  have hx:(wedge a b j A B F).coeff (A.natDegree+B.natDegree+F.natDegree)=0 := by
    rw [←coeff_X_pow_mul _ i]
    rw [h]
    rcases hr with he|he
    · simp [he]
    apply coeff_eq_zero_of_natDegree_lt
    refine natDegree_mul_le.trans_lt ?_
    have ht:=natDegree_mul_le (p:=R) (q:=A)
    omega
  rw [wedge,coeff_add,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul] at hx
  have h₁:(xx*A.derivative*B).natDegree≤A.natDegree+B.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add (euler_bound A) le_rfl)
  have h₂:(A*(xx*B.derivative)).natDegree≤A.natDegree+B.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add le_rfl (euler_bound B))
  simp only [coeff_mul_add_eq_of_natDegree_le h₁ le_rfl,
    coeff_mul_add_eq_of_natDegree_le h₂ le_rfl,
    coeff_mul_add_eq_of_natDegree_le (euler_bound A) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_bound B),
    coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le (p:=A) (q:=B)) le_rfl,
    coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le (p:=A) (q:=B)) (euler_bound F),
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,euler_coeff] at hx
  apply sharp_natural (K:=K) hn hm
  apply sub_eq_zero.mp
  have hz: A.coeff A.natDegree*B.coeff B.natDegree*F.coeff F.natDegree≠0:=
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb))
      (leadingCoeff_ne_zero.mpr hf)
  apply mul_left_cancel₀ hz
  rw [mul_zero,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  linear_combination hx

theorem wedge_scale (u v w:(Polynomial K)) (a b j:ℕ) :
    wedge a b j (C u*P) (C v*Q) (C w*M)=C u*C v*C w*wedge a b j P Q M := by
  rw [wedge,wedge,derivative_C_mul,derivative_C_mul,derivative_C_mul]
  ring

theorem wedge_fiber (a b j:ℕ) :
    fiber (wedge a b j P Q M)=wedge a b j (fiber P) (fiber Q) (fiber M) := by
  simp [wedge,fiber,Polynomial.map_mul,←derivative_map]
end
section
theorem per_degree (h:xc*zoom L=(xc:(Polynomial K)[X])^n*J) :
    fiber J=0 ∨ (fiber J).natDegree<n := by
  cases n with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact .inl ((fiber_clear _).mp ⟨_,h.symm⟩)
  | succ n =>
    rw [pow_succ',mul_assoc] at h
    exact .inr (Nat.lt_succ_of_le (flank_degree (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) h)))

theorem front_match (hp:fiber P≠0) (hq:fiber Q≠0)
    (h:(xc:(Polynomial K)[X])^(n+1)∣(xc:(Polynomial K)[X])^n*U-(xc*zoom L)*(P*Q)) :
    ∃ J:(Polynomial K), (J=0 ∨ J.natDegree<n) ∧ fiber U=J*fiber P*fiber Q := by
  have h₁:(xc:(Polynomial K)[X])^n∣xc*zoom L*(P*Q) := by
    have hz:=(pow_dvd_pow (xc:(Polynomial K)[X]) (show n≤n+1 by omega)).trans h
    exact (dvd_sub_right (dvd_mul_right ..)).mp hz
  have hx:Prime (xc:(Polynomial K)[X]):=prime_C_iff.mpr prime_X
  have he:¬(xc:(Polynomial K)[X])∣P*Q:=by
    rw [fiber_clear,show fiber (P*Q)=fiber P*fiber Q by simp [fiber,Polynomial.map_mul]]
    exact mul_ne_zero hp hq
  obtain ⟨R,hR⟩:=(hx.irreducible.isRelPrime_iff_not_dvd.mpr he).pow_left.dvd_of_dvd_mul_right h₁
  refine ⟨_,per_degree hR,?_⟩
  rw [hR,mul_assoc _ R,←mul_sub,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hx.ne_zero)] at h
  simpa only [fiber,Polynomial.map_sub,Polynomial.map_mul,sub_eq_zero,←mul_assoc] using
    (fiber_clear _).mp h

theorem wedge_match [CharP K 2130706433]
    (hp:fiber P≠0) (hq:fiber Q≠0) (hm:fiber M≠0)
    (h:(xc:(Polynomial K)[X])^(d+m+n+1)∣
      xx^i*wedge a b j (C (xx^d)*P) (C (xx^m)*Q) (C (xx^n)*M)-
        xc*zoom L*(C (xx^d)*P)*(C (xx^m)*Q))
    (ht:n≤(fiber M).natDegree+i)
    (hu:(fiber P).natDegree+a+j*(fiber M).natDegree<2130706433)
    (hv:(fiber Q).natDegree+b<2130706433) :
    (fiber P).natDegree+a+j*(fiber M).natDegree=(fiber Q).natDegree+b := by
  have hh:(xc:(Polynomial K)[X])^(n+1)∣(xc:(Polynomial K)[X])^n*(xx^i*wedge a b j P Q M)-
      xc*zoom L*(P*Q):=by
    rw [wedge_scale] at h
    rw [←mul_dvd_mul_iff_left (pow_ne_zero (d+m) (C_ne_zero.mpr X_ne_zero)),←pow_add]
    rw [show d+m+(n+1)=d+m+n+1 by omega]
    convert h using 1
    simp only [map_pow,pow_add]
    ring
  obtain ⟨R,hR,hf⟩:=front_match hp hq hh
  rw [show fiber (xx^i*wedge a b j P Q M)=xx^i*wedge a b j (fiber P) (fiber Q) (fiber M) by
    rw [←wedge_fiber];simp [fiber,Polynomial.map_mul]] at hf
  refine edge_degree hp hq hm hf ?_ hu hv
  exact hR.imp_right (fun hr=>lt_of_lt_of_le hr ht)
end
end Aster71.Plane.Cubic.Grid.Arc.Ridge
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B E M W H:Aster71.Plane.Cramer.Poly k} {a r:k} {m q:ℕ}


def shell (a r:k) (B E M:Aster71.Plane.Cramer.Poly k) (d m:ℕ) :=
  let L:=ray a r (lin B E)
  let P:=ray a r E
  let Q:=ray a r M
  (2*((d:Aster71.Plane.Cramer.Poly k)+2-(m:Aster71.Plane.Cramer.Poly k)))*P*P*Q+2*P*Q*δ L-L*(P*δ Q+Q*δ P)

set_option maxHeartbeats 2500000 in
theorem shell_bound (h:Spun B E M G) (hb:δ B=0) (he:δ E=0) (hm:δ M=0)
    (hd:tick a^d∣ray a r E) (hu:tick a^m∣ray a r M)
    (hp:tick a^(q+1)∣tube a r G) (hq:ExactRay a r (η G) q) :
    tick a^(d+d+m+1)∣shell a r B E M d m := by
  have hh:=drop hp
  let n:=d+d+m+q+1
  have h₁:=combine₄ (n:=n) hd hu hh (ray_load hd) (by unfold n;omega)
  have h₃:=combine₄ (n:=n) hd hd hh (ray_load hu) (by unfold n;omega)
  have h₆:=combine₄ (n:=n) hd hd hu (reduce hp) (by unfold n;omega)
  have hS:=congrArg (ray a r) (show
    2*E*M*η G*(drift E+θ (lin B E))-2*E^2*η G*drift M-
      lin B E*η G*(E*θ M+M*θ E)=4*E^2*M*δ G from h)
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat] at hS
  have hL:δ (lin B E)=2*E:=by
    have h₂:δ (2:Aster71.Plane.Cramer.Poly k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    rw [lin,map_add,pderiv_mul,pderiv_mul,h₂,hb,he,pderiv_X_self];ring
  have hx:tick a^n∣ray a r (η G)*shell a r B E M d m:=by
    convert dvd_sub (dvd_add (dvd_mul_of_dvd_right h₆ (4:Aster71.Plane.Cramer.Poly k))
      (dvd_mul_of_dvd_right h₃ (2:Aster71.Plane.Cramer.Poly k))) (dvd_mul_of_dvd_right h₁ (2:Aster71.Plane.Cramer.Poly k)) using 1
    dsimp only [shell]
    rw [ray_turn,ray_turn,ray_turn,he,hm,hL,map_mul,map_ofNat,map_zero]
    linear_combination tick a*hS
  obtain ⟨R,hR⟩:=hq.1
  have hn:¬tick a∣R:=by
    intro hz;apply hq.2;rw [hR,pow_succ];exact mul_dvd_mul_left _ hz
  have hp':Prime (tick a):=(prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  rw [show n=q+(d+d+m+1) by unfold n;omega,pow_add,hR,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp'.ne_zero)] at hx
  exact (hp'.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left hx

end Radius
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Cramer
open Polynomial Koala29.Contact.Syl QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {μ : ℕ} {α r : k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def window (α : k) (w v : (Frozen k)[X][X]) : Aster71.Plane.Cramer.Poly k →+* (Frozen k)[X][X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (C.comp (C.comp (Aster71.Plane.Cramer.incl k))) (C (Polynomial.X + C (Aster71.Plane.Cramer.incl k α))))
    ![w,v,C (C (algebraMap (Salt k) (Frozen k) (mx 0))),
      C (C (algebraMap (Salt k) (Frozen k) (mx 1)))]

theorem window_dx (α : k) (w v : (Frozen k)[X][X]) :
    window α w v (mc (Polynomial.X-C α)) = C Polynomial.X := by
  rw [map_sub,map_sub]
  simp [window]
  ring

theorem window_embed (α r : k) (w v : (Frozen k)[X][X])
    (hv : C Polynomial.X * v + (C Polynomial.X)^2*w = C Polynomial.X * Polynomial.X) (A : Four k) :
    window α w v (tube α r (embed k A)) =
      (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k A)).comp (C Polynomial.X * Polynomial.X) := by
  have he : (window α w v).comp ((tube α r).comp (embed k)) =
      (compRingHom (C Polynomial.X * Polynomial.X)).comp ((moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r)).comp (polar k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [window,tube,embed,polar,moved_cast]
    intro i
    fin_cases i
    · simp [window,tube,embed,polar,moved_cast]
    · have hx : moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) Polynomial.X = Polynomial.X + C (C (Aster71.Plane.Cramer.incl k r)) := by
        rw [moved_def,map_X,taylor_X]
      simp [window,tube,embed,polar,hx,add_comp]
      have hd := window_dx α w v
      simp [window] at hd
      rw [hd,add_assoc,hv,add_comm]
    · simp [window,tube,embed,polar,moved_cast]
    · simp [window,tube,embed,polar,moved_cast]
  exact DFunLike.congr_fun he A

open Aster71.Plane.Jet.Radius
open MvPolynomial (pderiv pderiv_mul pderiv_X pderiv_C)
local notation "win" => window α 0 Polynomial.X

variable [Infinite k] [CharP k 2130706433]

theorem window_ray (A:Four k) (hA:MvPolynomial.degreeOf 2 A=0) :
    win (ray α r (embed k A))=zoom (Cubic.Grid.Arc.spot α r A) := by
  have he:(win).comp (raised α)=(win).comp plain := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [window,raised,plain]
    intro i
    fin_cases i <;> simp [window,raised,plain]
  have hz:plain.comp (ray α r)=ray α r:=by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [plain,ray]
    intro i
    fin_cases i <;> simp [plain,ray,tick]
  have hh:=DFunLike.congr_fun he (ray α r (embed k A))
  rw [RingHom.comp_apply,RingHom.comp_apply,←RingHom.comp_apply plain,hz,raise_ray,no_label hA] at hh
  rw [←hh]
  exact window_embed α r _ _ (by simp) _




end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open Cramer (Frozen incl Salt)
open Koala29.Contact.Syl Cubic.Grid.Arc.Ridge
open scoped Classical
variable {k:Type} [Field k] [Infinite k] [CharP k 2130706433] {P Q F G E H M N W L:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "xc" => Polynomial.C Polynomial.X
variable {A B U V D:Four k} {d m n p q i:ℕ} {a r:k}
set_option maxHeartbeats 960000
set_option maxRecDepth 11500
section
def lens (a r:k) : Aster71.Plane.Cramer.Poly k→+*Polynomial (Polynomial (Frozen k)) :=
  eval₂Hom (probeC a) ![px+pc (pc (Aster71.Plane.Cramer.incl k r)),0,0,pc (pc (algebraMap (Salt k) (Frozen k) (MvPolynomial.X 1)))]

theorem lens_part (a r:k) (F:Aster71.Plane.Cramer.Poly k) :
    lens a r (θ F)=(lens a r F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [lens,probe_eq]
  | add P Q hp hq => rw [map_add,map_add,map_add,Polynomial.derivative_add,hp,hq]
  | mul_X P i hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp]
    fin_cases i <;>simp [pderiv_X,Pi.single_apply,lens]

theorem lens_fixed (a r:k) (hs:Solid P) : lens a r P=chartAt a r P := by
  rw [←stage_solid _ _ hs]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i <;> first | rfl | exact (hh hs.2.2).elim

theorem lens_tick (a:k) : window a 0 px (tick a)=pc px := window_dx ..

theorem lens_ray (a r:k) (h:degreeOf 1 F=0) :
    window a 0 px (ray a r F)=zoom (lens a r F) := by
  let L : Polynomial (Polynomial (Frozen k))→+*Polynomial (Polynomial (Frozen k)) :=
    Polynomial.compRingHom (pc px*px)
  let U:=px+pc (pc (Aster71.Plane.Cramer.incl k r))
  let T₀:=pc (pc (algebraMap (Salt k) (Frozen k) (MvPolynomial.X 1)))
  let P:=eval₂Hom (probeC a) ![L U,px,0,T₀]
  have hw (c:Polynomial k):window a 0 px (C c)=probeC a c:=by
    rw [probe_eq]
    induction c using Polynomial.induction_on' with
    | add p q hp hq=>rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add,map_add]
    | monomial i b=>
      rw [←Polynomial.C_mul_X_pow_eq_monomial]
      simp [window,Polynomial.taylor_apply]
  have hp:(window a 0 px).comp (ray a r)=P := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [ray,P,hw]
    intro i
    fin_cases i
    · have ht:window a 0 px (MvPolynomial.X 1)=px := by simp [window]
      have h0:ray a r (MvPolynomial.X 0)=C (pc r)+tick a*MvPolynomial.X 1 := by simp [ray]
      change (window a 0 px).comp (ray a r) (MvPolynomial.X 0)=P (MvPolynomial.X 0)
      rw [RingHom.comp_apply,h0]
      rw [map_add,map_mul,ht,lens_tick,hw]
      simp [P,L,U,probe_eq,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp]
      exact add_comm ..
    all_goals simp [window,ray,P,T₀]
  have hq:L.comp (lens a r)=eval₂Hom (probeC a) ![L U,0,0,T₀] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,lens,eval₂Hom_C,eval₂Hom_C,probe_eq]
      exact Polynomial.C_comp
    intro i
    fin_cases i <;> simp [lens,U,L,T₀]
  change (window a 0 px).comp (ray a r) F=L.comp (lens a r) F
  rw [hp,hq]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i <;> first | rfl | exact (hn h).elim

theorem lens_rate (a r:k) (ha:degreeOf 2 A=0) :
    lens a r (em A)=Cubic.Grid.Arc.spot a r A := by
  have hh:=lens_ray a r (F:=em A) (Nat.eq_zero_of_le_zero (Cramer.degree_embed _ _))
  rw [window_ray _ ha] at hh
  apply Polynomial.ext;intro i
  have hm:=congrArg (fun W:Polynomial (Polynomial (Frozen k))=>W.coeff i) hh.symm
  simp only [zoom,Polynomial.comp_C_mul_X_coeff] at hm
  exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hm
end
section
def spoke (a r:k) (l c j:ℕ) (D M N:Aster71.Plane.Cramer.Poly k) :=
  let t:=tick a*MvPolynomial.X 1
  let z:=ray a r
  t*z (θ D)*z M*z N-z D*(t*z (θ M))*z N+
    ((l:Aster71.Plane.Cramer.Poly k)-c)*(z D*z M*z N)+(j:Aster71.Plane.Cramer.Poly k)*(z D*z M*(t*z (θ N)))

theorem lens_turn (a r:k) (h:degreeOf 1 P=0) :
    window a 0 px (tick a*MvPolynomial.X 1*ray a r (θ P))=
      px*(zoom (lens a r P)).derivative := by
  have hh:degreeOf 1 (θ P)=0 := Nat.eq_zero_of_le_zero ((part_bound ..).trans (by simp [h]))
  rw [map_mul,map_mul,lens_tick,lens_ray _ _ hh,lens_part,
    show window a 0 px (MvPolynomial.X 1)=px by simp [window]]
  simp only [zoom,Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_X,
    Polynomial.derivative_C]
  ring

theorem lens_spoke (a r:k) (l c j:ℕ) (hd:degreeOf 1 P=0) (hm:degreeOf 1 M=0)
    (hn:degreeOf 1 N=0) :
    window a 0 px (spoke a r l c j P M N)=
      wedge l c j (zoom (lens a r P)) (zoom (lens a r M)) (zoom (lens a r N)) := by
  dsimp only [spoke,Aster71.Plane.Cubic.Grid.Arc.Ridge.wedge]
  rw [map_add,map_add,map_sub,map_mul,map_mul,lens_turn _ _ hd,map_mul,map_mul,lens_turn _ _ hm,
    map_mul,map_sub,map_mul,map_mul,map_mul,map_mul,map_mul,lens_turn _ _ hn]
  simp only [lens_ray _ _ hd,lens_ray _ _ hm,lens_ray _ _ hn,map_natCast,map_sub]

theorem turn_match {L₁ L₂ L₃:Polynomial (Polynomial (Frozen k))} {l c j:ℕ}
    (hd:degreeOf 1 P=0) (hm:degreeOf 1 M=0) (hn:degreeOf 1 N=0) (hl:degreeOf 1 L=0)
    (h:tick a^(d+m+n+1)∣(MvPolynomial.X 1)^i*spoke a r l c j P M N-
       tick a*ray a r L*ray a r P*ray a r M)
    (h₁:zoom (lens a r P)=pc (px^d)*L₁) (h₂:zoom (lens a r M)=pc (px^m)*L₂)
    (h₃:zoom (lens a r N)=pc (px^n)*L₃)
    (hd':fiber L₁≠0) (hm':fiber L₂≠0) (hn':fiber L₃≠0)
    (ht:n≤(fiber L₃).natDegree+i)
    (hu:(fiber L₁).natDegree+l+j*(fiber L₃).natDegree<2130706433)
    (hv:(fiber L₂).natDegree+c<2130706433) :
    (fiber L₁).natDegree+l+j*(fiber L₃).natDegree=(fiber L₂).natDegree+c := by
  letI : CharP (Frozen k) 2130706433 := charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective _
  have hw:=map_dvd (window a 0 px) h
  rw [map_pow,lens_tick,map_sub,map_mul,map_pow,show window a 0 px (MvPolynomial.X 1)=px by simp [window],
    lens_spoke a r l c j hd hm hn,map_mul,map_mul,map_mul,lens_tick,lens_ray _ _ hl,
    lens_ray _ _ hd,lens_ray _ _ hm,h₁,h₂,h₃] at hw
  exact wedge_match hd' hm' hn' hw ht hu hv
end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
open Cubic.Grid.Arc Polynomial.Bivariate Koala29.Contact.Syl
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Wake

local notation "Dc" => wheel (1:(Polynomial K)[X]) 0
variable {P Q:(Polynomial K)[X]} {a b n i j:ℕ} {u v c:K}

variable {A h:(Polynomial K)[X]}

theorem widen (f g:(Polynomial K)) (hp:Koala29.Contact.Syl.ordinary P n) (hq:Koala29.Contact.Syl.ordinary Q n) :
    Koala29.Contact.Syl.ordinary (C f*P+C g*(Q-P)) n := by
  intro j
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_sub]
  exact dvd_add (dvd_mul_of_dvd_right (hp j) f)
    (dvd_mul_of_dvd_right (dvd_sub (hq j) (hp j)) g)

theorem widen_eq (f g a b c d e l:R) :
    e*(f*a+g*(b-a))-l*(f*c+g*(d-c))=
      f*(e*a-l*c)+g*((e*b-l*d)-(e*a-l*c)) := by ring

theorem travel (σ:K→+*K) (hσ:σ u=u) (hτ:σ v=v) (f g:(Polynomial K)) (hn:2≤n)
    (ha:Koala29.Contact.Syl.ordinary (moved u v A) (n-1))
    (hh:Koala29.Contact.Syl.ordinary (moved u v h) (n-1))
    (hc:Koala29.Contact.Syl.ordinary (C Polynomial.X*moved u v A-Polynomial.X*moved u v h) (n+1)) :
    Double (moved u v (C f*h+C g*(h.map (mapRingHom σ)-h)))
      (moved u v (C f*A+C g*(A.map (mapRingHom σ)-A))) n := by
  simp only [map_add,map_mul,moved_cast,map_sub]
  refine Double.of_gate hn (widen _ _ ha ?_) (widen _ _ hh ?_) ?_
  · rw [Directions.moved_map σ hσ hτ];exact Directions.ordinary_map σ ha
  · rw [Directions.moved_map σ hσ hτ];exact Directions.ordinary_map σ hh
  rw [widen_eq]
  exact widen _ _ hc (Directions.crossed_map σ hσ hτ hc)

end Wake
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Tensor Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

private def rise (a i : ℕ) : ℕ :=
  (a-i) + (if a≤ i+1 ∧ i≤a+1 then 1 else 0)

private def tilt (a j : ℕ) : ℕ :=
  (a-j) + if j=a then 1 else 0

private def shift (e w : ℕ) (j : Fin (e+e)) : ℕ :=
  j.addCases (fun i => (w-1)-i.val) (fun i => tilt (w-1) i.val)

private theorem rise_entry (hp : heavy P w) (h : j≤ i) (u : ℕ) :
    (Polynomial.X : (Polynomial K))^(rise (u+w) i - (u-j)) ∣ P.coeff (i-j) := by
  obtain ⟨h₀,h₁,h₂⟩ := hp
  by_cases h' : i-j+1=w
  · rw [show i-j=w-1 by omega]
    refine dvd_trans (pow_dvd_pow _ ?_) h₂
    unfold rise
    split_ifs <;> omega
  by_cases h'' : w≤ i-j ∧ i-j<w+2
  · have ht := h₁ _ h''.2
    rw [← pow_one «X»] at ht
    refine dvd_trans (pow_dvd_pow _ ?_) ht
    unfold rise
    split_ifs <;> omega
  refine dvd_trans (pow_dvd_pow _ ?_) (h₀ _)
  unfold rise
  split_ifs <;> omega

private theorem left_entry (hp:Koala29.Contact.Syl.ordinary P w) (hv:vertical_order P (w+1)) (h:j≤ i) (hw:1≤w) :
    (Polynomial.X : (Polynomial K))^(rise (w-1+w) i - tilt (w-1) j) ∣ P.coeff (i-j) := by
  by_cases hj:i-j<w+1
  · have hh:=hv _ hj
    by_cases ht:i-j+1≥w
    · exact (pow_dvd_pow Polynomial.X (show rise (w-1+w) i-tilt (w-1) j≤1 by
        unfold rise tilt
        split_ifs <;> omega)).trans (by simpa using hh)
    refine (pow_dvd_pow Polynomial.X ?_).trans (hp _)
    unfold rise tilt
    split_ifs <;> omega
  refine (pow_dvd_pow Polynomial.X ?_).trans (hp _)
  unfold rise tilt
  split_ifs <;> omega

private theorem syl_heavy (hw:1≤w) (hq:Koala29.Contact.Syl.ordinary Q w) (hv:vertical_order Q (w+1)) (hp : heavy P w) (i j : Fin (e+e)) :
    (Polynomial.X : (Polynomial K))^(rise (w-1+w) i.val - shift e w j) ∣ sylvester Q P e e i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_left]
    split
    · rename_i h
      exact rise_entry hp h.1 _
    · exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_right]
    split
    · rename_i h
      exact left_entry hq hv h.1 hw
    · exact dvd_zero _


theorem slope (hw:w=3∨w=4) (hq:Koala29.Contact.Syl.ordinary Q w) (hv:vertical_order Q (w+1)) (hp:heavy P w) :
    (Polynomial.X:(Polynomial K))^(w*w+2)∣resultant Q P 5 5 := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (5+5)) := rise (w-1+w) (σ i).val - shift 5 w i
  have hsum : ∑ i : Fin (5+5), rise (w-1+w) i.val ≤
      (∑ i : Fin (5+5), a i) + ∑ i : Fin (5+5), shift 5 w i := by
    rw [← sum_add_distrib,← Equiv.sum_comp σ]
    exact sum_le_sum fun i _ => by dsimp only [a]; omega
  have hm : w*w+2+ (∑ i : Fin (5+5),shift 5 w i) ≤
      ∑ i:Fin (5+5),rise (w-1+w) i.val := by
    rcases hw with rfl|rfl <;> decide +kernel
  have hd:w*w+2≤∑i:Fin (5+5),a i := by omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => syl_heavy (by omega) hq hv hp (σ i) i)

end Turning
end
section
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

theorem shift_res {δ α β:(Polynomial K)} {F:(Polynomial K)[X]}
    (hp:P.natDegree≤5) (hd:δ.coeff 0≠0)
    (he:C δ*F=C α*P+C β*Q)
    (h:(Polynomial.X:(Polynomial K))^n ∣ resultant P Q 5 5) :
    (Polynomial.X:(Polynomial K))^n ∣ resultant P F 5 5 := by
  have hδ:IsCoprime (Polynomial.X:(Polynomial K)) δ :=
    irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hd)
  have h₀:=(show (Polynomial.X:(Polynomial K))^n ∣ resultant P (C δ*F) 5 5 from by
    rw [he,add_comm,mul_comm (C α),resultant_add_mul_right _ _ _ _ _ (by simp) hp,
      resultant_C_mul_right]
    exact dvd_mul_of_dvd_right h _)
  rw [resultant_C_mul_right] at h₀
  exact hδ.pow_left.pow_right.dvd_of_dvd_mul_left h₀

private theorem peel (hp:Koala29.Contact.Syl.ordinary (C (Polynomial.X:(Polynomial K))*P) n) : Koala29.Contact.Syl.ordinary P (n-1) := by
  intro j
  have h:=hp j
  rw [coeff_C_mul] at h
  by_cases hh:n≤j
  · simp [show n-1-j=0 by omega]
  rw [show n-j=n-1-j+1 by omega,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at h
  exact h

theorem flat_gain (hp:Koala29.Contact.Syl.ordinary P 3) (hq:Koala29.Contact.Syl.ordinary Q 3)
    (hv:vertical_order Q 6) (hd:Q.natDegree≤5) :
    (Polynomial.X:(Polynomial K))^11 ∣ resultant P Q 5 5 := by
  have h:C (Polynomial.X:(Polynomial K)) ∣ Q:=by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj:j<6
    · exact hv j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j)]
    exact dvd_zero _
  obtain ⟨U,rfl⟩:=h
  rw [resultant_C_mul_right,show 11=5+3*(3-1) by decide,pow_add]
  exact mul_dvd_mul_left _ (order_resultant Dp hp (peel hq))

theorem heavy_prime (hn:4≤n)
    (hp:Aster71.Plane.Cramer.Tensor.Segre.Wake.Heavy P n) (hq:Aster71.Plane.Cramer.Tensor.Segre.Wake.Heavy Q n)
    (hc:crown P n≠0) (hs:skew P Q n=0) :
    ∃ c:K, heavy (Q+P*C (C c)) (n-1) := by
  let c:=-(crown Q n)/crown P n
  have hc':crown Q n+c*crown P n=0:=by
    rw [div_mul_cancel₀ _ hc,add_neg_cancel]
  have hs':heel Q n+c*heel P n=0:=by
    unfold skew at hs
    apply mul_right_cancel₀ hc
    linear_combination heel P n*hc'-hs
  refine ⟨c,?_⟩
  rw [mul_comm P]
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [coeff_add,coeff_C_mul]
    exact dvd_add (hq.init j) (dvd_mul_of_dvd_right (hp.init j) _)
  · intro j hj
    rw [X_dvd_iff,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul]
    by_cases he:j=n
    · exact he.symm ▸ hc'
    rw [hp.edge j (by omega),hq.edge j (by omega),mul_zero,add_zero]
  rw [X_pow_dvd_iff]
  intro j hj
  rw [coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,show n-1-1=n-2 by omega]
  rcases (show j=0∨j=1 by omega) with rfl|rfl
  · rw [hp.edge _ (by omega),hq.edge _ (by omega),mul_zero,add_zero]
  exact hs'

end Turning
end
section
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}

variable {A m U D l B E:(Polynomial K)[X]} [CharP K 2130706433]

theorem site_gain (g:Site n P Q A m U D l B E) (hn:n≤5)
    (hp:P.natDegree≤5) (hq:Q.natDegree≤5)
    (hc:crown P n≠0) (h5:n=5 → crown Q 5≠0) :
    (Polynomial.X:(Polynomial K))^((n-1)*(n-1)+2) ∣ resultant P Q 5 5 := by
  have h₄:=g.zone
  by_cases hs:skew P Q n=0
  · obtain ⟨c,hc'⟩:=heavy_prime h₄ g.first.toHeavy g.second.toHeavy hc hs
    rw [←resultant_add_mul_right _ _ (C (C c)) _ _ (by simp) hp]
    apply slope (by omega) g.first.init _ hc'
    rw [Nat.sub_add_cancel (by omega)]
    exact fun j hj=>X_dvd_iff.mpr (g.first.edge j hj)
  by_cases hz:Koala29.Contact.Syl.ordinary Q n
  · have hm:(n-1)*(n-1)+2≤(n-1)*n := by interval_cases n <;> decide
    exact dvd_trans (pow_dvd_pow _ hm) (order_resultant (by omega) g.first.init hz)
  obtain ⟨h₁,h₂⟩:=g.finish hs hn hz
  have h₄':n=4:=by
    have hn':n≠5:=fun h=>h5 h (h ▸ h₁)
    omega
  subst n
  apply flat_gain g.first.init g.second.init _ hq
  intro j hj
  apply X_dvd_iff.mpr
  rcases (show j<4∨j=4∨j=5 by omega) with h|rfl|rfl
  · exact g.second.edge _ h
  · exact h₁
  exact h₂

end Turning
end
end
section
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
section
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

theorem coeff_two (p q:(Polynomial K)[X]) :
    (p*q).coeff 2=p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]
theorem coeff_three (p q:(Polynomial K)[X]) :
    (p*q).coeff 3=p.coeff 0*q.coeff 3+p.coeff 1*q.coeff 2+p.coeff 2*q.coeff 1+
      p.coeff 3*q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

def wr (h z:(Polynomial K)[X]) := h*z.derivative-z*h.derivative

theorem wr0 (h z:(Polynomial K)[X]) :
    (wr h z).coeff 0=h.coeff 0*z.coeff 1-z.coeff 0*h.coeff 1 := by
  simp [wr,coeff_derivative]

theorem wr2 (hh:Koala29.Contact.Syl.ordinary h 2) (hz:Koala29.Contact.Syl.ordinary z 2)
    (hv:vertical_order h 3) (hu:vertical_order z 3) :
    («X»:(Polynomial K))^2∣(wr h z).coeff 2 := by
  have H (a b:(Polynomial K)[X]) (ha:Koala29.Contact.Syl.ordinary a 2) (hb:Koala29.Contact.Syl.ordinary b 2)
      (hc:vertical_order a 3) (hd:vertical_order b 3) :
      («X»:(Polynomial K))^2∣(a*b.derivative).coeff 2 := by
    rw [coeff_two,coeff_derivative,coeff_derivative,coeff_derivative]
    refine dvd_add (dvd_add (dvd_mul_of_dvd_left (ha 0) _) ?_) ?_
    · rw [pow_two]
      exact mul_dvd_mul (hc 1 Dp) (dvd_mul_of_dvd_left (hd 2 Dp) _)
    rw [pow_two]
    exact mul_dvd_mul (hc 2 Dp) (dvd_mul_of_dvd_left (hd 1 Dp) _)
  rw [wr,coeff_sub]
  exact dvd_sub (H h z hh hz hv hu) (H z h hz hh hu hv)

theorem wr3 (hv:vertical_order h 3) (hu:vertical_order z 3) :
    («X»:(Polynomial K))∣(wr h z).coeff 3 := by
  have H (a b:(Polynomial K)[X]) (ha:vertical_order a 3) (hb:vertical_order b 3) :
      («X»:(Polynomial K))∣(a*b.derivative).coeff 3 := by
    rw [coeff_three,coeff_derivative,coeff_derivative,coeff_derivative,coeff_derivative]
    refine dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (ha 0 Dp) _)
      (dvd_mul_of_dvd_left (ha 1 Dp) _)) (dvd_mul_of_dvd_left (ha 2 Dp) _)) ?_
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hb 1 Dp) _) _
  rw [wr,coeff_sub]
  exact dvd_sub (H h z hv hu) (H z h hu hv)

end CubicFee
end
section
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

theorem scaled_lows (hh:Koala29.Contact.Syl.ordinary h 2) (hz:Koala29.Contact.Syl.ordinary z 2)
    (hv:vertical_order h 3) (hu:vertical_order z 3)
    (hn:¬Koala29.Contact.Syl.ordinary h 3)
    (hw:(«X»:(Polynomial K))^4 ∣ h.coeff 0*z.coeff 1-z.coeff 0*h.coeff 1) :
    ∃c:(Polynomial K),Koala29.Contact.Syl.ordinary (z+C c*h) 3 := by
  have H (a:(Polynomial K)[X]) (ha:Koala29.Contact.Syl.ordinary a 2) :
      ∃u v:(Polynomial K),a.coeff 0=«X»^2*u ∧ a.coeff 1=«X»*v := by
    obtain ⟨u,hu⟩ := ha 0
    obtain ⟨v,hv⟩ := ha 1
    exact ⟨u,v,hu,by simpa using hv⟩
  obtain ⟨a,b,ha,hb⟩ := H h hh
  obtain ⟨d,e,hd,he⟩ := H z hz
  have hh₁ : ¬(«X»∣a ∧ «X»∣b) := by
    rintro ⟨h1,h2⟩
    apply hn
    intro j
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ 3≤j) with rfl|rfl|rfl|hj
    · rw [ha,show 3-0=2+1 by decide,pow_succ]
      exact mul_dvd_mul_left _ h1
    · rw [hb,show 3-1=2 by decide,pow_two]
      exact mul_dvd_mul_left _ h2
    · simpa using hv 2 Dp
    simp [Nat.sub_eq_zero_of_le hj]
  have hh₂ : «X»∣a*e-d*b := by
    have h₁ : h.coeff 0*z.coeff 1-z.coeff 0*h.coeff 1=«X»^3*(a*e-d*b) := by
      rw [ha,hb,hd,he];ring
    rw [h₁,show 4=3+1 by decide,pow_succ] at hw
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hw
  have hz₀ : a.coeff 0*e.coeff 0-d.coeff 0*b.coeff 0=0 := by
    simpa [X_dvd_iff] using hh₂
  obtain ⟨c,hc,hc'⟩ : ∃c:K,d.coeff 0+c*a.coeff 0=0 ∧ e.coeff 0+c*b.coeff 0=0 := by
    by_cases h₀ : a.coeff 0=0
    · have h₁ : b.coeff 0≠0 := fun h=>hh₁ ⟨X_dvd_iff.mpr h₀,X_dvd_iff.mpr h⟩
      have h₂ : d.coeff 0=0 := by
        apply mul_right_cancel₀ h₁
        rw [h₀] at hz₀
        linear_combination -hz₀
      exact ⟨-e.coeff 0/b.coeff 0,by rw [h₀,h₂];ring,by field_simp;ring⟩
    exact ⟨-d.coeff 0/a.coeff 0,by field_simp;ring,by field_simp;linear_combination hz₀⟩
  refine ⟨C c,?_⟩
  intro j
  rw [coeff_add,coeff_C_mul]
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ 3≤j) with rfl|rfl|rfl|hj
  · rw [hd,ha,mul_left_comm (C c),←mul_add,show 3-0=2+1 by decide,pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simpa [coeff_C_mul] using hc))
  · rw [he,hb,mul_left_comm (C c),←mul_add,show 3-1=2 by decide,pow_two]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simpa [coeff_C_mul] using hc'))
  · simpa using dvd_add (hu 2 Dp) (dvd_mul_of_dvd_right (hv 2 Dp) (C c))
  simp [Nat.sub_eq_zero_of_le hj]
end CubicFee
end
section
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

theorem At_two (hp:At p 2 2) (hf:fiber p≠0) : ¬«X»∣p.coeff 2 := by
  intro he
  have h : vertical_order p 3 := by
    intro j hj
    rcases (by omega : j<2 ∨ j=2) with hl|rfl
    · exact hp.vertical j hl
    exact he
  have hl : 3≤(fiber p).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hf,map_zero,sub_zero]
    exact vertical_equiv.mp h
  rw [←hp.vert] at hl
  omega

theorem tend (hp:At p 2 2) (hf:fiber p≠0) (hh:Koala29.Contact.Syl.ordinary h 2) (hz:Koala29.Contact.Syl.ordinary z 2)
    (hv:vertical_order h 3) (hu:vertical_order z 3) (hw:p∣wr h z) :
    («X»:(Polynomial K))^4 ∣ h.coeff 0*z.coeff 1-z.coeff 0*h.coeff 1 := by
  have h₂:=wr2 hh hz hv hu
  have h₃:=wr3 hv hu
  have ht : ¬«X»∣p.coeff 2 := At_two hp hf
  obtain ⟨r,hr⟩ := hw
  rw [hr,coeff_two] at h₂
  rw [hr,coeff_three] at h₃
  have h0 := hp.vertical 0 Dp
  have h1 := hp.vertical 1 Dp
  have h₂' := (dvd_pow_self («X»:(Polynomial K)) (by decide : 2≠0)).trans h₂
  have H0 : («X»:(Polynomial K))∣r.coeff 0 := by
    rw [dvd_add_right (dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _))] at h₂'
    exact ((prime_X (R:=K)).dvd_or_dvd h₂').resolve_left ht
  have H1 : («X»:(Polynomial K))∣r.coeff 1 := by
    rw [dvd_add_left (dvd_mul_of_dvd_right H0 _),
      dvd_add_right (dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _))] at h₃
    exact ((prime_X (R:=K)).dvd_or_dvd h₃).resolve_left ht
  have h00 : («X»:(Polynomial K))^2∣p.coeff 0 := hp.ord.low 0
  have H00 : («X»:(Polynomial K))^2∣r.coeff 0 := by
    have h₄ : («X»:(Polynomial K))^2∣p.coeff 1*r.coeff 1 := by
      rw [pow_two]
      exact mul_dvd_mul h1 H1
    rw [dvd_add_right (dvd_add (dvd_mul_of_dvd_left h00 _) h₄)] at h₂
    obtain ⟨d,hd⟩ := H0
    rw [hd,mul_left_comm,pow_two] at h₂
    have h₅ := (mul_dvd_mul_iff_left X_ne_zero).mp h₂
    rw [hd,pow_two]
    exact mul_dvd_mul_left _ (((prime_X (R:=K)).dvd_or_dvd h₅).resolve_left ht)
  rw [←wr0,hr,show (p*r).coeff 0 = p.coeff 0*r.coeff 0 by simp,show 4=2+2 by decide,pow_add]
  exact mul_dvd_mul h00 H00

end CubicFee
end
end
section
open Directions Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
section
set_option maxHeartbeats 170000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}


theorem order_six (hp:At p 2 2) (hf:fiber p≠0) (hh:At h 2 3)
    (hd:h.natDegree=3) (σ:K →+* K) (hw:p∣wr h (h.map (mapRingHom σ))) :
    («X»:(Polynomial K))^6 ∣ resultant h (h.map (mapRingHom σ)) 3 3 := by
  have hv:=hh.vertical
  have hu:vertical_order (h.map (mapRingHom σ)) 3:=by
    intro j hj
    rw [coeff_map]
    simpa using map_dvd (mapRingHom σ) (hv j hj)
  have hz:=ordinary_map σ hh.ord.low
  have hl:=tend hp hf hh.ord.low hz hv hu hw
  obtain ⟨c,hc⟩:=scaled_lows hh.ord.low hz hv hu hh.ord.high hl
  rw [mul_comm (C c)] at hc
  have hs:=order_resultant (q:=3) (by decide : 2≤3) hh.ord.low hc
  have he:=resultant_add_mul_right h (h.map (mapRingHom σ)) (C c) 3 3 (by simp) hd.le
  rw [he] at hs
  exact hs

theorem moved_wr (a b : K) (h z:(Polynomial K)[X]) :
    moved a b (wr h z) = wr (moved a b h) (moved a b z) := by
  simp only [wr, map_sub, map_mul, derivative_moved]

end CubicFee
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}


def boost (a:Mark) : ℕ := if a.s=2 ∧ a.v=2 ∧ a.r=2 ∧ a.l=3 then 1 else 0

variable {a b:K} {P Q:(Polynomial K)[X]} {q n:ℕ}
theorem tariff (σ : K →+* K) (ha : σ a=a) (hb : σ b=b)
    (hq : P.natDegree=q) (h : («X»:(Polynomial K))^n ∣ resultant (moved a b P) ((moved a b P).map (mapRingHom σ)) q q) (U : (Polynomial K)) :
    («X» - C a)^(2*q*U.rootMultiplicity a + n) ∣
      resultant (C U * P) ((C U * P).map (mapRingHom σ)) q q := by
  have h₁ : («X»-C a)^U.rootMultiplicity a ∣ U := pow_rootMultiplicity_dvd U a
  have h₂ := map_dvd (mapRingHom σ) h₁
  simp only [map_pow,map_sub] at h₂
  have h' : («X»-C a)^U.rootMultiplicity a ∣ (mapRingHom σ) U := by simpa [ha] using h₂
  have hr : («X»-C a)^n ∣ resultant P (P.map (mapRingHom σ)) q q := by
    rw [←xd_taylor]
    have ht := moved_resultant (R:=P) a b (P:=P.map (mapRingHom σ))
      (natDegree_map_le.trans hq.le)
    rw [hq,moved_map σ ha hb] at ht
    rw [←ht]
    exact h
  rw [Polynomial.map_mul,map_C,resultant_C_mul_left,resultant_C_mul_right,
    show 2*q*U.rootMultiplicity a + n =
      U.rootMultiplicity a*q + (U.rootMultiplicity a*q + n) by ring,
    pow_add,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h₁ q) (mul_dvd_mul (pow_dvd_pow_of_dvd h' q) hr)


theorem tariff_bonus (σ:K →+* K) (ha:σ a=a) (hb:σ b=b)
    (hq:Q.natDegree=3) (hp:P.IsPrimitive) (hw:P∣wr Q (Q.map (mapRingHom σ)))
    (f:Mark) (h₁:At (moved a b P) f.s f.v) (h₂:At (moved a b Q) f.r f.l)
    (h₃:f.r≤f.l) (h₄:f.l≤3) (U:(Polynomial K)) :
    («X»-C a)^(2*3*U.rootMultiplicity a + (f.price+boost f)) ∣
      resultant (C U * Q) ((C U * Q).map (mapRingHom σ)) 3 3 := by
  refine tariff σ ha hb hq ?_ U
  by_cases hh:f.s=2 ∧ f.v=2 ∧ f.r=2 ∧ f.l=3
  · rw [hh.1,hh.2.1] at h₁
    rw [hh.2.2.1,hh.2.2.2] at h₂
    rw [show f.price + boost f=6 by simp [Mark.price,boost,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]]
    have hv:=map_dvd (moved a b) hw
    rw [moved_wr,moved_map σ ha hb] at hv
    exact order_six h₁ (moved_full a b hp) h₂ ((moved_natDegree _ _ _).trans hq) σ hv
  rw [boost,if_neg hh,add_zero]
  exact Stamp.order σ (.basic h₃ h₄ h₂.ord.low h₂.vertical le_rfl)
end CubicFee
end
end
section
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
section
set_option maxHeartbeats 360000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

section
variable {R:Type} [CommRing R] [IsDomain R] {h z:R[X]}
theorem quad_poly (hh:h.natDegree≤2) :
    h=C (h.coeff 0)+C (h.coeff 1)*Polynomial.X+C (h.coeff 2)*Polynomial.X^2 := by
  simpa [sum_range_succ] using (as_sum_range_C_mul_X_pow' h (show h.natDegree<3 by omega))

theorem wronski_height (hh:h.natDegree≤2) (hz:z.natDegree≤2) :
    (h*z.derivative-z*h.derivative).natDegree≤2 := by
  have hu (a b c f g j:R) :
      let H:=C a+C b*Polynomial.X+C c*Polynomial.X^2
      let zLine:=C f+C g*Polynomial.X+C j*Polynomial.X^2
      H*zLine.derivative-zLine*H.derivative=
        C (a*g-f*b)+C (2*(a*j-f*c))*Polynomial.X+C (b*j-g*c)*Polynomial.X^2 := by
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,map_ofNat]
    ring
  rw [quad_poly hh,quad_poly hz,hu]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; decide
    exact (natDegree_C_mul_le _ (Polynomial.X:R[X])).trans (by simp : (Polynomial.X:R[X]).natDegree≤2)
  exact (natDegree_C_mul_le _ _).trans (by simp)

end

theorem wr_factor (r h z:(Polynomial K)[X]) : wr (r*h) (r*z)=r^2*wr h z := by
  rw [wr,wr,Polynomial.derivative_mul,Polynomial.derivative_mul]
  ring

theorem free (hp:p.natDegree=3) (hm:Prime p)
    (hh:h.natDegree=3) (hz:z.natDegree=3)
    (hf:h.IsPrimitive) (hv:¬p∣h) (hw:p∣wr h z) (hn:wr h z≠0) :
    IsRelPrime h z := by
  intro r hr hr'
  by_cases hr₀:r.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero hr₀] at hr ⊢
    exact isUnit_C.mpr (hf _ hr)
  have hu:r≠0:=ne_zero_of_natDegree_gt (by omega : 0<r.natDegree)
  have ha:¬p∣r:=fun e=>hv (e.trans hr)
  obtain ⟨a,rfl⟩:=hr
  obtain ⟨b,rfl⟩:=hr'
  have h₁:=ne_zero_of_natDegree_gt (by omega : 0<(r*a).natDegree)
  have h₂:=ne_zero_of_natDegree_gt (by omega : 0<(r*b).natDegree)
  rw [natDegree_mul hu (right_ne_zero_of_mul h₁)] at hh
  rw [natDegree_mul hu (right_ne_zero_of_mul h₂)] at hz
  rw [wr_factor] at hw hn
  have h₃: p∣wr a b:=(hm.dvd_or_dvd hw).resolve_left (mt hm.dvd_of_dvd_pow ha)
  have h₄ := natDegree_le_of_dvd h₃ (right_ne_zero_of_mul hn)
  have h₅ : (wr a b).natDegree≤2:=wronski_height (h:=a) (z:=b) (by omega) (by omega)
  omega

end CubicFee
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

variable {P Q:(Polynomial K)[X]} {U:(Polynomial K)}

theorem wr_const (u v:(Polynomial K)) (a b:(Polynomial K)[X]) :
    wr (C u*a) (C v*b) = C (u*v)*wr a b := by
  rw [wr,wr,Polynomial.derivative_mul,Polynomial.derivative_mul,derivative_C,derivative_C,map_mul]
  ring

theorem receive (σ:K →+* K)
    (hp:P.IsPrimitive) (hd:P.natDegree=3) (hm:Prime P)
    (hq:Q.IsPrimitive) (he:Q.natDegree=3) (hu:U≠0) (hv:¬P∣Q)
    (hw:P∣wr (C U*Q) ((C U*Q).map (mapRingHom σ)))
    (hn:wr (C U*Q) ((C U*Q).map (mapRingHom σ))≠0) :
    P∣wr Q (Q.map (mapRingHom σ)) ∧
    resultant (C U*Q) ((C U*Q).map (mapRingHom σ)) 3 3 ≠ 0 := by
  rw [Polynomial.map_mul,Polynomial.map_C,wr_const] at hw hn
  have hu' : mapRingHom σ U≠0 := Polynomial.map_ne_zero hu
  have h₁ := (prim_relConst hp (mul_ne_zero hu hu')).dvd_of_dvd_mul_left hw
  have h₂ : (Q.map (mapRingHom σ)).natDegree=3 := by
    rw [natDegree_map_eq_of_injective (show Function.Injective (mapRingHom σ) from
      Polynomial.map_injective _ σ.injective) _,he]
  refine ⟨h₁,?_⟩
  have hr := free hd hm he h₂ hq hv h₁ (right_ne_zero_of_mul hn)
  have hs := Koala29.Contact.resultant_ne_of_relPrime hq.ne_zero hr h₂.le
  rw [he] at hs
  rw [Polynomial.map_mul,Polynomial.map_C,resultant_C_mul_left,resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (pow_ne_zero _ hu') hs)

end CubicFee
end
section
set_option maxHeartbeats 360000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

variable {P Q:(Polynomial K)[X]} {U W:(Polynomial K)} {w N z:ℕ}
  {ι:Type} {I:Finset ι} {site value:ι→K} {a:ι→Mark}

def Extra (I:Finset ι) (site value:ι→K) (P Q:(Polynomial K)[X]) (U:(Polynomial K)) (w:ℕ) : Prop :=
  ∀ (a:ι→Mark) (N z:ℕ), Records I site value P Q U a →
    weighted (C U * Q) N (3*N+z) →
    3*w+∑ i∈I,(2*3*U.rootMultiplicity (site i)+((a i).price+boost (a i))) ≤
      3^2*N+2*3*z

theorem pay (σ : K →+* K) (hσ : ∀ i∈I, σ (site i)=site i ∧ σ (value i)=value i)
    (hi : Set.InjOn site ↑I)
    (hp:P.IsPrimitive) (hd:P.natDegree=3) (hm:Prime P)
    (hq:Q.IsPrimitive) (he:Q.natDegree=3) (hu:U≠0) (hv:¬P∣Q)
    (hw:P∣wr (C U*Q) ((C U*Q).map (mapRingHom σ)))
    (hn:wr (C U*Q) ((C U*Q).map (mapRingHom σ))≠0)
    (hh : w≤W.natDegree) (hv' : ∀i∈I,W.eval (site i)≠0)
    (hu' : Wedge (C U*Q) ((C U*Q).map (mapRingHom σ)) W) :
    Extra I site value P Q U w := by
  obtain ⟨hw₀,hf⟩:=receive σ hp hd hm hq he hu hv hw hn
  intro a N z hr hw
  have hw' : weighted ((C U*Q).map (mapRingHom σ)) N (3*N+z) := by
    intro j hj
    rw [coeff_map] at hj ⊢
    have hn : (C U*Q).coeff j ≠ 0 := by
      intro hh
      exact hj (by rw [hh,map_zero])
    change ((C U*Q).coeff j |>.map σ).natDegree + j*N ≤ _
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hw j hn)

  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hh) _).trans ?_
  refine (charge_less (m:=fun i=>2*3*U.rootMultiplicity (site i)+((a i).price+boost (a i)))
    hf hi ?_ hv' (hu'.result ((natDegree_C_mul_le ..).trans he.le))).trans
    ((degree_resultant hw hw').trans (by exact le_of_eq (by ring)))
  intro i hx
  obtain ⟨h₁,h₂,_⟩:=hr i hx
  have h₃:=h₂.bounds (moved_full _ _ hq)
  rw [moved_natDegree,he] at h₃
  exact tariff_bonus σ (hσ i hx).1 (hσ i hx).2 he hp hw₀ (a i) h₁ h₂ h₃.1 h₃.2.1 U
end CubicFee
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 520000
set_option maxRecDepth 28000
namespace Frame
open Pole

theorem reopen (q:Frame R) (a:Row R) (x y:R) :
    (q.m-q.s*q.l)*(q.f-q.t*q.n)*(a 0+x*a 1+y*(a 2+x*a 3)) =
    (q.m-x*q.l)*(q.f-y*q.n)*q.act a 0 + (x-q.s)*(q.f-y*q.n)*q.act a 1+
      (q.m-x*q.l)*(y-q.t)*q.act a 2+(x-q.s)*(y-q.t)*q.act a 3 := by
  simp only [act,roll,flip,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem expose (q:Frame R) (a:Row R) (x y:R) {p h z:R}
    (he:q.act a=face (p*h) (p*z) 0) :
    (q.m-q.s*q.l)*(q.f-q.t*q.n)*(a 0+x*a 1+y*(a 2+x*a 3)) =
      p*((q.m-x*q.l)*(q.f-y*q.n)*h +
      ((x-q.s)*(q.f-y*q.n)-(q.m-x*q.l)*(y-q.t))*z) := by
  rw [reopen,he]
  simp only [face,slab,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

end Frame
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 18000
namespace CubicFee
variable {K:Type} [Field K] {p h z r:(Polynomial K)[X]}

theorem proportional {A B:(Polynomial K)[X]} {δ α:(Polynomial K)} (hδ:δ≠0) (he:C δ*B=C α*A) (i j:ℕ) :
    A.coeff i * B.coeff j - B.coeff i * A.coeff j=0 := by
  have h (n:ℕ) : δ*B.coeff n=α*A.coeff n := by
    simpa only [coeff_C_mul] using congrArg (fun p:(Polynomial K)[X]=>p.coeff n) he
  apply mul_left_cancel₀ hδ
  rw [mul_sub,mul_left_comm δ,←mul_assoc δ, h i,h j]
  ring

theorem swivel {δ α β:(Polynomial K)} (hp:p.IsPrimitive) (hδ:δ≠0) (hw:p∣wr h z) (hn:wr h z≠0)
    (he:C δ*r=C α*h+C β*z)
    (hi:∃i j,(p*h).coeff i * (p*r).coeff j - (p*r).coeff i * (p*h).coeff j≠0) :
    p∣wr h r ∧ wr h r≠0 := by
  have hb:β≠0:=by
    intro hz
    rw [hz,map_zero,zero_mul,add_zero] at he
    obtain ⟨i,j,hij⟩:=hi
    exact hij (proportional (A:=p*h) (B:=p*r) hδ (α:=α) (by rw [mul_left_comm,he,mul_left_comm]) i j)
  have hm:C δ*wr h r=C β*wr h z:=by
    calc
      _ = wr h (C δ*r) := by
        rw [wr,wr,Polynomial.derivative_mul,derivative_C]
        ring
      _ = _ := by
        rw [he,wr,wr,map_add,Polynomial.derivative_mul,Polynomial.derivative_mul,
          derivative_C,derivative_C]
        ring
  have hv:p∣C δ*wr h r:=by rw [hm];exact dvd_mul_of_dvd_right hw _
  refine ⟨(prim_relConst hp hδ).dvd_of_dvd_mul_left hv,?_⟩
  intro hh
  rw [hh,mul_zero] at hm
  exact mul_ne_zero (C_ne_zero.mpr hb) hn hm.symm

end CubicFee
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0


open Pole Cramer.Flux CubicFee
variable {q:Frame (Frozen k)[X]} {p:k[X][X]} {h z:(Frozen k)[X][X]}


theorem Mobile.refocus (hq:Mobile q) (hp:(fixedPlane k p).IsPrimitive)
    (h₂:q.push B=face (fixedPlane k p*h) (fixedPlane k p*z) 0)
    (σ:Frozen k →+* Frozen k) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    ∃ δ α β:J,δ≠0 ∧ C δ * h.map (mapRingHom σ)=C α*h+C β*z := by
  let x:= q.s.map σ
  let y:= q.t.map σ
  have h₀:q.push B 0=fixedPlane k p*h:=by rw [h₂];rfl
  have he:=congrArg (Polynomial.map (mapRingHom σ)) h₀
  simp only [push,act,roll,flip,along,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
    flat,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,fixed_plane_map hσ] at he
  have hf:flat B 0+C x*flat B 1+C y*(flat B 2+C x*flat B 3)=fixedPlane k p*h.map (mapRingHom σ):=he
  refine ⟨(q.m-q.s*q.l)*(q.f-q.t*q.n),(q.m-x*q.l)*(q.f-y*q.n),
    (x-q.s)*(q.f-y*q.n)-(q.m-x*q.l)*(y-q.t),mul_ne_zero hq.left hq.right,?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  rw [mul_left_comm (fixedPlane k p),←hf]
  simp only [map_mul,map_sub]
  exact expose (q.along C) (flat B) (C x) (C y) h₂

theorem Mobile.gauge (hq:Mobile q) (hp:(fixedPlane k p).IsPrimitive)
    (h₂:q.push B=face (fixedPlane k p*h) (fixedPlane k p*z) 0)
    (hw:fixedPlane k p∣wr h z) (hn:wr h z≠0)
    (σ:Frozen k →+* Frozen k) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hi:Independent (fixedPlane k p*h) ((fixedPlane k p*h).map (mapRingHom σ))) :
    fixedPlane k p∣wr h (h.map (mapRingHom σ)) ∧ wr h (h.map (mapRingHom σ))≠0 := by
  obtain ⟨δ,α,β,hδ,he⟩:=hq.refocus hp h₂ σ hσ
  rw [Polynomial.map_mul,fixed_plane_map hσ] at hi
  exact swivel hp hδ hw hn he hi

end Frame
end Aster71.Plane.Cramer.Tensor.Segre
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Koala29.Contact.Syl

theorem face_shift (h₂:q.push B=face h z 0) (σ:Frozen k →+* Frozen k)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    ∃ α β:J,C q.st * h.map (mapRingHom σ)=C α*h+C β*z := by
  let x:= q.s.map σ
  let y:= q.t.map σ
  have h₀:q.push B 0=h:=by rw [h₂];rfl
  have he:=congrArg (Polynomial.map (mapRingHom σ)) h₀
  simp only [push,act,roll,flip,along,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
    flat,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,fixed_plane_map hσ] at he
  have hf:flat B 0+C x*flat B 1+C y*(flat B 2+C x*flat B 3)=h.map (mapRingHom σ):=he
  refine ⟨(q.m-x*q.l)*(q.f-y*q.n),
    (x-q.s)*(q.f-y*q.n)-(q.m-x*q.l)*(y-q.t),?_⟩
  rw [←hf]
  have hf':(q.along C).act (flat B)=face (1*h) (1*z) 0 := by
    rw [one_mul,one_mul]
    exact h₂
  have hb:=expose (q.along C) (flat B) (C x) (C y) hf'
  rw [one_mul] at hb
  simp only [st,dl,dr,map_mul,map_sub]
  exact hb

end Frame
end Aster71.Plane.Cramer.Tensor.Segre
end
