import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeWr
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.TwinJetJoin17
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadPadExtend
import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadRecastSource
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
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Koala29.Contact.Syl Cramer.Flux.Turning

theorem crown_end {E:Type} [Field E] (x y:E) {P:E[X][X]} {n:ℕ} (hp:P.natDegree≤n) :
    crown (moved x y P) n = (P.coeff n).eval x := by
  unfold crown
  rcases hp.eq_or_lt with hh|hh
  · subst n
    suffices ((moved x y P).leadingCoeff).coeff 0=P.leadingCoeff.eval x from by
      simpa only [leadingCoeff,moved_natDegree] using this
    rw [moved_def,leadingCoeff_taylor]
    have ht:Function.Injective ((taylorAlgHom x).toRingHom:E[X]→+*E[X]):=taylor_injective x
    rw [leadingCoeff_map_of_injective ht]
    exact taylor_coeff_zero x P.leadingCoeff
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [moved_natDegree] : (moved x y P).natDegree<n),
    coeff_eq_zero_of_natDegree_lt hh]
  simp

variable {n:ℕ} {x y:Frozen k}

theorem Report.station [CharP (Frozen k) 2130706433]
    (hr:Report q h z a m e) (hn:4≤n) (h5:n≤5)
    (hl:q.dl.eval x≠0) (hh:q.dr.eval x≠0) (hw:q.wrL.eval x≠0)
    (h₁:Double (moved x y h) (moved x y a) n)
    (h₂:Double (moved x y z) (moved x y m) n)
    (he:Koala29.Contact.Syl.ordinary (moved x y e) n)
    (hB:q.push B=face h z 0) (hd:h.natDegree=5) (hz:z.natDegree≤5)
    (hc:crown (moved x y h) n≠0) (ht:n=5 → (z.coeff 5).eval x≠0)
    (σ:Frozen k →+* Frozen k) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    (Polynomial.X-C x)^((n-1)*(n-1)+2)∣resultant h (h.map (mapRingHom σ)) 5 5 := by
  have γ:=hr.locate hn hl hh hw h₁ h₂ he
  have hp:(moved x y h).natDegree≤5:=by rw [moved_natDegree,hd]
  have hq:(moved x y z).natDegree≤5:=by rwa [moved_natDegree]
  have hs:=site_gain γ h5 hp hq hc (by rw [crown_end x y hz]; exact ht)
  have hh':=moved_resultant (R:=h) x y (P:=h.map (mapRingHom σ)) (natDegree_map_le.trans hd.le)
  rw [hd] at hh'
  rw [←xd_taylor,←hh']
  obtain ⟨α,β,hα⟩:=face_shift hB σ hσ
  have hδ:=(congrArg (moved x y)) hα
  simp only [map_mul,map_add,moved_cast] at hδ
  exact shift_res hp (by rw [taylor_coeff_zero,st,eval_mul];exact mul_ne_zero hl hh) hδ hs

end Frame
end
section
namespace Frame
open QuadTaylor.Singular.Fine.Arrow.Origin
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {q:Frame (Frozen k)[X]} {p:k[X][X]}

theorem corners_calc {R:Type} [CommRing R] (a b c d s t:R) :
    a+s*(b-a)+t*(c-a+s*(d-b-c+a)) =
    (1-s)*(1-t)*a+s*(1-t)*b+(1-s)*t*c+s*t*d := by ring

theorem at_corner (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (s t:Frozen k) :
    flat B 0+C (C s)*flat B 1+C (C t)*(flat B 2+C (C s)*flat B 3)=
    planeAt (Aster71.Plane.Cramer.incl k) s t B := by
  rw [span_plane (Aster71.Plane.Cramer.incl k) 0 0 s t h]
  simp only [sub_zero,zero_add,flat,plain,corners,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,fixedPlane,Polynomial.map_sub,Polynomial.map_add]
  change fixedPlane k (pane B 0 0)+C (C s)*
      (fixedPlane k (pane B 1 0)-fixedPlane k (pane B 0 0))+C (C t)*
      (fixedPlane k (pane B 0 1)-fixedPlane k (pane B 0 0)+C (C s)*
      (fixedPlane k (pane B 1 1)-fixedPlane k (pane B 1 0)-fixedPlane k (pane B 0 1)+
        fixedPlane k (pane B 0 0)))=_
  simp only [place_plane,map_one,map_zero,spanQuad,map_mul,map_sub]
  exact corners_calc (R:=J[X]) _ _ _ _ _ _

theorem push_base (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:q.s=C (atS k)) (ht:q.t=C (atT k)) :
    q.push B 0=polar k B := by
  simp only [push,act,roll,flip,along,hs,ht,Matrix.cons_val,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact at_corner h _ _

theorem raised_calc {R:Type} [CommRing R] (a b c d s t l m:R) :
    l*a+m*b+t*(l*c+m*d)=l*(a+s*b+t*(c+s*d))+(m-s*l)*
      ((a+(s+1)*b+t*(c+(s+1)*d))-(a+s*b+t*(c+s*d))) := by ring

theorem push_shift (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:q.s=C (atS k)) (ht:q.t=C (atT k)) :
    q.push B 1=C q.l*polar k B+C (q.m-q.s*q.l)*(polar k (nudge k B)-polar k B) := by
  have hh : polar k (nudge k B)=planeAt (Aster71.Plane.Cramer.incl k) (atS k+1) (atT k) B :=
    pane_s B (atS k) (atT k)
  rw [hh,←at_corner h]
  have hj : polar k B=planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) B := rfl
  rw [hj,←at_corner h]
  simp only [push,act,roll,flip,along,hs,ht,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_mul,map_sub,map_add,map_one]
  exact raised_calc (R:=J[X]) _ _ _ _ _ _ _ _

theorem slide_minus (B:Four k) : slide k (-1) B=nudge k B := by
  suffices slide k (-1)=nudge k from DFunLike.congr_fun this B
  refine MvPolynomial.ringHom_ext (fun a=>?_) (fun i=>?_)
  · simp [slide,nudge]
  fin_cases i <;>simp [slide,nudge]

private theorem factor_line {R:Type} [CommRing R] (a b c d e:R)
    (hb:a∣b) (hc:a∣c) : a∣d*b+e*(c-b) :=
  dvd_add (dvd_mul_of_dvd_right hb d) (dvd_mul_of_dvd_right (dvd_sub hc hb) e)

theorem push_factor (h:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:q.s=C (atS k)) (ht:q.t=C (atT k))
    (hp:fixedPlane k p∣polar k B) :
    fixedPlane k p∣q.push B 1 ∧ (q.push B 1).natDegree≤(polar k B).natDegree := by
  obtain ⟨σ,hσ,h₁⟩ := slide_lift (k:=k) (-1)
  have hx : fixedPlane k p∣polar k (nudge k B) := by
    have hw := map_dvd (mapRingHom σ) hp
    rw [fixed_plane_map hσ,h₁,slide_minus] at hw
    exact hw
  rw [push_shift h hs ht]
  constructor
  · exact factor_line (R:=J[X]) (fixedPlane k p) (polar k B) (polar k (nudge k B))
      (C q.l) (C (q.m-q.s*q.l)) hp hx
  apply natDegree_add_le_of_degree_le
  · exact natDegree_C_mul_le _ _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  rw [←slide_minus,←h₁]
  exact max_le natDegree_map_le le_rfl

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open Koala29.Contact.Syl Cramer.Flux.Turning
variable {n:ℕ} {x y:k} {W:Fin 4→Fin 4→k[X]}

def Deep (h z a m:J[X]) : Prop :=
  ∃ (σ:Frozen k →+* Frozen k) (f g:J), (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
    z=C f*h+C g*(h.map (mapRingHom σ)-h) ∧
    m=C f*a+C g*(a.map (mapRingHom σ)-a)

theorem Deep.shift (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:q.s=C (atS k)) (ht:q.t=C (atT k)) :
    Deep (polar k B) (q.push B 1) (polar k A) (q.push A 1) := by
  obtain ⟨σ,hσ,h₁⟩:=slide_lift (k:=k) (-1)
  refine ⟨σ,q.l,q.m-q.s*q.l,hσ,?_,?_⟩
  · rw [push_shift hb hs ht,h₁,slide_minus]
  rw [push_shift ha hs ht,h₁,slide_minus]

theorem Report.visit [CharP (Frozen k) 2130706433] [NeZero (2:k)]
    (hr:Report (arms W) h z a m e) (hn:4≤n) (h5:n≤5)
    (hV:Alive (k:=k) (arms W)) (hm:Mobile (arms W))
    (hw:(arms W).wrL.eval (Aster71.Plane.Cramer.incl k x)≠0)
    (h₀:Deep h z a m)
    (ha:Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) a) (n-1))
    (hh:Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) h) (n-1))
    (ho:0<n → Koala29.Contact.Syl.ordinary (C Polynomial.X*moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) a-
      Polynomial.X*moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) h) (n-1+2))
    (he:Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) e) n)
    (hB:(arms W).push B=face h z 0) (hd:h.natDegree=5) (hz:z.natDegree≤5)
    (hc:crown (moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) h) n≠0)
    (ht:n=5 → (z.coeff 5).eval (Aster71.Plane.Cramer.incl k x)≠0)
    (σ:Frozen k →+* Frozen k) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^((n-1)*(n-1)+2)∣resultant h (h.map (mapRingHom σ)) 5 5 := by
  obtain ⟨hl,hh'⟩:=hV.awake hm x hw
  have hc':=ho (by omega)
  rw [show n-1+2=n+1 by omega] at hc'
  apply hr.station hn h5 hl hh' hw (Double.of_gate (by omega) ha hh hc') _ he hB hd hz hc ht σ hσ
  obtain ⟨τ,f,g,hτ,hz',hm'⟩:=h₀
  rw [hz',hm']
  exact travel τ (hτ x) (hτ y) _ _ (by omega) ha hh hc'

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

open QuadTaylor.Singular.Fine.Arrow Cramer.Flux
variable {W:Fin 4→Fin 4→k[X]} {w N v:ℕ}

theorem low_arms (hb:∀r s,(W r s).natDegree≤w) :
    (arms W).l.natDegree≤w ∧ (arms W).dl.natDegree≤w ∧
      (arms W).wrL.natDegree≤2*w := by
  let T:=Cross.send (Cross.spreadMap k) W
  have hw:∀r s,(T r s).natDegree≤w:=fun r s=>natDegree_map_le.trans (hb r s)
  have hs:(arms W).s.natDegree=0:=natDegree_C _
  have ht:(arms W).t.natDegree=0:=natDegree_C _
  obtain ⟨h₁,h₂,_⟩:=Cross.spin_bounds T (arms W).s (arms W).t hw hs ht
  have hl:(arms W).l.natDegree≤w:=h₁
  have hm:(arms W).m.natDegree≤w:=h₂
  refine ⟨hl,(natDegree_sub_le ..).trans (max_le hm ((natDegree_mul_le ..).trans (by omega))),?_⟩
  have h₃:=natDegree_derivative_le (arms W).l
  have h₄:=natDegree_derivative_le (arms W).m
  apply (natDegree_sub_le ..).trans
  exact max_le ((natDegree_mul_le ..).trans (by omega)) ((natDegree_mul_le ..).trans (by omega))

theorem tilt_limit {E:Type} [Field E] (σ:E→+*E) (P:E[X][X]) (f g:E[X])
    (hf:f.natDegree≤w) (hg:g.natDegree≤w) (h:(P.coeff 5).natDegree≤v) :
    ((C f*P+C g*(P.map (mapRingHom σ)-P)).coeff 5).natDegree≤v+w := by
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_sub,coeff_map]
  have hm:((mapRingHom σ) (P.coeff 5)).natDegree≤v:=natDegree_map_le.trans h
  have hs:= (natDegree_sub_le ..).trans (max_le hm h)
  exact (natDegree_add_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega))
    ((natDegree_mul_le ..).trans (by omega)))

theorem apex (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hW:∀r s,(W r s).natDegree≤w)
    (hh:(polar k B).natDegree=5)
    (hw:Koala29.Contact.Syl.weighted (polar k B) N (5*N+v)) :
    (((arms W).push B 1).coeff 5).natDegree≤v+w := by
  obtain ⟨σ,hσ,h₁⟩:=slide_lift (k:=k) (-1)
  obtain ⟨hl,hd,_⟩:=low_arms hW
  have h₃:(arms W).s=C (atS k):=rfl
  have h₄:(arms W).t=C (atT k):=rfl
  rw [push_shift hb h₃ h₄,←slide_minus,←h₁]
  refine tilt_limit _ _ _ _ hl hd ?_
  have hn:(polar k B).coeff 5≠0 := by
    rw [←hh,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<(polar k B).natDegree))
  have :=hw _ hn
  omega

end Frame
end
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

theorem Mobile.know [CharP k 2130706433] [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B)
    (h₁:q.push A=face a m e) (h₂:q.push B=face h z 0)
    (hp:Pairing (flat B)) (hh:h.natDegree=5) (hz:z.natDegree≤5)
    (he:e≠0) (hV:¬Hidden q A B) :
    Alive (k:=k) q ∧ q.view (pderiv 0 B) 3=0 := by
  have hwr:=hq.solve_quint (p:=1) (h:=h) (z:=z) (B:=B) (by simpa only [one_mul] using h₂) hp hh hz
  have hsn:send k z≠0:=by
    intro h₀
    rw [h₀,map_zero,zero_mul,mul_zero,sub_zero] at hwr
    exact hwr rfl
  have hen:send k e≠0:=(map_ne_zero_iff (send k) (send_i (k:=k))).mpr he
  obtain ⟨α,β,γ,δ,hv⟩:=hq.swift
  obtain ⟨_,hu⟩:=((q.along ι).along C).seal_rows (C.comp (pin k)) Polynomial.X ha hb ht
  simp only [←view_eq,view_face h₁,view_face h₂,map_zero] at hu
  have hg:=view_face_y h₁
  have hs:=view_face_y h₂
  simp only [map_zero] at hs
  obtain ⟨hr₀,hr₁,hr₂,hr₃⟩:=hv.rates B
  have d0 : dx (0:J[X])=0 := by simp [dx,wheel]
  have dN (u:J[X]) : dx (0-u)=0-dx u := by simp [dx,wheel]
  simp only [view_face h₂,h₂,face,slab,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_zero,d0,dN,mul_zero,add_zero] at hr₀ hr₁ hr₂ hr₃
  obtain ⟨hαγ,hrr⟩:=shared hen hwr hsn hg hs hr₃ hu
  subst γ
  have hα:α≠0:=by
    intro h
    subst α
    exact hV (hv.hidden (by rw [view_face h₁];rfl) (by rw [view_face h₂];rfl))
  exact ⟨⟨α,β,δ,hv,hα⟩,hrr⟩

end Frame
end
section
set_option maxHeartbeats 380000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole Wake
variable {q:Frame (Frozen k)[X]} {a m e h z:(Frozen k)[X][X]}

theorem Mobile.enter [CharP k 2130706433] [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B)
    (h₁:q.push A=face a m e) (h₂:q.push B=face h z 0)
    (hp:Pairing (flat B)) (hh:h.natDegree=5) (hz:z.natDegree≤5)
    (he:e≠0) (hV:¬Hidden q A B) :
    q.Alive ∧ q.push (pderiv 0 B) 3=0 ∧ Report q h z a m e := by
  have hrr':=hq.know ha hb ht h₁ h₂ hp hh hz he hV
  obtain ⟨⟨α,β,δ,hv,hα⟩,hrr⟩:=hrr'
  refine ⟨⟨_,_,_,hv,hα⟩,send_i (k:=k) (by rw [map_zero];exact hrr),?_⟩
  have hwr:=hq.solve_quint (p:=1) (h:=h) (z:=z) (B:=B) (by simpa only [one_mul] using h₂) hp hh hz
  have hsn:send k z≠0:=by
    intro h₀
    simp [h₀] at hwr
  have hen:send k e≠0:=(map_ne_zero_iff (send k) (send_i (k:=k))).mpr he
  obtain ⟨h₀,hu⟩:=((q.along ι).along C).seal_rows (C.comp (pin k)) Polynomial.X ha hb ht
  simp only [←view_eq,view_face h₁,view_face h₂,map_zero] at h₀ hu
  have hg:=view_face_y h₁
  have hs:=view_face_y h₂
  simp only [map_zero] at hs
  obtain ⟨hr₀,hr₁,hr₂,hr₃⟩:=hv.rates B
  have d0 : dx (0:J[X])=0 := by simp [dx,wheel]
  have dN (u:J[X]) : dx (0-u)=0-dx u := by simp [dx,wheel]
  simp only [view_face h₂,h₂,face,slab,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_zero,d0,dN,mul_zero,add_zero] at hr₀ hr₁ hr₂ hr₃
  obtain ⟨hf₀,hf₁,hf₂,hf₃⟩:=hv.rates A
  have dsub (u v:J[X]):dx (u-v)=dx u-dx v:=by simp [dx,wheel]
  simp only [view_face h₁,h₁,face,slab,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_zero,d0,dsub,mul_zero,add_zero] at hf₀ hf₁ hf₂ hf₃
  obtain ⟨_,_,hl,hr,hc⟩:=hv.scale
  have h₄ : q.view (pderiv 0 B) 3=0:=hrr
  have hu':=emit hen hwr hsn hα hl hr hc hf₀ hf₁ hf₂ hf₃ hr₀ hr₁ hr₂ hrr hg hs h₀
  unfold Report
  apply send_i (k:=k)
  refine (echo_map (R:=J[X]) (S:=(Polynomial K)) (send k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [map_zero]
  have hsym (P:J[X]) : send k (derivative P)=(send k P).derivative :=
    by simp [send,derivative_map]
  simp only [hsym]
  exact hu'

end Frame
end
end
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
variable {K k R:Type} [Field K] [Field k] [CommRing R]
local notation "Fk" => RatFunc k
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
def area (a b c d:Row R) :=
  cr a b c 0*d 0 - cr a b c 1*d 1 + cr a b c 2*d 2 - cr a b c 3*d 3

theorem area_map {T:Type} [CommRing T] (f:R→+*T) (a b c d:Row R) :
    f (area a b c d)=area (fun i=>f (a i)) (fun i=>f (b i)) (fun i=>f (c i)) (fun i=>f (d i)) := by
  simp [area,cr,minor]

theorem at_frame {a b c d:Row K} {s t:K}
    (ha:dot a s t=0) (hb:dot b s t=0) (hc:dot c s t=0)
    (hd:dot d s t≠0) (he:area a b c d=0) (i:Fin 4) : cr a b c i=0 := by
  have h (a:Row K) (ha:dot a s t=0) : a 0= -(a 1*s+a 2*t+a 3*(s*t)) := by
    unfold dot at ha
    rw [add_assoc,add_assoc] at ha
    rw [add_assoc]
    exact eq_neg_of_add_eq_zero_left ha
  have h₁ : cr a b c 1 = -s*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  have h₂ : cr a b c 2 = t*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  have h₃ : cr a b c 3 = -s*t*cr a b c 0 := by
    simp [cr,minor,h a ha,h b hb,h c hc]
    ring
  have hv : cr a b c 0=0 := by
    apply (mul_eq_zero.mp (show cr a b c 0*dot d s t=0 from ?_)).resolve_right hd
    rw [area,h₁,h₂,h₃] at he
    unfold dot
    linear_combination he
  fin_cases i
  · exact hv
  · change cr a b c 1=0;rw [h₁,hv,mul_zero]
  · change cr a b c 2=0;rw [h₂,hv,mul_zero]
  change cr a b c 3=0;rw [h₃,hv,mul_zero]

theorem at_two {a b d:Row K} {s t:K}
    (ha:dot a s t=0) (hb:dot b s t=0) (hd:dot d s t≠0)
    (hc:∀i,cr a b d i=0) (i j:Fin 4) : a i*b j-a j*b i=0 := by
  have hm (r:Fin 4) : minor a b d i j r=0 := by
    have h₀ : minor a b d 1 2 3=0 := hc 0
    have h₁ : minor a b d 0 2 3=0 := hc 1
    have h₂ : minor a b d 0 1 3=0 := hc 2
    have h₃ : minor a b d 0 1 2=0 := hc 3
    fin_cases i <;> fin_cases j <;> fin_cases r
    · change minor a b d 0 0 0=0
      unfold minor;ring
    · change minor a b d 0 0 1=0
      unfold minor;ring
    · change minor a b d 0 0 2=0
      unfold minor;ring
    · change minor a b d 0 0 3=0
      unfold minor;ring
    · change minor a b d 0 1 0=0
      unfold minor;ring
    · change minor a b d 0 1 1=0
      unfold minor;ring
    · change minor a b d 0 1 2=0
      exact h₃
    · change minor a b d 0 1 3=0
      exact h₂
    · change minor a b d 0 2 0=0
      unfold minor;ring
    · change minor a b d 0 2 1=0
      unfold minor at h₃ ⊢; linear_combination -h₃
    · change minor a b d 0 2 2=0
      unfold minor;ring
    · change minor a b d 0 2 3=0
      exact h₁
    · change minor a b d 0 3 0=0
      unfold minor;ring
    · change minor a b d 0 3 1=0
      unfold minor at h₂ ⊢; linear_combination -h₂
    · change minor a b d 0 3 2=0
      unfold minor at h₁ ⊢; linear_combination -h₁
    · change minor a b d 0 3 3=0
      unfold minor;ring
    · change minor a b d 1 0 0=0
      unfold minor;ring
    · change minor a b d 1 0 1=0
      unfold minor;ring
    · change minor a b d 1 0 2=0
      unfold minor at h₃ ⊢; linear_combination -h₃
    · change minor a b d 1 0 3=0
      unfold minor at h₂ ⊢; linear_combination -h₂
    · change minor a b d 1 1 0=0
      unfold minor;ring
    · change minor a b d 1 1 1=0
      unfold minor;ring
    · change minor a b d 1 1 2=0
      unfold minor;ring
    · change minor a b d 1 1 3=0
      unfold minor;ring
    · change minor a b d 1 2 0=0
      unfold minor at h₃ ⊢; linear_combination h₃
    · change minor a b d 1 2 1=0
      unfold minor;ring
    · change minor a b d 1 2 2=0
      unfold minor;ring
    · change minor a b d 1 2 3=0
      exact h₀
    · change minor a b d 1 3 0=0
      unfold minor at h₂ ⊢; linear_combination h₂
    · change minor a b d 1 3 1=0
      unfold minor;ring
    · change minor a b d 1 3 2=0
      unfold minor at h₀ ⊢; linear_combination -h₀
    · change minor a b d 1 3 3=0
      unfold minor;ring
    · change minor a b d 2 0 0=0
      unfold minor;ring
    · change minor a b d 2 0 1=0
      unfold minor at h₃ ⊢; linear_combination h₃
    · change minor a b d 2 0 2=0
      unfold minor;ring
    · change minor a b d 2 0 3=0
      unfold minor at h₁ ⊢; linear_combination -h₁
    · change minor a b d 2 1 0=0
      unfold minor at h₃ ⊢; linear_combination -h₃
    · change minor a b d 2 1 1=0
      unfold minor;ring
    · change minor a b d 2 1 2=0
      unfold minor;ring
    · change minor a b d 2 1 3=0
      unfold minor at h₀ ⊢; linear_combination -h₀
    · change minor a b d 2 2 0=0
      unfold minor;ring
    · change minor a b d 2 2 1=0
      unfold minor;ring
    · change minor a b d 2 2 2=0
      unfold minor;ring
    · change minor a b d 2 2 3=0
      unfold minor;ring
    · change minor a b d 2 3 0=0
      unfold minor at h₁ ⊢; linear_combination h₁
    · change minor a b d 2 3 1=0
      unfold minor at h₀ ⊢; linear_combination h₀
    · change minor a b d 2 3 2=0
      unfold minor;ring
    · change minor a b d 2 3 3=0
      unfold minor;ring
    · change minor a b d 3 0 0=0
      unfold minor;ring
    · change minor a b d 3 0 1=0
      unfold minor at h₂ ⊢; linear_combination h₂
    · change minor a b d 3 0 2=0
      unfold minor at h₁ ⊢; linear_combination h₁
    · change minor a b d 3 0 3=0
      unfold minor;ring
    · change minor a b d 3 1 0=0
      unfold minor at h₂ ⊢; linear_combination -h₂
    · change minor a b d 3 1 1=0
      unfold minor;ring
    · change minor a b d 3 1 2=0
      unfold minor at h₀ ⊢; linear_combination h₀
    · change minor a b d 3 1 3=0
      unfold minor;ring
    · change minor a b d 3 2 0=0
      unfold minor at h₁ ⊢; linear_combination -h₁
    · change minor a b d 3 2 1=0
      unfold minor at h₀ ⊢; linear_combination -h₀
    · change minor a b d 3 2 2=0
      unfold minor;ring
    · change minor a b d 3 2 3=0
      unfold minor;ring
    · change minor a b d 3 3 0=0
      unfold minor;ring
    · change minor a b d 3 3 1=0
      unfold minor;ring
    · change minor a b d 3 3 2=0
      unfold minor;ring
    · change minor a b d 3 3 3=0
      unfold minor;ring
  have he : (a i*b j-a j*b i)*dot d s t=0 := by
    have h₀:=hm 0
    have h₁:=hm 1
    have h₂:=hm 2
    have h₃:=hm 3
    simp only [minor,dot] at *
    linear_combination h₀+s*h₁+t*h₂+s*t*h₃-(b i*d j-b j*d i)*ha-(a j*d i-a i*d j)*hb
  exact (mul_eq_zero.mp he).resolve_right hd

end
section
variable {a b c j d:Row (Plane k)} {D P Q:Plane k} {s t:K} {ρ:Plane k→+*K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
theorem area_zero (htop:degreeOf 3 D=2)
    (hρ:∀J:Plane k,ρ J=0 → D∣J) (h:ρ P=0) (hp:degreeOf 3 P≤1) : P=0 := by
  by_contra hn
  obtain ⟨z,hz⟩:=hρ _ h
  rw [hz] at hn hp
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),htop] at hp
  omega

theorem peel_right {i:Fin 4} (hp:degreeOf i P=0)
    (he:P-Q*«X» i=0) : Q=0 := by
  by_contra hq
  have hu : («X» i:Plane k)≠0 := X_ne_zero _
  rw [sub_eq_zero.mp he,degreeOf_mul_eq hq hu,degreeOf_X_self] at hp
  omega

theorem area_three (htop:degreeOf 3 D=2)
    (hρ:∀J:Plane k,ρ J=0 → D∣J)
    (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hd:Cold d)
    (h:∀i, ρ (cr a (second b d («X» 2)) (third c j d («X» 2) («X» 3)) i)=0) (i:Fin 4) :
    cr a (second b d («X» 2)) d i=0 := by
  have hp := (lead_piece ha hb hc hj hd i).1.degree.2
  have he := area_zero htop hρ (h i) (by omega)
  rw [cr_expand, ←add_sub_assoc] at he
  have hz : cr a b d i=0 := by
    apply peel_right _ he
    have h₀ : Bound 0 (0:Plane k) := by simpa using Bound.C (K:=k) 0
    have hx : Bound 1 («X» 2:Plane k) := Bound.X 2
    have h₁ := (h₀.sub (cr_cold ha hd hj i)).degree.2
    have h₃ : degreeOf 3 ((«X» 2:Plane k)^2) = 0 := by
      rw [pow_two]
      have h₄ : degreeOf 3 («X» 2:Plane k)=0 := degreeOf_X_of_ne Dp
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by omega))
    have h₂ := ((cr_cold ha hb hc i).mono (by decide : 0≤1) |>.add
      (((cr_cold ha hb hj i).sub (cr_cold ha hd hc i)).mul hx)).degree.2
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans (by omega)) (by omega)))
  suffices cr a (second b d («X» 2)) d i=cr a b d i by rw [this,hz]
  fin_cases i <;> simp [cr,minor,second] <;> ring

theorem area_two (htop:degreeOf 3 D=2)
    (hρ:∀J:Plane k,ρ J=0 → D∣J) (ha:Cold a) (hb:Cold b) (hd:Cold d)
    (i j:Fin 4)
    (h:ρ (a i*second b d («X» 2) j-a j*second b d («X» 2) i)=0) :
    a i*d j-a j*d i=0 := by
  let Q:=a i*d j-a j*d i
  let P:=a i*b j-a j*b i
  have hp:Bound 0 P := ((ha i).mul (hb j)).sub ((ha j).mul (hb i))
  have hq:Bound 0 Q := ((ha i).mul (hd j)).sub ((ha j).mul (hd i))
  have hx : Bound 1 («X» 2:Plane k) := Bound.X 2
  have hu:=((hp.mono (by decide : 0≤1)).sub (hq.mul hx)).degree.2
  have he:ρ (P-Q*«X» 2)=0 := by
    rw [←h]
    congr 1
    unfold P Q second
    ring
  have hv:degreeOf 3 (P-Q*«X» 2)≤1 := by omega
  exact peel_right (Nat.eq_zero_of_le_zero hp.degree.1) (area_zero htop hρ he hv)

end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
theorem cancel_row {k K:Type} [Field k] [Field K] {D:Plane k} {s t:K} {ρ:Plane k→+*K}
    {a b c j d:Row (Plane k)}
    (htop:degreeOf 3 D=2) (hρ:∀J:Plane k,ρ J=0 → D∣J)
    (ha:Cold a) (hb:Cold b) (hc:Cold c) (hj:Cold j) (hd:Cold d)
    (he:area a (second b d («X» 2)) (third c j d («X» 2) («X» 3)) d=0)
    (h₁:dot (fun i=>ρ (a i)) s t=0)
    (h₂:dot (fun i=>ρ (second b d («X» 2) i)) s t=0)
    (h₃:dot (fun i=>ρ (third c j d («X» 2) («X» 3) i)) s t=0)
    (hu:dot (fun i=>ρ (d i)) s t≠0) (i:Fin 4) : a i=0 := by
  have he':=congrArg ρ he
  rw [area_map,map_zero] at he'
  have hm (i:Fin 4) : ρ (cr a (second b d («X» 2)) (third c j d («X» 2) («X» 3)) i)=0 := by
    have hx := at_frame h₁ h₂ h₃ hu he' i
    fin_cases i <;>simpa [cr,minor] using hx
  have hm' := area_three htop hρ ha hb hc hj hd hm
  have hn (i:Fin 4) :
      cr (fun r=>ρ (a r)) (fun r=>ρ (second b d («X» 2) r)) (fun r=>ρ (d r)) i=0 := by
    have hh := congrArg ρ (hm' i)
    fin_cases i <;>simpa [cr,minor] using hh
  have hw (r:Fin 4) : a i*d r-a r*d i=0 := by
    apply area_two htop hρ ha hb hd
    rw [map_sub,map_mul,map_mul]
    exact at_two h₁ h₂ hu hn i r
  have hx (r:Fin 4) : ρ (a i)*ρ (d r)-ρ (a r)*ρ (d i)=0 := by
    rw [←map_mul,←map_mul,←map_sub,hw,map_zero]
  apply area_zero htop hρ _ (by have h:=(ha i).degree.2;omega)
  have hq : ρ (a i)*dot (fun z=>ρ (d z)) s t=0 := by
    unfold dot at h₁ ⊢
    linear_combination hx 0+s*hx 1+t*hx 2+s*t*hx 3+ρ (d i)*h₁
  exact (mul_eq_zero.mp hq).resolve_right hu

private theorem pin_first (A:Four k) (s t:k) : degreeOf 1 (pinned s t A)≤0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [pinned]
  | add F G h h' => rw [map_add];exact (degreeOf_add_le ..).trans (max_le h h')
  | mul_X F i h =>
    rw [map_mul]
    apply (degreeOf_mul_le ..).trans
    have ht : degreeOf 1 (pinned s t («X» i))=0 := by
      fin_cases i <;> simp [pinned,degreeOf_X]
    omega

theorem line_first (A:Four k) (i:Fin 4) : degreeOf 1 (line A i)=0 := by
  have sub {P Q:Plane Fk} (hp:degreeOf 1 P≤0) (hq:degreeOf 1 Q≤0) :
      degreeOf 1 (P-Q)≤0 := by
    rw [sub_eq_add_neg]
    exact (degreeOf_add_le ..).trans (max_le hp (by rw [degreeOf_neg];exact hq))
  apply Nat.eq_zero_of_le_zero
  fin_cases i
  · exact pin_first A 0 0
  · exact sub (pin_first A 1 0) (pin_first A 0 0)
  · exact sub (pin_first A 0 1) (pin_first A 0 0)
  exact (degreeOf_add_le ..).trans (max_le
    (sub (sub (pin_first A 1 1) (pin_first A 1 0)) (pin_first A 0 1)) (pin_first A 0 0))

end
section
variable {A B:Four k} {v w u x y s t:K}
local notation "d" => MvPolynomial.pderiv
variable {ρ:Plane (RatFunc k)→+*K} {ι:k→+*K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
theorem segre_points (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hι:∀a,ρ (C (RatFunc.C a))=ι a) (hx:ρ (C RatFunc.X)=x)
    (hy:ρ («X» 0)=y) (hv:ρ («X» 1)=v) (hw:ρ («X» 2)=w) (hu:ρ («X» 3)=u)
    (h:let e:=eval₂Hom ι ![x,y,s,t]
       e B≠0 ∧ e A=e B*v ∧ e (gust A B)=e B^3*w ∧ e (gale A B)=e B^5*u) :
    atPoint ρ s t (line B)≠0 ∧
    atPoint ρ s t (speed A B)=0 ∧
    atPoint ρ s t (second (drag A B) (line B) («X» 2))=0 ∧
    atPoint ρ s t (third (lift A B) (jerk A B) (line B) («X» 2) («X» 3))=0 := by
  obtain ⟨hb,h₀,h₁,h₂⟩ := h
  have hL {F:Four k} (hf:Aster71.Plane.QuadTaylor.Euler.Simple.narrow F) :
      atPoint ρ s t (line F) = eval₂Hom ι ![x,y,s,t] F := line_apply hι hx hy s t hf
  refine ⟨by rw [hL hB];exact hb,?_,?_,?_⟩
  · change atPoint ρ s t (speed A B)=0
    unfold speed
    rw [at_sub,hv,hL hA,hL hB,h₀]
    ring
  · change atPoint ρ s t (second (drag A B) (line B) («X» 2))=0
    rw [at_second,hw,hL hB]
    unfold drag
    rw [at_sub,hv,tangent_apply hι hx hy hv s t hA,tangent_apply hι hx hy hv s t hB,
      gust_apply hb h₀ h₁]
    ring
  change atPoint ρ s t (third (lift A B) (jerk A B) (line B) («X» 2) («X» 3))=0
  rw [at_third,hw,hu,hL hB]
  unfold lift jerk
  rw [at_sub,at_sub,at_sub,hv,map_ofNat,accel_apply hι hx hy hv s t hA,accel_apply hι hx hy hv s t hB,
    hL (narrow_grad hA _),hL (narrow_grad hB _),tangent_apply hι hx hy hv s t hB]
  linear_combination gale_apply hb h₀ h₁ h₂


theorem area_ne (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B) :
    area (speed A B) (second (drag A B) (line B) («X» 2))
      (third (lift A B) (jerk A B) (line B) («X» 2) («X» 3)) (line B)≠0 := by
  obtain ⟨D,hD,K,inst,ι,ψ,x,y,s,t,v,w,u,hψ,h₀,h₁,_⟩ := hs
  have hι (a:k) : ψ (RatFunc.C a)=ι a := by
    have hh := DFunLike.congr_fun hψ (Polynomial.C a)
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_C,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] using hh
  have hx : ψ RatFunc.X=x := by
    have hh := DFunLike.congr_fun hψ Polynomial.X
    simpa only [RingHom.comp_apply,RatFunc.algebraMap_X,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] using hh
  obtain ⟨hu,ha',hb',hc'⟩ := segre_points (ρ:=eval₂Hom ψ ![y,v,w,u]) (ι:=ι) (x:=x) (s:=s) (t:=t)
    (y:=y) (v:=v) (w:=w) (u:=u) ha hb (fun a=>by simp [hι]) (by simp [hx])
    (by simp) (by simp) (by simp) (by simp) h₀
  intro he
  have hM := cancel_row (s:=s) (t:=t) hD.top h₁ (Cold.speed A B) (Cold.drag A B)
    (Cold.lift A B) (Cold.jerk A B) (line_cold B) he ha' hb' hc' hu
  have hz (i:Fin 4) : line B i=0 := by
    apply peel_right (line_first A i)
    rw [mul_comm]
    exact hM i
  apply hu
  simp [atPoint,dot,hz]

end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
section
def annihilatesRow (v a:Row R) := (∑i,a i*v i)=0
variable {a b c d v: Row R}

theorem annihilatesRow.plus (ha:annihilatesRow v a) (hb:annihilatesRow v b) : annihilatesRow v (fun i=>a i+b i) := by
  unfold annihilatesRow at *
  simp only [add_mul,sum_add_distrib,ha,hb,add_zero]
theorem annihilatesRow.minus (ha:annihilatesRow v a) (hb:annihilatesRow v b) : annihilatesRow v (fun i=>a i-b i) := by
  unfold annihilatesRow at *
  simp only [sub_mul,sum_sub_distrib,ha,hb,sub_zero]
theorem annihilatesRow.left (ha:annihilatesRow v a) (r:R) : annihilatesRow v (fun i=>r*a i) := by
  unfold annihilatesRow at *
  simp only [mul_assoc,←mul_sum,ha,mul_zero]
theorem annihilatesRow.right (ha:annihilatesRow v a) (r:R) : annihilatesRow v (fun i=>a i*r) := by
  simpa only [mul_comm r] using ha.left r

theorem annihilatesRow.null (ha:annihilatesRow v a) (hb:annihilatesRow v b) (hc:annihilatesRow v c) (hd:annihilatesRow v d) (i:Fin 4) :
    area a b c d*v i=0 := by
  have hh : (if i=0 ∨ i=2 then 1 else -1:R)*
      (cr a b c i*(∑l,d l*v l)-cr d b c i*(∑l,a l*v l)+cr d a c i*(∑l,b l*v l)-
        cr d a b i*(∑l,c l*v l))=area a b c d*v i := by
    fin_cases i <;>simp [area,cr,minor,Fin.sum_univ_four] <;> ring
  unfold annihilatesRow at *
  rw [←hh,ha,hb,hc,hd]
  ring

theorem common_area [IsDomain R] (hv:v≠0)
    (ha:annihilatesRow v a) (hb:annihilatesRow v b) (hc:annihilatesRow v c) (hd:annihilatesRow v d) : area a b c d=0 := by
  by_contra hn
  apply hv
  funext i
  exact (mul_eq_zero.mp (ha.null hb hc hd i)).resolve_left hn

end
section
theorem gate_variable (A:Four k) (φ:Fk→+*K) (x:R)
    (ι:K→+*R) (p:R→+*Plane K) (hx:p x=«X» 0) (hi:∀r,p (ι r)=C r) (i:Fin 4) :
    p (slit (ι.comp φ) x A i) = MvPolynomial.map φ (line A i) := by
  let q:= atV (ι.comp φ) x 0
  have h (s t:k) :
      p (q (pinned s t A)) = MvPolynomial.map φ (pinned s t A) := by
    suffices p.comp (q.comp (pinned s t))=(MvPolynomial.map φ).comp (pinned s t)
      from DFunLike.congr_fun this A
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [q,pinned,atV,hi]
    intro j
    fin_cases j <;>simp [q,pinned,atV,hi,hx]
  change p (q (line A i))=_
  fin_cases i <;> simp [line,h]

def bank (v:Fin 4→K) : Row (Plane K) := fun i=>C (v i)
def port (φ:Fk→+*K) (a:Row (Plane Fk)) : Row (Plane K) := fun i=>MvPolynomial.map φ (a i)

variable {v:Fin 4→K} {A:Four k} {φ:RatFunc k→+*K}


theorem on_variable {x:R} {ι:K→+*R} (p:R→+*Plane K) (hx:p x=«X» 0) (hi:∀r,p (ι r)=C r)
    (h:(∑l,slit (ι.comp φ) x A l*ι (v l))=0) : annihilatesRow (bank v) (port φ (line A)) := by
  have hh:=congrArg p h
  simp only [map_sum,map_mul,map_zero,gate_variable _ _ _ _ _ hx hi,hi] at hh
  exact hh


end
section
theorem no_common_over {k K : Type} [Field k] [Field K] [CharP k 2130706433]
    {A B : Four k} (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B)
    (φ:RatFunc k →+* K) (v : Fin 4→K) (hv : v≠0)
    {R:Type} [CommRing R] (ι:K→+*R) (x:R) (p:R→+*Plane K)
    (hx:p x=«X» 0) (hi:∀r,p (ι r)=C r)
    (h : ∀ F:Four k, F=A ∨ F=B →
      (∀ i j:Fin 4, i.val≤1 → j.val≤1 →
        (∑ l, slit (ι.comp φ) x (pderiv i (pderiv j F)) l * ι (v l))=0) ∧
      (∀ i:Fin 4, i.val≤1 →
        (∑ l, slit (ι.comp φ) x (pderiv i F) l * ι (v l))=0) ∧
      (∑ l, slit (ι.comp φ) x F l * ι (v l))=0) : False := by
  have hz : bank v≠0 := by
    intro he
    apply hv
    funext i
    exact MvPolynomial.C_injective (R:=K) (σ:=Fin 4)
      (by simpa [bank] using congrFun he i)
  have hA := h _ (.inl rfl)
  have hB := h _ (.inr rfl)
  have h₀ (F:Four k) (he:F=A ∨ F=B) : annihilatesRow (bank v) (port φ (tangent F)) := by
    have h' := (h F he).2.1
    unfold port
    simpa only [tangent,port,map_add,map_mul,map_X] using
      (on_variable p hx hi (h' 0 Dp)).plus ((on_variable p hx hi (h' 1 Dp)).left («X» 1))
  have h₁ (F:Four k) (he:F=A ∨ F=B) : annihilatesRow (bank v) (port φ (accel F)) := by
    have h' := (h F he).1
    have ht (i:Fin 4) (hi':i.val≤1) : annihilatesRow (bank v) (port φ (tangent (pderiv i F))) := by
      unfold port
      simpa only [tangent,port,map_add,map_mul,map_X] using
        (on_variable p hx hi (h' 0 i Dp hi')).plus ((on_variable p hx hi (h' 1 i Dp hi')).left («X» 1))
    unfold port
    simpa only [accel,port,map_add,map_mul,map_X] using
      (ht 0 Dp).plus ((ht 1 Dp).left («X» 1))
  have h₂ : annihilatesRow (bank v) (port φ (speed A B)) := by
    unfold port
    simpa only [speed,port,map_sub,map_mul,map_X] using
      (on_variable p hx hi hA.2.2).minus ((on_variable p hx hi hB.2.2).left («X» 1))
  have h₃ : annihilatesRow (bank v) (port φ (drag A B)) := by
    unfold port
    simpa only [drag,port,map_sub,map_mul,map_X] using
      (h₀ A (.inl rfl)).minus ((h₀ B (.inr rfl)).left («X» 1))
  have h₄ : annihilatesRow (bank v) (port φ (lift A B)) := by
    unfold port
    simpa only [lift,port,map_sub,map_mul,map_X] using
      (h₁ A (.inl rfl)).minus ((h₁ B (.inr rfl)).left («X» 1))
  have h₅ : annihilatesRow (bank v) (port φ (jerk A B)) := by
    unfold port
    simpa only [jerk,port,map_sub,map_mul,map_X,map_ofNat] using
      ((on_variable p hx hi (hA.2.1 1 Dp)).minus ((on_variable p hx hi (hB.2.1 1 Dp)).left («X» 1))).minus
        ((h₀ B (.inr rfl)).left 2)
  apply area_ne ha hb hs
  apply MvPolynomial.map_injective φ φ.injective
  rw [area_map,map_zero]
  apply common_area hz h₂ _ _ (on_variable p hx hi hB.2.2)
  · simpa only [second,port,map_sub,map_mul,map_X] using
      h₃.minus ((on_variable p hx hi hB.2.2).right («X» 2))
  simpa only [third,port,map_sub,map_add,map_mul,map_X] using
    (h₄.plus (h₅.right («X» 2))).minus ((on_variable p hx hi hB.2.2).right («X» 3))

theorem no_common {k K : Type} [Field k] [Field K] [CharP k 2130706433]
    {A B : Four k} (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hs:Coal.Seal A B)
    (φ:RatFunc k →+* K) (v : Fin 4→K) (hv : v≠0)
    (h : ∀ F:Four k, F=A ∨ F=B →
      (∀ i j:Fin 4, i.val≤1 → j.val≤1 →
        (∑ l, slit (Polynomial.C.comp φ) Polynomial.X (pderiv i (pderiv j F)) l * Polynomial.C (v l))=0) ∧
      (∀ i:Fin 4, i.val≤1 →
        (∑ l, slit (Polynomial.C.comp φ) Polynomial.X (pderiv i F) l * Polynomial.C (v l))=0) ∧
      (∑ l, slit (Polynomial.C.comp φ) Polynomial.X F l * Polynomial.C (v l))=0) : False := by
  exact no_common_over ha hb hs φ v hv Polynomial.C Polynomial.X
    (Polynomial.eval₂RingHom C («X» 0)) (by simp) (fun r=>by simp) h

end
end
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {q:Frame (Frozen k)[X]}
theorem Mobile.stop [CharP k 2130706433]
    (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (hv:Hidden q A B) : False :=
  no_common hA hB hSeal (pin k) (q.along ι).vector (vector_ne hq.left' hq.right') hv
end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {p:(Frozen k)[X][X]}
theorem solid_irr (hp:p.IsPrimitive) (hd:3≤p.natDegree)
    (h : ∀ f g:J[X],p=f*g → 1≤f.natDegree → f.natDegree≤g.natDegree → False) :
    Irreducible p := by
  constructor
  · intro hu
    have hv := natDegree_eq_zero_of_isUnit hu
    omega
  intro a b he
  by_cases ha:a.natDegree=0
  · left
    rw [eq_C_of_natDegree_eq_zero ha] at he ⊢
    exact isUnit_C.mpr (hp _ (by rw [he];exact dvd_mul_right ..))
  by_cases hb:b.natDegree=0
  · right
    rw [eq_C_of_natDegree_eq_zero hb] at he ⊢
    exact isUnit_C.mpr (hp _ (by rw [he];exact dvd_mul_left ..))
  rcases le_total a.natDegree b.natDegree with hh|hh
  · exact (h a b he (by omega) hh).elim
  exact (h b a (he.trans (_root_.mul_comm a b)) (by omega) hh).elim

end Frame
end
end
section
open QuadTaylor.Singular.Fine.Arrow.Cross Cramer.Flux
section
set_option maxHeartbeats 170000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

open Pole

private theorem one_row {S:Type} [CommRing S] (q:Frame S) (a:Row S[X]) (i:ℕ) :
    (((q.along C).act a 1).coeff i+((q.along C).act a 2).coeff i=
      ray (fun j=>(a j).coeff i) q.l q.m 1 q.t+ray (fun j=>(a j).coeff i) 1 q.s q.n q.f) ∧
    ((q.along C).act a 3).coeff i=ray (fun j=>(a j).coeff i) q.l q.m q.n q.f := by
  simp [act,roll,flip,along,ray,coeff_C_mul]
  constructor <;> ring

theorem push_mixed (q:Frame J) (F:Four k) (i:ℕ) :
    ((q.push F 1).coeff i+(q.push F 2).coeff i=
      ray (spreadMap k ∘ Flux.panel F i) q.l q.m 1 q.t+
      ray (spreadMap k ∘ Flux.panel F i) 1 q.s q.n q.f) ∧
    (q.push F 3).coeff i=ray (spreadMap k ∘ Flux.panel F i) q.l q.m q.n q.f := by
  have H := one_row q (flat F) i
  have h₀ : (fun j=>(flat F j).coeff i)=spreadMap k ∘ Flux.panel F i :=
    funext (panel_flat F i)
  rw [h₀] at H
  exact H

private theorem step_row (q:Frame J) (F:Four k) (hs:q.s=atom k 0) (ht:q.t=atom k 1) :
    q.push F 1+q.push F 2=Flux.step F q.l q.m q.n q.f := by
  apply Polynomial.ext
  intro i
  have h := (push_mixed q F i).1
  rw [hs,ht] at h
  simp only [Flux.step,coeff_add,tile_coeff]
  exact h

private theorem last_row (q:Frame J) (F:Four k)
    (h:∀i,ray (spreadMap k ∘ Flux.panel F i) q.l q.m q.n q.f=0) : q.push F 3=0 := by
  apply Polynomial.ext
  intro i
  exact ((push_mixed q F i).2.trans (h i)).trans (coeff_zero i).symm

theorem arms_energy (W:Fin 4→Fin 4→k[X]) (A:Four k) :
    (arms W).push A 1+(arms W).push A 2=energy A W :=
  step_row (arms W) A rfl rfl

theorem arms_lines (ho:Operates A B W) :
    (arms W).push A 3=0 ∧ (arms W).push B 3=0 ∧ energy B W=0 := by
  refine ⟨last_row (arms W) A (fun i=>(ho i).2.2),last_row (arms W) B (fun i=>(ho i).2.1),?_⟩
  apply Polynomial.ext
  intro i
  simp only [energy,Flux.step,coeff_add,tile_coeff,coeff_zero]
  exact (ho i).1

private theorem face_of {S:Type} [CommRing S] (x:Row S) {a m e:S}
    (h₀:x 0=a) (h₁:x 1=m) (h₂:x 1+x 2=e) (h₃:x 3=0) :
    x=face a m e := by
  rw [←h₀,←h₁,←h₂]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change x 2=_
    simp [face,slab]
  exact h₃

theorem arms_face (q:Frame J) (F:Four k) {a m e:J[X]} (h₀:q.push F 0=a)
    (h₁:q.push F 1=m) (h₂:q.push F 1+q.push F 2=e) (h₃:q.push F 3=0) :
    q.push F=face a m e :=
  face_of (S:=J[X]) (q.push F) h₀ h₁ h₂ h₃

end Frame
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
variable {W:Fin 4→Fin 4→k[X]} {w:ℕ}

open Pole
variable {p:k[X][X]}
theorem settle [CharP k 2130706433]
    (ha:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (ht:Coal.Seal A B) (ho:Operates A B W)
    (hp:Plucker B W w) (hq:Mobile (arms W))
    (hv:(fixedPlane k p).IsPrimitive) (hd:3≤(fixedPlane k p).natDegree)
    (hu:(fixedPlane k p).natDegree≤4) (hr:Irreducible (fixedPlane k p))
    (hA:¬fixedPlane k p∣polar k A) {h:J[X]} (hB:polar k B=fixedPlane k p*h)
    (hh:h.natDegree=2) (he:fixedPlane k p∣energy A W) (hs:¬(fixedPlane k p)^2∣energy A W) :
    Hidden (arms W) A B := by
  let φ:k→+*(Polynomial K) := C.comp ((RatFunc.C:Frozen k→+*K).comp (Aster71.Plane.Cramer.incl k))
  have h2 : (2:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  have h3 : (3:k)≠0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 3).not.mpr Dp
  haveI : NeZero (2:(Polynomial K)) := ⟨fun he=>h2 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  haveI : NeZero (3:(Polynomial K)) := ⟨fun he=>h3 (φ.injective (by rw [map_ofNat,map_zero,he]))⟩
  have h₃ : (arms W).s=C (atS k) := rfl
  have h₄ : (arms W).t=C (atT k) := rfl
  obtain ⟨ha',hb',he'⟩ := arms_lines ho
  obtain ⟨⟨z,hz⟩,h₁⟩ := push_factor hb h₃ h₄ (by rw [hB];exact dvd_mul_right ..)
  obtain ⟨c,hc⟩ := he
  have hz' : z.natDegree≤2 := by
    by_cases h₀:z=0
    · simp [h₀]
    rw [hz,hB,natDegree_mul hv.ne_zero h₀,natDegree_mul hv.ne_zero
      (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))] at h₁
    omega
  have hf : ¬fixedPlane k p∣c := by
    rintro ⟨r,hr⟩
    exact hs ⟨r,by rw [hc,hr,pow_two,mul_assoc]⟩
  exact hq.hide ha hb ht
    (arms_face _ _ (push_base ha h₃ h₄) rfl ((arms_energy W A).trans hc) ha')
    (arms_face _ _ ((push_base hb h₃ h₄).trans hB) hz ((arms_energy W B).trans he') hb')
    (panel_pair hp) hh hz' hv hr hd hu hA hf

end Frame
end
end
end
end Aster71.Plane.Cramer.Tensor.Segre
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
section
def Mark.fresh (a : Mark) (u : ℕ) :=
  if a.t=0 ∧ 2≤u ∧ a.s+a.r+1=u ∧ a.v+a.l=u then 1 else 0

structure Writ {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ)
    (a : ι → Mark) (x y w : ℕ) : Prop where
  site : ∀i∈I, (a i).good p q (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ h
  static : (∑i∈I,(a i).fee) ≤ (p-1)*(p*N+2*x)
  dynamic : q*w+(∑i∈I,(a i).price) ≤ q^2*N+2*q*y
  turn : (∑i∈I,(a i).fresh (μ i)) ≤ m+(p+q)*w
  line : p=1 → (∑i∈I,μ i*(a i).s) ≤ (p+q+1)*N+h+(p+q+1)*x

def Waged {ι : Type*} (I : Finset ι) (μ : ι → ℕ) (p q N h m : ℕ) :=
  ∃ (a : ι → Mark) (x y w : ℕ), Writ I μ p q N h m a x y w

structure Wage where
  t : ℕ
  c : ℕ
  d : ℕ
  f : ℕ
  k : ℕ

def Wage.cost (b : Wage) (e u : ℕ) (a : Mark) :=
  b.t*a.t + b.c*a.fee + b.d*a.price + b.f*(u*a.s) + b.k*a.fresh u

abbrev Wage.valid (b : Wage) (p q : ℕ) :=
  b.c*(p-1)*2 + b.f*(p+q+1) ≤ b.t ∧
  b.d*(2*q) ≤ b.t ∧ b.k*(p+q) ≤ b.d*q ∧
  (b.f=0 ∨ p=1)

def Wage.cap (b : Wage) (p q N h m : ℕ) :=
  b.t*h+b.c*((p-1)*(p*N))+b.d*(q^2*N)+b.f*((p+q+1)*N+h)+b.k*m

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : Wage}
    {p q N h m w x y : ℕ}

theorem Writ.total (z : Writ I μ p q N h m a x y w) (hb : b.valid p q) :
    (∑i∈I,b.cost (p+q) (μ i) (a i)) ≤ b.cap p q N h m := by
  obtain ⟨hx,hy,hw,hf⟩ := hb
  have hf' : b.f*(∑i∈I, μ i*(a i).s) ≤ b.f*((p+q+1)*N+h+(p+q+1)*x) := by
    rcases hf with h|h
    · simp [h]
    exact Nat.mul_le_mul_left b.f (z.line h)
  have hk' := Nat.mul_le_mul_left b.k z.turn
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [Wage.cost,Wage.cap,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hk' ⊢
  omega


abbrev Inspect (b : Wage) (p q : ℕ) (v : ℕ → ℕ) :=
  ∀ u : Fin (p+q+3), ∀ s l : Fin (p+1), ∀ r j : Fin (q+1), ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ b.cost (p+q) u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem Inspect.le {v : ℕ → ℕ} (hc : Inspect b p q v) {u : ℕ} {a : Mark}
    (hu : u ≤ p+q+2) (ha : a.good p q u) :
    v u ≤ b.cost (p+q) u a := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := ha
  specialize hc ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩
    ⟨a.r,by omega⟩ ⟨a.l,by omega⟩
  dsimp only at hc
  by_cases ht : a.t=0
  · have hh := hc true h₁ h₃ h₄ h₆ (fun _ => ⟨by omega,h₈ ht⟩)
    simpa only [minimumT,if_true,← ht] using hh
  have hh := hc false h₁ h₃ h₄ h₆ (by simp)
  have h' : minimumT u a.s a.r false ≤ a.t := by simp [minimumT];omega
  have hn : minimumT u a.s a.r false ≠ 0 := by simp [minimumT]
  refine hh.trans ?_
  simp only [Wage.cost,Mark.fee,Mark.price,Mark.fresh,ht,hn,
    false_and,if_false]
  have h := Nat.mul_le_mul_left b.t h'
  omega
end
section
structure Frame where
  D : ℕ
  B : ℕ
  L : ℕ
  n : ℕ
  p : ℕ
  j : ℕ

def slice (d D B L : ℕ) := cells D B L - cells (D-d) (B-1) (L-1)

def Frame.left (z : Frame) (d u : ℕ) :=
  toll (z.D-d) (z.B-1) (z.L-1) (z.n+z.p-u) +
  toll (z.D+z.p-d) (z.B-1) (z.L-1) (z.n+z.p-u) +
  toll (z.D+z.p-d) (z.B-1) (z.L-1) (z.n-u)

def Frame.right (z : Frame) (d u : ℕ) :=
  toll (z.D+z.p-d) (z.B-1) (z.L-1) (z.n+z.p+z.p-u) +
  toll (z.D-d) (z.B-1) (z.L-1) (z.n-u)

def Frame.start (z : Frame) (d h m s : ℕ) :=
  (132162*d+h)*cells (z.D-d) (z.B-1) (z.L-1) + 132162*degrees (z.D-d) (z.B-1) (z.L-1) +
  (z.p*s+z.n*178305)*slice d z.D z.B z.L +
  s*toll (z.D+z.p) z.B z.L (z.n+z.p+z.p) +
  z.j*(z.B-z.j-1)*(m*(z.L+1)^2) + s*toll z.D z.B z.L z.n

def Frame.finish (z : Frame) (d h s : ℕ) :=
  132162*degrees z.D z.B z.L + s*toll z.D z.B z.L (z.n+z.p) +
  z.p*s*slice d (z.D+z.p) z.B z.L +
  s*toll (z.D+z.p) z.B z.L (z.n+z.p) + s*toll (z.D+z.p) z.B z.L z.n +
  (slice d (z.D+z.j*(d-1)) (z.B-z.j) (z.L+z.j) - slice d z.D z.B z.L)*
    (132162*z.D+(132162*d+h)+s*z.n+1-z.n*178305)

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {p q h m f g c : ℕ}
    {u v : Frame} {b : Wage} {r : ℕ → ℕ}

def Frame.draw (z : Frame) (I : Finset ι) (μ : ι → ℕ) (d h m : ℕ) :=
  z.start d h m I.card + (∑i∈I,z.left d (μ i)) ≤ z.finish d h I.card + (∑i∈I,z.right d (μ i))

theorem Waged.dual (z : Waged I μ p q 132162 h m)
    (hu : ∀i∈I,μ i≤p+q+2)
    (h₁ : u.draw I μ (p+q+1) h m) (h₂ : v.draw I μ (p+q+1) h m)
    (hb : b.valid p q) (hc : Inspect b p q r)
    (hf : ∀ i:ℕ, i ≤ p+q+2 →
      f*u.right (p+q+1) i + g*v.right (p+q+1) i ≤
      f*u.left (p+q+1) i + g*v.left (p+q+1) i + r i + c) :
    f*u.start (p+q+1) h m I.card + g*v.start (p+q+1) h m I.card ≤
    f*u.finish (p+q+1) h I.card + g*v.finish (p+q+1) h I.card +
      b.cap p q 132162 h m + I.card*c := by
  obtain ⟨a,x,y,w,ha⟩ := z
  have ht := ha.total hb
  have h₃ := sum_le_sum (s:=I) fun i hi => (hf _ (hu i hi)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (hc.le (hu i hi) (ha.site i hi)) _) _)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h₃
  unfold Frame.draw at h₁ h₂
  have h₄ := Nat.mul_le_mul_left f h₁
  have h₅ := Nat.mul_le_mul_left g h₂
  simp only [mul_add] at h₄ h₅
  omega
end
end
section
open Tensor Koala29.Contact.Syl Finset
section
variable {K : Type} [Field K] {P Q A : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h x y w m : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {a : ι → Mark}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Records.signal (z : Records I site value P Q U a)
    (hp : P.IsPrimitive) (hq : Q.IsPrimitive) (hd : P.natDegree=p) (he : Q.natDegree=q)
    (hu : U≠0) (hl : 2≤p+q) (hc : gates I site value μ A (C U*(P*Q))) :
    (∀i∈I,(a i).good p q (μ i)) ∧
    (∑i∈I,(a i).fresh (μ i)) ≤
      (I.filter fun i => eligible (P*Q) U (site i) (value i) (μ i)).card := by
  have h (i : ι) (hi : i∈I) : (a i).good p q (μ i) ∧
      (a i).fresh (μ i) ≤
        if eligible (P*Q) U (site i) (value i) (μ i) then 1 else 0 := by
    obtain ⟨h₁,h₂,ht⟩ := z i hi
    unfold Mark.good Mark.fresh
    rw [ht]
    refine ⟨(spot hd he hl hp hq hu h₁ h₂ (hc i hi).2.1 (vertical_contact (hc i hi).2.2)).1,?_⟩
    split
    · rename_i h
      have hv := mul_ne_zero (moved_full (site i) (value i) hp) (moved_full (site i) (value i) hq)
      rw [h₁.vert,h₂.vert,←rootMultiplicity_mul hv,←fiber_mul,←map_mul] at h
      have h₃ := h₁.ord.mul h₂.ord
      rw [←map_mul] at h₃
      have h₄ : fiber (moved (site i) (value i) (P*Q))≠0 := by rw [map_mul,fiber_mul];exact hv
      have hr : eligible (P*Q) U (site i) (value i) (μ i) := by
        refine ⟨h.1,h.2.1,?_,?_,?_,?_⟩
        · rw [show μ i-1=(a i).s+(a i).r by omega]
          exact h₃.low
        · rw [vertical_equiv,← h.2.2.2]
          simpa using pow_rootMultiplicity_dvd (fiber (moved (site i) (value i) (P*Q))) 0
        · rw [← h.2.2.1]
          exact h₃.high
        intro hh
        have hw := (le_rootMultiplicity_iff h₄).mpr
          (by rw [map_zero,sub_zero];exact vertical_equiv.mp hh.2.1 :
            («X»-C (0:K))^(μ i-1+2) ∣ fiber (moved (site i) (value i) (P*Q)))
        omega
      rw [if_pos hr]
    exact Nat.zero_le _
  refine ⟨fun i hi => (h i hi).1,?_⟩
  have hh := sum_le_sum (s:=I) fun i hi => (h i hi).2
  simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one] using hh

theorem Records.gather (z : Records I site value P Q U a)
    (hi : Set.InjOn site ↑I) (hp : P.IsPrimitive) (hq : Q.IsPrimitive)
    (hd : P.natDegree=p) (he : Q.natDegree=q) (hu : U≠0) (hl : 2≤p+q)
    (hc : gates I site value μ A (C U*(P*Q)))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hr : IsRelPrime P A) (hb : ∀j:ℕ, 0<j → j≤p+q → (j:K)≠0)
    (hf : 2≤p → IsRelPrime P P.derivative)
    (hx : weighted P N (p*N+x)) (hy : weighted (C U*Q) N (q*N+(y+U.natDegree)))
    (hh : x+y+U.natDegree ≤ h) (hD : D2 I site value Q U q w)
    (he' :
      (I.filter fun i => eligible (P*Q) U (site i) (value i) (μ i)).card ≤ m+(p+q)*w)
    : Waged I μ p q N h m := by
  obtain ⟨h₁,h₂⟩ := z.signal hp hq hd he hu hl hc
  have hs : (∑i∈I,(a i).t) ≤ U.natDegree := by
    refine charge_length hu hi (fun i h => ?_)
    rw [(z i h).2.2]
    exact pow_rootMultiplicity_dvd U _
  let b := U.natDegree - (∑i∈I,(a i).t)
  refine ⟨a,x,y+b,w,h₁,by unfold b;omega,z.stat hi hp hd hx (fun _ => hb p (by omega) (by omega)) hf,
    ?_,h₂.trans he',?_⟩
  · have hq' := hD (fun i => (a i).price) N _ hy (fun i h =>
      Stamp.basic (h₁ i h).dyn.1 (h₁ i h).dyn.2.1 (z i h).2.1.ord.low (z i h).2.1.vertical le_rfl)
    have hE : ∑i∈I,U.rootMultiplicity (site i) = ∑i∈I,(a i).t :=
      sum_congr rfl fun i h => (z i h).2.2.symm
    rw [sum_add_distrib,←mul_sum,hE] at hq'
    have hb' := Nat.add_sub_of_le hs
    have ht' : (∑i∈I,(a i).t)+b = U.natDegree := hb'
    rw [← ht',mul_add,mul_add] at hq'
    rw [mul_add (2*q)]
    omega
  intro hp'
  exact z.line hi hp (hd.trans hp') (hp' ▸ hx) (by omega) ha hw hr hc
end
section
variable {K : Type} [Field K] {P Q : (Polynomial K)[X]} {U : (Polynomial K)} {p q N h : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem divide_weight1 (hp : P≠0) (hq : Q≠0) (hu : U≠0)
    (hd : P.natDegree=p) (he : Q.natDegree=q)
    (hw : weighted (C U*(P*Q)) N ((p+q+1)*N+h-N)) :
    ∃ x y, weighted P N (p*N+x) ∧ weighted Q N (q*N+y) ∧
      weighted (C U*Q) N (q*N+(y+U.natDegree)) ∧ x+y+U.natDegree ≤ h := by
  have hc : crest N (C U) = U.natDegree := by
    apply le_antisymm _ (crest_scalar N hu)
    apply crest_weighted_iff.mpr
    intro i hi
    by_cases hz : i=0
    · simp [hz]
    simp [coeff_C,hz] at hi
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hp)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq)
  rw [hd] at hx
  rw [he] at hy
  refine ⟨x,y,crest_weighted_iff.mp hx.le,crest_weighted_iff.mp hy.le,?_,?_⟩
  · rw [←crest_weighted_iff,crest_mul (C_ne_zero.mpr hu) hq,hc,hy]
    omega
  rw [←crest_weighted_iff,crest_mul (C_ne_zero.mpr hu) (mul_ne_zero hp hq),
    crest_mul hp hq,hc,hx,hy,add_mul,add_mul] at hw
  omega

variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}

theorem Parts.waged (z : Parts I site value B w H D F) (g : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i))
      μ A (polar k B))
    (ha : A.natDegree≤p+q+1) (hw : weighted A N ((p+q+1)*N+h))
    (hh : weighted (polar k B) N ((p+q+1)*N+h-N)) (hr : IsRelPrime A (polar k B))
    (ht : ∀j:ℕ, 0<j → j≤p+q → (j:Frozen k)≠0)
    (hf : 2≤p → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy :
      (I.filter fun i => eligible (liftPlane H * D) F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
        (μ i)).card ≤ m+(p+q)*w) :
    Waged I μ p q N h m := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq] at hc hh hr
  have hr' : IsRelPrime (liftPlane H) A :=
    fun L h₁ h₂ => hr h₂ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁ D) (C F))
  obtain ⟨x,y,hx,hy',h₁,h₂⟩ := divide_weight1 z.hp.ne_zero z.hq.ne_zero z.hu hd he hh
  obtain ⟨a,ha'⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i))
    (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  have hp := z.d2
  rw [he] at hp
  refine Records.gather ha' hi' z.hp z.hq hd he z.hu (by omega) hc ha hw hr' ht hf hx h₁ h₂ hp hy

theorem Parts.protect1 (z : Parts I site value B w H D F) {A : Form4 k} {E : (R k)[X]}
    (t : Track A B E w)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1 ∧ MvPolynomial.degreeOf 3 A ≤ 1)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hh : (polar k A).natDegree≤p+q+1)
    (hr : IsRelPrime (polar k A) (polar k B))
    (hcast : ((p+q:ℕ):Frozen k)≠0)
    (hk : IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative)
    (hn : IsRelPrime (liftPlane H * D) E)
    {«Z» : k[X]} (hz : «Z»≠0) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := liftPlane H * D
    ∃ f : R k, f ≠ 0 ∧ f ∣ resultant P (polar k A) (p+q) (p+q+1) ∧
      IsCoprime P.leadingCoeff f ∧ IsCoprime (resultant P P.derivative (p+q) (p+q-1)) f ∧
      IsCoprime F f ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) f ∧
      (I.filter fun i => eligible P F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min f.natDegree (2*N) + (p+q)*w := by
  have hp : (liftPlane H * D).natDegree=p+q := by
    rw [natDegree_mul z.hp.ne_zero z.hq.ne_zero,hd,he]
  have hi' := (simple_axis (by omega : 2≤p+q) hp hcast hk).2.2
  rw [z.eq] at hr
  have hu := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<(liftPlane H*D).natDegree) hh (hr.symm.of_dvd_left (dvd_mul_left ..))
  rw [hp] at hu
  exact t.protected ha hb z.eq z.hu hh (by omega) hp (z.hp.mul z.hq) hn hu hi' hz hi hs ht
end
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Sieve
open MvPolynomial (degreeOf)
open QuadTaylor.Singular.Fine.Arrow (Firm)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {e w r m p q : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (R k)[X]} {F : R k} {μ : ι → ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
section
abbrev Frame.ready (z : Frame) (e : ℕ) :=
  z.B+e≤z.D ∧ 1≤z.L ∧ 2*z.j+1≤z.B ∧ z.B≤2130706433 ∧
  z.D+z.j*e+z.B*(e+1)+2*(e+1)*(z.L+z.j+z.B)≤148980 ∧
  z.D+z.p+z.B*(e+1)+2*(e+1)*(z.L+z.B)≤148980

def Frame.bar (z : Frame) (I : Finset ι) (site : ι → k) : k[X] :=
  mesh I site z.p * mesh I site z.n

theorem Frame.bar_ne (z : Frame) (I : Finset ι) (site : ι → k) :
    z.bar I site ≠ 0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)

theorem Frame.pull (z : Frame) (hz : z.ready e)
    (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (ha : Data Γ g S T I site value (law A B) (e+1) 1 132162 μ)
    (hl : 178305≤I.card)
    (hr : altitude 132162 (law A B)=132162*(e+1)+r)
    (hs : River.Supply A B (z.bar I site) e z.L 132162 m) :
    z.draw I μ (e+1) r m := by
  have ht : River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨hD,hL,hj,hB,hc,hc'⟩ := hz
  unfold Frame.bar at hs
  have hx := hs.current (D:=z.D) (B:=z.B) (j:=z.j)
    (R:=132162*z.D+altitude 132162 (law A B)+I.card*z.n)
    ht ha hD hL (by omega) hj hB (h.mixed_cuts hd _ _ _ hc)
  have ht' := ha.river (p:=z.p) ⟨by omega,by omega,hL,by omega,by omega⟩
    (h.mixed_cuts hd _ _ _ hc') h.hits z.n z.p hl hx (le_refl _)
  rw [hr] at ht'
  unfold Frame.draw Frame.start Frame.finish Frame.left Frame.right
  simp only [Nat.add_sub_cancel,slice,gap,sum_add_distrib] at ht' ⊢
  omega
end
section
theorem Parts.river (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime (liftPlane H*D) E)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Waged I μ (liftPlane H).natDegree D.natDegree 132162 r m ∧
      u.draw I μ (e+1) r m ∧ v.draw I μ (e+1) r m := by
  have h₁ : liftPlane H * D ∣ polar k B :=
    z.eq.symm ▸ dvd_mul_left (liftPlane H * D) (Polynomial.C F)
  have h₂ := (dvd_mul_right (liftPlane H) D).trans h₁
  have hs := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₁ (z.hp.mul z.hq)
  have hs' := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₂ z.hp
  have hd' : (liftPlane H).natDegree+D.natDegree=e := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  have hw' : (liftPlane H*D).natDegree=e :=
    (natDegree_mul z.hp.ne_zero z.hq.ne_zero).trans hd'
  have hA : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hm := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ht : (e+1)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at ht
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
  have h₃ := z.protect1 t h.num.2 h.den.2 h.sites rfl rfl (by omega)
    (by rw [hd'];exact hA) (polar_prime h.reduced) (Tensor.small_degree (by omega) (by omega))
    hs hn (mul_ne_zero (u.bar_ne I site) (v.bar_ne I site))
    (h.size.trans (by decide : 262144≤2*132162)) (μ:=μ) (fun i _ => (hμ i).1)
  dsimp only at h₃
  rw [hd'] at h₃
  obtain ⟨f,hf,hq,hl,hk,hU,hZ,hc⟩ := h₃
  rw [Polynomial.map_mul,IsCoprime.mul_left_iff] at hZ
  have hu' : 178305≤I.card := by
    have := h.large
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits a ha).trans (card_filter_le ..)
  obtain ⟨ha,_⟩ := h.sieve_data hd hμ
  refine ⟨μ,r,min f.natDegree (2*132162),hm,hu',?_,?_,?_⟩
  · obtain ⟨hx,hy⟩ := polar_weights A B 132162
    rw [hr,mul_comm 132162] at hx hy
    refine z.waged hp h.den.2 h.sites rfl rfl (by omega)
      (fun i _ => center_contact_pow (hμ i).1) (by rw [hd'];exact hA) (by rw [hd'];exact hx)
      (by rw [hd'];exact hy) (polar_prime h.reduced)
      (fun j hl hu => Tensor.small_degree hl (by omega)) (fun _ => hs') ?_
    rw [hd']
    exact hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end
end
end Aster71.Plane.Cramer.Flux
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
variable {W : Fin 4→Fin 4→D} {M : Fin 4→D}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
def stepL (W:Fin 4→Fin 4→D) (a b:D) := (W 0 3+W 1 2)*a+2*W 1 3*b
def stepM (W:Fin 4→Fin 4→D) (a b:D) := -(2*W 0 2)*a-(W 0 3+W 1 2)*b
def stepN (W:Fin 4→Fin 4→D) (a b:D) := (W 1 2-W 0 3)*a-2*W 2 3*b
def stepF (W:Fin 4→Fin 4→D) (a b:D) := 2*W 0 1*a+(W 0 3-W 1 2)*b

def linearStep (W:Fin 4→Fin 4→D) (M:Fin 4→D) (a b c d:D) :=
  ray M (stepL W a b) (stepM W a b) c d + ray M a b (stepN W c d) (stepF W c d)

def normL (W:Fin 4→Fin 4→D) := (W 0 3+W 1 2)^2 - 4*W 0 2*W 1 3
def normR (W:Fin 4→Fin 4→D) := (W 1 2-W 0 3)^2 - 4*W 0 1*W 2 3

theorem dull.homogeneous (h:dull W M) (a b c d:D) : linearStep W M a b c d=0 := by
  have h₀:=(h 0 0).1
  have h₁:=(h 1 0).1
  have h₂:=(h 0 1).1
  have h₃:=(h 1 1).1
  simp only [linearStep,horizontal,ray,stepL,stepM,stepN,stepF,spinL,spinM,spinN,spinF] at *
  linear_combination (a-b)*(c-d)*h₀+b*(c-d)*h₁+(a-b)*d*h₂+b*d*h₃

theorem wind_left (W:Fin 4→Fin 4→D) (M:Fin 4→D) (s t:D) :
    linearStep W M (spinL W s) (spinM W s) 1 t =
      normL W * ray M 1 s 1 t + vertical W s t M := by
  simp only [linearStep,stepL,stepM,stepN,stepF,normL,spinL,spinM,spinN,spinF,vertical,ray]
  ring

theorem wind_right (W:Fin 4→Fin 4→D) (M:Fin 4→D) (s t:D) :
    linearStep W M 1 s (spinN W t) (spinF W t) =
      normR W * ray M 1 s 1 t + vertical W s t M := by
  simp only [linearStep,stepL,stepM,stepN,stepF,normR,spinL,spinM,spinN,spinF,vertical,ray]
  ring

theorem dull.zero_norm [IsDomain D] (h:dull W M) (hn:gdet M≠0) :
    normL W = 0 ∧ normR W = 0 := by
  obtain ⟨s,t,hx⟩ : ∃ s t:D,ray M 1 s 1 t≠0 := by
    by_contra! hx
    have ha:=hx 0 0
    have hb:=hx 1 0
    have hc:=hx 0 1
    apply hn
    unfold ray at ha hb hc
    unfold gdet
    linear_combination (M 3+M 2)*ha-M 2*hb
  have hl:=h.homogeneous (spinL W s) (spinM W s) 1 t
  have hr:=h.homogeneous 1 s (spinN W t) (spinF W t)
  rw [wind_left,(h s t).2,add_zero] at hl
  rw [wind_right,(h s t).2,add_zero] at hr
  exact ⟨(mul_eq_zero.mp hl).resolve_right hx,(mul_eq_zero.mp hr).resolve_right hx⟩

theorem angle_wt (h:∀s t,vertical W s t M=0) (hn:normL W=0 ∧ normR W=0)
    (s t x y:D) : deltaL W s*deltaR W t*horizontal W x y M =
      ((spinM W s-x*spinL W s)*(spinF W t-y*spinN W t))*horizontal W s t M := by
  have hl := wind_left W M s y
  have hr := wind_right W M s t
  rw [hn.1,zero_mul,h,add_zero] at hl
  rw [hn.2,zero_mul,h,add_zero] at hr
  have p : deltaL W s*horizontal W x y M =
      (spinM W s-x*spinL W s)*horizontal W s y M := by
    simp only [horizontal,deltaL,linearStep,stepL,stepM,stepN,stepF,spinL,spinM,spinN,spinF,ray] at hl ⊢
    linear_combination (x-s)*hl
  have q : deltaR W t*horizontal W s y M =
      (spinF W t-y*spinN W t)*horizontal W s t M := by
    simp only [horizontal,deltaR,linearStep,stepL,stepM,stepN,stepF,spinL,spinM,spinN,spinF,ray] at hr ⊢
    linear_combination (y-t)*hr
  linear_combination deltaR W t*p+(spinM W s-x*spinL W s)*q

theorem dull.square (h:dull W M) (s t:D) :
    deltaL W s*deltaR W t*gdet M = (ray M (spinL W s) (spinM W s) 1 t)^2 := by
  have hv:= (h s t).2
  have hh:= (h s t).1
  unfold vertical at hv
  unfold horizontal at hh
  have ht : deltaL W s*deltaR W t*gdet M=
      gdet (rowsAt M 1 s (spinL W s) (spinM W s) 1 t (spinN W t) (spinF W t)) := by
    simp [deltaL,deltaR,gdet,rowsAt,ray];ring
  rw [ht]
  simp [rowsAt,gdet,hv,eq_neg_of_add_eq_zero_right hh]
  ring

end
section
variable {W:Fin 4→Fin 4→k[X]}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
def prism (F:Form k) : Fin 4→k[X][X] :=
  ![plane 0 0 F,plane 1 0 F-plane 0 0 F,plane 0 1 F-plane 0 0 F,
    plane 1 1 F-plane 1 0 F-plane 0 1 F+plane 0 0 F]

theorem prism_plate (F:Form k) : gdet (prism F)=plate F := by
  simp [prism,gdet,plate];ring

private def dyad (x y:k) : k[X][X]→+*k := (evalRingHom x).comp (evalRingHom (C y))

private theorem dyad_eval (x y:k) :
    dyad x y ∘ prism F = steel F x y := by
  have hh (s t:k) : (dyad x y) (plane s t F) = MvPolynomial.eval ![x,y,s,t] F := by
    suffices (dyad x y).comp (plane s t) = MvPolynomial.eval ![x,y,s,t] from
      DFunLike.congr_fun this F
    apply MvPolynomial.ringHom_ext
    · intro a;simp [plane,dyad]
    · intro i;fin_cases i <;>simp [plane,dyad]
  funext i
  fin_cases i <;>simp [prism,steel,hh]

private theorem dyad_zero [Infinite k] {P:k[X][X]} (h:∀x y:k,dyad x y P=0) : P=0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (C_injective (R:=k))).mono
  rintro _ ⟨y,rfl⟩
  apply Polynomial.funext
  intro x
  rw [eval_zero,eval_zero]
  exact h x y

theorem prism_horizontal [Infinite k] (F:Form k)
    (h:∀x y s t:k,horizontal (send (evalRingHom x) W) s t (steel F x y)=0)
    (s t:k[X][X]) : horizontal (send C W) s t (prism F)=0 := by
  apply dyad_zero
  intro x y
  have hw : send (dyad x y) (send C W) = send (evalRingHom x) W := by
    funext i j;simp [send,dyad]
  rw [send_h,hw,dyad_eval,h]

theorem prism_vertical [Infinite k] (F:Form k)
    (h:∀x y s t:k,vertical (send (evalRingHom x) W) s t (steel F x y)=0)
    (s t:k[X][X]) : vertical (send C W) s t (prism F)=0 := by
  apply dyad_zero
  intro x y
  have hw : send (dyad x y) (send C W) = send (evalRingHom x) W := by
    funext i j;simp [send,dyad]
  rw [send_v,hw,dyad_eval,h]

theorem iced.prism_dull [Infinite k] (h:iced W F) : dull (send C W) (prism F) :=
  fun s t=>⟨prism_horizontal F (fun x y a b=>(h.steel_dull x y a b).1) s t,
    prism_vertical F (fun x y a b=>(h.steel_dull x y a b).2) s t⟩

theorem Operates.prism_dull [Infinite k] (h:Operates A B W) : dull (send C W) (prism B) := by
  apply iced.prism_dull
  constructor
  · apply Polynomial.ext
    intro i
    rw [Flux.step,coeff_add,tile_coeff,tile_coeff,coeff_zero]
    exact (h i).1
  · apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.1

def fork (W:Fin 4→Fin 4→k[X]) (B:Form k) (u v:k[X]) :=
  ray (prism B) (C (spinL W u)) (C (spinM W u)) 1 (C v)

theorem Operates.square [Infinite k] (h:Operates A B W) (u v:k[X]) :
    C (deltaL W u*deltaR W v)*plate B = (fork W B u v)^2 := by
  have hh:=h.prism_dull.square (C u) (C v)
  rw [prism_plate] at hh
  simpa only [fork,deltaL,deltaR,spinM,spinL,spinN,spinF,map_ofNat,map_add,map_sub,
      map_mul,map_neg,send] using hh


end
section
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
variable {W:Fin 4→Fin 4→k[X]}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private def chillAt (x y:k) : (R k)[X] →+* Frozen k :=
  (evalRingHom (Aster71.Plane.Cramer.incl k x)).comp (evalRingHom (C (Aster71.Plane.Cramer.incl k y)))

private theorem chill_plane (F:Form k) (a b x y:k) :
    chillAt x y (liftPlane (Flux.plane a b F)) =
      Aster71.Plane.Cramer.incl k (MvPolynomial.eval ![x,y,a,b] F) := by
  suffices (chillAt x y).comp ((mapRingHom (spreadMap k)).comp (Flux.plane a b)) =
      (Aster71.Plane.Cramer.incl k).comp (MvPolynomial.eval ![x,y,a,b]) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro z;simp [Flux.plane,chillAt,spreadMap]
  · intro i;fin_cases i <;>simp [Flux.plane,chillAt,spreadMap]

private theorem chill_tile (F:Form k) (x y:k) (a b c d:R k) :
    chillAt x y (tile F a b c d) = ray (Aster71.Plane.Cramer.incl k ∘ steel F x y)
      (a.eval (Aster71.Plane.Cramer.incl k x)) (b.eval (Aster71.Plane.Cramer.incl k x)) (c.eval (Aster71.Plane.Cramer.incl k x)) (d.eval (Aster71.Plane.Cramer.incl k x)) := by
  have hc (p:R k) : chillAt x y (C p) = p.eval (Aster71.Plane.Cramer.incl k x) := by simp [chillAt]
  have ha (p q:k[X][X]) : liftPlane (p+q) = liftPlane p+liftPlane q := Polynomial.map_add ..
  have hs (p q:k[X][X]) : liftPlane (p-q) = liftPlane p-liftPlane q := Polynomial.map_sub ..
  simp only [tile,ha,hs,map_add,map_sub,map_mul,hc,eval_mul,chill_plane,steel,ray,
    Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  simp


private theorem melt_v {M : Fin 4→k} {W : Fin 4→Fin 4→k}
    (h : let ι:=algebraMap (Salt k) (Frozen k)
         vertical (send (Aster71.Plane.Cramer.incl k) W) (ι (mx 0)) (ι (mx 1)) (Aster71.Plane.Cramer.incl k ∘ M)=0)
    (s t:k) : vertical W s t M=0 := by
  let P := send (mc : k →+* Salt k) W
  let L := (mc : k →+* Salt k) ∘ M
  let ι:=algebraMap (Salt k) (Frozen k)
  have hi : Function.Injective ι:=IsFractionRing.injective _ _
  have hy : vertical P (mx 0) (mx 1) L = 0 := by
    apply hi
    rw [send_v,map_zero]
    exact h
  let u := MvPolynomial.eval ![s,t]
  have hv:=congrArg u hy
  rw [send_v,map_zero] at hv
  have hp : send u P=W := by funext i j;simp [u,P,send]
  have hl : u ∘ L=M := by funext i;simp [u,L]
  rw [hp,hl] at hv
  simpa [u] using hv

theorem Operates.upward [Infinite k] (h:Operates A B W) (s t:k[X][X]) :
    vertical (send C W) s t (prism A)=0 := by
  refine prism_vertical A ?_ s t
  intro x y
  let P := send (spreadMap k) W
  have hy : tile A (spinL P (atom k 0)) (spinM P (atom k 0))
      (spinN P (atom k 1)) (spinF P (atom k 1))=0 := by
    apply Polynomial.ext
    intro i
    rw [tile_coeff,coeff_zero]
    exact (h i).2.2
  have hv:=congrArg (chillAt x y) hy
  have hs (p:k[X]) : (spreadMap k p).eval (Aster71.Plane.Cramer.incl k x) = Aster71.Plane.Cramer.incl k (p.eval x) := by
    rw [spreadMap,coe_mapRingHom,eval_map,eval₂_at_apply]
  apply melt_v
  simp only [P,map_zero,chill_tile,spinL,spinM,spinN,spinF,send,eval_add,
    eval_sub,eval_neg,eval_mul,eval_one,hs,atom,eval_C] at hv
  dsimp only
  simpa [vertical,spinL,spinM,spinN,spinF,send] using hv

theorem Operates.norm_zero [Infinite k] (h:Operates A B W) (hd:plate B≠0) :
    normL (send C W)=0 ∧ normR (send C W)=0 :=
  h.prism_dull.zero_norm (by rw [prism_plate];exact hd)


end
section
variable {D E : Type} [CommRing D] [CommRing E]
variable {W : Fin 4→Fin 4→D} {M : Fin 4→D}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem vertical_push (φ:D→+*E) (h:∀a b,vertical W a b M=0)
    (x y:E) : vertical (send φ W) x y (φ ∘ M) = 0 := by
  have h₀:=congrArg φ (h 0 0)
  have h₁:=congrArg φ (h 1 0)
  have h₂:=congrArg φ (h 0 1)
  have h₃:=congrArg φ (h 1 1)
  simp only [send_v,map_one,map_zero] at h₀ h₁ h₂ h₃
  simp only [vertical,ray,spinL,spinM,spinN,spinF] at h₀ h₁ h₂ h₃ ⊢
  linear_combination (1-x)*(1-y)*h₀+x*(1-y)*h₁+(1-x)*y*h₂+x*y*h₃

private theorem push_norm (φ:D→+*E) (h:normL W=0 ∧ normR W=0) :
    normL (send φ W)=0 ∧ normR (send φ W)=0 := by
  simpa only [normL,normR,send,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
    And.intro (congrArg φ h.1) (congrArg φ h.2)

theorem push_swing (φ:D→+*E) (h:∀a b,vertical W a b M=0) (hn:normL W=0 ∧ normR W=0)
    (s t:D) (x y:E) : φ (deltaL W s*deltaR W t)*horizontal (send φ W) x y (φ ∘ M) =
      ((φ (spinM W s)-x*φ (spinL W s))*(φ (spinF W t)-y*φ (spinN W t)))*φ (horizontal W s t M) := by
  have hs:=angle_wt (vertical_push φ h) (push_norm φ hn) (φ s) (φ t) x y
  rw [send_h]
  simpa only [deltaL,deltaR,spinM,spinL,spinN,spinF,map_mul,map_sub,map_add,map_neg,map_ofNat,send] using hs

section
variable {W:Fin 4→Fin 4→k[X]} {w : ℕ}

def stone (k:Type) [Field k] : k[X][X]→+*(R k)[X] := mapRingHom (spreadMap k)
private theorem stone_c (p:k[X]) : stone k (C p) = C (spreadMap k p) := by simp [stone]

theorem energy_ray (F:Form k) (W:Fin 4→Fin 4→k[X]) :
    energy F W = horizontal (send (stone k) (send C W))
      (C (atom k 0)) (C (atom k 1)) (stone k ∘ prism F) := by
  have ht (a b c d:R k) : tile F a b c d = ray (stone k ∘ prism F) (C a) (C b) (C c) (C d) := by
    simp only [tile,ray,Function.comp_apply,map_mul]
    rfl
  have hw : send (stone k) (send C W)= (fun i j => Polynomial.C (spreadMap k (W i j))) := by
    funext i j; simp [send,stone_c]
  rw [hw,energy,horizontal,Flux.step,ht,ht]
  simp only [send,spinL,spinM,spinN,spinF,map_sub,map_neg,map_mul,map_add,map_ofNat,map_one]

def slate (W:Fin 4→Fin 4→k[X]) (F:Form k) (u v:k[X]) : k[X][X] :=
  horizontal (send C W) (C u) (C v) (prism F)

def marks (W:Fin 4→Fin 4→k[X]) (u v:k[X]) : R k :=
  (spreadMap k (spinM W u)-atom k 0*spreadMap k (spinL W u))*
  (spreadMap k (spinF W v)-atom k 1*spreadMap k (spinN W v))

theorem Operates.steady [Infinite k] (h:Operates A B W) (hd:plate B≠0) (u v:k[X]) :
    C (spreadMap k (deltaL W u*deltaR W v))*energy A W =
      C (marks W u v)*liftPlane (slate W A u v) := by
  have hh:=push_swing (stone k) h.upward (h.norm_zero hd)
      (C u) (C v) (C (atom k 0)) (C (atom k 1))
  have hs (b:k[X][X]) : liftPlane b=stone k b := rfl
  have hl (e:k[X]) : deltaL (send C W) (C e)=C (deltaL W e) := by
    simp only [deltaL,spinL,spinM,send,map_mul,map_sub,map_add,map_neg,map_ofNat]
  have hr (e:k[X]) : deltaR (send C W) (C e)=C (deltaR W e) := by
    simp only [deltaR,spinN,spinF,send,map_mul,map_sub,map_add,map_neg,map_ofNat]
  rw [hl,hr,←map_mul,stone_c,←energy_ray] at hh
  rw [hs,slate,marks]
  convert hh using 2
  simp only [spinL,spinM,spinN,spinF,send,stone_c,map_neg,map_mul,map_sub,map_add,map_ofNat]

theorem Operates.twist [Infinite k] [CharP k 2130706433] (h:Operates A B W)
    (hp:Plucker B W w) (hd:plate B≠0) :
    ∃ s t:k,deltaL W (C s)≠0 ∧ deltaR W (C t)≠0 ∧ ∃ J «Z»:k[X][X],
      C (deltaL W (C s)*deltaR W (C t))*plate B=J^2 ∧
      C (spreadMap k (deltaL W (C s)*deltaR W (C t)))*energy A W =
        C (marks W (C s) (C t))*liftPlane «Z» := by
  obtain ⟨s,t,hs,ht⟩ := h.fixed hp hd
  exact ⟨s,t,hs,ht,_,_,h.square _ _,h.steady hd _ _⟩
end

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
open Finset
variable {k:Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def walk (a b:k) : Frozen k→+*Frozen k := (relocate a b).choose
theorem walk_fixed (a b x:k) : walk a b (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x := (relocate a b).choose_spec.1 x
theorem walk_label (a b:k) (i:Fin 4) : walk a b (here k i)=there a b i :=
  (relocate a b).choose_spec.2 i

def shiftBy (a b:k) (D:(R k)[X]) := D.map (mapRingHom (walk a b))

theorem shift_coeff (a b:k) (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (i:ℕ) :
    (shiftBy a b (polar k B)).coeff i =
      ∑r, C (there a b r)*(panel B i r).map (Aster71.Plane.Cramer.incl k) := by
  have he : (walk a b).comp (Aster71.Plane.Cramer.incl k)=Aster71.Plane.Cramer.incl k:=RingHom.ext (walk_fixed a b)
  rw [shiftBy,coeff_map,here_expand B hb]
  simp only [coe_mapRingHom,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,he,walk_label]

private theorem shot_axis (B : Form4 k)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (a b : k) (σ : Frozen k →+* Frozen k) (hs : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hv : ∀i, σ (here k i)=there a b i) (i j : ℕ) :
    (polar k B).coeff i * ((polar k B).map (mapRingHom σ)).coeff j -
    ((polar k B).map (mapRingHom σ)).coeff i * (polar k B).coeff j =
      shot (blade B i j) a b := by
  have he : σ.comp (Aster71.Plane.Cramer.incl k) = Aster71.Plane.Cramer.incl k := RingHom.ext hs
  have hf (l : ℕ) : ((polar k B).map (mapRingHom σ)).coeff l =
      ∑ s, C (there a b s) * (panel B l s).map (Aster71.Plane.Cramer.incl k) := by
    rw [coeff_map,here_expand B hb]
    change (∑ r, C (here k r) * (panel B l r).map (Aster71.Plane.Cramer.incl k)).map σ = _
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_map,he,hv]
  rw [hf i,hf j,here_expand B hb i,here_expand B hb j,mul_comm (∑ r, C (here k r) * _),
    sum_mul,sum_mul,←sum_sub_distrib,shot]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [blade,Polynomial.map_sub,Polynomial.map_mul]
  ring


private theorem across {P Q R₀:(R k)[X]} (hq:Q≠0)
    (h₁:¬Independent P Q) (h₂:¬Independent Q R₀) : ¬Independent P R₀ := by
  have he (i j): P.coeff i*Q.coeff j-Q.coeff i*P.coeff j=0 :=
    by_contra fun e=>h₁ ⟨_,_,e⟩
  have hf (i j): Q.coeff i*R₀.coeff j-R₀.coeff i*Q.coeff j=0 :=
    by_contra fun e=>h₂ ⟨_,_,e⟩
  rintro ⟨i,j,hij⟩
  let n:=Q.natDegree
  have hn : Q.coeff n≠0 := leadingCoeff_ne_zero.mpr hq
  apply hij
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination Q.coeff n*R₀.coeff j*he i n -
    Q.coeff n*R₀.coeff i*he j n + Q.coeff n*P.coeff n*hf i j

private theorem across_walk {P Q:(R k)[X]} (a b:k)
    (h : ¬Independent P Q) : ¬Independent (shiftBy a b P) (shiftBy a b Q) := by
  rintro ⟨i,j,hij⟩
  apply hij
  rw [shiftBy,shiftBy,coeff_map,coeff_map,coeff_map,coeff_map,←map_mul,←map_mul,←map_sub]
  rw [show P.coeff i*Q.coeff j-Q.coeff i*P.coeff j=0 from by_contra fun h'=>h ⟨_,_,h'⟩,map_zero]

private theorem across_step (a b:k) (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1) :
    shiftBy a 0 (shiftBy 0 b (polar k B)) = shiftBy a b (polar k B) := by
  have he : (walk a 0).comp (Aster71.Plane.Cramer.incl k)=Aster71.Plane.Cramer.incl k:=RingHom.ext (walk_fixed a 0)
  have hh (r:Fin 4) : walk a 0 (there 0 b r)=there a b r := by
    have h₀:=walk_label a 0 1
    have h₁:=walk_label a 0 2
    simp [there,here,vector] at h₀ h₁
    fin_cases r <;> simp [there,vector,h₀,h₁,walk_fixed]
  apply Polynomial.ext
  intro i
  rw [shift_coeff _ _ hb,shiftBy,coeff_map,shift_coeff _ _ hb]
  simp only [coe_mapRingHom,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,he,hh]

theorem Plucker.pick_axis [Infinite k] (h:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1) :
    ∃a b:k,(a=0 ∨ b=0) ∧ Independent (polar k B) (shiftBy a b (polar k B)) := by
  obtain ⟨a,b,h₀,_,_⟩:=h.aim ∅
  have hm : Independent (polar k B) (shiftBy a b (polar k B)) := by
    obtain ⟨i,j,u,hu,hv⟩:=h.source
    refine ⟨i,j,?_⟩
    rw [shiftBy,shot_axis B hb a b _ (walk_fixed a b) (walk_label a b),shot_mul _ W a b u hv]
    exact mul_ne_zero (Polynomial.map_ne_zero hu) h₀
  by_cases hn:Independent (polar k B) (shiftBy a 0 (polar k B))
  · exact ⟨a,0,.inr rfl,hn⟩
  refine ⟨0,b,.inl rfl,?_⟩
  by_contra h₁
  have hw := across_walk a 0 h₁
  rw [across_step a b hb] at hw
  have hne : polar k B ≠ 0 := by
    intro e
    obtain ⟨i,j,hij⟩:=hm
    rw [e] at hij
    simp [shiftBy] at hij
  apply across _ hn hw hm
  exact (map_ne_zero_iff (mapRingHom (mapRingHom (walk a 0)))
    (Polynomial.map_injective _ (Polynomial.map_injective _ (walk a 0).injective))).mpr hne
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
section
open Finset
variable {k:Type} [Field k] {B:Form4 k} {D P : (R k)[X]} {H «Z»:k[X][X]} {a b:k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem straight (h:a=0 ∨ b=0) (t:k) (i:Fin 4) :
    there (a*t) (b*t) i = (1-Aster71.Plane.Cramer.incl k t)*here k i + Aster71.Plane.Cramer.incl k t*there a b i := by
  rcases h with h|h <;> fin_cases i <;> simp [h,there,here,vector] <;> ring

theorem shift_straight (h:a=0 ∨ b=0)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1) (t:k) :
    shiftBy (a*t) (b*t) (polar k B) = (1-C (C (Aster71.Plane.Cramer.incl k t)))*polar k B +
      C (C (Aster71.Plane.Cramer.incl k t))*shiftBy a b (polar k B) := by
  apply Polynomial.ext
  intro i
  rw [←map_one (C:R k→+*(R k)[X]),←map_sub (C:R k→+*(R k)[X]),coeff_add,coeff_C_mul,coeff_C_mul,
    shift_coeff _ _ hb,shift_coeff _ _ hb,here_expand B hb,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun r _=>?_
  rw [straight h,map_add,map_mul,map_mul,map_sub,map_one]
  ring

theorem shift_deg (a b:k) (D:(R k)[X]) : (shiftBy a b D).natDegree=D.natDegree :=
  natDegree_map_eq_of_injective (show Function.Injective (mapRingHom (walk a b)) from
    Polynomial.map_injective _ (walk a b).injective) _

private theorem cut_coeff {S:Type} [CommRing S] {U P Q x y:S}
    (h₁:U∣(1-x)*P+x*Q) (h₂:U∣(1-y)*P+y*Q) :
    U∣(x-y)*P ∧ U∣(x-y)*Q := by
  constructor
  · convert dvd_sub (dvd_mul_of_dvd_right h₂ x) (dvd_mul_of_dvd_right h₁ y) using 1
    ring
  · convert dvd_sub (dvd_mul_of_dvd_right h₁ (1-y)) (dvd_mul_of_dvd_right h₂ (1-x)) using 1
    ring

private theorem shift_disjoint (h:a=0 ∨ b=0)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hh:(liftPlane H).IsPrimitive) (he:polar k B=liftPlane H*D)
    (hd:D.natDegree≠0) (hr:resultant D (shiftBy a b D) D.natDegree D.natDegree ≠ 0)
    (hp:P.IsPrimitive) (hP:P∣D) {u v:k} (hu:u≠v) :
    IsRelPrime (shiftBy (a*u) (b*u) P) (shiftBy (a*v) (b*v) P) := by
  have hz (t:k) : shiftBy (a*t) (b*t) D =
      (1-C (C (Aster71.Plane.Cramer.incl k t)))*D+C (C (Aster71.Plane.Cramer.incl k t))*shiftBy a b D := by
    have hy:=shift_straight h hb t
    rw [he,shiftBy,shiftBy,Polynomial.map_mul,lift_fixed _ (walk_fixed _ _),
      Polynomial.map_mul,lift_fixed _ (walk_fixed _ _)] at hy
    apply mul_left_cancel₀ hh.ne_zero
    rw [shiftBy,shiftBy]
    linear_combination hy
  intro Q h₁ h₂
  have hq:= isPrimitive_of_dvd (primitive_map hp (walk (a*u) (b*u))) h₁
  have hz₁ : Q∣shiftBy (a*u) (b*u) D:=h₁.trans (Polynomial.map_dvd _ hP)
  have hz₂ : Q∣shiftBy (a*v) (b*v) D:=h₂.trans (Polynomial.map_dvd _ hP)
  rw [hz u] at hz₁
  rw [hz v] at hz₂
  let x:=C (Aster71.Plane.Cramer.incl k u)
  let y:=C (Aster71.Plane.Cramer.incl k v)
  have hxy:x-y ≠0:=sub_ne_zero.mpr fun e=>hu ((Aster71.Plane.Cramer.incl k).injective (C_injective e))
  have hm := cut_coeff (x:=C x) (y:=C y) (P:=D) (Q:=shiftBy a b D) (U:=Q) hz₁ hz₂
  rw [←map_sub (C:R k→+*(R k)[X])] at hm
  have hQD := (Tensor.prim_relConst hq hxy).dvd_of_dvd_mul_left hm.1
  have hQD' := (Tensor.prim_relConst hq hxy).dvd_of_dvd_mul_left hm.2
  obtain ⟨r,s,_,_,he'⟩:=exists_mul_add_mul_eq_C_resultant D (shiftBy a b D)
    le_rfl (shift_deg _ _ _).le (.inl hd)
  apply (Tensor.prim_relConst hq hr) dvd_rfl
  rw [←he']
  exact dvd_add (dvd_mul_of_dvd_left hQD r) (dvd_mul_of_dvd_left hQD' s)

theorem infinite_disjoint [Infinite k] {K:Type} [Field K] (F:k→(Polynomial K)[X])
    (hF:∀i,(F i).natDegree≠0) (hh:∀i j,i≠j→IsRelPrime (F i) (F j))
    (n:ℕ) (Q:(Polynomial K)[X]) (hq:Q≠0) (hn:Q.natDegree≤n)
    (he:∀ᶠi in cofinite,F i∣Q) : False := by
  induction n generalizing Q with
  | zero =>
    obtain ⟨i,hi⟩:=he.exists
    exact hF i (Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hi hq).trans hn))
  | succ n ih =>
    obtain ⟨i,R,hR⟩:=he.exists
    rw [hR] at hq hn
    have hr:=right_ne_zero_of_mul hq
    rw [natDegree_mul (left_ne_zero_of_mul hq) hr] at hn
    refine ih R hr (by have := hF i;omega) ?_
    have ht : ∀ᶠ j in cofinite,j≠i := by
      rw [eventually_cofinite];simpa using (Set.finite_singleton i)
    filter_upwards [ht,he] with j hj hv
    rw [hR] at hv
    exact (hh j i hj).dvd_of_dvd_mul_left hv

theorem static_free [Infinite k] (h:a=0 ∨ b=0)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hh:(liftPlane H).IsPrimitive) (he:polar k B=liftPlane H*D)
    (hd:D.natDegree≠0) (hr:resultant D (shiftBy a b D) D.natDegree D.natDegree ≠ 0)
    (hz:liftPlane «Z»≠0) : IsRelPrime D.primPart (liftPlane «Z») := by
  intro P h₁ h₂
  have hp := isPrimitive_of_dvd D.isPrimitive_primPart h₁
  by_cases hq : P.natDegree=0
  · have h' := eq_C_of_natDegree_eq_zero hq
    have hn : P.coeff 0≠0:=fun e=>hp.ne_zero (by nth_rw 1 [h'];rw [e,map_zero])
    exact (Tensor.prim_relConst hp hn) dvd_rfl (dvd_of_eq h')
  apply False.elim
  let f (t:k):=shiftBy (a*t) (b*t) P
  refine infinite_disjoint f (fun i=>by rw [show f i=shiftBy _ _ P from rfl,shift_deg];exact hq)
    (fun _ _ hv=>shift_disjoint h hb hh he hd hr hp (h₁.trans D.primPart_dvd) hv)
    _ _ hz le_rfl ?_
  apply Eventually.of_forall
  intro t
  have h' : f t ∣ (liftPlane «Z»).map (mapRingHom (walk (a*t) (b*t))) := Polynomial.map_dvd _ h₂
  rwa [lift_fixed _ (walk_fixed _ _)] at h'
end
section
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site : ι → k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Plucker.pure_parts (h : Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1) (hi : Set.InjOn site ↑I)
    (value:ι→k) :
    ∃ H D F, Parts I site value B w H D F ∧
      ∀«Z»:k[X][X],liftPlane «Z»≠0 → IsRelPrime D (liftPlane «Z») := by
  obtain ⟨H,D,hh,hD,hg⟩ := h.slice hb
  obtain ⟨W,σ,hσ,hw,hd,hI,hu,hv⟩ := h.pair (I.image site) hb
  obtain ⟨hn,hr⟩ := hg σ hσ hv
  have hn' : D ≠ 0 := by intro e;exact hn (by rw [e,natDegree_zero])
  rw [hD,Polynomial.map_mul,lift_fixed _ hσ] at hu
  have hu' := hu.strip hh hw
  have hh' : ∀«Z»:k[X][X],liftPlane «Z»≠0 → IsRelPrime D.primPart (liftPlane «Z») := by
    obtain ⟨a,b,ha,hb'⟩:=h.pick_axis hb
    obtain ⟨_,hr'⟩:=hg _ (walk_fixed a b) hb'
    exact fun _ hh₀=>static_free ha hb hh hD hn hr' hh₀
  refine ⟨H,D.primPart,D.content,⟨hh,D.isPrimitive_primPart,mt content_eq_zero_iff.mp hn',
    (by rwa [natDegree_primPart]),?_,?_⟩,hh'⟩
  · exact hD.trans ((congrArg (liftPlane H * ·) D.eq_C_content_mul_primPart).trans (mul_left_comm (liftPlane H) (C D.content) D.primPart))
  intro m N z hwt hm
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  refine residual_price (U:=D.content) (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) (m:=m) σ
    (fun i _ => ⟨hσ (site i),hσ (value i)⟩) hi' rfl hwt hd
    (fun i hI' => hI _ (mem_image_of_mem _ hI')) ?_ ?_ hm
  · rwa [←D.eq_C_content_mul_primPart]
  · rwa [←D.eq_C_content_mul_primPart,natDegree_primPart]
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
set_option backward.isDefEq.respectTransparency true
open Polynomial Cramer Flux
open scoped Classical
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {A B : Form k} {W : Fin 4 → Fin 4 → k[X]} {w : ℕ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
theorem Operates.pure (h:Operates A B W) (hp:Plucker B W w) (hd:plate B≠0)
    (he:energy A W≠0) {D:(R k)[X]} (hD:D.IsPrimitive)
    (hf:∀«Z»:k[X][X], liftPlane «Z»≠0 → IsRelPrime D (liftPlane «Z»)) :
    IsRelPrime D (energy A W) := by
  obtain ⟨s,t,hl,hr,J,«Z»,_,hi⟩ := h.twist hp hd
  have hn : C (marks W (C s) (C t))*liftPlane «Z» ≠ 0 := by
    rw [← hi]
    exact mul_ne_zero (C_ne_zero.mpr (Polynomial.map_ne_zero (mul_ne_zero hl hr))) he
  have hm := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have h₀ := (Tensor.prim_relConst hD hm).mul_right (hf «Z» (right_ne_zero_of_mul hn))
  rw [←hi] at h₀
  exact h₀.of_dvd_right (dvd_mul_left ..)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl Finset
variable {K : Type} [Field K] {P D : (Polynomial K)[X]} {a b : K} {U : (Polynomial K)} {u : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem eligible_small (hp : P.IsPrimitive) (hd : D.IsPrimitive) (hh : P.natDegree≤1)
    (h : eligible (P*D) U a b u) :
    boundPoint (P*D) D U a b u := by
  have hP := moved_full a b hp
  have hD := moved_full a b hd
  obtain ⟨s,hs,_⟩ := pick_exact hP
  obtain ⟨r,hr,_⟩ := pick_exact hD
  have hf : At (moved a b P) s ((fiber (moved a b P)).rootMultiplicity 0) := ⟨hs,rfl⟩
  have hb := hf.bounds hP
  rw [moved_natDegree] at hb
  have he : s=(fiber (moved a b P)).rootMultiplicity 0 := by omega
  have hc : s+r≤u-1 := by
    by_contra! hz
    apply h.2.2.2.2.1
    rw [map_mul]
    intro j
    exact dvd_trans (pow_dvd_pow _ (by omega)) ((hs.mul hr).low j)
  have hv := vertical_equiv.mp h.2.2.2.1
  rw [map_mul,fiber_mul] at hv
  have hprod := mul_ne_zero hP hD
  have h₁ : u≤(fiber (moved a b P)).rootMultiplicity 0+
      (fiber (moved a b D)).rootMultiplicity 0 := by
    rw [←rootMultiplicity_mul hprod,le_rootMultiplicity_iff hprod,map_zero,sub_zero]
    exact hv
  have h₂ := h.2.1
  refine ⟨h,r,hr,?_⟩
  rw [vertical_equiv]
  have h₃ : r+1 ≤ (fiber (moved a b D)).rootMultiplicity 0 := by omega
  rw [le_rootMultiplicity_iff hD,map_zero,sub_zero] at h₃
  exact h₃

variable {k : Type} [Field k] {P D E : (R k)[X]} {w : ℕ} {U : R k} {H : k[X][X]}

def Orbit.cut (o : Orbit P (C U*(liftPlane H*D)) E w)
    (hn : liftPlane H≠0) : Orbit P (C U*D) E w :=
  { o with
    den := by
      have hh : o.act.comp (mapRingHom (Aster71.Plane.Cramer.incl k)) = (stay (R k)).comp (mapRingHom (Aster71.Plane.Cramer.incl k)) := by
        apply Polynomial.ringHom_ext
        · intro x
          change o.act ((C x).map (Aster71.Plane.Cramer.incl k)) = stay (R k) ((C x).map (Aster71.Plane.Cramer.incl k))
          rw [map_C]
          exact o.scalar x
        change o.act («X».map (Aster71.Plane.Cramer.incl k)) = stay (R k) («X».map (Aster71.Plane.Cramer.incl k))
        rw [map_X,o.vel]
      have he : (liftPlane H).map o.act=(liftPlane H).map (stay (R k)) := by
        simp only [liftPlane,Polynomial.map_map,hh]
      have hm : (liftPlane H).map (stay (R k)) ≠ 0 :=
        (map_ne_zero_iff (mapRingHom (stay (R k))) (Polynomial.map_injective _
          ((up_injective _).comp C_injective))).mpr hn
      have h := o.den
      simp only [Polynomial.map_mul,he] at h
      apply mul_right_cancel₀ hm
      simp only [Polynomial.map_mul]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h }
end
section
open Finset Tensor Koala29.Contact.Syl
variable {K : Type} [Field K] {P A E R Q D : (Polynomial K)[X]} {U «Z» V : (Polynomial K)} {e d n r : ℕ}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
theorem bound_direct (he : e≠0) (hp : R.natDegree≤e) (hf : R.IsPrimitive) (hs : R∣P)
    (ha : A.natDegree≤d) (hd : D.natDegree≤d) (hn : resultant R D e d ≠ 0)
    (hv : C V∣pencil R A D e d)
    (hU : U≠0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i)) :
    (I.filter fun i => boundPoint P R U (site i) (value i) (μ i)).card + V.natDegree ≤ (resultant R D e d).natDegree := by
  have hD : D≠0 := by
    intro h
    rw [h,resultant_zero_right,zero_pow he,zero_mul] at hn
    contradiction
  obtain ⟨f,hf'⟩ := hv
  have ht := pencil_coeff R A D e d
  rw [hf',coeff_C_mul] at ht
  rw [← ht] at hn ⊢
  have hV := left_ne_zero_of_mul hn
  have h₀ := right_ne_zero_of_mul hn
  rw [natDegree_mul hV h₀,add_comm V.natDegree]
  have hb := pencil_dvd he hp ha hd hD
  rw [hf',blend_scalar] at hb
  have hc := (prim_relConst hf hV).dvd_of_dvd_mul_left hb
  apply Nat.add_le_add_right
  let J := I.filter fun i => boundPoint P R U (site i) (value i) (μ i)
  have hJ : Set.InjOn site ↑J := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' : ∑ _i∈J,(1:ℕ) ≤ (f.coeff e).natDegree := by
    apply charge_length h₀ hJ
    intro i h
    obtain ⟨hi',hr⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz⟩ := hm i hi'
    rw [pow_one]
    exact bound_share hc hU hr hs hx (hy (lt_of_lt_of_le (by decide : 0<2) hr.1.2.1)) hz
  simpa [J] using ht'


variable [Infinite K]
theorem tangent_small (t : Tangent A (C U * P) E «Z» d)
    (hU : U ≠ 0) (he : e ≠ 0) (hp : P.natDegree=e) (hf : R.IsPrimitive)
    (hgR : Glide t.act R) (hrd : R.natDegree=r) (hr₀ : r≠0) (hP : P=Q*R)
    (ha : A.natDegree ≤ d) (hd : E.natDegree ≤ d)
    (hr : resultant R A r d ≠ 0) (hn : resultant R E r d ≠ 0)
    (hk : resultant P P.derivative e (e-1) ≠ 0) (hz : «Z» ≠ 0)
    (hx : (resultant R E r d).natDegree ≤ (resultant R A r d).natDegree + n)
    (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) E) (μ i)) :
    ∃ q : (Polynomial K), q ≠ 0 ∧ q ∣ resultant P A e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime «Z» q ∧
      (I.filter fun i => boundPoint P R U (site i) (value i) (μ i)).card ≤ q.natDegree+n := by
  have hp' : P ≠ 0 := fun h => he (hp.symm.trans (by simp [h]))
  obtain ⟨pu,pp⟩ := t.fixed.split t.lift (mul_ne_zero (by simpa using hU) hp')
  let J := P.leadingCoeff * resultant P P.derivative e (e-1) * U * «Z»
  have hj : J ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hp') hk) hU) hz
  have hs : Pure t.act J :=
    ((pp.leading.mul (pp.result pp.deriv _ _)).mul pu).mul t.mesh
  obtain ⟨G,q,hg,hq,b,hG⟩ := peel_fixed J hr
  have hG' : G ∣ resultant R A r d := by rw [hg];exact dvd_mul_right ..
  have hq' : q ∣ resultant R A r d := by rw [hg];exact dvd_mul_left ..
  have hcp := (isRelPrime_iff_isCoprime.mp hq).symm
  unfold J at hcp
  simp only [IsCoprime.mul_left_iff] at hcp
  obtain ⟨⟨⟨hc,hk'⟩,hu⟩,hz'⟩ := hcp
  have hp₀ := hp'
  rw [hP] at hp₀
  have hq₁ : q ∣ resultant P A e d := by
    rw [←hp,hP,natDegree_mul (left_ne_zero_of_mul hp₀) (right_ne_zero_of_mul hp₀),
      resultant_mul_left _ _ _ _ ha,hrd]
    exact dvd_mul_of_dvd_right hq' _
  refine ⟨q,ne_zero_of_dvd_ne_zero hr hq',hq₁,hc,hk',hu,hz',?_⟩
  have hdvd := pencil_saved t.lift hgR t.line
    (Pure.of_dvd t.lift (pow_ne_zero _ hj) (hs.pow b) hG)
    hG' (ne_zero_of_dvd_ne_zero hr hG') hrd ha hd
  have ht := bound_direct hr₀ hrd.le hf (show R∣P by rw [hP];exact dvd_mul_left ..) ha hd hn hdvd hU hi hm
  rw [hg,natDegree_mul (ne_zero_of_dvd_ne_zero hr hG') (ne_zero_of_dvd_ne_zero hr hq')] at hx
  rw [add_comm] at ht
  rw [add_assoc] at hx
  exact Nat.le_of_add_le_add_left (ht.trans hx)

end
section
open Koala29.Contact.Syl Tensor Finset
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] [Infinite k] {A B : Form4 k}
    {E D : (R k)[X]} {H : k[X][X]} {r : ℕ} {U : R k} {w e d N : ℕ} {«Z» : k[X]}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Track.short (t : Track A B E w)
    (ha : degreeOf 2 A ≤ 1 ∧ degreeOf 3 A ≤ 1)
    (hb : degreeOf 2 B ≤ 1 ∧ degreeOf 3 B ≤ 1)
    (hB : polar k B = C U * (liftPlane H * D)) (hu : U ≠ 0)
    (hh : (polar k A).natDegree ≤ d) (he : e ≠ 0) (hp : (liftPlane H * D).natDegree=e)
    (hf : (liftPlane H).IsPrimitive) (hl : (liftPlane H).natDegree ≤ 1)
    (hg : D.IsPrimitive) (hd₀ : D.natDegree=r) (hr₀ : r ≠ 0) (hn : IsRelPrime D E)
    (hr : resultant D (polar k A) r d ≠ 0)
    (hk : resultant (liftPlane H * D) (liftPlane H * D).derivative e (e-1) ≠ 0)
    (hz : «Z» ≠ 0) (hi : Set.InjOn site ↑I) (hs : I.card ≤ 2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ q : R k, q ≠ 0 ∧ q ∣ resultant (liftPlane H * D) (polar k A) e d ∧
      IsCoprime (liftPlane H * D).leadingCoeff q ∧ IsCoprime (resultant (liftPlane H * D) (liftPlane H * D).derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) q ∧
      (I.filter fun i => eligible (liftPlane H * D) U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min q.natDegree (2*N) + e*w := by
  letI : Infinite (Frozen k) := Infinite.of_injective _ (Aster71.Plane.Cramer.incl k).injective
  obtain ⟨o⟩ := t.orbit ha hb
  have hd := o.dash hh
  have hv : resultant D E r d ≠ 0 := by
    rw [←hd₀]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hd hn
  have hS : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((Aster71.Plane.Cramer.incl k).injective h)
  have hz' : «Z».map (Aster71.Plane.Cramer.incl k) ≠ 0 := Polynomial.map_ne_zero hz
  rw [hB] at o
  have hm : ∀ i∈I,
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A)) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X» * moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (polar k A) -
        «X»*moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (C U * (liftPlane H * D))) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i) := by
    intro i hI
    obtain ⟨h₀,_,h₁⟩ := center_contact_pow (ht i hI)
    rw [hB] at h₁
    have hc (h : 0<μ i) := h₁ h
    refine ⟨h₀,fun hx => by simpa [show μ i-1+2=μ i+1 by omega] using hc hx,?_⟩
    by_cases h : μ i=0
    · rw [h]
      exact ordinary_zero _
    apply o.radial
    simpa [show μ i-1+2=μ i+1 by omega] using hc (by omega)
  have hgR : Glide (o.tangent «Z» d).act D :=
    (((o.cut hf.ne_zero).tangent «Z» d).fixed.split (o.cut hf.ne_zero).lift
      (mul_ne_zero (C_ne_zero.mpr hu) hg.ne_zero)).2
  obtain ⟨q,hq,hr',hc,hk',hu',hx,hw⟩ :=
    tangent_small (o.tangent «Z» d) hu he hp hg hgR hd₀ hr₀ rfl hh hd hr hv hk hz'
      ((o.cut hf.ne_zero).peak hu hr hv) hS
      (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hm
  refine ⟨q,hq,hr',hc,hk',hu',hx,?_⟩
  have hy := (card_filter_le I (fun i =>
    eligible (liftPlane H * D) U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))).trans hs
  have hw' := card_le_card (show
      (I.filter (fun i => eligible (liftPlane H*D) U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))) ⊆
      I.filter (fun i => boundPoint (liftPlane H*D) D U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))
      from fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
        eligible_small hf hg hl (mem_filter.mp hi).2⟩)
  have hw₀ := Nat.mul_le_mul_right w (show r≤e by
    rw [←hp,natDegree_mul hf.ne_zero hg.ne_zero,hd₀]
    omega)
  omega
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
section
open Tensor Koala29.Contact.Syl Finset
variable {k : Type} [Field k] [Infinite k] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m N h p q : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.short (z : Parts I site value B w H D F) {A : Form4 k} {E : (R k)[X]}
    (t : Track A B E w)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1 ∧ MvPolynomial.degreeOf 3 A ≤ 1)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi : Set.InjOn site ↑I) (hd : (liftPlane H).natDegree=p) (he : D.natDegree=q)
    (hl : 3≤p+q) (hh : (polar k A).natDegree≤p+q+2)
    (hr : IsRelPrime (polar k A) (polar k B))
    (hcast : ((p+q:ℕ):Frozen k)≠0)
    (hk : IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative)
    (hn : IsRelPrime D E) (hh₀ : (liftPlane H).natDegree ≤ 1)
    {«Z» : k[X]} (hz : «Z»≠0) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := liftPlane H * D
    ∃ f : R k, f ≠ 0 ∧ f ∣ resultant P (polar k A) (p+q) (p+q+2) ∧
      IsCoprime P.leadingCoeff f ∧ IsCoprime (resultant P P.derivative (p+q) (p+q-1)) f ∧
      IsCoprime F f ∧ IsCoprime («Z».map (Aster71.Plane.Cramer.incl k)) f ∧
      (I.filter fun i => eligible P F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
        min f.natDegree (2*N) + (p+q)*w := by
  have hp : (liftPlane H * D).natDegree=p+q := by
    rw [natDegree_mul z.hp.ne_zero z.hq.ne_zero,hd,he]
  have hi' := (simple_axis (by omega : 2≤p+q) hp hcast hk).2.2
  rw [z.eq] at hr
  have hu := Koala29.Contact.resultant_ne_of_isRelPrime
    (Nat.pos_of_ne_zero z.hpos) hh
    (hr.symm.of_dvd_left (show D∣C F*(liftPlane H*D) by
      exact ⟨C F*liftPlane H, by ring⟩))
  exact t.short ha hb z.eq z.hu hh (by omega) hp z.hp hh₀ z.hq rfl z.hpos hn hu hi' hz hi hs ht
end
section
open Finset Lens Lens.Sieve Lens.Sieve.River
variable {k ι : Type} [Field k] [CharP k 2130706433] {Γ : Finset k} {g : k → Polynomial k}
  {S T : k → k} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
  {A B : Form4 k} {e h D b L n m : ℕ}
open Polynomial Tensor Koala29.Contact.Syl
variable [Infinite k] {W : Fin 4 → Fin 4 → k[X]} {w : ℕ} {E D : (R k)[X]} {F : R k}
  {H : k[X][X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Scene.slim (z : Scene Γ g S T I site value A B μ e h)
    (he : 4≤e) (he' : e≤5) (hB : (polar k B).natDegree=e)
    (hwt : weighted (polar k A) 132162 (altitude 132162 (law A B)) ∧
      weighted (polar k B) 132162 (altitude 132162 (law A B)-132162))
    (hr : IsRelPrime A B) (hg : Grant A B I site e)
    (hp : Plucker B W w) (t : Track A B E w)
    (parts : Parts I site value B w H D F)
    (hf : 2≤(liftPlane H).natDegree → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hd₀ : D.natDegree≠1) (hc : (liftPlane H).natDegree≤1 →
      IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative ∧ IsRelPrime D E) :
    False := by
  have hd : (liftPlane H).natDegree+D.natDegree=e := by
    rwa [parts.eq,natDegree_C_mul parts.hu,natDegree_mul parts.hp.ne_zero parts.hq.ne_zero] at hB
  have hj := z.data.inj
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];exact z.chart.y
  have h₁ := polar_prime hr
  have h₂ := z.data.lower
  have hh := z.height
  rw [mul_comm 132162] at hh
  obtain ⟨hx,hy⟩ := hwt
  rw [hh] at hx hy
  have go (m : ℕ)
      (h₄ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
        (I.filter fun i => eligible (liftPlane H * D) F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
          (μ i)).card ≤ m+e*w)
      (h₅ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1 →
        Supply A B (lock I site e) e (slots e) 132162 m) : False := by
    refine z.no he he' parts.hpos hd ?_ h₅
    refine parts.paid hp z.chart.n hj rfl rfl (by omega)
      (fun i hI => center_contact_pow (h₂ i hI))
      (by rw [hd];exact ha) (by rw [hd];exact hx) (by rw [hd];exact hy) h₁
      (fun j hl hu => small_degree hl (by omega)) hf ?_
    rw [hd]
    exact h₄
  by_cases h₃ : D.natDegree=1 ∨ (liftPlane H).natDegree≤1
  · have hz : lock I site e ≠ 0 := by
      unfold lock
      split <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
    have h₃ := h₃.resolve_left hd₀
    have ht := parts.short t z.chart.m z.chart.n hj rfl rfl (by omega) (by rw [hd]; exact ha)
      h₁ (small_degree (by omega) (by omega)) (hc h₃).1 (hc h₃).2 h₃ hz
      (z.high.trans (by decide : 262144≤2*132162)) h₂
    rw [hd] at ht
    obtain ⟨f,hf,hq,hl,hk,hU,hZ,hh⟩ := ht
    have hy' : (liftPlane H * D).natDegree=e := by
      rw [natDegree_mul parts.hp.ne_zero parts.hq.ne_zero,hd]
    exact go _ (fun _ => hh) (fun _ => hg _ _ f hf (by omega) hy' parts.eq ha hq hl hk hU hZ)
  exact go 0 (fun h => (h₃ h).elim) (fun h => (h₃ h).elim)
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Firm.flux_slim (h : Firm Γ g S T I site value A B)
    (he : 4≤e) (he' : e≤5) (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e) (hp : Plucker B W w) (t : Flux.Track A B E w)
    (parts : Parts I site value B w H D F)
    (hf : 2≤(liftPlane H).natDegree → IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hd₀ : D.natDegree≠1) (hc : (liftPlane H).natDegree≤1 →
      IsRelPrime (liftPlane H * D) (liftPlane H * D).derivative ∧ IsRelPrime D E) :
    False := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hl : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB]
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ' := (radial_budget (μ:=μ) h.reduced h.live hd hB le_rfl h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨q,_⟩ := h.sieve_data hd hμ
  have hw : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hd hl,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,h.degrees,q.zero⟩
  have hi : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have z : Flux.Scene Γ g S T I site value A B μ e r :=
    ⟨ht,hw,Lens.Sieve.River.cuts_of_firm h hd,h.hits,hi,h.size,hμ',hr⟩
  refine z.slim he he' hB (polar_weights A B 132162) h.reduced ?_ hp t parts hf hd₀ hc
  intro P u f h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact Lens.Sieve.River.copy_supply (Cramer.Sieve.Gulf.grant h₀ h₁ h₂ h₃ h₄ h₅ h₆
    h₇ h₈ h₉ (slots e) 132162)

open Cross

private theorem merge_rel {L:Type} [Field L] {f g h₀ : (Polynomial (Polynomial L))} (h : IsRelPrime f h₀) (i : IsRelPrime g h₀) :
    IsRelPrime (f*g) h₀ := h.mul_left i

theorem Firm.flux_linear (h : Firm Γ g S T I site value A B)
    (he : 4≤e) (he' : e≤5) (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e) (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0)
    (hs : ∀ P : (Flux.R k)[X], P ∣ polar k B → P.IsPrimitive → IsRelPrime P P.derivative) :
    ∃ H D F, Parts I site value B w H D F ∧ D.natDegree=1 ∧ IsRelPrime D (energy A W) ∧
      ¬ IsRelPrime (liftPlane H) (energy A W) := by
  obtain ⟨H,D,F,z,hf⟩ := hp.pure_parts h.den.2 h.sites value
  have h₁ : liftPlane H * D ∣ polar k B := z.eq.symm ▸ dvd_mul_left (liftPlane H * D) (Polynomial.C F)
  have h₂ : liftPlane H ∣ polar k B := (dvd_mul_right (liftPlane H) D).trans h₁
  have hr := ho.pure hp hD hE z.hq hf
  refine ⟨H,D,F,z,?_,hr,?_⟩
  · by_contra hn
    exact h.flux_slim he he' hd hB hp t z (fun _ => hs _ h₂ z.hp) hn
      (fun _ => ⟨hs _ h₁ (z.hp.mul z.hq),hr⟩)
  intro hn
  have h₃ := merge_rel hn hr
  exact h.flux_parts he he' hd hB hp t z (fun _ => hs _ h₂ z.hp)
    (fun _ => ⟨hs _ h₁ (z.hp.mul z.hq),h₃⟩)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
variable {ι : Type} {I : Finset ι} {μ : ι→ℕ} {h m : ℕ}
private def u : Frame := ⟨1016,302,14211,740,1323,0⟩
private def v : Frame := ⟨141,74,14737,100,154,25⟩
private def b : Wage := ⟨1000003311700602312,113622360090707744,500000000000000000,0,125000000000000000⟩
private def r (i:ℕ) := [0, 0, 227244720181415488, 465867080272123232, 965867080272123232, 1681737472244848776, 2181737472244848776].getD i 0

private theorem test : Inspect b 3 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    4294*u.right 5 i + 479570*v.right 5 i ≤
    4294*u.left 5 i + 479570*v.left 5 i + r i + 567608025733802353168 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale51 (z : Waged I μ 3 1 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨1016,302,14211,740,1323,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨141,74,14737,100,154,25⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 3 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
