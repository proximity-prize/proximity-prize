import ProximityPrize.SubmissionLower.QuadFocusProportional
import ProximityPrize.SubmissionLower.TwinJetJoin17
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxCubicCost
import ProximityPrize.SubmissionLower.QuadLoomFluxSevenOdd
import ProximityPrize.SubmissionLower.QuadLoomFluxSevenEven
import ProximityPrize.SubmissionLower.QuadTensorAmberRate
import ProximityPrize.SubmissionLower.QuadCoalGlide
import ProximityPrize.SubmissionLower.QuadLoomFluxFare611
import ProximityPrize.SubmissionLower.MidFulfilled
import ProximityPrize.SubmissionLower.EntryTrailFinal
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeWr
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadJetAltitude
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Flux
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

theorem center_match (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (ht:∀r s,blade B 5 4 r s=0) (σ:Frozen k→+*Frozen k) (hσ:∀z:k,σ (Aster71.Plane.Cramer.incl k z)=Aster71.Plane.Cramer.incl k z) :
    let E:=polar k B
    E.coeff 5*(E.coeff 4).map σ-E.coeff 4*(E.coeff 5).map σ=0:=by
  by_cases hn:(polar k B).coeff 5=0
  · simp [hn]
  obtain ⟨f,g,b,_,_,_,hf,hg⟩:=weave_cut hb ht hn
  have he:σ.comp (Aster71.Plane.Cramer.incl k)=Aster71.Plane.Cramer.incl k:=by ext z;exact hσ z
  dsimp only
  rw [hf,hg,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,he]
  ring

theorem weave_add (f g:Fin 4→k[X]) (c:k) :
    weave (fun i=>f i+C c*g i)=weave f+C (Aster71.Plane.Cramer.incl k c)*weave g:=by
  rw [weave,weave,weave,Finset.mul_sum,←Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [Polynomial.map_add,Polynomial.map_mul,map_C]
  ring

theorem aim_vanish {K:Type} [Field K] {E:(Polynomial K)[X]} {x y:K}
    (he:E.natDegree=5) (hv:vertical_order (moved x y E) 5) :
    (E.coeff 4+C (5*y)*E.coeff 5).eval x=0:=by
  have hl:=aim_pass (D:=1) (f:=E.coeff 5) (g:=E.coeff 4) he (one_mul _).symm (one_mul _).symm
  have hm:=Tensor.center_pass (e:=4) hv 0
  rw [hl,map_one,one_mul,Nat.sub_zero,pow_one,X_dvd_iff,moved_def,taylor_coeff_zero,
    aim,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,map_C,eval_add,
    eval_mul,eval_C,eval_X,eval_C] at hm
  change (taylor x (5*E.coeff 5)*C y+taylor x (E.coeff 4)).coeff 0=0 at hm
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,←coeff_zero_eq_eval_zero,
    ←coeff_zero_eq_eval_zero,taylor_coeff_zero,taylor_coeff_zero,eval_mul] at hm
  rw [eval_add,eval_mul,eval_C]
  norm_num at hm
  linear_combination hm

end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open Tensor.Segre.Frame
open QuadTaylor.Singular.Fine.Arrow.Cross (energy)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000
namespace Turning
variable {k:Type} [Field k] [CharP k 2130706433] [Infinite k] {A B:Form4 k}
    {ι:Type} {I:Finset ι} {site value:ι→k} {μ:ι→ℕ} {a:ι→Mark}
    {W:Fin 4→Fin 4→k[X]} {mode w N h m:ℕ} {U:R k} {P Q:(R k)[X]}

theorem rates (g:Tensor.Segre.Frame.Scene A B W) (hp:Plucker B W w)
    (hc:gates I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ (polar k A) (polar k B))
    (ho:∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
      (energy A W)) (μ i))
    (hw:weighted (polar k B) N (5*N+h))
    (σ:Frozen k→+*Frozen k) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:mode≤2) (h1:mode=1 → ((arms W).push B 1).coeff 5≠0)
    (h2:mode=2 → ∀r s,blade B 5 4 r s=0) :
    ∃ E:R k, E≠0 ∧ E.natDegree+lapse mode*w+10*h ≤ 5*w+high mode*h ∧
      ∀i∈I,Gain (polar k B) σ E (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) mode (μ i) := by
  letI : CharP (Frozen k) 2130706433 := charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective _
  letI : NeZero (2:k):=⟨by simpa using
    (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp⟩
  have hn:=(g.alive.wr g.moving).1
  have hd:=(low_arms hp.bound).2.2
  interval_cases mode
  · refine ⟨(arms W).wrL,hn,by simp [lapse,high] <;> omega,?_⟩
    intro i hi hf hv hq
    obtain ⟨ha,hb,hx⟩:=hc i hi
    exact g.rule.visit (by omega) (by omega) g.alive g.moving hv g.pair ha hb hx
      (ho i hi) g.faceB g.top g.size hq (fun hh=>by omega) σ hσ
  · refine ⟨(arms W).wrL*((arms W).push B 1).coeff 5,mul_ne_zero hn (h1 rfl),?_,?_⟩
    · have hz:=apex g.hb hp.bound g.top hw
      have hs:=(natDegree_mul_le ..).trans (Nat.add_le_add hd hz)
      simp [lapse,high]
      omega
    intro i hi hf hv hq
    rw [eval_mul] at hv
    obtain ⟨ha,hb,hx⟩:=hc i hi
    exact g.rule.visit (by omega) (by omega) g.alive g.moving (left_ne_zero_of_mul hv)
      g.pair ha hb hx (ho i hi) g.faceB g.top g.size hq (fun _=>right_ne_zero_of_mul hv) σ hσ
  refine ⟨1,one_ne_zero,by simp [lapse,high] <;> omega,?_⟩
  intro i hi hf hv hq
  have hu:μ i=4:=by omega
  obtain ⟨ha,hb,hx⟩:=hc i hi
  have he:=hx (by omega)
  rw [hu] at ha hb he hq ⊢
  exact aligned _ _ g.top hq (Double.of_gate (by decide:2≤4) ha hb he).toHeavy
    σ (hσ _) (hσ _) (center_match g.hb (h2 rfl) σ hσ)

end Turning
end
section
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
section
set_option synthInstance.maxSize 4096

open Tensor.Segre
variable {S:Type} [CommRing S]

def hook (u v:Fin 4→S) (i j:Fin 4) : S := u i*v j-u j*v i
def bend (i j:Fin 4) : Fin 4 :=
  ![![0,0,2,2],![1,1,3,3],![0,0,2,2],![1,1,3,3]] i j


def unfoldRow (q:Aster71.Plane.Cramer.Tensor.Segre.Frame S) (x:Fin 4→S) : Fin 4→S :=
  ![q.f*(q.m*x 0-q.s*x 1)-q.t*(q.m*x 2-q.s*x 3),
    q.f*(x 1-q.l*x 0)-q.t*(x 3-q.l*x 2),
    (q.m*x 2-q.s*x 3)-q.n*(q.m*x 0-q.s*x 1),
    (x 3-q.l*x 2)-q.n*(x 1-q.l*x 0)]

theorem unfold_act (q:Aster71.Plane.Cramer.Tensor.Segre.Frame S) (x:Fin 4→S) (i:Fin 4) :
    unfoldRow q (q.act x) i=(q.m-q.s*q.l)*(q.f-q.t*q.n)*x i:=by
  fin_cases i <;> simp [unfoldRow,Frame.act,roll,Tensor.Segre.flip] <;>ring

theorem unfold_hook (q:Aster71.Plane.Cramer.Tensor.Segre.Frame S) (x y:Fin 4→S) (i j:Fin 4) :
    hook (unfoldRow q (q.act x)) (unfoldRow q (q.act y)) i j =
      ((q.m-q.s*q.l)*(q.f-q.t*q.n))^2*hook x y i j:=by
  simp only [hook,unfold_act];ring

end
section
set_option synthInstance.maxSize 4096

open Tensor.Segre
variable {K:Type} [Field K]

theorem act_deriv (q:Aster71.Plane.Cramer.Tensor.Segre.Frame (Polynomial K)) (x:Fin 4→(Polynomial K))
    (hl:q.m-q.s*q.l≠0) (hr:q.f-q.t*q.n≠0)
    (hs:q.s.derivative=0) (ht:q.t.derivative=0)
    (h₁:q.act x 1=0) (h₂:q.act x 2=0) (h₃:q.act x 3=0) :
    let y:=fun i=>(x i).derivative
    (q.m-q.s*q.l)*q.act y 1+(q.l.derivative*q.m-q.m.derivative*q.l)*q.act x 0=0 ∧
    (q.f-q.t*q.n)*q.act y 2+(q.n.derivative*q.f-q.f.derivative*q.n)*q.act x 0=0 ∧
    q.act y 3=0:=by
  have d₁:=congrArg derivative h₁
  have d₂:=congrArg derivative h₂
  have d₃:=congrArg derivative h₃
  dsimp only
  simp [Frame.act,roll,Tensor.Segre.flip,derivative_mul,hs,ht] at h₁ h₂ h₃ d₁ d₂ d₃ ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination (q.m-q.s*q.l)*d₁-(q.m.derivative-q.s*q.l.derivative)*h₁
  · linear_combination (q.f-q.t*q.n)*d₂-(q.f.derivative-q.t*q.n.derivative)*h₂
  have p₀:q.l*x 0+q.m*x 1=0:=by
    apply mul_left_cancel₀ hr
    linear_combination q.f*h₁-q.t*h₃
  have p₁:q.l*x 2+q.m*x 3=0:=by
    apply mul_left_cancel₀ hr
    linear_combination h₃-q.n*h₁
  have p₂:q.n*x 0+q.f*x 2=0:=by
    apply mul_left_cancel₀ hl
    linear_combination q.m*h₂-q.s*h₃
  have p₃:q.n*x 1+q.f*x 3=0:=by
    apply mul_left_cancel₀ hl
    linear_combination h₃-q.l*h₂
  linear_combination d₃-q.n.derivative*p₀-q.f.derivative*p₁-q.l.derivative*p₂-q.m.derivative*p₃

theorem act_twins (q:Aster71.Plane.Cramer.Tensor.Segre.Frame (Polynomial K)) (x:Fin 4→(Polynomial K))
    (hl:q.m-q.s*q.l≠0) (hr:q.f-q.t*q.n≠0)
    (hs:q.s.derivative=0) (ht:q.t.derivative=0)
    (h₀:q.act x 0≠0)
    (h₁:q.act x 1=0) (h₂:q.act x 2=0) (h₃:q.act x 3=0)
    (hn:q.l.derivative*q.m-q.m.derivative*q.l≠0)
    (he:(q.l.derivative*q.m-q.m.derivative*q.l)*(q.f-q.t*q.n)=
        (q.n.derivative*q.f-q.f.derivative*q.n)*(q.m-q.s*q.l)) :
    let y:=fun i=>(x i).derivative
    q.act y 1≠0 ∧ q.act y 1=q.act y 2 ∧ q.act y 3=0:=by
  obtain ⟨h1,h2,h3⟩:=act_deriv q x hl hr hs ht h₁ h₂ h₃
  refine ⟨?_,?_,h3⟩
  · intro hz
    rw [hz,mul_zero,zero_add] at h1
    exact mul_ne_zero hn h₀ h1
  apply mul_left_cancel₀ (mul_ne_zero hl hr)
  linear_combination (q.f-q.t*q.n)*h1-(q.m-q.s*q.l)*h2-q.act x 0*he

end
section
set_option synthInstance.maxSize 4096

open Tensor.Segre
variable {S:Type} [CommRing S]

theorem mirror_cut (q:Aster71.Plane.Cramer.Tensor.Segre.Frame S) (a b c d h t e:S) (i j:Fin 4) :
    (a*d-b*c)*hook (unfoldRow q ![h,0,0,0]) (unfoldRow q ![t,e,e,0]) (bend i j) (bend j i)=
    h*e*hook (unfoldRow q ![a,b,-b,0]) (unfoldRow q ![c,d,-d,0]) i j:=by
  fin_cases i <;> fin_cases j <;> simp [unfoldRow,hook,bend] <;>ring

theorem mirror_identity [IsDomain S] (q:Aster71.Plane.Cramer.Tensor.Segre.Frame S) (hs:q.m-q.s*q.l≠0) (ht:q.f-q.t*q.n≠0)
    (x y u v:Fin 4→S)
    (hx:q.act x 1=0) (hy:q.act x 2=0) (hz:q.act x 3=0)
    (he:q.act y 1=q.act y 2) (hf:q.act y 3=0)
    (hu:q.act u 1+q.act u 2=0) (hu':q.act u 3=0)
    (hv:q.act v 1+q.act v 2=0) (hv':q.act v 3=0)
    (i j:Fin 4) :
    hook (q.act u) (q.act v) 0 1*hook x y (bend i j) (bend j i)=
    q.act x 0*q.act y 1*hook u v i j:=by
  have hx₀:![q.act x 0,0,0,0]=q.act x:=by funext r;fin_cases r <;> simp [hx,hy,hz]
  have hy₀:![q.act y 0,q.act y 1,q.act y 1,0]=q.act y:=by funext r;fin_cases r <;> simp [he,hf]
  have hrow (z:Fin 4→S) (hz₁:q.act z 1+q.act z 2=0) (hz₂:q.act z 3=0) :
      ![q.act z 0,q.act z 1,-q.act z 1,0]=q.act z:=by
    have h₃:=neg_eq_of_add_eq_zero_right hz₁
    funext r;fin_cases r <;> simp [hz₂,h₃]
  have hm:=mirror_cut q (q.act u 0) (q.act u 1) (q.act v 0) (q.act v 1)
    (q.act x 0) (q.act y 0) (q.act y 1) i j
  rw [hx₀,hy₀,hrow u hu hu',hrow v hv hv',unfold_hook,unfold_hook] at hm
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hs ht))
  unfold hook at *
  linear_combination hm

end
section
set_option synthInstance.maxSize 4096

open Tensor.Segre QuadTaylor.Singular.Fine.Arrow.Cross
variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}
variable {b:Fin 4→k[X]} {f:k[X]}

theorem map_act {S:Type} [CommRing S] (q:Tensor.Segre.Frame S) (x:Fin 4→S[X]) (i:ℕ) (j:Fin 4) :
    (((q.along C).act x) j).coeff i=q.act (fun r=>(x r).coeff i) j:=by
  fin_cases j <;> simp [Tensor.Segre.Frame.act,Tensor.Segre.Frame.along,roll,Tensor.Segre.flip,coeff_C_mul]

theorem row_act (q:Tensor.Segre.Frame (R k)) (B:Form4 k) (i:ℕ) (j:Fin 4) :
    (q.push B j).coeff i=q.act (spreadMap k ∘ panel B i) j:=by
  rw [Tensor.Segre.Frame.push,map_act]
  simp only [Tensor.Segre.Frame.panel_flat,Function.comp_def]

theorem act_scale {S:Type} [CommRing S] (q:Tensor.Segre.Frame S) (x:Fin 4→S) (s:S) (j:Fin 4) :
    q.act (fun i=>s*x i) j=s*q.act x j:=by
  fin_cases j <;> simp [Tensor.Segre.Frame.act,roll,Tensor.Segre.flip] <;> ring

theorem row_shape {q:Tensor.Segre.Frame (R k)} (hc:q.push B 1+q.push B 2=0) (hk:q.push B 3=0) (i:ℕ) :
    q.act (spreadMap k ∘ panel B i) 1+q.act (spreadMap k ∘ panel B i) 2=0 ∧
    q.act (spreadMap k ∘ panel B i) 3=0:=by
  rw [←row_act,←row_act,←row_act,←coeff_add,hc,hk]
  simp

theorem row_head {q:Tensor.Segre.Frame (R k)}
    (h5:∀i,panel B 5 i=f*b i)
    (h₀:(q.push B 0).coeff 5≠0)
    (hz:(q.push B 1).coeff 5=0)
    (hc:q.push B 1+q.push B 2=0) (hk:q.push B 3=0) :
    let x:=spreadMap k ∘ b
    q.act x 0≠0 ∧ q.act x 1=0 ∧ q.act x 2=0 ∧ q.act x 3=0:=by
  have hf:∀j,(q.push B j).coeff 5=spreadMap k f*q.act (spreadMap k ∘ b) j:=by
    intro j
    rw [row_act,←act_scale]
    simp only [Function.comp_def,h5,map_mul]
  have hy:=congrArg (fun p=>(p:(R k)[X]).coeff 5) hc
  simp only [coeff_add,hz,zero_add,coeff_zero] at hy
  have ht:=congrArg (fun p=>(p:(R k)[X]).coeff 5) hk
  simp only [coeff_zero] at ht
  rw [hf] at h₀ hz hy ht
  have hn:=left_ne_zero_of_mul h₀
  exact ⟨right_ne_zero_of_mul h₀,(mul_eq_zero.mp hz).resolve_left hn,
    (mul_eq_zero.mp hy).resolve_left hn,(mul_eq_zero.mp ht).resolve_left hn⟩

end
section
set_option synthInstance.maxSize 4096

open Tensor.Segre QuadTaylor.Singular.Fine.Arrow.Cross
variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}
variable {b:Fin 4→k[X]} {f:k[X]}

def spine (b:Fin 4→k[X]) (r s:Fin 4) : k[X] :=
  hook b (fun i=>(b i).derivative) (bend r s) (bend s r)

theorem spread_spine (r s:Fin 4) :
    spreadMap k (spine b r s) =
    hook (spreadMap k ∘ b) (fun i=>(spreadMap k (b i)).derivative) (bend r s) (bend s r):=by
  simp [spine,hook,spreadMap,derivative_map]

theorem spread_hook {i j:ℕ} (r s:Fin 4) :
    hook (spreadMap k ∘ panel B i) (spreadMap k ∘ panel B j) r s=
    spreadMap k (blade B i j r s):=by
  simp [hook,blade]

theorem spine_main (hp:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (h5:∀i,panel B 5 i=f*b i) (h₀:(polar k B).coeff 5≠0)
    (hz:((Tensor.Segre.Frame.arms W).push B 1).coeff 5=0)
    (hc:((Tensor.Segre.Frame.arms W).push B 1)+((Tensor.Segre.Frame.arms W).push B 2)=0)
    (hk:((Tensor.Segre.Frame.arms W).push B 3)=0)
    (hv:((Tensor.Segre.Frame.arms W).push (MvPolynomial.pderiv 0 B) 3)=0)
    (hn:let q:=Tensor.Segre.Frame.arms W; q.l.derivative*q.m-q.m.derivative*q.l≠0)
    (hm:Tensor.Segre.Frame.Mobile (Tensor.Segre.Frame.arms W))
    (hsw:∃ α β δ:(RatFunc (Frozen k))[X], Tensor.Segre.Frame.Swift (k:=k) (Tensor.Segre.Frame.arms W) α β α δ ∧ α≠0) :
    ∃u:k[X],u≠0 ∧ ∀i j,spine b i j=u*W i j:=by
  let q:=Tensor.Segre.Frame.arms W
  have hq:(q.push B 0).coeff 5≠0:=by
    rw [Tensor.Segre.Frame.push_base (q:=q) (B:=B) hb rfl rfl]
    exact h₀
  obtain ⟨h0,h1,h2,h3⟩:=row_head (q:=q) h5 hq hz hc hk
  obtain ⟨α,β,δ,hα,_⟩:=hsw
  let x:=spreadMap k ∘ b
  let y:=fun i=>(x i).derivative
  obtain ⟨hN,hE,hF⟩:=act_twins q x hm.left hm.right hm.s hm.t h0 h1 h2 h3 hn hα.scale.1
  obtain ⟨i,j,u,hu,hU⟩:=hp.source
  have hi:=row_shape (q:=q) hc hk i
  have hj:=row_shape (q:=q) hc hk j
  have hin:Function.Injective (spreadMap k):=Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective
  have hu':=(map_ne_zero_iff (spreadMap k) hin).mpr hu
  let z:=spreadMap k ∘ panel B i
  let t:=spreadMap k ∘ panel B j
  apply hp.proportional (spine b) (spreadMap k) hin (a:=hook (q.act z) (q.act t) 0 1)
    (mul_ne_zero (mul_ne_zero h0 hN) hu')
  intro r s
  have he:=mirror_identity q hm.left hm.right x y z t h1 h2 h3 hE hF hi.1 hi.2 hj.1 hj.2 r s
  have ht:hook z t r s=spreadMap k u*spreadMap k (W r s):=by
    rw [show hook z t r s=spreadMap k (blade B i j r s) from spread_hook ..,hU,map_mul]
  rw [ht,←mul_assoc] at he
  rw [spread_spine]
  exact he

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

variable {b:Fin 4→k[X]} {u:k[X]}

theorem spine_dvd {d:k[X]} (hd:∀r,d∣b r) (i j:Fin 4) : d^2∣spine b i j:=by
  obtain ⟨x,hx⟩:=hd (bend i j)
  obtain ⟨y,hy⟩:=hd (bend j i)
  refine ⟨x*y.derivative-y*x.derivative,?_⟩
  dsimp only [spine,hook]
  rw [hx,hy,derivative_mul,derivative_mul]
  ring

theorem spine_degree (b:Fin 4→k[X]) (i j:Fin 4) :
    (spine b i j).natDegree≤2*(weave b).natDegree:=by
  dsimp only [spine,hook]
  apply (natDegree_sub_le _ _).trans
  rw [two_mul]
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add (weave_degree b _) ((natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (weave_degree b _))))
  exact natDegree_mul_le.trans (Nat.add_le_add (weave_degree b _) ((natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (weave_degree b _))))

theorem spine_count (hp:Plucker B W w)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hd:U∣weave b) (hu:u≠0) (he:∀i j,spine b i j=u*W i j) :
    w+2*∑i∈I,(a i).t≤2*(weave b).natDegree:=by
  have hh:(∑i∈I,2*(a i).t)≤u.natDegree:=by
    refine charge_length hu hi ?_
    intro i hi'
    have hv:(Polynomial.X-C (Aster71.Plane.Cramer.incl k (site i)))^(a i).t∣weave b:=by
      rw [(hr i hi').2.2]
      exact (pow_rootMultiplicity_dvd U _).trans hd
    refine hp.primitive_scale (pow_ne_zero _ (X_sub_C_ne_zero _)) ?_
    intro r s
    rw [←he,mul_comm 2,pow_mul]
    exact spine_dvd (weave_root hv) r s
  rw [←Finset.mul_sum] at hh
  obtain ⟨i,j,hn,hp⟩:=hp.peak
  have hd':=spine_degree b i j
  rw [he,natDegree_mul hu hn,hp] at hd'
  omega

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}
variable [Infinite k] [CharP k 2130706433]

theorem center_bill (hp:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B= C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (ht:∀r s,blade B 5 4 r s=0)
    (hs:∃σ:Frozen k→+*Frozen k,(∀z:k,σ (Aster71.Plane.Cramer.incl k z)=Aster71.Plane.Cramer.incl k z) ∧ IsRelPrime Q (Q.map (mapRingHom σ)))
    (hz:((Tensor.Segre.Frame.arms W).push B 1).coeff 5=0)
    (hc:((Tensor.Segre.Frame.arms W).push B 1)+((Tensor.Segre.Frame.arms W).push B 2)=0)
    (hk:((Tensor.Segre.Frame.arms W).push B 3)=0)
    (hv:((Tensor.Segre.Frame.arms W).push (MvPolynomial.pderiv 0 B) 3)=0)
    (hn:let q:=Tensor.Segre.Frame.arms W; q.l.derivative*q.m-q.m.derivative*q.l≠0)
    (hm:Tensor.Segre.Frame.Mobile (Tensor.Segre.Frame.arms W))
    (hsw:∃ α β δ:(RatFunc (Frozen k))[X], Tensor.Segre.Frame.Swift (k:=k) (Tensor.Segre.Frame.arms W) α β α δ ∧ α≠0) :
    2*(∑i∈I,if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0) + 5*w + 10*(∑i∈I,(a i).t) ≤ 10*N+12*h:=by
  obtain ⟨f,b,_,hf,hD,_,hh⟩:=center_cost hp hb hi hr hp₀ hq hd he hu hb₀ hw ht hs
  have he':(polar k B).natDegree=5:=by
    rw [hb₀,natDegree_C_mul hu,natDegree_mul hp₀.ne_zero hq.ne_zero,hd,he]
  have hn':(polar k B).coeff 5≠0:=by
    rw [←he',coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<(polar k B).natDegree))
  obtain ⟨u,hu',he'⟩:=spine_main hp hb hf hn' hz hc hk hv hn hm hsw
  have hcnt:=spine_count hp hi hr hD hu' he'
  omega

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}

theorem aim_fiber {x y:k}
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (he:(polar k B).natDegree=5)
    (hv:vertical_order (moved (Aster71.Plane.Cramer.incl k x) (Aster71.Plane.Cramer.incl k y) (polar k B)) 5)
    (r s:Fin 4) : Polynomial.X-C x∣blade B 5 4 r s:=by
  have h:=aim_vanish he hv
  have hd:Polynomial.X-C (Aster71.Plane.Cramer.incl k x)∣
      weave (fun i=>panel B 4 i+C (5*y)*panel B 5 i):=by
    rw [dvd_iff_isRoot,IsRoot.def,weave_add]
    rw [here_expand B hb,here_expand B hb] at h
    rw [map_mul,map_ofNat]
    exact h
  have hh (i:Fin 4) : (panel B 4 i).eval x + (5*y)*(panel B 5 i).eval x=0:=by
    have h₁:=weave_root (v:=x) (n:=1) (by rwa [pow_one]: (Polynomial.X-C (Aster71.Plane.Cramer.incl k x))^1∣
      weave (fun j=>panel B 4 j+C (5*y)*panel B 5 j)) i
    rwa [pow_one,dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,eval_C] at h₁
  rw [dvd_iff_isRoot,IsRoot.def,blade,eval_sub,eval_mul,eval_mul]
  linear_combination (panel B 5 r).eval x*hh s - (panel B 5 s).eval x*hh r

theorem panel_cap {j t:ℕ}
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hw:weighted (polar k B) N (5*N+h)) (ht:5*N+h≤t+j*N)
    (i:Fin 4) : (panel B j i).natDegree≤t:=by
  have he:(polar k B).coeff j=weave (panel B j):=here_expand B hb j
  refine (weave_degree _ i).trans ?_
  rw [←he]
  by_cases hn:(polar k B).coeff j=0
  · simp [hn]
  exact Nat.le_of_add_le_add_right ((hw j hn).trans ht)

theorem blade_cap (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hw:weighted (polar k B) N (5*N+h))
    (i j:Fin 4) : (blade B 5 4 i j).natDegree≤N+2*h:=by
  have h5:=panel_cap (j:=5) (t:=h) hb hw (by omega)
  have h4:=panel_cap (j:=4) (t:=N+h) hb hw (by omega)
  unfold blade
  apply (natDegree_sub_le _ _).trans
  rw [show N+2*h=h+(N+h) by omega]
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (h5 i) (h4 j)))
    (natDegree_mul_le.trans (Nat.add_le_add (h5 j) (h4 i)))

end
section
set_option synthInstance.maxSize 4096

variable {k : Type} [Field k] {B:Form4 k} {W:Fin 4→Fin 4→k[X]} {w N h:ℕ}
    {ι:Type} {I:Finset ι} {site value:ι→k} {a:ι→Mark}
    {P Q:(R k)[X]} {U:R k}
variable [Infinite k] [CharP k 2130706433]

theorem center_else (hp:Plucker B W w)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B= C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (ht:¬∀r s,blade B 5 4 r s=0) :
    w + (∑i∈I,if (a i).l=5 then 1 else 0) ≤ N + 2*h:=by
  obtain ⟨u,heq⟩:=hp.multiple 5 4
  have hn:u≠0:=by
    intro hu
    exact ht (by simp [heq,hu])
  have h5:(polar k B).natDegree=5:=by
    rw [hb₀,natDegree_C_mul hu,natDegree_mul hp₀.ne_zero hq.ne_zero,hd,he]
  have hh:(∑i∈I,if (a i).l=5 then 1 else 0)≤u.natDegree:=by
    refine charge_length hn hi ?_
    intro i hi'
    split
    · next hl =>
        rw [pow_one]
        refine hp.primitive_scale (X_sub_C_ne_zero _) ?_
        intro r s
        rw [←heq]
        apply aim_fiber (y:=value i) hb h5
        have hv:=(hr i hi').2.1.vertical
        rw [hl,Tensor.vertical_equiv] at hv
        rw [hb₀,Tensor.vertical_equiv,map_mul,map_mul,fiber_mul,fiber_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hv _) _
    rw [pow_zero];exact one_dvd _
  obtain ⟨r,s,hr',hs⟩:=hp.peak
  have hz:=blade_cap hb hw r s
  rw [heq,natDegree_mul hn hr',hs] at hz
  omega

end
end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Tensor Koala29.Contact.Syl Tensor.Segre.Wake
open Tensor.Segre.Frame
open QuadTaylor.Singular.Fine.Arrow.Cross (energy)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 28000
section
namespace Turning
variable {k:Type} [Field k] [CharP k 2130706433] [Infinite k] {A B:Form4 k}
    {ι:Type} {I:Finset ι} {site value:ι→k} {μ:ι→ℕ} {a:ι→Mark}
    {W:Fin 4→Fin 4→k[X]} {mode w N h m:ℕ} {U:R k} {P Q:(R k)[X]}

theorem front (g:Tensor.Segre.Frame.Scene A B W) (hp:Plucker B W w)
    (hi:Set.InjOn site ↑I)
    (hr:Records I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) P Q U a)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B=C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (hs:∃σ:Frozen k→+*Frozen k,(∀z:k,σ (Aster71.Plane.Cramer.incl k z)=Aster71.Plane.Cramer.incl k z) ∧ IsRelPrime Q (Q.map (mapRingHom σ))) :
    ∃ mode:ℕ, mode≤2 ∧ (mode=1 → ((arms W).push B 1).coeff 5≠0) ∧
      (mode=2 → ∀r s,blade B 5 4 r s=0) ∧
      up mode*w+(∑i∈I,first mode (a i)) ≤ count mode*N+height mode*h := by
  by_cases ht:∀r s,blade B 5 4 r s=0
  · by_cases hz:((arms W).push B 1).coeff 5=0
    · refine ⟨2,by decide,fun h=>by omega,fun _=>ht,?_⟩
      have hc:=center_bill hp g.hb hi hr hp₀ hq hd he hu hb₀ hw ht hs hz g.rowZero
        g.rowLast g.deriv (g.alive.wr g.moving).1 g.moving g.alive
      change 5*w+(∑i∈I,(2*(if (a i).l=5 ∧ (a i).t=0 then (a i).r else 0)+10*(a i).t))≤10*N+12*h
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      omega
    refine ⟨1,by decide,fun _=>hz,fun h=>by omega,?_⟩
    simpa [up,first,count,height] using center_cheap hp g.hb hi hr hp₀ hq hd he hu hb₀ hw ht hs
  refine ⟨0,by decide,fun h=>by omega,fun h=>by omega,?_⟩
  simpa [up,first,count,height] using center_else hp g.hb hi hr hp₀ hq hd he hu hb₀ hw ht

end Turning
end
section
namespace Turning
variable {k:Type} [Field k] [CharP k 2130706433] [Infinite k] {A B:Form4 k}
    {ι:Type} {I:Finset ι} {site value:ι→k} {μ:ι→ℕ} {a:ι→Mark}
    {W:Fin 4→Fin 4→k[X]} {mode w N h m:ℕ} {U:R k} {P Q:(R k)[X]}

theorem complete (g:Tensor.Segre.Frame.Scene A B W) (hp:Plucker B W w)
    (hi:Set.InjOn site ↑I) (hf:Flux.Fresh B Q U)
    (hp₀:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=0)
    (he:Q.natDegree=5) (hu:U≠0) (hb₀:polar k B=C U*(P*Q))
    (hw:weighted (polar k B) N (5*N+h))
    (hc:gates I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ (polar k A) (polar k B))
    (ho:∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
      (energy A W)) (μ i))
    (hy:(I.filter fun i=>boundPoint (P*Q) Q U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
      (μ i)).card ≤ m+5*w) :
    ∃ mode,mode≤2 ∧ Certified mode I μ N h m := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨a,hr⟩:=records hp₀ hq I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) U
  obtain ⟨h₁,h₂⟩:=hr.call (A:=polar k A) (μ:=μ) hp₀ hq hd he hu Dp (by rw [←hb₀];exact hc)
  obtain ⟨V,σ,hσ,hV,hv,h₃,h₄,h₅⟩:=choose_pair hp g.hb (I.image site) hf hp₀ hq hd he hb₀
  obtain ⟨mode,hm,ha,hb,h₆⟩:=front g hp hi hr hp₀ hq hd he hu hb₀ hw ⟨σ,hσ,h₄⟩
  obtain ⟨E,hE,h₇,h₈⟩:=rates g hp hc ho hw σ hσ hm ha hb
  refine ⟨mode,hm,a,w,h₁,h₂.trans hy,?_,h₆⟩
  exact Turning.clear hi' hd hp₀ he hq hu hb₀ hr h₁ σ
    (fun i _=>⟨hσ (site i),hσ (value i)⟩) hV
    (fun i hi=>hv _ (mem_image_of_mem _ hi)) h₃ h₅ hw hE h₇ h₈

end Turning
end
end
section
open Polynomial Finset Sieve Koala29.Contact.Syl Tensor
open MvPolynomial (degreeOf)
open QuadTaylor.Singular.Fine.Arrow (Firm)
open QuadTaylor.Singular.Fine.Arrow.Cross (energy)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {e w r m p q : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (R k)[X]} {F : R k} {μ : ι → ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Parts.wakeRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B (energy A W) w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D (energy A W))
    (hg:Tensor.Segre.Frame.Scene A B W) (hfresh:Flux.Fresh B D F)
    (hq₅:D.natDegree=5) (h₅:e=5)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      (∃ mode, mode≤2 ∧ Turning.Certified mode I μ 132162 r m) ∧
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
  have h₃ := z.extended t h.num.2 h.den.2 h.sites rfl rfl (by omega)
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
    obtain ⟨o⟩:=t.orbit h.num.2 h.den.2
    have ho:∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (energy A W)) (μ i) := by
      intro i hI
      by_cases hz:μ i=0
      · rw [hz];exact ordinary_zero _
      apply o.radial
      simpa [show μ i-1+2=μ i+1 by omega] using (center_contact_pow (hμ i).1).2.2 (by omega)
    have hd₀:(liftPlane H).natDegree=0:=by omega
    rw [h₅] at hy
    refine Turning.complete hg hp h.sites hfresh z.hp z.hq hd₀ hq₅ z.hu z.eq ?_
      (fun i _=>center_contact_pow (hμ i).1) ho ?_
    · rw [show (5+1)*132162+r-132162=5*132162+r by omega] at hy
      exact hy
    rw [hq₅] at hc
    exact hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end
section
open Polynomial Finset Tensor Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}


structure Bill where
  j:ℕ
  f:ℕ
  b:ℕ

abbrev Bill.valid (z:Bill) (mode:ℕ) :=
  5*z.b ≤ z.j*lapse mode + z.f*up mode

def Bill.point (z:Bill) (mode u:ℕ) (a:Mark) :=
  z.j*charge mode u a+z.f*first mode a+z.b*a.boost u
def Bill.total (z:Bill) (mode N h m:ℕ) :=
  z.j*(25*N+high mode*h) + z.f*(count mode*N+height mode*h) + z.b*m

variable {ι:Type} {I:Finset ι} {μ:ι→ℕ} {a:ι→Mark} {mode w N h m:ℕ}
theorem Ticket.sum (q:Ticket mode I μ N h m a w) {z:Bill} (hz:z.valid mode) :
    (∑i∈I,z.point mode (μ i) (a i)) ≤ z.total mode N h m := by
  have h₁:=Nat.mul_le_mul_left z.j q.joint
  have h₂:=Nat.mul_le_mul_left z.f q.front
  have h₃:=Nat.mul_le_mul_left z.b q.turn
  have h₄:=Nat.mul_le_mul_right w hz
  simp only [Bill.point,Bill.total,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc,mul_comm 5 z.b] at h₁ h₂ h₃ h₄ ⊢
  omega

abbrev Test (z:Bill) (mode:ℕ) (v:ℕ→ℕ) :=
  ∀u:Fin 8,∀r l:Fin 6,∀t:Bool, r.val≤l.val → (r.val=0 → l.val=0) →
    (t=true → u.val-1≤r.val ∧ u.val≤l.val) →
    v u.val ≤ z.point mode u.val ⟨0,r,0,l,minimumT u 0 r t⟩

theorem Test.le {z:Bill} {v:ℕ→ℕ} (hc:Test z mode v) {a:Mark}
    (hu:u≤7) (ha:a.good 0 5 u) : v u≤z.point mode u a := by
  obtain ⟨s,r,v',l,t⟩:=a
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩:=ha
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  obtain rfl: v'=0:=by omega
  obtain rfl: s=0:=by omega
  specialize hc ⟨u,by omega⟩ ⟨r,by omega⟩ ⟨l,by omega⟩
  dsimp only at hc
  by_cases ht:t=0
  · have hh:=hc true h₄ h₆ (fun _=>⟨by omega,by specialize h₈ ht;omega⟩)
    subst t
    exact hh
  have hh:=hc false h₄ h₆ (by simp)
  have h':minimumT u 0 r false≤t:=by simp [minimumT];omega
  have hn:minimumT u 0 r false≠0:=by simp [minimumT]
  refine hh.trans ?_
  simp only [Bill.point,charge,first,bonus,Mark.boost,Mark.price,ht,hn,
    false_and,and_false,if_false,ite_self]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    omega
  apply Nat.mul_le_mul_left
  split_ifs <;> omega
section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {h m f g c w : ℕ}
    {u v : Frame} {z : Bill} {b:ℕ} {a:ι→Mark} {r : ℕ → ℕ}

theorem Ticket.dual (q : Ticket b I μ 132162 h m a w)
    (hu : ∀i∈I,μ i≤7)
    (h₁ : u.draw I μ 6 h m) (h₂ : v.draw I μ 6 h m)
    (hb : z.valid b) (hc : Test z b r)
    (hf : ∀ i:ℕ, i ≤ 7 →
      f*u.right 6 i + g*v.right 6 i ≤
      f*u.left 6 i + g*v.left 6 i + r i + c) :
    f*u.start 6 h m I.card + g*v.start 6 h m I.card ≤
    f*u.finish 6 h I.card + g*v.finish 6 h I.card +
      z.total b 132162 h m + I.card*c := by
  have ht := q.sum hb
  have h₃ := sum_le_sum (s:=I) fun i hi => (hf _ (hu i hi)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (hc.le (hu i hi) (q.sites i hi)) _) _)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h₃
  unfold Frame.draw at h₁ h₂
  have h₄ := Nat.mul_le_mul_left f h₁
  have h₅ := Nat.mul_le_mul_left g h₂
  simp only [mul_add] at h₄ h₅
  omega
end

end Turning
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
namespace Turning

variable {P Q:(Polynomial K)[X]} {e i j u t w n:ℕ}


private def u₀ : Frame := ⟨823,325,11762,574,1154,0⟩
private def v₀ : Frame := ⟨95,48,12311,67,72,17⟩
variable {ι:Type} {I:Finset ι} {μ:ι→ℕ} {a:ι→Mark} {w h m:ℕ}

private def tariff0 : Bill := ⟨91237789674654926928,43811045563503788032,63504882917493713763⟩
private def amount0 (i:ℕ) := [0,91237789674654926928,245980462266803567619,519693831290768348403,1047426731984707984240,1658358352950131259571,2372182531541028100128,3237133684176426230512].getD i 0

private theorem test0 : Test tariff0 0 amount0 := by decide +kernel
private theorem check0 (i:ℕ) (hi:i≤7) :
    20435620*u₀.right 6 i + 821447354*v₀.right 6 i ≤
    20435620*u₀.left 6 i + 821447354*v₀.left 6 i + amount0 i + 1149018721613912039443565 := by
  interval_cases i <;> decide +kernel

theorem Ticket.close0 (q:Ticket 0 I μ 132162 h m a w)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨823,325,11762,574,1154,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨95,48,12311,67,72,17⟩ I μ 6 h m) : False := by
  have ht:=q.dual (u:=u₀) (v:=v₀) hu h₁ h₂ (by decide : tariff0.valid 0) test0 check0
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,tariff0,
    Bill.total,u₀,v₀,high,count,height] at ht
  omega

private def tariff1 : Bill := ⟨83727015641884491776,7933093775312038912,23799281325936316416⟩
private def amount1 (i:ℕ) := [0,83727015641884491776,191253312609705299968,442434359535358775296,944796453386665526272,1562617937981105324032,2176902406688996786176,2930445547465957212160].getD i 0

private theorem test1 : Test tariff1 1 amount1 := by decide +kernel
private theorem check1 (i:ℕ) (hi:i≤7) :
    28856526*u₀.right 6 i + 307848083*v₀.right 6 i ≤
    28856526*u₀.left 6 i + 307848083*v₀.left 6 i + amount1 i + 1598826524205668400160960 := by
  interval_cases i <;> decide +kernel

theorem Ticket.close1 (q:Ticket 1 I μ 132162 h m a w)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨823,325,11762,574,1154,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨95,48,12311,67,72,17⟩ I μ 6 h m) : False := by
  have ht:=q.dual (u:=u₀) (v:=v₀) hu h₁ h₂ (by decide : tariff1.valid 1) test1 check1
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,tariff1,
    Bill.total,u₀,v₀,high,count,height] at ht
  omega

private def tariff2 : Bill := ⟨79653309595708522496,15930661919141705728,95583971488205278080⟩
private def amount2 (i:ℕ) := [0,79653309595708522496,238959928787125567488,477919857574251134976,971770377040999025536,1577135529968383806336,2230292668679838642176,2947172455041215344640].getD i 0

private theorem test2 : Test tariff2 2 amount2 := by decide +kernel
private theorem check2 (i:ℕ) (hi:i≤7) :
    13632173*u₀.right 6 i + 1236396257*v₀.right 6 i ≤
    13632173*u₀.left 6 i + 1236396257*v₀.left 6 i + amount2 i + 785767047488742996850140 := by
  interval_cases i <;> decide +kernel

theorem Ticket.close2 (q:Ticket 2 I μ 132162 h m a w)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨823,325,11762,574,1154,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨95,48,12311,67,72,17⟩ I μ 6 h m) : False := by
  have ht:=q.dual (u:=u₀) (v:=v₀) hu h₁ h₂ (by decide : tariff2.valid 2) test2 check2
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,tariff2,
    Bill.total,u₀,v₀,high,count,height] at ht
  omega


end Turning
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
open Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
section
theorem Firm.flux_square7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) (ht:Aster71.Plane.Cubic.Grid.Generic.Coal.Seal A B) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      D.natDegree=3 ∧ Solid (liftPlane H) ∧ liftPlane H^2∣energy A W := by
  obtain ⟨H,D,F,z,hr,hq,hs,hk⟩:=h.flux_narrow7 hd hB hp t ho hD hE ht
  refine ⟨H,D,F,z,hr,hq,hs,?_⟩
  by_contra hn
  have he : (liftPlane H).natDegree=3 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    omega
  have hf:=z.eq.trans (_root_.mul_left_comm (C F) (liftPlane H) D)
  have hh:=Tensor.Segre.Frame.lock_cube (h:=C F*D) h.num.2 h.den.2 ht ho hp hD z.hp
    he.ge (by omega) hs (polar_prime h.reduced) hf (by rw [natDegree_C_mul z.hu,hq]) hk hn
  have hm:=Tensor.Segre.Frame.solid_irr z.hp he.ge hs
  have hv : ¬liftPlane H∣D:=fun h' => hm.not_isUnit (hr h' hk)
  have hx:=CubicFee.award (value:=value) hp h.den.2 h.sites z.hp z.hq z.hu hf he hq hm.prime hv hh
  obtain ⟨μ,r,m,hu,hl,hp',h₁,h₂⟩:=z.prizeRiver h hp t (by decide : 4≤6) Dp
    hd hB hr he hq hx hs.lower ⟨65,59,10522,46,140,18⟩ ⟨232,226,10265,168,289,0⟩ Dp Dp
  exact hp'.duty73Z hu hl h.size h₁ h₂
end
section
theorem Firm.flux_last7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) (ht:Aster71.Plane.Cubic.Grid.Generic.Coal.Seal A B) :
    False := by
  obtain ⟨H,D,F,z,hr,hq,hs,hk⟩:=h.flux_square7 hd hB hp t ho hD hE ht
  have he : (liftPlane H).natDegree=3 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    omega
  have hm:=Tensor.Segre.Frame.solid_irr z.hp he.ge hs
  obtain ⟨μ,r,m,hu,hl,⟨b,a,x,w,hp'⟩,h₁,h₂⟩:=z.sevenRiver h hp t (by decide : 4≤6) Dp
    hd hB hr he hq hs.lower hm hE hk ⟨65,59,10522,46,140,18⟩ ⟨232,226,10265,168,289,0⟩
    Dp Dp
  cases b
  · exact hp'.even7 hu hl h.size h₁ h₂
  exact hp'.odd7 hu hl h.size h₁ h₂
end
end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
open Cramer.Flux Cross Cubic.Grid.Generic
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def Sixth (k : Type) [Field k] : Prop :=
  ∀{α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Form k}
    {W : Fin 4 → Fin 4 → k[X]} {w : ℕ},
    Firm Γ g S T I site value A B →
    6=max (degreeOf 1 A) (degreeOf 1 B+1) → (polar k B).natDegree=5 →
    Plucker B W w → Flux.Track A B (energy A W) w → Operates A B W →
    plate B≠0 → energy A W≠0 → Coal.Seal A B → Coal.Glass A B → False

theorem of_sixth (hh:Sixth k) : Cross.Window k := by
  intro α Γ g S T I site value A B d h ht hs hj hd hl hu ha
  rcases ha with he|he
  · have hb:(polar k B).natDegree=degreeOf 1 B:=polar_natDegree B
    rcases ht with hf|⟨W,w,hp,ho,⟨t⟩,ξ,P,Q,hx,hL,hm⟩
    · exact h.static_high hs (he.symm.trans hd) (by omega) (by omega) rfl hf
    have hD:=hL.plate_ne h hx hm
    have hE:=hL.energy_ne h hx hm hp ho
    rcases (show d=5 ∨ d=6 ∨ d=7 by omega) with h₅|h₆|h₇
    · subst h₅
      exact h.flux_duty5 hd (by omega) hp t ho hD hE
    · subst h₆
      exact hh h hd (by omega) hp t ho hD hE hs hj
    subst h₇
    exact h.flux_last7 hd (by omega) hp t ho hD hE hs
  have ed:degreeOf 1 B+2=max (degreeOf 1 A) (degreeOf 1 B+1):=by omega
  have hf:=h.low_flat ht ed (by omega) (by omega) rfl
  exact h.static_low hs ed (by omega) (by omega) rfl hf

end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Cramer Cramer.Flux Cross
open scoped Classical
variable {k:Type} [Field k] [CharP k 2130706433] [Infinite k]
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
theorem wake_sixth : Sixth k := by
  intro ι Γ g S T I site value A B W w h hd hB hp t ho hD hE ht _
  obtain ⟨H,D,F,z,hf,hn,hq⟩:=h.wake_narrow6 hd hB hp t ho hD hE ht
  have hg:=Tensor.Segre.Frame.scene h.num.2 h.den.2 ht ho hp hD hE hB
  obtain ⟨μ,r,m,hu,hl,⟨b,hb,a,w',h₀⟩,h₁,h₂⟩:=z.wakeRiver h hp t (by decide:4≤5) Dp
    hd hB hn hg hf hq rfl ⟨823,325,11762,574,1154,0⟩ ⟨95,48,12311,67,72,17⟩
    (by decide +kernel) (by decide +kernel)
  interval_cases b
  · exact h₀.close0 hu hl h.size h₁ h₂
  · exact h₀.close1 hu hl h.size h₁ h₂
  exact h₀.close2 hu hl h.size h₁ h₂

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem first_window : Cross.Window k := of_sixth wake_sixth
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency true
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k]
open Atlas71.Physical.Mixed.Numeric
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem exclude_of_matched
    (hc : MatchedLimit (AlgebraicClosure K)) :
    ¬ Rest7117 := by
  rintro ⟨g,w,t,r,B,V,f,a,c,ht,hm,hl,hu⟩
  obtain ⟨fam,D,S,h⟩ := layer_of_chord c ht hm hl hu
  letI : CharP (AlgebraicClosure K) 2130706433 := charP_of_injective_ringHom (algebraMap K (AlgebraicClosure K)).injective 2130706433
  exact h.resolved Entry.Trail.all_paid (MidLayer.principal_limit_with_match Arrow.first_window hc)

end Aster71.Swell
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
def Horizontal (A:Four k) : Prop :=
  ∀B:Four k,degreeOf 1 B=0→B∣A→IsUnit B

theorem Horizontal.part (ha:Horizontal A) (hd:B∣A) : Horizontal B :=
  fun C hC he=>ha C hC (he.trans hd)

theorem Horizontal.relative (ha:Horizontal A) (hb:B≠0) (hl:degreeOf 1 B=0) :
    IsRelPrime A B :=
  fun D hd hv=>ha D (Nat.eq_zero_of_le_zero ((small_factor hv hb 1).trans hl.le)) hd

theorem Horizontal.adjoin (ha:Horizontal A) (hA:A≠0) (hp:Prime B) (hy:0<degreeOf 1 B) :
    Horizontal (B*A) := by
  intro D hd hv
  have hne:D≠0:=ne_zero_of_dvd_ne_zero (mul_ne_zero hp.ne_zero hA) hv
  have hrel:¬B∣D := by
    intro hh
    exact hy.not_ge ((small_factor hh hne 1).trans hd.le)
  exact ha D hd ((hp.irreducible.isRelPrime_iff_not_dvd.mpr hrel).symm.dvd_of_dvd_mul_left hv)

theorem horizontal_part (h:A≠0) :
    ∃P B:Four k, A=P*B ∧ Horizontal P ∧ degreeOf 1 B=0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=> contradiction
  | h₂ A hu=>exact ⟨A,1,(mul_one A).symm,fun B _ hb=>isUnit_of_dvd_one (hb.trans hu.dvd),by simp⟩
  | h₃ A P ha hp ih=>
    obtain ⟨B,J,rfl,hb,hj⟩:=ih ha
    by_cases hy:0<degreeOf 1 P
    · exact ⟨P*B,J,(mul_assoc ..).symm,hb.adjoin (left_ne_zero_of_mul ha) hp hy,hj⟩
    exact ⟨B,P*J,mul_left_comm ..,hb,Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by omega))⟩

theorem Horizontal.small (ha:Horizontal A) (hn:A≠0) (hd:degreeOf 1 A≤3)
    (hp:Prime B) (h₂:2≤degreeOf 1 B) (hb:B∣A) : Squarefree A := by
  intro Z₀ hz
  obtain ⟨J,hJ⟩:=hz
  have hZ:Z₀≠0:=left_ne_zero_of_mul (left_ne_zero_of_mul (show Z₀*Z₀*J≠0 by rwa [←hJ]))
  have hJ':J≠0:=right_ne_zero_of_mul (show Z₀*Z₀*J≠0 by rwa [←hJ])
  rw [hJ,degreeOf_mul_eq (mul_ne_zero hZ hZ) hJ',degreeOf_mul_eq hZ hZ] at hd
  rw [hJ] at hb
  have hnot:¬B∣Z₀:=fun h=>by have:=small_factor h hZ 1;omega
  have hb':=small_factor ((hp.dvd_or_dvd hb).resolve_left (fun h=>Or.elim (hp.dvd_or_dvd h) hnot hnot)) hJ' 1
  exact ha Z₀ (by omega) (by rw [hJ];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)

end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
local notation "δ" => pderiv (1:Fin 4)

theorem part_nonzero {i:Fin 4} (h:0<degreeOf i A) (ht:degreeOf i A<2130706433) :
    pderiv i A≠0 ∧ degreeOf i (pderiv i A)<degreeOf i A := by
  have ha:A≠0:=by intro hz;simp [hz] at h
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup A.support (support_nonempty.mpr ha) (fun u=>u i)
  rw [←degreeOf_eq_sup] at he
  let n:=m-Finsupp.single i 1
  have hn:n+Finsupp.single i 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hl:n i+1=m i := by simpa using congrArg (fun u:Fin 4→₀ℕ=>u i) hn
  have hx:(m i:k)≠0:=by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    rw [he] at h ht
    exact fun e=>ht.not_ge (Nat.le_of_dvd h e)
  have hn':n∈(pderiv i A).support:=mem_support_iff.mpr (by
    rw [coeff_pderiv,hn,←Nat.cast_succ,show (n i).succ=m i from hl]
    exact mul_ne_zero (mem_support_iff.mp hm) hx)
  have ht':pderiv i A≠0:=support_nonempty.mp ⟨n,hn'⟩
  obtain ⟨u,hu,hu'⟩:=Finset.exists_mem_eq_sup (pderiv i A).support (support_nonempty.mpr ht') (fun u=>u i)
  rw [←degreeOf_eq_sup] at hu'
  have hv:u+Finsupp.single i 1∈A.support:=by
    by_contra hg
    apply mem_support_iff.mp hu
    rw [coeff_pderiv,notMem_support_iff.mp hg,zero_mul]
  refine ⟨ht',?_⟩
  have :=monomial_le_degreeOf i hv
  simpa [hu'] using this

theorem Horizontal.clean (ha:Horizontal A) (h:A≠0) (hs:Squarefree A)
    (ht:degreeOf 1 A<2130706433) : IsRelPrime A (δ A) := by
  intro J hj he
  by_contra hu
  obtain ⟨B,hb,hB⟩:=WfDvdMonoid.exists_irreducible_factor hu (ne_zero_of_dvd_ne_zero h hj)
  have hy:0<degreeOf 1 B:=Nat.pos_of_ne_zero (fun hz=>hb.not_isUnit (ha B hz (hB.trans hj)))
  have hv:=part_nonzero hy (lt_of_le_of_lt (small_factor (hB.trans hj) h 1) ht)
  obtain ⟨D,hD⟩:=hB.trans hj
  have hf:B∣δ A:=hB.trans he
  rw [hD,pderiv_mul] at hf
  have hg:B∣δ B*D:=(dvd_add_left (dvd_mul_right B (δ D))).mp hf
  rcases hb.prime.dvd_or_dvd hg with hj|hj
  · exact hv.2.not_ge (small_factor hj hv.1 1)
  exact hb.not_isUnit (hs B (by rw [hD];exact mul_dvd_mul_left _ hj))

open Cramer (altitude)
theorem alt_part_y (A:Four k) (hn:δ A≠0) (N:ℕ) :
    Cramer.altitude N (em (δ A))+N ≤ Cramer.altitude N (em A) := by
  have hne:pderiv 0 (em A)≠0:=by
    rw [vy_embed]
    intro hh
    have hx:=Cramer.forward_embed (δ A)
    rw [hh,map_zero] at hx
    exact hn (Polynomial.C_eq_zero.mp hx.symm)
  rw [←vy_embed]
  obtain ⟨m,hm,hh⟩ := (pderiv 0 (em A)).support.exists_mem_eq_sup (support_nonempty.mpr hne)
    (fun m => ((pderiv 0 (em A)).coeff m).natDegree+N*(m 0+m 1))
  have hv : m + Finsupp.single 0 1 ∈ (em A).support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have h := term_alt N hv
  have hl : ((pderiv 0 (em A)).coeff m).natDegree ≤ ((em A).coeff (m + Finsupp.single 0 1)).natDegree := by
    rw [coeff_pderiv]
    exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  simp [Finsupp.single_apply,Nat.mul_add] at h
  rw [Cramer.altitude,hh,Nat.mul_add]
  omega
end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
local notation "δ" => pderiv (1:Fin 4)

theorem part_exact {i:Fin 4} (h:0<degreeOf i A) (ht:degreeOf i A<2130706433) :
    degreeOf i (pderiv i A)=degreeOf i A-1 := by
  have ha:A≠0:=by intro hz;simp [hz] at h
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup A.support (support_nonempty.mpr ha) (fun u=>u i)
  rw [←degreeOf_eq_sup] at he
  let n:=m-Finsupp.single i 1
  have hn:n+Finsupp.single i 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hl:n i+1=m i := by simpa using congrArg (fun u:Fin 4→₀ℕ=>u i) hn
  have hx:(m i:k)≠0:=by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    rw [he] at h ht
    exact fun e=>ht.not_ge (Nat.le_of_dvd h e)
  have hn':n∈(pderiv i A).support:=mem_support_iff.mpr (by
    rw [coeff_pderiv,hn,←Nat.cast_succ,show (n i).succ=m i from hl]
    exact mul_ne_zero (mem_support_iff.mp hm) hx)
  have :=monomial_le_degreeOf i hn'
  have :=(part_nonzero h ht).2
  omega

theorem Horizontal.gradient (ha:Horizontal A) (h:A≠0) (hs:Squarefree A)
    (hd:0<d) (he:degreeOf 1 A=d) (ht:d<2130706433) :
    IsRelPrime (δ A) (strip d A) := by
  have hp:(d:k)≠0:=by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e=>ht.not_ge (Nat.le_of_dvd hd e)
  have hu:IsUnit (d:Four k):=by
    rw [←map_natCast C]
    exact (isUnit_iff_ne_zero.mpr hp).map _
  intro J hJ hh
  have hx:J∣(d:Four k)*A:=by
    have hf:=dvd_sub (dvd_mul_of_dvd_right hJ (MvPolynomial.X 1)) hh
    simpa only [strip,sub_sub_cancel] using hf
  exact ha.clean h hs (by omega) (hu.dvd_mul_left.mp hx) hJ

theorem strip_cost (hn:δ A≠0) (N d:ℕ) :
    Cramer.altitude N (em (strip d A)) ≤ Cramer.altitude N (em A) := by
  have hx:Cramer.altitude N (MvPolynomial.X 0:Aster71.Plane.Cramer.Poly k)=N:=by
    simp [Cramer.altitude,support_X,coeff_X,Finsupp.single_apply]
  have hu:Cramer.altitude N (d:Aster71.Plane.Cramer.Poly k)=0:=by
    rw [←map_natCast C,←map_natCast Polynomial.C,Cramer.altitude]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    have hl:=mem_support_iff.mp hm
    by_cases hz:m=0
    · simp [hz]
    simp [coeff_C,hz] at hl
  have hm:=alt_part_y A hn N
  rw [strip,map_sub,map_mul,map_mul,map_natCast,show em (MvPolynomial.X 1)=(MvPolynomial.X 0:Aster71.Plane.Cramer.Poly k) by simp [Cramer.embed],sub_eq_add_neg]
  exact (Cubic.Grid.Arc.alt_sum ..).trans (max_le
    ((alt_mul ..).trans (by rw [hx,add_comm];exact hm))
    ((alt_neg ..).trans ((alt_mul ..).trans (by rw [hu,zero_add]))))

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d e:ℕ}
variable {A B:Four k}
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
theorem measure_own (A:Four k) (ha:A≠0) (v:ℕ) :
    MvPolynomial.degreeOf 1 A * v ≤ altitude v (embed k A) := by
  have hn:polar k A≠0:=(map_ne_zero_iff _ (polar_injective k)).mpr ha
  have hv:=(weighted_spot A v) _ (leadingCoeff_ne_zero.mpr hn)
  rw [←polar_natDegree A]
  exact (Nat.le_add_left ..).trans hv

theorem charge_bound {L:ℕ} (hp:IsRelPrime A B) (ht:degreeOf 1 A=e) (he:0<e)
    (hd:degreeOf 1 B≤d) (v:ℕ) (hv:d*v≤L) (hL:altitude v (embed k B)≤L)
    (hi:Set.InjOn site I) (hc:∀ i∈I, (Polynomial.X:(Frozen k)[X])^(m i)∣
      resultant (Cubic.Grid.Arc.spot (site i) (value i) A) (Cubic.Grid.Arc.spot (site i) (value i) B) e d) :
    (∑i∈I,m i)+d*e*v ≤ e*L+d*altitude v (embed k A) := by
  have ha:(polar k B).natDegree≤d := (polar_natDegree _).trans_le hd
  have hE:(polar k A).natDegree=e := (polar_natDegree _).trans ht
  have hn:=Koala29.Contact.resultant_ne_of_isRelPrime (show 0<(polar k A).natDegree by omega) ha (polar_prime hp)
  have hs:Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) I := by
    intro i hi' j hj' hh
    exact hi hi' hj' ((Aster71.Plane.Cramer.incl k).injective hh)
  have hm:=charge_length (m:=m) hn hs (by
    intro i hi'
    rw [←xd_taylor,←moved_resultant (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) ha,hE]
    exact hc i hi')
  rw [hE] at hm
  have hw:=weighted_spot A v
  have hw':=hw _ (show (polar k A).coeff (polar k A).natDegree≠0 from leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0<(polar k A).natDegree by omega)))
  have hk:e*v≤altitude v (embed k A) := by rw [←hE];exact (Nat.le_add_left _ _).trans hw'
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hk
  obtain ⟨y,hy⟩:=Nat.exists_eq_add_of_le hv
  have hq:weighted (polar k B) v L:=fun i hi=>(weighted_spot B v i hi).trans hL
  rw [hz] at hw ⊢
  rw [hy] at hq ⊢
  exact (Nat.add_le_add_right (hm.trans (degree_resultant hw hq)) _).trans (le_of_eq (by ring))

end
section
open Cramer
open Polynomial Koala29.Contact.Syl QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {μ : ℕ} {α r : k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private def flattenSlice (α : k) (w v : (Frozen k)[X][X]) : Aster71.Plane.Cramer.Poly k →+* (Frozen k)[X][X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (C.comp (C.comp (Aster71.Plane.Cramer.incl k))) (C (Polynomial.X + C (Aster71.Plane.Cramer.incl k α))))
    ![w,v,C (C (algebraMap (Salt k) (Frozen k) (mx 0))),
      C (C (algebraMap (Salt k) (Frozen k) (mx 1)))]

private theorem flattenSlice_dx (α : k) (w v : (Frozen k)[X][X]) :
    flattenSlice α w v (mc (Polynomial.X-C α)) = C Polynomial.X := by
  rw [map_sub,map_sub]
  simp [flattenSlice]
  ring

private theorem flattenSlice_embed (α r : k) (w v : (Frozen k)[X][X])
    (hv : C Polynomial.X * v + (C Polynomial.X)^2*w = C Polynomial.X * Polynomial.X) (A : Four k) :
    flattenSlice α w v (tube α r (embed k A)) =
      (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k A)).comp (C Polynomial.X * Polynomial.X) := by
  have he : (flattenSlice α w v).comp ((tube α r).comp (embed k)) =
      (compRingHom (C Polynomial.X * Polynomial.X)).comp ((moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r)).comp (polar k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [flattenSlice,tube,embed,polar,moved_cast]
    intro i
    fin_cases i
    · simp [flattenSlice,tube,embed,polar,moved_cast]
    · have hx : moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) Polynomial.X = Polynomial.X + C (C (Aster71.Plane.Cramer.incl k r)) := by
        rw [moved_def,map_X,taylor_X]
      simp [flattenSlice,tube,embed,polar,hx,add_comp]
      have hd := flattenSlice_dx α w v
      simp [flattenSlice] at hd
      rw [hd,add_assoc,hv,add_comm]
    · simp [flattenSlice,tube,embed,polar,moved_cast]
    · simp [flattenSlice,tube,embed,polar,moved_cast]
  exact DFunLike.congr_fun he A

theorem ordinary_contact {W:Four k} (h : mc (Polynomial.X-C α)^μ ∣ tube α r (embed k W)) :
    Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot α r W) μ := by
  have he:=map_dvd (flattenSlice α 0 Polynomial.X) h
  rw [map_pow,flattenSlice_dx,flattenSlice_embed α r _ _ (by simp)] at he
  exact ordinary_iff.mpr he

end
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
open Koala29.Contact.Syl
variable {W:Four k} {a r:k} {n:ℕ}
local notation "ct" => Cramer.tube

theorem pass_contact (a r s t:k) (P:Aster71.Plane.Cramer.Poly k) :
    pass s t (ct a r P)=ct a r (pass s t P) := by
  suffices (pass s t).comp (ct a r)=(ct a r).comp (pass s t) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro z;simp [pass,Cramer.tube]
  intro i
  fin_cases i <;> simp [pass,Cramer.tube,cn]

theorem clip_ordinary (h:tick a^n∣ct a r (em W)) (s t:k) :
    Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a r (clip s t W)) n := by
  have hm:=map_dvd (pass s t) h
  rw [map_pow,show pass s t (tick a)=tick a by simp [tick,pass],pass_contact,pass_lift,lift] at hm
  have hh:=(clip_limit W s t).1
  have hx:=ray_low _ _ (solid_embed hh).1 ((contact_iff hh.1 a r n).mp hm)
  rwa [stage_solid a r (solid_embed hh),chartAt_embed] at hx

theorem clip_invariant (hu:Fixed U) (hv:Fixed V) (hm:Fixed M) (hn:M≠0)
    (hd:Fixed D) (hd':D≠0) (hi:invariant U V D (M*W)) (s t:k) :
    invariant U V W (clip s t W) := by
  have hh:invariant U V D (M*clip s t W) := by
    have he:=congrArg (clip s t) (show D*τ U V (M*W)=τ U V D*(M*W) from hi)
    rw [clip_mul,clip_mul,←clip_transport hu hv,←clip_transport hu hv,clip_mul,clip_fixed hd,
        clip_fixed hm] at he
    exact he
  exact remove_both hn (linked hd' hi hh)

end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
variable {N R:ℕ}

theorem alt_add (h:Cramer.altitude N F≤R) (hh:Cramer.altitude N G≤R) : Cramer.altitude N (F+G)≤R := by
  rw [Cramer.altitude,Finset.sup_le_iff] at *
  intro i hi
  have hne:=mem_support_iff.mp hi
  rw [MvPolynomial.coeff_add] at hne ⊢
  by_cases hf:F.coeff i=0
  · rw [hf,zero_add] at hne ⊢
    exact hh i (mem_support_iff.mpr hne)
  by_cases hg:G.coeff i=0
  · rw [hg,add_zero]
    exact h i (mem_support_iff.mpr hf)
  have hs:=h i (mem_support_iff.mpr hf)
  have ht:=hh i (mem_support_iff.mpr hg)
  have ha:=Polynomial.natDegree_add_le (F.coeff i) (G.coeff i)
  omega

theorem alt_sum {ι:Type} {I:Finset ι} {R N:ℕ} {f:ι→Aster71.Plane.Cramer.Poly k}
    (h:∀i∈I,Cramer.altitude N (f i)≤R) : Cramer.altitude N (∑i∈I,f i)≤R := by
  induction I using Finset.induction_on with
  | empty => simp [Cramer.altitude]
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact alt_add (h _ (Finset.mem_insert_self ..))
      (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))

theorem pass_piece (s t:k) (u:Fin 4→₀ℕ) (c:Polynomial k) :
    pass s t (monomial u c)=C (c*Polynomial.C (s^u 2*t^u 3))*monomial (Cramer.idx (u 0) (u 1) 0 0) 1 := by
  rw [←Cramer.idx_mon,monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  simp [pass,cn]
  ring

theorem pass_altitude (s t:k) (P:Aster71.Plane.Cramer.Poly k) (N:ℕ) :
    Cramer.altitude N (pass s t P)≤Cramer.altitude N P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine alt_sum fun u hu=>?_
  rw [pass_piece,Cramer.altitude,Finset.sup_le_iff]
  intro i hi
  have ht:=mem_support_iff.mp hi
  rw [coeff_C_mul,coeff_monomial] at ht ⊢
  split at ht
  · rename_i he
    subst i
    have hh:=Polynomial.natDegree_mul_le (p:=P.coeff u) (q:=Polynomial.C (s^u 2*t^u 3))
    simp only [Polynomial.natDegree_C,add_zero] at hh
    have hc:=(Finset.le_sup (f:=fun v=>(P.coeff v).natDegree+N*(v 0+v 1)) hu)
    simp [Cramer.idx,Finsupp.single_apply]
    simpa only [map_mul,map_pow,Cramer.altitude] using (Nat.add_le_add_right hh _).trans hc
  simp_all

theorem clip_altitude (s t:k) (A:Four k) (N:ℕ) :
    Cramer.altitude N (em (clip s t A))≤Cramer.altitude N (em A) := by
  simpa only [pass_lift,lift] using pass_altitude s t (em A) N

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
section
variable {V P₀ Q₀:Four k} {d g:ℕ}
local notation "τ" => Tag.transport
open Tag
open Aster71.Plane.Jet.Radius Aster71.Plane.Jet.Panel
set_option maxHeartbeats 320000
set_option maxRecDepth 5600
theorem transverse_bound {E:Type} [Field E] [CharP E 2130706433] {P Q A B:E[X][X]}
    (hp:Koala29.Contact.Syl.ordinary P n) (hq:Koala29.Contact.Syl.ordinary Q n) (hn:n≤d)
    (h₁:P.natDegree≤d) (h₂:Q.natDegree≤d) (hc:d<2130706433)
    {t:ℕ} (hv:Koala29.Contact.Syl.ordinary A g) (hu:ExactAt (2*A*Polynomial.X+B*C Polynomial.X) t)
    (ht:t≤g+1) (hi:P*wheel (2*A) (-B) Q=wheel (2*A) (-B) P*Q) :
    (Polynomial.X:E[X])^(n*(n+1))∣resultant P Q d d := by
  by_cases hh:Koala29.Contact.Syl.ordinary P (n+1)
  · rw [resultant_comm]
    exact dvd_mul_of_dvd_right (order_resultant (q:=d) hn hq hh) _
  have ha:Koala29.Contact.Syl.ordinary (2*A) g := by
    simpa only [zero_add] using ordinary_mul (ordinary_zero (2:E[X][X])) hv
  refine transverse_resultant (B:=-B) ⟨hp,hh⟩ hq hn h₁ h₂ hc ha (d:=t) ?_ ht hi
  convert hu using 1;ring

theorem projected_charge [CharP k 2130706433]
    (hi:P₀*τ U V Q₀=τ U V P₀*Q₀)
    (hp:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a b P₀) n) (hq:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a b Q₀) n)
    (hn:n≤d) (h₁:degreeOf 1 P₀≤d) (h₂:degreeOf 1 Q₀≤d)
    (hc:d<2130706433) {t:ℕ}
    (hv:Koala29.Contact.Syl.ordinary (Cubic.Grid.Arc.spot a b V) g)
    (hu:ExactAt (2*Cubic.Grid.Arc.spot a b V*Polynomial.X+Cubic.Grid.Arc.spot a b U*C Polynomial.X) t)
    (ht:t≤g+1) :
    (Polynomial.X:(Frozen k)[X])^(n*(n+1))∣resultant (Cubic.Grid.Arc.spot a b P₀) (Cubic.Grid.Arc.spot a b Q₀) d d := by
  letI : CharP (Frozen k) 2130706433 :=
    charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective 2130706433
  exact transverse_bound hp hq hn ((spot_degree a b P₀).trans_le h₁)
    ((spot_degree a b Q₀).trans_le h₂) hc hv hu ht (spot_transport hi a b)

end
section
open Aster71.Plane.Jet.Radius Aster71.Plane.Jet.Panel
open Tag
local notation "em" => embed k
variable {ι:Type} {I:Finset ι} {site value:ι→k} {p t h:ι→ℕ} {d:ℕ} {V A B L:Four k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
local notation "px" => Polynomial.X
variable {K : Type*} [Field K]
variable {R P : (Polynomial K)[X]} {e q r d : ℕ}
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
theorem bonus_entry (hR : Koala29.Contact.Syl.ordinary R r) (hP : Koala29.Contact.Syl.ordinary P d)
    (hr : px ∣ R.coeff r) (hp : px ∣ P.coeff d) (i j : Fin (e+q)) :
    (px : (Polynomial K))^(r+d-i.val+(if i.val=r+d then 1 else 0)-credit e q r d j) ∣
      sylvester R P e q i j := by
  split
  swap
  · rw [add_zero,tsub_tsub]
    simpa [tsub_tsub] using entry hR hP i j
  rename_i hi
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_left]
    split
    · rename_i hh
      have hij:j.val ≤ i.val:=hh.1
      by_cases hy:j.val=r
      · simpa [hi,hy] using hp
      by_cases hk:j.val<r
      · rw [show r+d-i.val+1-(r-j.val)=0 by omega,pow_zero]
        exact one_dvd _
      have hpj:i.val-j.val<d:=by omega
      exact dvd_trans (pow_dvd_pow _ (show r+d-i.val+1-(r-j.val)≤d-(i.val-j.val) from
        le_trans (by omega : r+d-i.val+1-(r-j.val)≤1) (Nat.sub_pos_of_lt hpj))) (hP _)
    · exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_right]
    split
    · rename_i hh
      have hij:j.val ≤ i.val:=hh.1
      by_cases hy:j.val=d
      · simpa [hi,hy] using hr
      by_cases hk:j.val<d
      · rw [show r+d-i.val+1-(d-j.val)=0 by omega,pow_zero]
        exact one_dvd _
      have hpj:i.val-j.val<r:=by omega
      exact dvd_trans (pow_dvd_pow _ (show r+d-i.val+1-(d-j.val)≤r-(i.val-j.val) from
        le_trans (by omega : r+d-i.val+1-(d-j.val)≤1) (Nat.sub_pos_of_lt hpj))) (hR _)
    · exact dvd_zero _

theorem bonus_resultant (hr : r ≤ e) (hm : r+d<e+q)
    (hR : Koala29.Contact.Syl.ordinary R r) (hP : Koala29.Contact.Syl.ordinary P d)
    (ht : px ∣ R.coeff r) (hu : px ∣ P.coeff d) :
    (px : (Polynomial K))^(r*d+1) ∣ resultant R P e q := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let b (i:Fin (e+q)):=if i.val=r+d then 1 else 0
  let a (i:Fin (e+q)):=r+d-(σ i).val+b (σ i)-credit e q r d i
  have hb : ∑ i:Fin (e+q), b i = 1 := by
    rw [Finset.sum_eq_single (⟨r+d,hm⟩:Fin (e+q))]
    · simp [b]
    · intro j hj hn
      exact if_neg (fun he=> hn (Fin.ext he))
    simp
  have h : cone (e+q) (r+d)+1 ≤ (∑ i : Fin (e+q), a i) + cone e r + cone q d := by
    rw [add_assoc (∑ i : Fin (e+q), a i),← credit_sum,← Finset.sum_add_distrib,←hb]
    unfold cone
    rw [← Finset.sum_add_distrib,← Equiv.sum_comp σ]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [a]
    omega
  have hd : r*d+1 ≤ ∑ i : Fin (e+q), a i := by
    have hh := cone_le (q:=q) (d:=d) hr
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => bonus_entry hR hP ht hu (σ i) i)

end Koala29.Contact.Syl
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
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport
open Koala29.Contact.Syl
open Cramer (polar incl Frozen)
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C

theorem moved_collapse {E:Type} [Field E] (a b:E) (P:Polynomial (Polynomial E))
    (h:fiber (moved a b P)=0) : pc (px-pc a)∣P := by
  rw [fiber,moved_def,Polynomial.map_taylor,Polynomial.taylor_eq_zero] at h
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  have he:=congrArg (fun Q:Polynomial E=>Q.coeff i) h
  simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at he
  have hh:px ∣Polynomial.taylor a (P.coeff i) :=by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    exact he
  simpa only [pow_one] using (xd_taylor (P.coeff i) a 1).mp (by rwa [pow_one])

theorem Horizontal.fiber_ne (ha:Horizontal A) (a b:k) : fiber (Cubic.Grid.Arc.spot a b A)≠0 := by
  have hn:MvPolynomial.X 0-C a≠(0:Four k) := by
    intro hz
    have he:=congrArg (degreeOf 0) (sub_eq_zero.mp hz)
    simp at he
  have hrel:=Cramer.polar_prime (ha.relative hn (Nat.eq_zero_of_le_zero
    ((degreeOf_sub_le ..).trans (by simp [degreeOf_X]))))
  have hf:polar k (MvPolynomial.X 0-C a)=pc (px-pc (Aster71.Plane.Cramer.incl k a)) := by
    rw [map_sub]
    simp [Cramer.polar]
  rw [hf] at hrel
  intro h
  have hu:=hrel (moved_collapse (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k A) h) (dvd_refl _)
  have hi:=hu.map (Polynomial.evalRingHom 0)
  have hj:=hi.map (Polynomial.evalRingHom (Aster71.Plane.Cramer.incl k a))
  simpa using hj

theorem Horizontal.linear (ha:Horizontal A) (hn:A≠0)
    (hp:∀P:Four k,Prime P→P∣A→degreeOf 1 P≤1)
    (a b:k) : ∃j:ℕ,Sharp (Cubic.Grid.Arc.spot a b A) j := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=>contradiction
  | h₂ A hu=>
    refine sharp_linear (ha.fiber_ne a b) ?_
    rw [spot_degree]
    have he:=small_factor (show A∣1 from hu.dvd) one_ne_zero 1
    simp at he
    omega
  | h₃ A P h hP ih =>
    have hl:=ha.part (dvd_mul_left A P)
    have hr:=ha.part (dvd_mul_right P A)
    obtain ⟨m,hm⟩:=ih hl h (fun J hj hd=>hp J hj (dvd_mul_of_dvd_right hd _))
    obtain ⟨n,hn⟩:=sharp_linear (hr.fiber_ne a b)
      ((spot_degree ..).trans_le (hp P hP (dvd_mul_right ..)))
    rw [map_mul]
    exact ⟨_,hn.mul hm⟩

end Radius
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
open MvPolynomial (pderiv pderiv_mul pderiv_X)
open scoped Classical
section
local notation "px" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
theorem spot_partial (A:Four k) (a b:k) :
    Cubic.Grid.Arc.spot a b (pderiv 1 A)=(Cubic.Grid.Arc.spot a b A).derivative := by
  induction A using MvPolynomial.induction_on with
  | C c=>simp [Cubic.Grid.Arc.spot,polar,moved_def]
  | add A B ha hb=>simp only [map_add,ha,hb]
  | mul_X A i ha=>
    have hh : Cubic.Grid.Arc.spot a b (pderiv 1 (MvPolynomial.X i))=(Cubic.Grid.Arc.spot a b (MvPolynomial.X i)).derivative := by
      fin_cases i <;> simp [Cubic.Grid.Arc.spot,polar,moved_def,pderiv_X,Pi.single_apply]
    rw [pderiv_mul,map_add,map_mul,map_mul,ha,hh,map_mul,derivative_mul]

section
variable {E:Type} [Field E] {L:E[X][X]} {m d:ℕ}

theorem ordinary_diff (h:Koala29.Contact.Syl.ordinary L m) : Koala29.Contact.Syl.ordinary L.derivative (m-1) := by
  intro j
  rw [coeff_derivative,tsub_tsub,add_comm 1 j]
  exact dvd_mul_of_dvd_left (h _) _

end
end
section
local notation "xx" => Polynomial.X
variable {E:Type} [Field E] {L:E[X][X]} {m d:ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
def grad (L:E[X][X]) (d:ℕ) := xx*L.derivative-(d:E[X][X])*L

theorem grad_hit (L:E[X][X]) (d j:ℕ) :
    (grad L d).coeff j = L.coeff j * ((j:E[X])-(d:E[X])) := by
  rw [grad,coeff_sub,←map_natCast C,coeff_C_mul]
  cases j with
  | zero => simp;ring
  | succ j => rw [coeff_X_mul,coeff_derivative];simp only [Nat.cast_succ];ring

theorem grad_low (h:Koala29.Contact.Syl.ordinary L m) (d:ℕ) : Koala29.Contact.Syl.ordinary (grad L d) m := by
  intro j
  rw [grad_hit]
  exact dvd_mul_of_dvd_left (h _) _

theorem grad_charge (hl:ExactAt L m) (hf:fiber L≠0) (hd:L.natDegree=d) (hm:m≤d) :
    (xx:E[X])^(m*(m-1)+(if Sharp L m then 0 else 1)) ∣
      resultant L.derivative (grad L d) (d-1) (d-1) := by
  have hh:=hl.low
  rw [mul_comm m]
  split
  · rw [add_zero]
    exact order_resultant (by omega) (ordinary_diff hh) (grad_low hh d)
  rename_i hx
  have ht:(L.coeff m).coeff 0=0:=by by_contra h;exact hx ⟨hh,h⟩
  have hv:0< m:=by
    by_contra! he
    have h₀:m=0:=by omega
    subst m
    apply hl.high
    intro j
    rcases Nat.eq_zero_or_pos j with hj|hj
    · simpa [hj,X_dvd_iff] using ht
    simp [show 0+1-j=0 by omega]
  have hy:m<d:=by
    by_contra! hy
    apply hf
    ext j
    rw [fiber_coeff,coeff_zero]
    rcases lt_trichotomy j m with hj|hj|hj
    · exact X_pow_dvd_iff.mp (hh j) 0 (by omega)
    · rwa [hj]
    rw [coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<j),coeff_zero]
  refine bonus_resultant (r:=m-1) (d:=m) (by omega) (by omega) (ordinary_diff hh) (grad_low hh d) ?_ ?_
  · rw [coeff_derivative,Nat.sub_add_cancel (show 1≤ m from hv)]
    exact dvd_mul_of_dvd_left (X_dvd_iff.mpr ht) _
  rw [grad_hit]
  exact dvd_mul_of_dvd_left (X_dvd_iff.mpr ht) _

open Jet.Panel
theorem spot_gradient {A:Four k} (a b:k) (d:ℕ) :
    Cubic.Grid.Arc.spot a b (strip d A)=grad (Cubic.Grid.Arc.spot a b A) d + (Cubic.Grid.Arc.spot a b A).derivative*C (C (Aster71.Plane.Cramer.incl k b)) := by
  have hx:Cubic.Grid.Arc.spot a b (MvPolynomial.X 1)=xx+C (C (Aster71.Plane.Cramer.incl k b)):=by simp [Cubic.Grid.Arc.spot,polar,moved_def]
  rw [strip,map_sub,map_mul,map_mul,map_natCast,spot_partial,hx,grad]
  ring

end
section
open Jet.Radius
open Finset
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d:ℕ}
variable {A:Four k}
open Jet.Panel
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
theorem discriminant_bill [Infinite k] [CharP k 2130706433]
    (ha:A≠0) (hs:Squarefree A) (hh:Aster71.Plane.Jet.Radius.Horizontal A) (ht:degreeOf 1 A=d)
    (hd:1<d) (hp:d<2130706433) (hi:Set.InjOn site I)
    (hm:∀ i∈I,m i≤d) (he:∀ i∈I,ExactAt (Cubic.Grid.Arc.spot (site i) (value i) A) (m i)) (v:ℕ) :
    (∑i∈I,(m i*(m i-1)+(if Sharp (Cubic.Grid.Arc.spot (site i) (value i) A) (m i) then 0 else 1)))
      + d*(d-1)*v ≤ 2*(d-1)*altitude v (embed k A) := by
  obtain ⟨hneq,hlt⟩:=part_nonzero (show 0<degreeOf 1 A by omega) (by omega)
  have hB:=alt_part_y A hneq v
  have hAv:=(measure_own A ha v)
  rw [ht] at hAv
  have hm':(d-1)*v≤altitude v (embed k A):=
    (Nat.mul_le_mul_right _ (Nat.sub_le d _)).trans hAv
  have hw:degreeOf 1 (pderiv 1 A)=d-1:=(part_exact (by omega : 0<degreeOf 1 A) (by omega)).trans
    (congrArg (fun z:ℕ=>z-1) ht)
  have hz:=charge_bound (site:=site) (value:=value) (m:=fun i=>m i*(m i-1)+
      (if Sharp (Cubic.Grid.Arc.spot (site i) (value i) A) (m i) then 0 else 1))
    (hh.gradient ha hs (by omega) ht hp) hw (by omega) (Aster71.Plane.Jet.Panel.strip_bound ht.le)
    v hm' (strip_cost hneq v d) hi (by
      intro i hi'
      rw [spot_partial,spot_gradient,resultant_add_mul_right _ _ _ _ _ (by simp)]
      · exact grad_charge (he i hi') (hh.fiber_ne _ _) ((spot_degree ..).trans ht) (hm i hi')
      rw [←spot_partial,spot_degree,hw])
  have hq:d*(d-1)*v=(d-1)*(d-1)*v+(d-1)*v:=by
    rw [←add_mul,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega:1≤d)]
  rw [hq,←add_assoc,two_mul,add_mul]
  refine (Nat.add_le_add_right hz _).trans ?_
  rw [add_assoc,←Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
local notation "px" => Polynomial.X
variable {K : Type*} [Field K]
variable {R P : (Polynomial K)[X]} {e q r d : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
theorem axis_single {m i j k:ℕ} {L:(Polynomial K)[X]}
    (h:Koala29.Contact.Syl.ordinary L m) (ht:px∣L.coeff m)
    (hi:i=m+k+1 ∨ i+1=m+k) (hj:j ≤ i)
    (hplus:i=m+k+1 → px∣L.coeff (m+1))
    (hminus:i+1=m+k → px^2∣L.coeff (m-1)) :
    px^(m+k-i+1-(k-j)) ∣ L.coeff (i-j) := by
  rcases hi with hi|hi
  · by_cases hm:i-j=m
    · exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤1)).trans (by rw [hm,pow_one];exact ht)
    by_cases hm':i-j=m+1
    · exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤1)).trans (by rw [hm',pow_one];exact hplus hi)
    exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤ m-(i-j))).trans (h _)
  by_cases hm:i-j=m
  · exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤1)).trans (by rw [hm,pow_one];exact ht)
  by_cases hm':i-j=m-1
  · exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤2)).trans (by rw [hm'];exact hminus hi)
  exact (pow_dvd_pow _ (by omega : m+k-i+1-(k-j)≤ m-(i-j))).trans (h _)

theorem axis_entry {u:ℕ} (hR:Koala29.Contact.Syl.ordinary R r) (hP:Koala29.Contact.Syl.ordinary P d)
    (hr:px∣R.coeff r) (hp:px∣P.coeff d)
    (hi:u=r+d+1 ∨ u+1=r+d)
    (hplus:u=r+d+1 → px∣R.coeff (r+1) ∧ px∣P.coeff (d+1))
    (hminus:u+1=r+d → px^2∣R.coeff (r-1) ∧ px^2∣P.coeff (d-1))
    (i j : Fin (e+q)) :
    (px:(Polynomial K))^(r+d-i.val+((if i.val=r+d then 1 else 0)+(if i.val=u then 1 else 0))-credit e q r d j) ∣
      sylvester R P e q i j := by
  by_cases he:i.val=u
  swap
  · rw [if_neg he,add_zero]
    exact bonus_entry hR hP hr hp i j
  subst u
  rw [if_neg (by omega : i.val≠r+d),if_pos rfl,zero_add]
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_left]
    split
    · rename_i hh
      rw [add_comm r d]
      exact axis_single hP hp (by omega) hh.1 (fun hh=>(hplus (by omega)).2)
        (fun hh=>(hminus (by omega)).2)
    exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_right]
    split
    · rename_i hh
      exact axis_single hR hr hi hh.1 (fun hh=>(hplus hh).1) (fun hh=>(hminus hh).1)
    exact dvd_zero _

theorem axis_resultant {u:ℕ}
    (hr : r ≤ e) (hm : r+d<e+q) (hv:u<e+q)
    (hR : Koala29.Contact.Syl.ordinary R r) (hP : Koala29.Contact.Syl.ordinary P d)
    (ht : px ∣ R.coeff r) (hu : px ∣ P.coeff d)
    (hi:u=r+d+1 ∨ u+1=r+d)
    (hplus:u=r+d+1 → px∣R.coeff (r+1) ∧ px∣P.coeff (d+1))
    (hminus:u+1=r+d → px^2∣R.coeff (r-1) ∧ px^2∣P.coeff (d-1)) :
    (px : (Polynomial K))^(r*d+2) ∣ resultant R P e q := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let b (i:Fin (e+q)):= (if i.val=r+d then 1 else 0)+(if i.val=u then 1 else 0)
  let a (i:Fin (e+q)):=r+d-(σ i).val+b (σ i)-credit e q r d i
  have hb₀ (k:ℕ) (hk:k<e+q) : ∑ i:Fin (e+q), (if i.val=k then 1 else 0)=1 := by
    rw [Finset.sum_eq_single (⟨k,hk⟩:Fin (e+q))]
    · simp
    · intro j hj hn
      exact if_neg (fun he=> hn (Fin.ext he))
    simp
  have hb : ∑ i:Fin (e+q), b i = 2 := by
    unfold b
    rw [Finset.sum_add_distrib,hb₀ _ hm,hb₀ _ hv]
  have h : cone (e+q) (r+d)+2 ≤ (∑ i : Fin (e+q), a i) + cone e r + cone q d := by
    rw [add_assoc (∑ i : Fin (e+q), a i),← credit_sum,← Finset.sum_add_distrib,←hb]
    unfold cone
    rw [← Finset.sum_add_distrib,← Equiv.sum_comp σ]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [a]
    omega
  have hd : r*d+2 ≤ ∑ i : Fin (e+q), a i := by
    have hh := cone_le (q:=q) (d:=d) hr
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => axis_entry hR hP ht hu hi hplus hminus (σ i) i)

end Koala29.Contact.Syl
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
variable {P₁ P₂:(Polynomial K)[X]} {e b m:ℕ}
local notation "xx" => Polynomial.X
set_option maxHeartbeats 730000
set_option maxRecDepth 5000
section
theorem terrace_y : Koala29.Contact.Syl.ordinary (xx:(Polynomial K)[X]) 1 := by
  intro i
  by_cases h:i=1
  · simp [h]
  simp [coeff_X,Ne.symm h]

theorem terrace_x : ExactAt (C (xx:(Polynomial K))) 1 := by
  constructor
  · intro i;cases i <;> simp [coeff_C]
  intro hz
  have hu:=hz 0
  rw [coeff_C_zero] at hu
  exact one_ne_zero ((coeff_X_one).symm.trans (X_pow_dvd_iff.mp hu 1 Dp))

theorem terrace_sub (h:Koala29.Contact.Syl.ordinary P d) (h':Koala29.Contact.Syl.ordinary Q r) (hd:n≤d) (hr:n≤r) :
    Koala29.Contact.Syl.ordinary (P-Q) n := by
  intro i
  rw [coeff_sub]
  exact dvd_sub ((pow_dvd_pow xx (by omega:n-i≤d-i)).trans (h i))
    ((pow_dvd_pow xx (by omega:n-i≤r-i)).trans (h' i))

theorem Second.before (h:Second P Q A n) (hp:Koala29.Contact.Syl.ordinary P d) :
    Koala29.Contact.Syl.ordinary (C xx*A+xx*Q) (min n d+1) := by
  have hh:=terrace_sub h.low (ordinary_mul terrace_y (ordinary_mul terrace_y hp))
    (show min n d+2≤n+2 by omega) (by omega)
  rw [show xx*(xx*P+C xx*Q)+C (xx^2)*A-xx*(xx*P)=C xx*(C xx*A+xx*Q) by
    rw [map_pow];ring] at hh
  have ho:=ordinary_tail terrace_x hh
  rw [show min n d+2-1=min n d+1 by omega] at ho
  exact ho

theorem Second.base (h:Second P Q A n) (hp:Koala29.Contact.Syl.ordinary P d) (hq:Koala29.Contact.Syl.ordinary Q r) :
    Koala29.Contact.Syl.ordinary A (min (min n d) r) := by
  have hh:=terrace_sub (h.before hp) (ordinary_mul terrace_y hq)
    (show min (min n d) r+1≤ min n d+1 by omega) (by omega)
  rw [add_sub_cancel_right] at hh
  have ho:=ordinary_tail terrace_x hh
  rw [Nat.add_sub_cancel] at ho
  exact ho

def terrace (e m n d r:ℕ) :=
  max (m*(n+2)-2*e) (max (m*(min n d+1)-e) (m*min (min n d) r))


end
section
theorem terrace_remove (hp:Sharp P m) (ht:Koala29.Contact.Syl.ordinary (C xx*A+P*Q) (n+1)) :
    ∃B:(Polynomial K)[X],B.natDegree≤Q.natDegree ∧ Koala29.Contact.Syl.ordinary (A+P*B) n := by
  let W:(Polynomial K)[X]:=(fiber Q).map C
  have hz:C xx ∣ Q-W:=by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [X_dvd_iff,coeff_sub,coeff_sub]
    simp [W,coeff_map,fiber_coeff]
  obtain ⟨B,hB⟩:=hz
  have hd:W.natDegree≤Q.natDegree:=natDegree_map_le.trans natDegree_map_le
  refine ⟨B,?_,?_⟩
  · have he: (Q-W).natDegree≤Q.natDegree := (natDegree_sub_le ..).trans (max_le le_rfl hd)
    rwa [hB,natDegree_C_mul X_ne_zero] at he
  have hf:xx^(n+1)∣fiber P * fiber Q := by
    rw [←fiber_mul]
    have hh:=ordinary_fiber ht
    simp [fiber] at hh ⊢
    exact hh
  have hw:Koala29.Contact.Syl.ordinary W (n+1-m) := by
    intro i
    by_cases hi:i<n+1-m
    · have hh:=X_pow_dvd_iff.mp (fiber_tail hp hf) i hi
      simp [W,coeff_map,hh]
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hi)]
    simp
  have he:=terrace_sub ht (ordinary_mul hp.low hw) le_rfl (by omega)
  rw [show C xx*A+P*Q-P*W = C xx*(A+P*B) by
    linear_combination P*hB] at he
  have hh:=ordinary_tail terrace_x he
  rwa [Nat.add_sub_cancel] at hh

theorem Second.stair (h:Second (P*P₂) (P*P₁) A n)
    (hr:Sharp P m) (hm:m≤e) (he:P.natDegree≤e)
    (h₁:P₁.natDegree+1+e≤b) (h₂:P₂.natDegree+2+e≤b) :
    (xx:(Polynomial K))^(m*n)∣resultant P A e b := by
  let W:=xx*(xx*P₂+C xx*P₁)
  have hd:W.natDegree+e≤b := by
    have ha:=natDegree_mul_le (p:=xx) (q:=P₂)
    have hb:=natDegree_mul_le (p:=C (xx:(Polynomial K))) (q:=P₁)
    have hc:=natDegree_add_le (xx*P₂) (C xx*P₁)
    have ht:=natDegree_mul_le (p:=xx) (q:=xx*P₂+C xx*P₁)
    rw [natDegree_X] at ha ht
    rw [natDegree_C] at hb
    unfold W
    omega
  have ho:Koala29.Contact.Syl.ordinary (C xx*(C xx*A)+P*W) (n+2) := by
    unfold W
    convert h.low using 1
    rw [map_pow]
    ring
  obtain ⟨B,hB,hb⟩:=terrace_remove hr ho
  obtain ⟨Z₀,hZ,hz⟩:=terrace_remove hr hb
  have hh:=order_resultant (q:=b) hm hr.low hz
  rwa [resultant_add_mul_right _ _ _ _ _ (by omega:Z₀.natDegree+e≤b) he] at hh
end
end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
section
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d e:ℕ}
set_option maxHeartbeats 295000
set_option maxRecDepth 5600
noncomputable def stair (e m n d r:ℕ) (p:Prop) [Decidable p] := if p then m*n else terrace e m n d r
open scoped Classical


end
section
open MvPolynomial (pderiv pderiv_mul pderiv_X)
open scoped Classical
section
local notation "xx" => Polynomial.X
variable {E:Type} [Field E] {L:E[X][X]} {m d:ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
def AxisHeavy (L:E[X][X]) (m:ℕ) : Prop :=
  ¬Sharp L m ∧ ((2≤ m ∧ xx^2∣L.coeff (m-1)) ∨ xx∣L.coeff (m+1))

def axisSpend (L:E[X][X]) (m:ℕ) :=
  if AxisHeavy L m then 2 else if Sharp L m then 0 else 1

theorem axis_full (hl:ExactAt L m) (hf:fiber L≠0) (hd:L.natDegree=d)
    (hx:¬Sharp L m) : 0< m ∧ m<d ∧ xx∣L.coeff m := by
  have ht:(L.coeff m).coeff 0=0:=by by_contra h;exact hx ⟨hl.low,h⟩
  refine ⟨?_,?_,X_dvd_iff.mpr ht⟩
  · by_contra! he
    have h₀:m=0:=by omega
    subst m
    apply hl.high
    intro j
    rcases Nat.eq_zero_or_pos j with hj|hj
    · simpa [hj,X_dvd_iff] using ht
    simp [show 0+1-j=0 by omega]
  by_contra! hy
  apply hf
  ext j
  rw [fiber_coeff,coeff_zero]
  rcases lt_trichotomy j m with hj|hj|hj
  · exact X_pow_dvd_iff.mp (hl.low j) 0 (by omega)
  · rwa [hj]
  rw [coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<j),coeff_zero]

theorem axis_grad (hl:ExactAt L m) (hf:fiber L≠0) (hd:L.natDegree=d) (hm:m≤d) :
    (xx:E[X])^(m*(m-1)+axisSpend L m) ∣
      resultant L.derivative (grad L d) (d-1) (d-1) := by
  by_cases h:AxisHeavy L m
  swap
  · rw [axisSpend,if_neg h]
    exact grad_charge hl hf hd hm
  rw [axisSpend,if_pos h,mul_comm m]
  obtain ⟨hn,hd',hx⟩:=axis_full hl hf hd h.1
  have h₁:xx∣L.derivative.coeff (m-1) := by
    rw [coeff_derivative,Nat.sub_add_cancel hn]
    exact dvd_mul_of_dvd_left hx _
  have h₂:xx∣(grad L d).coeff m := by rw [grad_hit];exact dvd_mul_of_dvd_left hx _
  rcases h.2 with ⟨hm',hh⟩|hh
  · refine axis_resultant (u:=m-1+m-1) (by omega) (by omega) (by omega)
      (ordinary_diff hl.low) (grad_low hl.low d) h₁ h₂ (Or.inr (by omega))
      (fun _=>by omega) ?_
    intro _
    rw [coeff_derivative,Nat.sub_add_cancel (by omega:1≤ m-1),grad_hit]
    exact ⟨dvd_mul_of_dvd_left hh _,dvd_mul_of_dvd_left hh _⟩
  have he:m+1<d:=by
    by_contra! he
    apply hf
    ext j
    rw [fiber_coeff,coeff_zero]
    rcases lt_trichotomy j m with hj|hj|hj
    · exact X_pow_dvd_iff.mp (hl.low j) 0 (by omega)
    · rw [hj];exact X_pow_dvd_iff.mp (show xx^1∣L.coeff m by simpa using hx) 0 Dp
    by_cases hj':j=m+1
    · rw [hj'];exact X_pow_dvd_iff.mp (show xx^1∣L.coeff (m+1) by simpa using hh) 0 Dp
    rw [coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<j),coeff_zero]
  refine axis_resultant (u:=m-1+m+1) (by omega) (by omega) (by omega)
    (ordinary_diff hl.low) (grad_low hl.low d) h₁ h₂ (Or.inl rfl)
    ?_ (fun _=>by omega)
  intro _
  rw [coeff_derivative,Nat.sub_add_cancel hn,grad_hit]
  exact ⟨dvd_mul_of_dvd_left hh _,dvd_mul_of_dvd_left hh _⟩
end
section
open Jet.Radius
open Finset
variable {ι:Type} {I:Finset ι} {site value:ι→k} {m:ι→ℕ} {d:ℕ}
variable {A:Four k}
open Jet.Panel
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
theorem axis_disc_bill [Infinite k] [CharP k 2130706433]
    (ha:A≠0) (hs:Squarefree A) (hh:Jet.Radius.Horizontal A) (ht:degreeOf 1 A=d)
    (hd:1<d) (hp:d<2130706433) (hi:Set.InjOn site I)
    (hm:∀ i∈I,m i≤d) (he:∀ i∈I,ExactAt (spot (site i) (value i) A) (m i)) (v:ℕ) :
    (∑i∈I,(m i*(m i-1)+axisSpend (spot (site i) (value i) A) (m i)))
      + d*(d-1)*v ≤ 2*(d-1)*altitude v (embed k A) := by
  obtain ⟨hneq,hlt⟩:=part_nonzero (show 0<degreeOf 1 A by omega) (by omega)
  have hB:=alt_part_y A hneq v
  have hAv:=(measure_own A ha v)
  rw [ht] at hAv
  have hm':(d-1)*v≤altitude v (embed k A):=
    (Nat.mul_le_mul_right _ (Nat.sub_le d _)).trans hAv
  have hw:degreeOf 1 (pderiv 1 A)=d-1:=(part_exact (by omega : 0<degreeOf 1 A) (by omega)).trans
    (congrArg (fun z:ℕ=>z-1) ht)
  have hz:=charge_bound (site:=site) (value:=value) (m:=fun i=>m i*(m i-1)+
      axisSpend (spot (site i) (value i) A) (m i))
    (hh.gradient ha hs (by omega) ht hp) hw (by omega) (Aster71.Plane.Jet.Panel.strip_bound ht.le)
    v hm' (strip_cost hneq v d) hi (by
      intro i hi'
      rw [spot_partial,spot_gradient,resultant_add_mul_right _ _ _ _ _ (by simp)]
      · exact axis_grad (he i hi') (hh.fiber_ne _ _) ((spot_degree ..).trans ht) (hm i hi')
      rw [←spot_partial,spot_degree,hw])
  have hq:d*(d-1)*v=(d-1)*(d-1)*v+(d-1)*v:=by
    rw [←add_mul,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega:1≤d)]
  rw [hq,←add_assoc,two_mul,add_mul]
  refine (Nat.add_le_add_right hz _).trans ?_
  rw [add_assoc,←Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _

end
end
end
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
variable {P₁ P₂:(Polynomial K)[X]} {e b m:ℕ}
local notation "xx" => Polynomial.X
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
def axisResidue (P:(Polynomial K)[X]) (n e m:ℕ) :=
  m*n-(if Sharp P m then 0 else 2*(e-m))

theorem axis_residue (h:Koala29.Contact.Syl.ordinary (xx*(xx*(P*P₂)+C xx*(P*P₁))+C (xx^2)*A) (n+2))
    (hr:Koala29.Contact.Syl.ordinary P m) (hm:m≤e) (he:P.natDegree≤e)
    (h₁:P₁.natDegree+1+e≤b) (h₂:P₂.natDegree+2+e≤b)
    :
    (xx:(Polynomial K))^axisResidue P n e m ∣ resultant P A e b := by
  unfold axisResidue
  split
  · rename_i hsharp
    rw [Nat.sub_zero]
    let W:=xx*(xx*P₂+C xx*P₁)
    have hd:W.natDegree+e≤b := by
      have ha:=natDegree_mul_le (p:=xx) (q:=P₂)
      have hb:=natDegree_mul_le (p:=C (xx:(Polynomial K))) (q:=P₁)
      have hc:=natDegree_add_le (xx*P₂) (C xx*P₁)
      have ht:=natDegree_mul_le (p:=xx) (q:=xx*P₂+C xx*P₁)
      rw [natDegree_X] at ha ht
      rw [natDegree_C] at hb
      unfold W
      omega
    have ho:Koala29.Contact.Syl.ordinary (C xx*(C xx*A)+P*W) (n+2) := by
      unfold W
      convert h using 1
      rw [map_pow]
      ring
    obtain ⟨B,hB,hb⟩:=terrace_remove hsharp ho
    obtain ⟨Z₀,hZ,hz⟩:=terrace_remove hsharp hb
    have hh:=order_resultant (q:=b) hm hr hz
    rwa [resultant_add_mul_right _ _ _ _ _ (by omega:Z₀.natDegree+e≤b) he] at hh
  rw [show m*n-2*(e-m)=m*(n+2)-2*e by rw [mul_add,mul_comm m 2,Nat.mul_sub];omega]
  let W:=Polynomial.X*(Polynomial.X*P₂+C Polynomial.X*P₁)
  have hd:W.natDegree+e≤b := by
    have ha:=natDegree_mul_le (p:=Polynomial.X) (q:=P₂)
    have hb:=natDegree_mul_le (p:=C (Polynomial.X:(Polynomial K))) (q:=P₁)
    have hc:=natDegree_add_le (Polynomial.X*P₂) (C Polynomial.X*P₁)
    have ht:=natDegree_mul_le (p:=Polynomial.X) (q:=Polynomial.X*P₂+C Polynomial.X*P₁)
    rw [natDegree_X] at ha ht
    rw [natDegree_C] at hb
    unfold W
    omega
  have ho:Koala29.Contact.Syl.ordinary (C (Polynomial.X^2)*A+P*W) (n+2) := by
    unfold W
    convert h using 1
    ring
  have hz:=order_resultant (q:=b) hm hr ho
  rw [resultant_add_mul_right _ _ _ _ _ hd he,resultant_C_mul_right,←pow_mul] at hz
  by_cases hh:2*e≤ m*(n+2)
  · apply (mul_dvd_mul_iff_left (pow_ne_zero (2*e) (X_ne_zero (R:=K)))).mp
    rw [←pow_add,Nat.add_sub_of_le hh]
    exact hz
  simp [Nat.sub_eq_zero_of_le (le_of_not_ge hh)]

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 180000
set_option maxRecDepth 4500
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

open Cramer (Frozen incl)
open Koala29.Contact.Syl
local notation "px" => Polynomial.X
local notation "pc" => Polynomial.C
local notation "pc₂" => Polynomial.C.comp Polynomial.C
variable {a r:k} {m n q p:ℕ}

theorem heat_two (hh:weightedTotalDegree heat G=2):
    degreeOf 1 G≤2:=by
  apply degreeOf_le_iff.mpr
  intro i hi
  have hx:=(le_weightedTotalDegree heat hi).trans hh.le
  simp [heat_eq] at hx
  omega

theorem elastic (hh:degreeOf 1 G≤2) : ∃A B:Four k,
    MvPolynomial.X 1*δ G-2*G=em A+MvPolynomial.X 1*em B := by
  have hv: (Cramer.velocity k G).natDegree≤2 := (veldeg G).trans_le hh
  have he:=Match.as_quad hv
  apply_fun (Cramer.velocity k).symm at he
  simp only [Match.quad,RingEquiv.symm_apply_apply,map_add,map_mul,map_pow,
    Cramer.from_C,Cramer.from_X] at he
  refine ⟨-2*(rate G 0),-(rate G 1),?_⟩
  have hp:=congrArg (δ) he
  rw [hp]
  conv_lhs => rhs;rhs;rw [he]
  simp only [rate,map_add,pderiv_mul,pderiv_pow,pderiv_X_self,vv_embed,map_neg,map_mul,map_ofNat]
  ring


def xoff (a:k):Four k:=MvPolynomial.X 0-C a
def yoff (r:k):Four k:=MvPolynomial.X 1-C r


end Radius
end Aster71.Plane.Jet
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
theorem wedge_edge (h:tick a^(n+1)∣tube a r G) (hh:degreeOf 1 G≤2) :
    ∃A:Four k,tick a^(n+1)∣
       tick a*(MvPolynomial.X 1)^2*ray a r (δ (δ G)) + 4*MvPolynomial.X 1*ray a r (η G) +tick a*ray a r (em A) := by
  obtain ⟨A,B,ha⟩:=elastic hh
  have hb:=congrArg (δ) ha
  rw [map_sub,pderiv_mul,pderiv_X_self,pderiv_mul,show δ (2:Aster71.Plane.Cramer.Poly k)=0 by rw [←map_ofNat C 2,pderiv_C],
    map_add,vv_embed,pderiv_mul,pderiv_X_self,vv_embed] at hb
  have hc:MvPolynomial.X 1^2*δ (δ G)-2*MvPolynomial.X 1*δ G+2*G+em A=0:=by
    linear_combination MvPolynomial.X 1*hb-ha
  have hz:=congrArg (ray a r) hc
  simp only [map_add,map_mul,map_ofNat,map_sub,map_pow,map_zero,show ray a r (MvPolynomial.X 1)=MvPolynomial.X 1 by simp [ray]] at hz
  have he:=map_dvd zeroes h
  rw [map_pow,lower,show zeroes (tick a)=tick a by simp [zeroes,tick]] at he
  refine ⟨A,?_⟩
  convert dvd_sub (dvd_mul_of_dvd_right (reduce h) (2*MvPolynomial.X 1))
    (dvd_mul_of_dvd_right he (2*tick a)) using 1
  linear_combination tick a*hz

theorem spokes_one (h:tick a^(n+1)∣tube a r G) (hh:degreeOf 1 G≤2)
    (hc:Balance E M G) (he:tick a^d∣ray a r E) (hm:tick a^m∣ray a r M) :
    ∃L:Aster71.Plane.Cramer.Poly k, degreeOf 1 L=0 ∧ tick a^(d+m+n+1)∣
      (MvPolynomial.X 1)^1*spoke a r 4 0 0 E M (η G) - tick a*ray a r L*ray a r E*ray a r M := by
  obtain ⟨A,hA⟩:=wedge_edge h hh
  have hz:=congrArg (ray a r) (show (M*θ E-E*θ M)*η G=M*E*δ (δ G) from hc)
  simp only [map_mul,map_sub] at hz
  refine ⟨-(em A),?_,?_⟩
  · rw [degreeOf_neg];exact Nat.eq_zero_of_le_zero (Cramer.degree_embed _ _)
  rw [show d+m+n+1=d+m+(n+1) by omega,pow_add,pow_add]
  convert mul_dvd_mul (mul_dvd_mul he hm) hA using 1
  dsimp only [spoke]
  rw [map_neg]
  simp only [Nat.cast_ofNat,Nat.cast_zero]
  linear_combination tick a*MvPolynomial.X 1^2*hz

theorem spokes_zero (h:tick a^(q+p+1)∣tube a r G) (hh:weightedTotalDegree heat G=2)
    (hc:Balance E (M*W) G) (he:tick a^d∣ray a r E) (hm:tick a^m∣ray a r M)
    (hη:η G=N*W) (hk:W∣kick G) (hn:Solid N)
    (hw:W≠0) (hv:degreeOf 1 W=0) (hp:ExactRay a r W p) :
    ∃L:Aster71.Plane.Cramer.Poly k, degreeOf 1 L=0 ∧ tick a^(d+m+q+1)∣
      (MvPolynomial.X 1)^0*spoke a r 2 (q+p) 1 E M N - tick a*ray a r L*ray a r E*ray a r M := by
  obtain ⟨R,hR⟩:=hk
  have ht:degreeOf 1 (η G)=0:=by
    rw [hη]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [hv,hn.1]))
  obtain ⟨Zeta,hZ,hZR⟩:=linear_kick (kick_width hh ht hw hR)
  have hz:=congrArg (ray a r) (rise_velocity hc hη hR hw hv hn)
  simp only [riseTerm,map_mul,map_add,map_sub] at hz
  have hx:=kick_tail h hη hR hp.1 hp.2
  conv_rhs at hx=>lhs;rhs;rw [hZR]
  rw [map_add,map_mul,show ray a r (MvPolynomial.X 1)=MvPolynomial.X 1 by simp [ray]] at hx
  refine ⟨-Zeta,by rw [degreeOf_neg,hZ],?_⟩
  rw [show d+m+q+1=d+m+(q+1) by omega,pow_add,pow_add]
  convert mul_dvd_mul (mul_dvd_mul he hm) hx using 1
  dsimp only [spoke]
  rw [map_neg]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linear_combination -tick a*MvPolynomial.X 1*hz
end Aster71.Plane.Jet.Radius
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
variable {D E W:(Polynomial K)[X]}
section
variable {b:ℕ}
set_option maxHeartbeats 390000
set_option maxRecDepth 5000
theorem crest_cut (h:(C xx)^(d+d+m+1) ∣ peak ((C xx)^d*P) ((C xx)^d*Q) ((C xx)^m*D) d m) :
    crest (fiber P) (fiber Q) (fiber D) d m=0 := by
  apply peak_cut
  simpa only [map_pow] using h



end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
structure Slit (J:(Polynomial K)[X]) (j l:ℕ) : Prop where
  width:l≤j
  vanishes:∀i, i≤j→j < i+l→xx^(j-i+1)∣J.coeff i

theorem slit_at {l:ℕ} (he:zoom J=C xx^j*P) (hj:ExactAt J j)
    (hl:(fiber P).natDegree+l≤j) : Slit J j l := by
  refine ⟨by omega,?_⟩
  intro i hi h
  have hd:=coeff_eq_zero_of_natDegree_lt (show (fiber P).natDegree < i by omega)
  rw [flank_coeff he,if_pos hi] at hd
  rw [X_pow_dvd_iff]
  intro n hn
  rcases show n<j-i ∨ n=j-i by omega with hn|hn
  · exact X_pow_dvd_iff.mp (hj.low i) n hn
  rwa [hn]


end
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
section
set_option maxHeartbeats 960000
set_option maxRecDepth 11500
def Profile (a r:k) (P:Aster71.Plane.Cramer.Poly k) (d e:ℕ) :=
  ∃J:Polynomial (Polynomial (Frozen k)), zoom (lens a r P)=xc^d*J ∧
    fiber J≠0 ∧ (fiber J).natDegree=e

variable {e f l j c:ℕ}

theorem profile_of (hp:ExactAt (lens a r P) d) : ∃e:ℕ, Profile a r P d e := by
  obtain ⟨J,hJ⟩:=ordinary_iff.mp hp.low
  exact ⟨_,J,hJ,flank_exact hJ hp,rfl⟩

theorem profile_sharp (hp:Sharp (lens a r P) d) : Profile a r P d d := by
  obtain ⟨J,hJ⟩:=ordinary_iff.mp hp.low
  exact ⟨J,hJ,flank_exact hJ hp.exactAt,flank_sharp hJ hp⟩

theorem Profile.small (hp:Profile a r P d e) : e≤d := by
  obtain ⟨J,hj,_,rfl⟩:=hp
  exact flank_degree hj

theorem Profile.spread (hp:Profile a r P d e) (ha:ExactAt (lens a r P) d) (hl:e+l≤d) :
    Slit (lens a r P) d l := by
  obtain ⟨J,hj,_,rfl⟩:=hp
  exact slit_at hj ha hl

theorem Profile.mul (hp:Profile a r P d e) (hq:Profile a r Q m f) :
    Profile a r (P*Q) (d+m) (e+f) := by
  obtain ⟨L,hl,hl',rfl⟩:=hp
  obtain ⟨J,hj,hj',rfl⟩:=hq
  refine ⟨L*J,?_,?_,?_⟩
  · rw [map_mul,zoom_mul,hl,hj,pow_add]; ring
  · rw [fiber_mul]
    exact mul_ne_zero hl' hj'
  rw [fiber_mul,Polynomial.natDegree_mul hl' hj']

theorem profile_match (hd:degreeOf 1 P=0) (hm:degreeOf 1 M=0)
    (hn:degreeOf 1 N=0) (hl:degreeOf 1 L=0)
    (h:tick a^(d+m+n+1)∣(MvPolynomial.X 1)^i*spoke a r l c j P M N-
       tick a*ray a r L*ray a r P*ray a r M)
    {g:ℕ} (hp:Profile a r P d e) (hv:Profile a r M m f) (hw:Profile a r N n g)
    (ht:n≤g+i) (hu:e+l+j*g<2130706433) (h₁:f+c<2130706433) :
    e+l+j*g=f+c := by
  obtain ⟨L₁,hp,hp',rfl⟩:=hp
  obtain ⟨L₂,hv,hv',rfl⟩:=hv
  obtain ⟨L₃,hw,hw',rfl⟩:=hw
  rw [←map_pow] at hp hv hw
  exact turn_match hd hm hn hl h hp hv hw hp' hv' hw' ht hu h₁
end
section
variable {d' m' p' q':ℕ}
set_option maxHeartbeats 960000
set_option maxRecDepth 11500
theorem outer_margin (h:tick a^(q+p+1)∣tube a r G) (hh:weightedTotalDegree heat G=2)
    (hc:Balance E (M*W) G) (he:tick a^d∣ray a r E) (hm:tick a^m∣ray a r M)
    (hη:η G=N*W) (hk:W∣kick G) (hn:Solid N)
    (hw:W≠0) (hv:degreeOf 1 W=0) (hp:ExactRay a r W p)
    (hd:degreeOf 1 E=0) (hm₀:degreeOf 1 M=0)
    (h₁:Profile a r E d d') (h₂:Profile a r M m m')
    (h₃:Profile a r W p p') (h₄:Profile a r N q q')
    (h₅:d+m+p+q+5<2130706433) :
    q'+p'<q+p ∧
    (q+p≤q'+p'+1 → d'+4=m'+p' ∧ q'+1=q ∧ p'=p) ∧
    (q'=q → p'+2≤p ∧ d'+2=m'+p) := by
  have h₁b:=h₁.small
  have h₂b:=h₂.small
  have h₃b:=h₃.small
  have h₄b:=h₄.small
  have ht:degreeOf 1 (η G)=0:=by
    rw [hη]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [hv,hn.1]))
  have hm':degreeOf 1 (M*W)=0:=
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [hv,hm₀]))
  have ha:q+p≤q'+p'+1→d'+4=m'+p' := by
    intro ht'
    have hu:tick a^(m+p)∣ray a r (M*W) := by
      rw [map_mul,pow_add];exact mul_dvd_mul hm hp.1
    obtain ⟨L,hl,he'⟩:=spokes_one h (heat_two hh) hc he hu
    have hnp:Profile a r (η G) (q+p) (q'+p') := by rw [hη];exact h₄.mul h₃
    have hf:=profile_match hd hm' ht hl he' h₁ (h₂.mul h₃) hnp ht' (by omega) (by omega)
    omega
  have hb:q'=q → d'+2=m'+p := by
    intro ht'
    obtain ⟨L,hl,he'⟩:=spokes_zero h hh hc he hm hη hk hn hw hv hp
    have hf:=profile_match hd hm₀ hn.1 hl he' h₁ h₂ h₄ (by omega) (by omega) (by omega)
    omega
  omega

end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j i m:ℕ}
local notation "xx" => Polynomial.X
section
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
def AxisLevel (P:(Polynomial K)[X]) (n i:ℕ) :=
  ∃J:(Polynomial K)[X], zoom P=(C xx)^n*J ∧ fiber J≠0 ∧ (fiber J).natDegree=i

def axisOrd (P:(Polynomial K)[X]) := rootMultiplicity 0 (fiber P)

theorem axisOrd_le (hf:fiber P≠0) : n≤axisOrd P ↔ xx^n∣fiber P := by
  simp [axisOrd,le_rootMultiplicity_iff hf]

theorem axisOrd_mul (hf:fiber P≠0) (hg:fiber Q≠0) :
    axisOrd (P*Q)=axisOrd P+axisOrd Q := by
  rw [axisOrd,axisOrd,axisOrd,fiber_mul,rootMultiplicity_mul (mul_ne_zero hf hg)]

theorem axisOfExact (hp:ExactAt P n) : ∃i, AxisLevel P n i := by
  obtain ⟨J,hJ⟩:=ordinary_iff.mp hp.low
  exact ⟨_,J,hJ,flank_exact hJ hp,rfl⟩

theorem axisOfFiber (hp:fiber P≠0) : ∃n i,AxisLevel P n i := by
  have hh:FiniteMultiplicity (C xx) (zoom P) := by
    refine ⟨P.natDegree,fun h=> ?_⟩
    exact (Nat.lt_irrefl _) (high_bound hp (ordinary_iff.mpr h))
  obtain ⟨Q,hQ,hq⟩:=hh.exists_eq_pow_mul_and_not_dvd
  exact ⟨_,_,Q,hQ,mt (fiber_clear _).mpr hq,rfl⟩

theorem AxisLevel.exactAt (h:AxisLevel P n i) : ExactAt P n := by
  obtain ⟨J,hJ,hf,_⟩:=h
  refine ⟨ordinary_iff.mpr ⟨J,hJ⟩,fun hv=>hf ((fiber_clear _).mp ?_)⟩
  rwa [ordinary_iff,hJ,pow_succ,mul_dvd_mul_iff_left
    (pow_ne_zero n (C_ne_zero.mpr X_ne_zero))] at hv

theorem AxisLevel.unique (h:AxisLevel P n i) (h':AxisLevel P m j) : n=m ∧ i=j := by
  have le {n i m j:ℕ} (h:AxisLevel P n i) (h':AxisLevel P m j) : n≤ m := by
    by_contra! ht
    apply h'.exactAt.high
    rw [ordinary_iff]
    exact dvd_trans (pow_dvd_pow _ ht) (ordinary_iff.mp h.exactAt.low)
  have eq: n=m:=le_antisymm (le h h') (le h' h)
  subst m
  obtain ⟨J,hJ,_,rfl⟩:=h
  obtain ⟨G,hG,_,rfl⟩:=h'
  have he:=mul_left_cancel₀ (pow_ne_zero n (C_ne_zero.mpr X_ne_zero)) (hJ.symm.trans hG)
  exact ⟨rfl,by rw [he]⟩

theorem AxisLevel.mul (h:AxisLevel P n i) (h':AxisLevel Q m j) :
    AxisLevel (P*Q) (n+m) (i+j) := by
  obtain ⟨L,hl,hl',rfl⟩:=h
  obtain ⟨J,hj,hj',rfl⟩:=h'
  refine ⟨L*J,?_,?_,?_⟩
  · rw [zoom_mul,hl,hj,pow_add]; ring
  · rw [fiber_mul]; exact mul_ne_zero hl' hj'
  rw [fiber_mul,natDegree_mul hl' hj']

theorem AxisLevel.small (h:AxisLevel P n i) : i≤n := by
  obtain ⟨J,hJ,_,rfl⟩:=h
  exact flank_degree hJ

theorem AxisLevel.tight (h:AxisLevel P n i) (hf:fiber P≠0) :
    n≤axisOrd P ∧ (i=n ↔ axisOrd P=n) := by
  have hl: n≤axisOrd P:=(axisOrd_le hf).mpr (ordinary_fiber h.exactAt.low)
  refine ⟨hl,?_⟩
  obtain ⟨J,hJ,hf',rfl⟩:=h
  have ht:(fiber J).coeff n=(fiber P).coeff n := by
    rw [flank_coeff hJ,if_pos le_rfl,Nat.sub_self,fiber_coeff]
  constructor
  · intro he
    by_contra! hn
    have hz:=X_pow_dvd_iff.mp ((axisOrd_le hf).mp (show n+1≤axisOrd P by omega)) n (Nat.lt_succ_self n)
    rw [←ht,←he] at hz
    exact leadingCoeff_ne_zero.mpr hf' hz
  intro he
  by_contra! hn
  have hac: (fiber J).natDegree<n:=lt_of_le_of_ne (flank_degree hJ) hn
  have hz:(fiber P).coeff n=0:=ht.symm.trans (coeff_eq_zero_of_natDegree_lt hac)
  have hu:n+1≤axisOrd P := by
    rw [axisOrd_le hf,X_pow_dvd_iff]
    intro l hle
    rcases lt_or_eq_of_le (show l≤n by omega) with h|rfl
    · exact X_pow_dvd_iff.mp ((axisOrd_le hf).mp hl) _ h
    exact hz
  omega
end
section
set_option maxHeartbeats 500000
set_option maxRecDepth 5600
section
theorem AxisLevel.light (h:AxisLevel P (i+1) i) (hp:axisOrd P=i+2)
    (hf:fiber P≠0) (hg:AxisLevel Q n j) (hd:Q∣P) :
    axisOrd Q+j=2*n := by
  obtain ⟨A,rfl⟩:=hd
  rw [fiber_mul] at hf
  have hq:=left_ne_zero_of_mul hf
  have ha:=right_ne_zero_of_mul hf
  obtain ⟨r,g,hA⟩:=axisOfFiber ha
  obtain ⟨he,hi⟩:=h.unique (hg.mul hA)
  rw [axisOrd_mul hq ha] at hp
  obtain ⟨h₁,h₂⟩:=hg.tight hq
  obtain ⟨h₃,h₄⟩:=hA.tight ha
  have h₅:=hg.small
  have h₆:=hA.small
  omega

theorem AxisLevel.route (h:AxisLevel P (i+1) i) (hp:axisOrd P=i+2)
    (hf:fiber P≠0) (hg:AxisLevel Q n j) (hq:fiber Q≠0)
    (hr:R≠0) (hd:Q∣P^d*C R) : axisOrd Q+j=2*n := by
  induction d generalizing Q n j with
  | zero =>
    rw [pow_zero,one_mul] at hd
    have hh:=natDegree_le_of_dvd hd (C_ne_zero.mpr hr)
    rw [natDegree_C] at hh
    have he:=high_bound hq hg.exactAt.low
    have h₁:=hg.small
    have h₂:=(hg.tight hq).2
    omega
  | succ d ih =>
    rw [pow_succ',mul_assoc] at hd
    obtain ⟨A,B,ha,hb,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hd
    rw [fiber_mul] at hq
    have h₁:=left_ne_zero_of_mul hq
    have h₂:=right_ne_zero_of_mul hq
    rw [axisOrd_mul h₁ h₂]
    obtain ⟨r,s,hA⟩:=axisOfFiber h₁
    obtain ⟨u,v,hB⟩:=axisOfFiber h₂
    obtain ⟨hx,hy⟩:=hg.unique (hA.mul hB)
    have he:=h.light hp hf hA ha
    have hf':=ih hB h₂ hb
    omega

theorem axisLevel_x (K:Type) [Field K] (n:ℕ) : AxisLevel ((C (xx:(Polynomial K)))^n) n 0 := by
  exact ⟨1,by rw [zoom,←map_pow,C_comp,map_pow,mul_one],by simp [fiber],by simp [fiber]⟩

theorem AxisLevel.strip (h:AxisLevel P n i) (hp:C xx∣P) :
    ∃(Q:(Polynomial K)[X]) (m j:ℕ),P=(C xx)^m*Q ∧ fiber Q≠0 ∧ AxisLevel Q j i ∧ j<n:=by
  have hn:P≠0:=by
    intro hz
    apply h.exactAt.high
    rw [hz]
    intro u; simp
  have hh:=FiniteMultiplicity.of_not_isUnit (prime_C_iff.mpr prime_X).not_unit hn
  obtain ⟨Q,hQ,hq⟩:=hh.exists_eq_pow_mul_and_not_dvd
  have hf:fiber Q≠0:=mt (fiber_clear _).mpr hq
  obtain ⟨j,s,hs⟩:=axisOfFiber hf
  have hv:=h
  rw [hQ] at hv
  obtain ⟨hx,hy⟩:=hv.unique ((axisLevel_x _ _).mul hs)
  refine ⟨Q,_,j,hQ,hf,by simpa [hy] using hs,?_⟩
  by_contra! hle
  have hz:multiplicity (C xx) P=0:=by omega
  rw [hz,pow_zero,one_mul] at hQ
  exact hq (hQ ▸ hp)

end
section
private theorem axis_euler {A:(Polynomial K)} (h:xx^d∣A) :
    xx^(d+1)∣xx*A.derivative - (d:(Polynomial K))*A := by
  obtain ⟨P,rfl⟩:=h
  refine ⟨P.derivative,?_⟩
  rw [derivative_mul,derivative_X_pow]
  cases d with
  | zero => simp
  | succ d => rw [Nat.succ_sub_one,map_natCast,pow_succ',pow_succ'];ring


theorem axis_fiber_equal [CharP K 2130706433] {D M H Zeta:(Polynomial K)}
    (hD:D≠0) (hM:M≠0) (hH:H≠0)
    (hd:rootMultiplicity 0 D=d) (hm:rootMultiplicity 0 M=m) (hh:rootMultiplicity 0 H=n)
    (hd':d<2130706433) (hm':m<2130706433)
    (he:(M*D.derivative-D*M.derivative)*H=M*D*Zeta) (hz:xx^n∣Zeta) :
    d=m := by
  have ha:xx^d∣D:=by simpa using (le_rootMultiplicity_iff hD).mp hd.ge
  have hb:xx^m∣M:=by simpa using (le_rootMultiplicity_iff hM).mp hm.ge
  have hc:xx^n∣H:=by simpa using (le_rootMultiplicity_iff hH).mp hh.ge
  have h₁:=mul_dvd_mul (mul_dvd_mul hb hc) (axis_euler ha)
  have h₂:=mul_dvd_mul (mul_dvd_mul ha hc) (axis_euler hb)
  have h₃:=mul_dvd_mul (mul_dvd_mul hb ha) (mul_dvd_mul_left xx hz)
  rw [←pow_add,←pow_add,show m+n+(d+1)=d+m+n+1 by omega] at h₁
  rw [←pow_add,←pow_add,show d+n+(m+1)=d+m+n+1 by omega] at h₂
  rw [←pow_succ',←pow_add,←pow_add,show m+d+(n+1)=d+m+n+1 by omega] at h₃
  have hu:xx^(d+m+n+1)∣((d:(Polynomial K))-(m:(Polynomial K)))*(D*M*H) := by
    convert dvd_add (dvd_sub h₂ h₁) h₃ using 1
    linear_combination xx*he
  apply Aster71.Plane.Jet.Radius.sharp_natural (K:=K) hd' hm'
  by_contra hn
  have hw:IsUnit ((d:(Polynomial K))-(m:(Polynomial K))):=by
    simpa only [map_sub,map_natCast] using (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map C
  have h₄:=hw.dvd_mul_left.mp hu
  have h₅:d+m+n+1≤rootMultiplicity 0 (D*M*H):=by
    rw [le_rootMultiplicity_iff (mul_ne_zero (mul_ne_zero hD hM) hH)]
    simpa using h₄
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hD hM) hH),
    rootMultiplicity_mul (mul_ne_zero hD hM),hd,hm,hh] at h₅
  omega

theorem axis_match [CharP K 2130706433] {D M H Zeta:(Polynomial K)[X]}
    (hD:fiber D≠0) (hM:fiber M≠0) (hH:fiber H≠0)
    (hd:axisOrd D<2130706433) (hm:axisOrd M<2130706433)
    (he:(M*D.derivative-D*M.derivative)*H=M*D*Zeta)
    (hz:xx^(axisOrd H)∣fiber Zeta) :
    axisOrd D=axisOrd M := by
  refine axis_fiber_equal hD hM hH rfl rfl rfl hd hm ?_ hz
  simpa only [fiber,Polynomial.map_mul,Polynomial.map_sub,←derivative_map] using congrArg fiber he

end
end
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
theorem axis_form (hh:weightedTotalDegree heat G=2) :
    G=em (rate G 2)*MvPolynomial.X 1^2+em (rate G 1)*MvPolynomial.X 1+em (rate G 0) := by
  have hv:(Cramer.velocity k G).natDegree≤2:=(veldeg G).trans_le (heat_two hh)
  have he:=Match.as_quad hv
  apply_fun (Cramer.velocity k).symm at he
  simp only [Match.quad,RingEquiv.symm_apply_apply,map_add,map_mul,map_pow,
    Cramer.from_C,Cramer.from_X] at he
  exact he

theorem axis_form_low (hh:weightedTotalDegree heat G=2) (h:tick a^n∣tube a r G) :
    Koala29.Contact.Syl.ordinary (px*(px*lens a r (em (rate G 2))+xc*lens a r (em (rate G 1)))+
        pc (px^2)*lens a r (em (rate G 0))) (n+2) := by
  have he:=map_dvd zeroes h
  rw [map_pow,lower,show zeroes (tick a)=tick a by simp [zeroes,tick]] at he
  rw [axis_form hh,map_add,map_add,map_mul,map_mul,map_pow,show ray a r (MvPolynomial.X 1)=MvPolynomial.X 1 by simp [ray]] at he
  have hw:=map_dvd (window a 0 px) he
  have hs (j:ℕ):degreeOf 1 (em (rate G j))=0:=
    Nat.eq_zero_of_le_zero (Cramer.degree_embed _ _)
  rw [map_pow,lens_tick,
    map_add,map_add,map_mul,map_mul,map_pow,
    show window a 0 px (MvPolynomial.X 1)=px by simp [window],lens_ray _ _ (hs 2),lens_ray _ _ (hs 1),
    lens_ray _ _ (hs 0)] at hw
  rw [ordinary_iff,pow_add]
  obtain ⟨U,hU⟩:=hw
  refine ⟨U,?_⟩
  unfold zoom at hU
  simp only [zoom,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.X_comp,
    Polynomial.C_comp]
  rw [map_pow]
  linear_combination xc^2*hU

theorem axis_lens_high (hh:weightedTotalDegree heat G=2) (h:tick a^n∣tube a r G) :
    px^n∣fiber (lens a r (δ (δ G))) := by
  have hu:=ordinary_fiber (axis_form_low hh h)
  have hf:δ (δ G)=2*em (rate G 2) := by
    conv_lhs => rhs; rhs;rw [axis_form hh]
    simp only [map_add,pderiv_mul,pow_two,pderiv_X_self,vv_embed,map_zero,show δ (1:Aster71.Plane.Cramer.Poly k)=0 by rw [←map_one C,pderiv_C]]
    ring
  have h₁:px^n∣fiber (lens a r (em (rate G 2))) := by
    rw [←mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero),←pow_add,add_comm 2]
    convert hu using 1
    simp [fiber,pow_two,Polynomial.map_add,Polynomial.map_mul,mul_assoc]
  rw [hf,map_mul,fiber_mul]
  exact dvd_mul_of_dvd_right h₁ _

end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j i m:ℕ}
local notation "xx" => Polynomial.X
variable {D M W N Zeta:(Polynomial K)[X]} {p q f e l:ℕ}
set_option maxHeartbeats 500000
set_option maxRecDepth 5600
theorem AxisLevel.fiber_small (h:AxisLevel P n i) (hf:fiber P≠0)
    (h':i+1=n) (hl:¬AxisHeavy P n) : axisOrd P=i+2 := by
  have hn:¬Sharp P n:=by
    intro hs
    have hh:=h
    obtain ⟨J,hJ,_,he⟩:=hh
    have ha:=flank_sharp hJ hs
    omega
  obtain ⟨h₁,h₂⟩:=h.tight hf
  by_contra! he
  have h₃:=X_pow_dvd_iff.mp ((axisOrd_le hf).mp
    (show n+2≤axisOrd P by omega)) (n+1) (by omega)
  exact hl ⟨hn,.inr (X_dvd_iff.mpr ((fiber_coeff _).symm.trans h₃))⟩

theorem axisOrd_cap (hf:fiber P≠0) : axisOrd P≤P.natDegree := by
  have hd:=natDegree_le_of_dvd ((axisOrd_le hf).mp le_rfl) hf
  rw [natDegree_X_pow] at hd
  exact hd.trans natDegree_map_le

theorem axis_level_sharp (h:Sharp W p) : AxisLevel W p p := by
  obtain ⟨J,hJ⟩:=ordinary_iff.mp h.low
  exact ⟨J,hJ,flank_exact hJ h.exactAt,flank_sharp hJ h⟩

theorem axis_crash [CharP K 2130706433]
    (hd:AxisLevel D d j) (hm:AxisLevel M m i) (hn:AxisLevel N (q+1) q)
    (hw:Sharp W p) (hf:fiber N≠0) (hl:axisOrd N=q+2)
    (hr:R≠0) (hs:D∣N^f*C R) (ht:M∣N^e)
    (hv:C xx∣D) (h₁:d+2=m+p) (h₂:j+4=i+p)
    (h₃:d+m+p+q+8<2130706433)
    (he:(M*W*D.derivative-D*(M*W).derivative)*(N*W)=M*W*D*Zeta)
    (hz:xx^(q+1+p+1)∣fiber Zeta) : False := by
  obtain ⟨A,u,r,hA,hfA,ha,hrd⟩:=hd.strip hv
  have hd':A∣N^f*C R:=dvd_trans (show A∣D from ⟨_,hA.trans (mul_comm ..)⟩) hs
  have hi:=hn.route hl hf ha hfA hr hd'
  have hfM:fiber M≠0:=by
    intro h
    have hh:=((prime_C_iff.mpr prime_X).dvd_of_dvd_pow (((fiber_clear M).mpr h).trans ht))
    exact hf ((fiber_clear _).mp hh)
  have hj:=hn.route hl hf hm hfM (one_ne_zero (α:=(Polynomial K))) (by simpa using ht: M∣N^e*C 1)
  have hfW:=high_live hw
  have hfMW:fiber (M*W)≠0:=by rw [fiber_mul];exact mul_ne_zero hfM hfW
  have hfNW:fiber (N*W)≠0:=by rw [fiber_mul];exact mul_ne_zero hf hfW
  have hw':axisOrd W=p:=((axis_level_sharp hw).tight hfW).2.mp rfl
  have hg:axisOrd (M*W)=axisOrd M+p:=by rw [axisOrd_mul hfM hfW,hw']
  have hz':xx^(axisOrd (N*W))∣fiber Zeta:=by
    rw [axisOrd_mul hf hfW,hl,hw',show q+2+p=q+1+p+1 by omega]
    exact hz
  have hE:(M*W*A.derivative-A*(M*W).derivative)*(N*W)=M*W*A*Zeta:=by
    rw [hA,←map_pow,derivative_C_mul] at he
    apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero u (X_ne_zero (R:=K))))
    linear_combination he
  have hy:=axis_match hfA hfMW hfNW (by omega) (by omega) hE hz'
  omega

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet.Radius
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
section
open Cramer (Frozen incl Salt)
open Koala29.Contact.Syl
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
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
theorem axis_heavy (h:tick a^(q+p+1)∣tube a r G) (hh:weightedTotalDegree heat G=2)
    (hc:Balance E (M*W) G) (he:tick a^d∣ray a r E) (hm:tick a^m∣ray a r M)
    (hη:η G=N*W) (hk:W∣kick G) (hn:Solid N)
    (hw:W≠0) (hv:degreeOf 1 W=0) (hp:ExactRay a r W p)
    (hd:Solid E) (hm₀:Solid M)
    (h₁:ExactAt (lens a r E) d) (h₂:ExactAt (lens a r M) m)
    (h₃:Sharp (lens a r W) p) (h₄:ExactAt (lens a r N) q)
    (h₅:d+m+p+q+8<2130706433) (h₆:E∣N*θ E) (h₇:E≠0)
    (h₈:degreeOf 0 E<2130706433) (h₉:∃e:ℕ,M∣N^e) :
    ¬Sharp (lens a r N) q ∧
    (xc∣lens a r E → d+2=m+p → fiber (lens a r N)≠0 → AxisHeavy (lens a r N) q) := by
  obtain ⟨d',hd'⟩:=profile_of h₁
  obtain ⟨m',hm'⟩:=profile_of h₂
  obtain ⟨q',hq'⟩:=profile_of h₄
  have hb:=outer_margin h hh hc he hm hη hk hn hw hv hp hd.1 hm₀.1 hd' hm'
    (profile_sharp h₃) hq' (by omega)
  have hn':¬Sharp (lens a r N) q := by
    intro hu
    have hw:=((show AxisLevel (lens a r N) q q' from hq').unique (axis_level_sharp hu)).2
    omega
  refine ⟨hn',fun ht hl hf => ?_⟩
  by_contra hx
  have hq:q≤q'+1:=by
    by_contra! hn₁
    have hl:=(hq'.spread h₄ (l:=2) (by omega)).vanishes (q-1) (by omega) (by omega)
    rw [show q-(q-1)+1=2 by omega] at hl
    exact hx ⟨hn',.inl ⟨by omega,hl⟩⟩
  obtain ⟨hdm,hqeq,_⟩:=hb.2.1 (by omega)
  obtain ⟨T,hT,hET⟩:=chartAt_support h₆ hd h₇ h₈ a r
  rw [←lens_fixed _ _ hd,←lens_fixed _ _ hn] at hET
  obtain ⟨e,hmn⟩:=h₉
  have hm'':=(map_dvd (lens a r) hmn)
  rw [map_pow] at hm''
  have hh':=congrArg (lens a r) (show (M*W*θ E-E*θ (M*W))*η G=M*W*E*δ (δ G) from hc)
  simp only [hη,map_mul,map_sub,lens_part] at hh'
  have hu:=axis_lens_high hh h
  subst q
  have hd₁:AxisLevel (lens a r N) (q'+1) q':=hq'
  have hv₀:=hd₁.fiber_small hf rfl hx
  letI : CharP (Frozen k) 2130706433 := charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective _
  exact axis_crash (show AxisLevel (lens a r E) d d' from hd')
    (show AxisLevel (lens a r M) m m' from hm') hd₁ h₃ hf hv₀ hT hET hm'' ht hl hdm
    (by omega) hh' hu
end
section
open scoped Classical
variable {k:Type} [Field k] {P Q F G E H M N W L R B:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {d m n p q i:ℕ}
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
theorem axis_log {S:Type} [CommRing S] [DecompositionMonoid S] (f:S→S)
    (h:∀ A B,f (A*B)=f A*B+A*f B) {T D:S} (hd:D∣T^n) : D∣T*f D := by
  induction n generalizing D with
  | zero =>
    rw [pow_zero] at hd
    exact (isUnit_of_dvd_one hd).dvd
  | succ n ih =>
    rw [pow_succ'] at hd
    obtain ⟨A,B,ha,hb,rfl⟩:=exists_dvd_and_dvd_of_dvd_mul hd
    rw [h,mul_add,←mul_assoc T (f A),mul_left_comm T A]
    exact dvd_add (mul_dvd_mul_right (dvd_mul_of_dvd_left ha _) _) (mul_dvd_mul_left _ (ih hb))

theorem axis_spun_dvd (hs:Spun B E M G) (he:E≠0) (hm:M≠0)
    (h₁:R*lin B E=E*H) (h₂:θ R=0)
    (h₃:P*η G=Q*W) (h₄:E∣Q^d) (h₅:M∣Q^m) : W∣P*4*R*δ G := by
  have hx (U V:Aster71.Plane.Cramer.Poly k):drift (U*V)=drift U*V+U*drift V:=by rw [drift_product]
  have hy (U V:Aster71.Plane.Cramer.Poly k):θ (U*V)=θ U*V+U*θ V:=by rw [pderiv_mul]
  obtain ⟨A,ha⟩:=axis_log drift hx h₄
  obtain ⟨C,hc⟩:=axis_log drift hx h₅
  obtain ⟨D,hd⟩:=axis_log (θ) hy h₄
  obtain ⟨F,hf⟩:=axis_log (θ) hy h₅
  have hl:=congrArg (θ) h₁
  rw [hy,hy,h₂,zero_mul,zero_add] at hl
  have hk: 4*R*E^2*M*δ G = η G*(
      2*R*E*M*drift E-2*R*E^2*drift M+
      E*M*H*θ E-E^2*H*θ M+2*E^2*M*θ H) := by
    dsimp only [Spun] at hs
    linear_combination -R*hs+2*E*M*η G*hl-η G*(E*θ M+M*θ E)*h₁
  refine ⟨2*R*A-2*R*C+H*D-H*F+2*Q*θ H,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 he) hm)
  linear_combination P*hk +
    (2*R*E*M*drift E-2*R*E^2*drift M+E*M*H*θ E-E^2*H*θ M+2*E^2*M*θ H)*h₃ +
    2*W*R*E*M*ha-2*W*R*E^2*hc+W*E*M*H*hd-W*E^2*H*hf

end
end Aster71.Plane.Jet.Radius
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:(Polynomial K)[X]} {R:(Polynomial K)} {n d r g j:ℕ}
section
local notation "xx" => Polynomial.X
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
section
theorem two_lead (hp:Sharp P d) (hj:Koala29.Contact.Syl.ordinary J (j+1))
    (ht:xx∣J.coeff (j+1)) (hh:xx^2∣(P*J).coeff (d+j)) : xx^2∣J.coeff j := by
  let I:=Finset.HasAntidiagonal.antidiagonal (d+j)
  have hi:(d,j)∈I:=Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hc:xx^2∣∑u∈I.erase (d,j),P.coeff u.1*J.coeff u.2 := by
    apply Finset.dvd_sum
    intro u hu
    obtain ⟨hn,ha⟩:=Finset.mem_erase.mp hu
    have hv:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have he:u.1≠d:=fun hz=>hn (Prod.ext hz (by omega))
    by_cases h₁:u.1+2≤d
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow xx (by omega)).trans (hp.low u.1)) _
    by_cases h₂:d<u.1
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow xx (by omega)).trans (hj u.2)) _
    rw [show u.2=j+1 by omega,pow_two]
    exact mul_dvd_mul ((show xx^1∣P.coeff u.1 by
      exact (pow_dvd_pow xx (by omega)).trans (hp.low u.1)) |>
      fun h=>by simpa using h) ht
  rw [coeff_mul,←Finset.add_sum_erase I _ hi] at hh
  have hn:¬xx∣P.coeff d:=mt X_dvd_iff.mp hp.top
  exact (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left
    ((dvd_add_left hc).mp hh)

theorem rim (hp:Sharp P d) (hj:ExactAt J j)
    (hl:Koala29.Contact.Syl.ordinary (P*J+C (xx^2)*A) n) (hn:d+j<n) :
    2≤j ∧ xx∣J.coeff j ∧ xx^2∣J.coeff (j-1) := by
  have hf:=ordinary_fiber hl
  rw [show fiber (P*J+C (xx^2)*A)=fiber P*fiber J by simp [fiber]] at hf
  have hd:=fiber_tail hp hf
  have ht:xx∣J.coeff j:=by
    rw [X_dvd_iff,←fiber_coeff]
    exact X_pow_dvd_iff.mp hd j (by omega)
  have hj₀:0<j:=by
    by_contra! hh
    apply hj.high
    intro i
    cases i with
    | zero=>simpa [Nat.eq_zero_of_le_zero hh] using ht
    | succ i=>simp [Nat.eq_zero_of_le_zero hh]
  have hv:=hl (d+(j-1))
  rw [coeff_add,coeff_C_mul] at hv
  have hs:xx^2∣(P*J).coeff (d+(j-1)):=
    (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (by omega)).trans hv)
  have hl':xx^2∣J.coeff (j-1):=two_lead hp (by rw [Nat.sub_add_cancel hj₀];exact hj.low)
    (by rwa [Nat.sub_add_cancel hj₀]) hs
  refine ⟨?_,ht,hl'⟩
  by_contra! he
  have hu:j=1:=by omega
  subst j
  apply hj.high
  intro i
  match i with
  | 0=>exact hl'
  | 1=>simpa using ht
  | i+2=>simp

end
section
theorem Second.lateral (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hj:ExactAt J j) (hr:¬xx∣R)
    (hn:2*g+j<n) :
    2≤j ∧ xx∣J.coeff j ∧ xx^2∣J.coeff (j-1) := by
  have hb:Sharp (C R) 0:=⟨ordinary_zero _,by rw [coeff_C_zero];exact mt X_dvd_iff.mpr hr⟩
  have hx:Sharp (xx:(Polynomial K)[X]) 1:=by
    refine ⟨fun i=>?_,by simp⟩
    cases i <;> simp
  have hp:Sharp (xx*(C R*G)) (g+1):=by
    simpa only [zero_add,Nat.add_comm 1] using hx.mul (hb.mul hg)
  have hc:Koala29.Contact.Syl.ordinary (center R G U) (n-(g+j)) :=
    (h.center_limit hg.exactAt hj (r:=0) (by simp) (by simpa using hr)).2
  have hs:Sharp (xx*(C R*G)+C xx*U) (g+1):=by
    constructor
    · intro i
      have hd:=hc i
      rw [center,add_assoc,coeff_add] at hd
      exact (dvd_add_right (hp.low i)).mp ((pow_dvd_pow xx (by omega)).trans hd)
    rw [coeff_add,coeff_C_mul,coeff_add]
    simpa [coeff_zero_eq_eval_zero] using hp.top
  have hv:Sharp (xx*G*(xx*(C R*G)+C xx*U)) (1+g+(g+1)) := (hx.mul hg).mul hs
  apply rim hv hj (n:=n+2) (A:=A) _ (by omega)
  convert h.low using 1
  ring

end
end
section
variable {N H : ℕ} {z : (Polynomial K)} {a b : K} {c : ℕ → ℕ}
variable {v l : ℕ}
local notation "xx" => Polynomial.X
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
def ledge (j v i:ℕ) := max (amount j v (j+1) i) (if i<j then 2 else 0)



theorem ledge_dvd (hj:ExactAt J j) (hv:C ((xx:(Polynomial K))^v)∣J)
    (ht:xx∣J.coeff j) (ht':xx^2∣J.coeff (j-1)) (i:ℕ) :
    xx^ledge j v i ∣ J.coeff i := by
  have hh:xx^(j+1)∣fiber J:=by
    rw [X_pow_dvd_iff]
    intro k hk
    rcases (show k<j ∨ k=j by omega) with hk|hk
    · exact X_pow_dvd_iff.mp (ordinary_fiber hj.low) k hk
    rw [hk,fiber_coeff]
    exact X_dvd_iff.mp ht
  have ha:=amount_static hj.low hv hh i
  unfold ledge
  split
  · rename_i hi
    have hs:xx^2∣J.coeff i:=by
      rcases (show i+2≤j ∨ i=j-1 by omega) with hu|hu
      · exact (pow_dvd_pow xx (by omega)).trans (hj.low i)
      rwa [hu]
    rcases le_total 2 (amount j v (j+1) i) with he|he
    · rwa [max_eq_left he]
    rwa [max_eq_right he]
  rwa [max_eq_left (Nat.zero_le _)]

theorem Second.ledge (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hj:ExactAt J j) (hr:¬xx∣R)
    (hn:2*g+j<n) (hv:C ((xx:(Polynomial K))^v)∣J) (i:ℕ) :
    xx^Aster71.Plane.Cubic.Grid.Arc.ledge j v i ∣ J.coeff i := by
  obtain ⟨_,ht,ht'⟩:=h.lateral hg hj hr hn
  exact ledge_dvd hj hv ht ht' i

end
section
local notation "xx" => Polynomial.X
set_option maxHeartbeats 930000
set_option maxRecDepth 6500
section
theorem two_through (hp:Koala29.Contact.Syl.ordinary P d) (hj:ExactAt J j)
    (ht:xx∣J.coeff j) (hu:xx^2∣J.coeff (j-1)) {i:ℕ} (hi:i<d+j) :
    xx^2∣(P*J).coeff i := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro u hu'
  have hv:=Finset.HasAntidiagonal.mem_antidiagonal.mp hu'
  by_cases h₁:u.1+2≤d
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow xx (by omega)).trans (hp u.1)) _
  by_cases h₂:u.2<j
  · apply dvd_mul_of_dvd_right
    rcases (show u.2+2≤j ∨ u.2=j-1 by omega) with hl|hl
    · exact (pow_dvd_pow xx (by omega)).trans (hj.low u.2)
    rwa [hl]
  rw [show u.2=j by omega,pow_two]
  refine mul_dvd_mul ?_ ht
  simpa using (show xx^1∣P.coeff u.1 from (pow_dvd_pow xx (by omega)).trans (hp u.1))

def Stride (P:(Polynomial K)[X]) (n:ℕ) :=
  (∀i:ℕ,i+2≤n→xx^2∣P.coeff i) ∨ (Koala29.Contact.Syl.ordinary P (n-1) ∧ C xx∣P)

theorem Second.stride (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hj:ExactAt J j) (h₂:(2:K)≠0) :
    Stride (C R*(G^2*J)) n := by
  have ho:=((hg.pow 2).exactAt.mul hj).low
  by_cases hv:xx∣R
  swap
  · left
    intro i hi
    rw [coeff_C_mul]
    apply dvd_mul_of_dvd_right
    by_cases ht:n≤2*g+j
    · exact (pow_dvd_pow xx (by omega)).trans (ho i)
    have hc:=center_limit_sharp h hg hj hv h₂
    obtain ⟨_,ht,hu⟩:=h.lateral hg hj hv (by omega)
    exact two_through (hg.pow 2).low hj ht hu (by omega)
  by_cases hv':xx^2∣R
  · left
    intro i hi
    rw [coeff_C_mul]
    exact dvd_mul_of_dvd_left hv' _
  by_cases ht:n≤2*g+j+2
  · right
    refine ⟨?_,dvd_mul_of_dvd_left (_root_.map_dvd C hv) _⟩
    intro i
    rw [coeff_C_mul]
    have hx:=mul_dvd_mul hv (ho i)
    rw [←pow_succ'] at hx
    exact (pow_dvd_pow xx (by omega)).trans hx
  left
  have hh:Koala29.Contact.Syl.ordinary (center R G U) (g+3):=fun i=>
    (pow_dvd_pow xx (by omega)).trans ((h.center_limit hg.exactAt hj (r:=1)
      (by simpa using hv) hv').2 i)
  have he:=h.double_edge hg hv hv' hh
  have hf:=mul_dvd_mul (ordinary_fiber (hg.pow 2).low) he
  rw [←pow_add,←fiber_mul] at hf
  intro i hi
  rw [coeff_C_mul,pow_two]
  refine mul_dvd_mul hv ?_
  rw [X_dvd_iff,←fiber_coeff]
  exact X_pow_dvd_iff.mp hf i (by omega)

end
section
def strideFee (u:ℕ) (p:Bool) (i:ℕ) : ℕ :=
  if p then max (rise i u) (if i+2≤u then 2 else 0) else max (u-1-i) 1

theorem stride_anti (u:ℕ) (p:Bool) : Antitone (strideFee u p) := by
  intro i k hi
  unfold strideFee rise
  split_ifs <;> omega

theorem stride_rise (u:ℕ) (p:Bool) (i j:ℕ) :
    strideFee u p j≤ strideFee u p (i+j)+i := by
  unfold strideFee rise
  split_ifs <;> omega

theorem stride_left (u:ℕ) (p:Bool) (i:ℕ) : u ≤ 2*strideFee u p i+i := by
  unfold strideFee rise
  split_ifs <;> omega

theorem stride_right (u:ℕ) (p:Bool) (i:ℕ) : u ≤ strideFee u p (i+2)+strideFee u p i+i := by
  unfold strideFee rise
  split_ifs <;> omega

theorem Stride.fee (h:Stride P n) (ht:Second P Q A n) :
    ∃ p:Bool,∀ i:ℕ,xx^strideFee n p i∣P.coeff i := by
  rcases h with h|⟨hd,hx⟩
  · refine ⟨true,fun i=>?_⟩
    simp only [strideFee,if_true]
    by_cases hi:i+2≤n
    · rw [if_pos hi]
      rcases le_total (rise i n) 2 with h'|h'
      · rw [max_eq_right h']; exact h i hi
      rw [max_eq_left h']
      exact ht.coefficient i
    rw [if_neg hi,max_eq_left (Nat.zero_le _)]
    exact ht.coefficient i
  obtain ⟨V,hV⟩:=hx
  refine ⟨false,fun i=>?_⟩
  simp only [strideFee,Bool.false_eq_true,if_false]
  rw [max_def]
  split
  · rw [hV,coeff_C_mul,pow_one]
    exact dvd_mul_right ..
  exact hd i

end
end
end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U W:Four k} {a b:k} {n:ℕ}
open MvPolynomial (degreeOf weightedTotalDegree)
open scoped Classical
variable {ι β:Type} {g:k→k[X]} {Γ:Finset k} {I:Finset ι} {site value:ι→k}
variable {S T:k→k} {u:ι→ℕ→ℕ} {e j:ℕ}
set_option maxHeartbeats 630000
set_option maxRecDepth 7200
theorem weighted_top (h:degreeOf 1 P=2) (N:ℕ) :
    weighted (polar k (lead P)) N (altitude N P-2*N) := by
  have he : (velocity k P).coeff 2=lead P := by rw [lead,leadingCoeff,veldeg,h]
  intro i hi
  rw [←he] at hi ⊢
  have ht:=polar_height P N 2 i hi
  rw [add_mul] at ht
  omega

def TopAccount (I L:Finset ι) (u:ι→ℕ→ℕ) (H e:ℕ) : Prop :=
  ∀j:ℕ,j≤e→(∑i∈I,if i∈L then u i j else u i e)+(j+2)*132162≤H

theorem Scene.top_account [CharP k 2130706433]
    (hs:Scene Γ g S T I site value P) (he:lowerDegree P=e) (he':e≤20)
    (hc:∀i∈I,∀r,(Polynomial.X:(Frozen k)[X])^(u i r) ∣
      (Cubic.Grid.Arc.spot (site i) (value i) (lead P)).coeff r)
    (ha:∀i∈I, Antitone (u i)) (hl:∀i∈I,∀r s,u i s≤u i (r+s)+r) :
    ∃L:Finset ι,L⊆I ∧ 178305≤L.card ∧ TopAccount I L u (altitude 132162 P) e := by
  letI : CharP (Frozen k) 2130706433 :=
    charP_of_injective_ringHom (Aster71.Plane.Cramer.incl k).injective 2130706433
  let g' := fun z => (g z).map (Aster71.Plane.Cramer.incl k)
  have hgi:Set.InjOn g' Γ := fun _ h _ h' he =>
    hs.inj h h' (Polynomial.map_injective (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k).injective he)
  have hq:polar k (lead P)≠0:=(map_ne_zero_iff _ (polar_injective k)).mpr (lead_ne hs.prime.ne_zero)
  change (polar k (lead P)).natDegree=e at he
  have hf:∀j∈Finset.range (e+1),j≤(polar k (lead P)).natDegree:=by
    intro j hj;rw [Finset.mem_range] at hj;omega
  have hh:(∑_j∈Finset.range (e+1),(polar k (lead P)).natDegree)<Γ.card:=by
    rw [Finset.sum_const,smul_eq_mul,Finset.card_range,he]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.succ_le_succ he') he') (lt_of_lt_of_le Dp hs.count)
  obtain ⟨z,hz,hw⟩:=fee_select (f:=id) (T:=Finset.range (e+1)) (W:=fun _=>polar k (lead P))
    hgi (fun _ _=>hq) hf (fun _ _=>by omega) hh
  let L := I.filter fun i=>(g z).eval (site i)=value i
  refine ⟨L,Finset.filter_subset ..,hs.hits z hz,?_⟩
  intro j hj
  have hi:Set.InjOn (fun i=>Aster71.Plane.Cramer.incl k (site i)) I:=fun _ h _ h' he=>
    hs.sites h h' ((Aster71.Plane.Cramer.incl k).injective he)
  have hn:(g' z).natDegree≤132162:= natDegree_map_le.trans (hs.degrees z hz)
  have h:=fee_charge (value:=fun i=>Aster71.Plane.Cramer.incl k (value i)) (u:=u) (weighted_top hs.velocity 132162)
    hn hq (hj.trans_eq he.symm) hi hc ha hl (hw j (Finset.mem_range.mpr (by omega)))
  have ht:=lead_height hs.prime.ne_zero hs.velocity 132162
  rw [add_mul,←add_assoc]
  apply (Nat.le_sub_iff_add_le (by omega:2*132162≤altitude 132162 P)).mp
  refine le_trans (le_of_eq (congrArg (·+j*132162) (Finset.sum_congr rfl fun i hi' => ?_))) h
  simp only [L,Finset.mem_filter,hi',true_and,g',eval_map_apply,(Aster71.Plane.Cramer.incl k).injective.eq_iff,he]

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Load
open Finset Cramer
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
structure Rate where
  d:ℕ
  D:ℕ
  B:ℕ
  L:ℕ
  n:ℕ

namespace Rate
def K (s:Rate):=cells (s.D-s.d) (s.B-2) (s.L-1)
def fixed (s:Rate):=132162*degrees (s.D-s.d) (s.B-2) (s.L-1)+
    s.n*178305*(cells s.D s.B s.L-s.K)
def cash (s:Rate) (u:ℕ):=toll (s.D-s.d) (s.B-2) (s.L-1) (s.n-u)
def full (s:Rate):=toll s.D s.B s.L s.n
def roof (s:Rate):=univ.sup (fun u:Fin (s.d+3)=>
  10*s.full-(7*u.val*s.K+10*s.cash u.val))
def Good (s:Rate) : Prop :=
  s.d≤ s.D ∧ 2≤ s.B ∧ 1≤ s.L ∧ s.B-2≤ s.D-s.d ∧ s.B≤ s.D ∧
  bound s.d s.D s.B s.L < 45000000000000000 ∧
  10*(132162*degrees s.D s.B s.L)+262144*s.roof < 360000*s.K+10*s.fixed
instance (s:Rate) : Decidable s.Good := by unfold Good; infer_instance
end Rate

def row : ℕ→Rate
  | 7=>⟨7,733,169,2544,538⟩
  | 8=>⟨8,711,177,2217,524⟩
  | 9=>⟨9,601,161,1975,445⟩
  | 10=>⟨10,656,185,1760,487⟩
  | 11=>⟨11,634,185,1594,472⟩
  | 12=>⟨12,623,185,1456,465⟩
  | 13=>⟨13,601,185,1340,450⟩
  | 14=>⟨14,568,185,1240,428⟩
  | 15=>⟨15,568,185,1153,428⟩
  | _=>⟨16,513,169,1084,387⟩

theorem checks {d:ℕ} (hd:7≤d) (he:d≤16) : ∃s:Rate,s.d=d ∧ s.Good := by
  refine ⟨row d,?_⟩
  interval_cases d <;> decide +kernel

end Aster71.Plane.Cubic.Grid.Arc.Load
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] [CharP k 2130706433]
variable {ι:Type} {g:k→Polynomial k} {Γ:Finset k} {I:Finset ι} {site value:ι→k}
variable {S T:k→k} {F:Aster71.Plane.Cramer.Poly k} {μ:ι→ℕ} {H:ℕ}
open MvPolynomial (weightedTotalDegree)
section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
namespace Load
variable {s:Rate}

theorem Rate.gross (hs:s.Good) (hi:I.card≤262144) (hu:∀i∈I,μ i≤ s.d+2)
    (hc:H*s.K+s.fixed+(∑i∈I,s.cash (μ i)) ≤
      132162*degrees s.D s.B s.L+I.card*s.full) :
    10*H<7*(∑i∈I,μ i)+360000 := by
  have ht:(∑_i∈I,10*s.full) ≤ ∑i∈I,((7*μ i*s.K+10*s.cash (μ i))+s.roof):=by
    refine sum_le_sum fun i hi' => ?_
    have hb:=le_sup (s:=univ) (f:=fun u:Fin (s.d+3)=>
      10*s.full-(7*u.val*s.K+10*s.cash u.val)) (mem_univ ⟨μ i,by have:=hu i hi';omega⟩)
    change 10*s.full-(7*μ i*s.K+10*s.cash (μ i))≤ s.roof at hb
    omega
  rw [sum_const,sum_add_distrib,sum_const,sum_add_distrib,smul_eq_mul,smul_eq_mul,
    ←sum_mul,←Finset.mul_sum,←Finset.mul_sum,mul_left_comm I.card] at ht
  have hp:=hs.2.2.2.2.2.2
  have hz:=Nat.mul_le_mul_left 10 hc
  rw [mul_add,mul_add,mul_add,←mul_assoc 10 H] at hz
  have hm:=Nat.mul_le_mul_right s.roof hi
  by_contra! hh
  have hl:=Nat.mul_le_mul_right s.K hh
  rw [add_mul] at hl
  omega

end Load

theorem Scene.mass (h:Scene Γ g S T I site value F)
    (hd:7≤weightedTotalDegree total F) (he:weightedTotalDegree total F≤16)
    (hμ:∀ i,MvPolynomial.C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) F ∧
        ¬ MvPolynomial.C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) F) :
    10*altitude 132162 F<7*(∑i∈I,μ i)+360000 := by
  obtain ⟨s,hse,hs⟩:=Load.checks hd he
  have hu:∀i∈I,μ i≤ s.d+2:=by
    rw [hse]
    exact (circle_resultant h.prime h.velocity h.sites μ (fun j _=>(hμ j).1) 132162).2
  obtain ⟨ν,hν,hres⟩:=h.costs
  have hh:μ=ν:=by
    funext i
    by_contra hn
    rcases lt_or_gt_of_ne hn with h₁|h₁
    · exact (hμ i).2 ((pow_dvd_pow _ h₁).trans (hν i).1)
    exact (hν i).2 ((pow_dvd_pow _ h₁).trans (hμ i).1)
  subst ν
  refine Load.Rate.gross hs h.size hu ?_
  obtain ⟨hD,hB,hL,hsmall,hBD,hcap,_⟩:=hs
  rw [←hse] at hres
  have hq:=hres s.D s.B s.L (s.n*178305) s.n (fun _=>s.n) (fun _ _=>le_rfl)
    hD hB hL hsmall hBD (hcap.trans_le h.count) (by
      intro z hz
      simp only [sum_const,smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))
  rw [sum_const,smul_eq_mul,add_assoc (_*_) (132162*_)] at hq
  exact hq

end
section
open Polynomial Koala29.Contact.Syl
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
theorem Scene.body (h:Scene Γ g S T I site value F)
    (hd:7≤weightedTotalDegree total F) (he:weightedTotalDegree total F≤16) :
    3*altitude 132162 F<2179748+586873*lowerDegree F ∧
    396486*weightedTotalDegree total F<2179748+586873*lowerDegree F ∧ 2≤lowerDegree F := by
  obtain ⟨μ,hμ,_⟩:=h.costs
  have hm:=h.mass hd he hμ
  have hc:∀i∈I,∀j,(Polynomial.X:(Frozen k)[X])^rise j (μ i)∣
      (Cubic.Grid.Arc.spot (site i) (value i) (lead F)).coeff j:=by
    intro i hi
    exact (contact_second (α:=site i) (r:=value i) (μ:=μ i) h.velocity (hμ i).1).coefficient
  have hw:=lead_weight h.prime.ne_zero h.velocity
  obtain ⟨L,hl,hh,ht⟩:=h.top_account (u:=fun i j=>rise j (μ i)) rfl (by omega) hc
    (by intro i hi j l hj; simp only [rise]; split_ifs <;> omega)
    (by intro i hi j l; simp only [rise]; split_ifs <;> omega)
  have hp:=ht 0 (Nat.zero_le _)
  dsimp only at hp
  have ha:(∑i∈I,μ i) ≤ ∑i∈I, ((if i∈L then rise 0 (μ i) else rise (lowerDegree F) (μ i))
      + 2 + if i∈L then 0 else lowerDegree F) := by
    refine sum_le_sum fun i hi=>?_
    unfold rise
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at ha
  have hg:(∑i∈I,if i∈L then 0 else lowerDegree F)≤83839*lowerDegree F:=by
    have hv:(∑i∈I,if i∈L then 0 else lowerDegree F)+L.card*lowerDegree F=
        I.card*lowerDegree F:=by
      have hL:(∑i∈I,if i∈L then lowerDegree F else 0)=L.card*lowerDegree F:=by
        rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hl,sum_const,smul_eq_mul]
      rw [←hL,←sum_add_distrib,←smul_eq_mul,←sum_const]
      exact sum_congr rfl (fun i hi=>by split <;> omega)
    have hl':=Nat.mul_le_mul_right (lowerDegree F) hh
    have hs:=Nat.mul_le_mul_right (lowerDegree F) h.size
    omega
  have :=h.size
  have :=min_altitude F 132162
  omega

end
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
namespace Radius
open Panel
local notation "η" => pderiv (2:Fin 4)
open Koala29.Contact.Syl
variable {A B:Four k} {M N W:Aster71.Plane.Cramer.Poly k}

theorem panel_y (A:Four k) : degreeOf 0 (em A)=degreeOf 1 A := by
  have h:rate (em A) 0=A:=by
    rw [rate,show Cramer.velocity k (em A)=Polynomial.C A from Cramer.forward_embed _,Polynomial.coeff_C_zero]
  exact le_antisymm (Cramer.degree_embed A 0)
    ((congrArg (degreeOf 1) h.symm).trans_le (rate_limit (em A) 0 1 Dp))

theorem support_degree (hN:N≠0) (hn:em A∣N*pderiv 0 (em A))
    (h:0<degreeOf 1 A) (ht:degreeOf 1 A<2130706433) : 1≤degreeOf 0 N := by
  obtain ⟨hd,hx⟩:=part_nonzero h ht
  have hv:em (pderiv 1 A)≠0:=by
    intro hz
    have hy:=Cramer.forward_embed (pderiv 1 A)
    rw [hz,map_zero] at hy
    exact hd (Polynomial.C_eq_zero.mp hy.symm)
  rw [vy_embed] at hn
  have he:=degree_dvd hn (mul_ne_zero hN hv) 0
  rw [panel_y,degreeOf_mul_eq hN hv,panel_y] at he
  omega

theorem scene_width (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hd:7≤weightedTotalDegree Cramer.total F) (hf:weightedTotalDegree Cramer.total F≤16)
    (hA:Fixed A) (hB:Fixed B) (hk:Tag.Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*A)
    (hm:Solid M) (hn:Solid N) (hw:Aster71.Plane.Jet.Radius.Cleared W) (he:em (axis (rate F 0) K)=M*W)
    (hN:η G=N*W) (hl:Balance (em A) (M*W) G) : 1≤degreeOf 0 N := by
  have hh:=scene_drift h p hA hB hk h₁ h₂ hm hw he hN
  have h₀:=axis_live h hA hB h₁ h₂
  rw [he] at h₀
  have hx:=left_ne_zero_of_mul h₀
  have he':=hl.support hN (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) hh
    (right_ne_zero_of_mul h₀) (solid_embed hA) hw hm hn
  have hld:Aster71.Plane.Cubic.Grid.Arc.lead F=rate F 2:=by
    rw [Aster71.Plane.Cubic.Grid.Arc.lead,rate,Polynomial.leadingCoeff,veldeg,h.velocity]
  have hKA:K*A≠0:=h₂ ▸ h.rate_ne
  have hdegree:lowerDegree F=degreeOf 1 A:=by
    rw [lowerDegree,Cramer.polar_natDegree,hld,h₂,
      degreeOf_mul_eq (left_ne_zero_of_mul hKA) (right_ne_zero_of_mul hKA),hk.2,zero_add]
  have hv:=lead_weight h.prime.ne_zero h.velocity
  have hs:=(h.body hd hf).2.2
  exact support_degree (eta_load p.linear hN).1 he'.1 (by omega) (by omega)


end Radius
end Aster71.Plane.Jet
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Aster71.Plane.Cramer.Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Z₀:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Aster71.Plane.Cramer.Poly k}

variable {L O H:Aster71.Plane.Cramer.Poly k}
open Koala29.Contact.Syl
def Long (A:Aster71.Plane.Cramer.Poly k) : Prop := ∀B:Aster71.Plane.Cramer.Poly k, degreeOf 0 B=0 → B∣A → IsUnit B

theorem Long.adjoin (hq:Long Q) (hn:Q≠0) (hp:Prime P) (hy:0<degreeOf 0 P) :
    Long (P*Q) := by
  intro D hd hv
  have hne:D≠0:=ne_zero_of_dvd_ne_zero (mul_ne_zero hp.ne_zero hn) hv
  have hrel:¬P∣D := by
    intro hh
    exact hy.not_ge ((degree_dvd hh hne 0).trans hd.le)
  exact hq D hd ((hp.irreducible.isRelPrime_iff_not_dvd.mpr hrel).symm.dvd_of_dvd_mul_left hv)

structure Bands (H M A B:Aster71.Plane.Cramer.Poly k) (I:Finset ℕ) (W:ℕ→Aster71.Plane.Cramer.Poly k) : Prop where
  base : Sheet A B
  left : degreeOf 0 A=0
  right : degreeOf 0 B=0
  src : H=A*∏i∈I,W i
  dst : M=B*∏i∈I,(W i)^i
  pos : ∀i∈I,0 < i ∧ 0<degreeOf 0 (W i)
  ne : ∀i,W i≠0
  horiz : ∀i,Long (W i)
  off : ∀i,i∉I→W i=1

variable {A₀ B₀:Aster71.Plane.Cramer.Poly k} {I₀:Finset ℕ} {W₀:ℕ→Aster71.Plane.Cramer.Poly k} {e:ℕ}

theorem Bands.extend (h:Bands Q M A₀ B₀ I₀ W₀)
    (hp:Prime P) (hy:0<degreeOf 0 P) (he:0<e) :
    Bands (P*Q) (P^e*M) A₀ B₀ (insert e I₀) (fun i=> (if i=e then P else 1)*W₀ i) := by
  have ep:(∏i∈insert e I₀,W₀ i)=∏i∈I₀,W₀ i := by
    by_cases hi:e∈I₀
    · rw [insert_eq_of_mem hi]
    rw [prod_insert hi,h.off e hi,one_mul]
  have eq:(∏i∈insert e I₀,W₀ i^i)=∏i∈I₀,W₀ i^i := by
    by_cases hi:e∈I₀
    · rw [insert_eq_of_mem hi]
    rw [prod_insert hi,h.off e hi,one_pow,one_mul]
  refine ⟨h.base,h.left,h.right,?_,?_,?_,?_,?_,?_⟩
  · rw [h.src,prod_mul_distrib,ep,prod_ite_eq',if_pos (mem_insert_self ..),mul_left_comm]
  · simp only [mul_pow,prod_mul_distrib,eq,ite_pow,one_pow]
    rw [h.dst,prod_ite_eq',if_pos (mem_insert_self ..),mul_left_comm]
  · intro i hi
    rcases mem_insert.mp hi with hi|hi
    · subst i
      rw [if_pos rfl,degreeOf_mul_eq hp.ne_zero (h.ne _)]
      exact ⟨he,by omega⟩
    have hx:=(h.pos i hi)
    split
    · rw [degreeOf_mul_eq hp.ne_zero (h.ne _)]
      exact ⟨hx.1,by omega⟩
    simpa using hx
  · intro i
    exact mul_ne_zero (by split;exact hp.ne_zero;exact one_ne_zero) (h.ne _)
  · intro i
    split
    · exact (h.horiz i).adjoin (h.ne _) hp hy
    simpa using h.horiz i
  · intro i hi
    rw [if_neg (fun hj=>hi (mem_insert.mpr (.inl hj))),one_mul]
    exact h.off i (fun hj=>hi (mem_insert.mpr (.inr hj)))

theorem Sheet.bands (h:Sheet H M) :
    ∃ (A B:Aster71.Plane.Cramer.Poly k) (I:Finset ℕ) (W:ℕ→Aster71.Plane.Cramer.Poly k), Bands H M A B I W := by
  refine Sheet.induct_sections (C₀:=fun H M=>∃(A B:Aster71.Plane.Cramer.Poly k) (I:Finset ℕ) (W:ℕ→Aster71.Plane.Cramer.Poly k),
    Bands H M A B I W) ?_ ?_ h
  · intro H M hm hd hd'
    exact ⟨H,M,∅,fun _=>1,hm,hd,hd',by simp,by simp,by simp,by simp,
      fun _ _ _ hd=>isUnit_of_dvd_one hd,fun _ _=>rfl⟩
  intro P Q B e hp hy he _ _ _ ih
  obtain ⟨A,C₀,I,W,h⟩:=ih
  exact ⟨_,_,_,_,h.extend hp hy he⟩

end Radius
end Aster71.Plane.Jet
end
