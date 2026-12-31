import ProximityPrize.SubmissionLower.QuadCoalGlide
import ProximityPrize.SubmissionLower.QuadTensorWovenSix
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadFocusProportional
import ProximityPrize.SubmissionLower.QuadLensFirm
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
variable (a:Patch K)

theorem fast [Infinite K] (he:a.E.y≠0) (hg:a.G.c≠0)
    (h₂:(2:K)≠0) (h₃:(3:K)≠0) (t:K) :
    ∃ v:K, v≠t ∧ a.thrust v≠0 ∧ a.stride v≠0 := by
  let p:K:= -a.thrust 0/(2*a.E.y*a.G.c)
  let q:K:= -a.stride 0/(3*a.E.y*a.G.c)
  obtain ⟨v,hv⟩:=Finset.exists_notMem ({t,p,q}:Finset K)
  simp only [mem_insert,mem_singleton,not_or] at hv
  refine ⟨v,hv.1,fun hh=>hv.2.1 ?_,fun hh=>hv.2.2 ?_⟩
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero h₂ he) hg)).mpr
    unfold thrust at hh ⊢
    linear_combination hh
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero h₃ he) hg)).mpr
  unfold stride at hh ⊢
  linear_combination hh

def baseD (K:Type) [Field K]:Dual K→+*K:=(TrivSqZeroExt.fstHom K K K).toRingHom
variable (m:Patch (Dual K))
theorem quick (he:(m.map (baseD K)).E.c=0) (hg:(m.map (baseD K)).G.c≠0)
    {v:K} (ht:(m.map (baseD K)).thrust v≠0) (hs:(m.map (baseD K)).stride v≠0)
    {i j:Dual K} (hi:baseD K i≠baseD K j) :
    IsUnit (m.stepQ (duo v 0) i - m.stepQ (duo v 0) j) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
  change baseD K (m.stepQ (duo v 0) i - m.stepQ (duo v 0) j) ≠ 0
  rw [map_sub,map_stepQ,map_stepQ,show baseD K (duo v 0)=v from rfl,
    stepQ_flat _ he,stepQ_flat _ he,add_sub_add_left_eq_sub,←mul_sub]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hg) ht) (sub_ne_zero.mpr hi)

theorem quick_zero {D:Terrain L} (f:L→+*K) (h:Bound D 7) (h₂:(2:K)≠0)
    (he:(m.map (baseD K)).E.c=0) (hg:(m.map (baseD K)).G.c≠0)
    (hz:∀p q:Dual K,m.shadow D (lift₁ f) p q 0=0)
    {v:K} (ht:(m.map (baseD K)).thrust v≠0) (hs:(m.map (baseD K)).stride v≠0) :
    brow D (lift₁ f) m.G.c (m.lin (duo v 0))=0 := by
  have he':m.E.c^2=0:=by
    have hh:m.E.c=duo 0 m.E.c.snd:=by
      change m.E.c.fst=0 at he
      exact TrivSqZeroExt.ext he rfl
    rw [pow_two,hh,duo_mul];simp
  apply m.shade _ h he' _ _ _ _ hz
  · apply m.quick he hg ht hs
    rw [map_zero,map_one];exact zero_ne_one
  · apply m.quick he hg ht hs
    rw [map_zero,map_ofNat];exact Ne.symm h₂
  apply m.quick he hg ht hs
  rw [map_one,map_ofNat]
  intro hj
  exact one_ne_zero (α:=K) (by linear_combination -hj)
end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch

structure Fresh (a:Patch (Polynomial K)) (x:K) : Prop where
  den:a.E.c.eval x=0
  vert:a.E.y.eval x≠0
  grad:a.E.c.derivative.eval x≠0
  dir:a.G.c.eval x≠0

def tilt (x:K) : Polynomial K→+*Dual K :=
  Polynomial.eval₂RingHom (lift₁ (RingHom.id K)) (duo x 1)
theorem tilt_eq (x:K) (p:Polynomial K) :
    tilt x p=duo (p.eval x) (p.derivative.eval x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.derivative_C,Polynomial.eval_C,Polynomial.eval_zero,tilt,Polynomial.coe_eval₂RingHom,
       Polynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,duo_add,Polynomial.eval_add]
  | monomial n a hp =>
    rw [pow_succ,←mul_assoc]
    generalize Polynomial.C a*Polynomial.X^n=P at hp ⊢
    have hx:tilt x Polynomial.X=duo x 1:=Polynomial.eval₂_X ..
    rw [map_mul,hp,hx,duo_mul]
    simp only [Polynomial.derivative_mul,Polynomial.derivative_X,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_one,Polynomial.eval_X]
    congr 1 <;> ring

theorem under_tilt (x:K) : (baseD K).comp (tilt x)=Polynomial.evalRingHom x := by
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply,tilt_eq]
  rfl

theorem fresh_thin [Infinite K] {D:Terrain L} (f:L→+*K) (h:Bound D 7)
    (ht:Tops D) (h₂:(2:K)≠0) (h₃:(3:K)≠0)
    {a:Patch (Polynomial K)} {x:K} (hp:a.Fresh x)
    (hz:∀p q:Dual K,(a.map (tilt x)).shadow D (lift₁ f) p q 0=0) : False := by
  let m:=a.map (tilt x)
  let b:=m.map (baseD K)
  have hb:b=a.map (Polynomial.evalRingHom x):=by unfold b m;rw [map_map,under_tilt]
  have he:b.E.c=0:=by rw [hb];exact hp.den
  have hy:b.E.y≠0:=by rw [hb];exact hp.vert
  have hg:b.G.c≠0:=by rw [hb];exact hp.dir
  obtain ⟨v,_,h₁,h₁'⟩ := b.fast hy hg h₂ h₃ 0
  obtain ⟨w,hv,h₂',h₂''⟩:=b.fast hy hg h₂ h₃ v
  have hv' := m.quick_zero f h h₂ he hg hz h₁ h₁'
  have hw' := m.quick_zero f h h₂ he hg hz h₂' h₂''
  have hc : lift₁ f (corner D 1)*m.E.c*duo (w-v) 0=0 := by
    rw [show duo (w-v) 0=duo w 0-duo v 0 by rw [duo_sub,sub_zero]]
    unfold brow lin at hv' hw'
    linear_combination hw'-hv'
  have h₀ : m.E.c=duo 0 (a.E.c.derivative.eval x):=by
    change tilt x a.E.c=_
    rw [tilt_eq,hp.den]
  rw [h₀,show lift₁ f (corner D 1)=duo (f (corner D 1)) 0 from rfl,duo_mul,duo_mul] at hc
  have hh:=congrArg (fun u:Dual K=>u.snd) hc
  simp only [duo_two,mul_zero,zero_add,add_zero,TrivSqZeroExt.snd_zero] at hh
  have h1:corner D 1=0:=(map_eq_zero_iff f f.injective).mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hv))).resolve_right hp.grad)
  rw [brow,h1,map_zero,zero_mul,add_zero] at hv'
  have h0:=congrArg (baseD K) hv'
  rw [map_mul,map_zero] at h0
  exact corner_live h ht ((map_eq_zero_iff f f.injective).mp ((mul_eq_zero.mp h0).resolve_right hg)) h1

end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
theorem fresh_brow [Infinite K] {D:Terrain L} (f:L→+*K) (h:Bound D 7)
    (h₂:(2:K)≠0) (h₃:(3:K)≠0)
    {a:Patch K} (he:a.E.c=0) (hy:a.E.y≠0) (hg:a.G.c≠0)
    (hz:∀p q:K,a.shadow D f p q 0=0) :
    brow D f a.G.c (-a.B.c)=0 := by
  obtain ⟨v,_,ht,hs⟩ := a.fast hy hg h₂ h₃ 0
  have hu {i j:K} (hij:i≠j) : IsUnit (a.stepQ v i-a.stepQ v j) := by
    rw [stepQ_flat _ he,stepQ_flat _ he,add_sub_add_left_eq_sub,←mul_sub,isUnit_iff_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hg) ht) (sub_ne_zero.mpr hij)
  have hd:=a.shade f h (by rw [he,pow_two,zero_mul]) v (hu zero_ne_one) (hu (Ne.symm h₂))
    (hu (fun hj=>one_ne_zero (α:=K) (by linear_combination -hj))) hz
  simpa [lin,he] using hd

theorem step_diff (a:Patch T₀) (h:Bound D 7) (f:R→+*T₀) (v w:T₀) :
    a.shadow D f v w 2-2*a.shadow D f v w 1+a.shadow D f v w 0 =
    2*(a.E.c*a.G.c^2)^2*brow D f a.G.c (a.lin v) := by
  have he (t:T₀) : a.second v w t=a.second v w 0+t*(a.E.c*a.G.c^2) := by
    unfold second ddot;ring
  simp only [shadow]
  rw [he 2,he 1,one_mul]
  exact haze_eq f h _ _ _ _ _
end Patch

namespace Sketch
variable {f:L→+*K} {a:Patch (Polynomial K)} {H D N:Terrain L} {x:K}
theorem gone (hs:Sketch f a H D N)
    {n:ℕ} (he:(«X» (0:Fin 4)-C x)^n∣eval₂Hom (C.comp f) ![«X» 0,«X» 1,«X» 2,0] N)
    (ψ:K→+*R) (y:R) (hy:(y-ψ x)^n=0) (p q:R) :
    (a.map (Polynomial.eval₂RingHom ψ y)).shadow D (ψ.comp f) p q 0=0 := by
  let g:=eval₂Hom ψ ![y,p,q,0]
  have hx:(fun i=>g (![«X» 0,«X» 1,«X» 2,0] i))=![y,p,q,0]:=by
    ext i;fin_cases i <;> simp [g]
  have hz:=map_dvd g he
  rw [map_pow,map_sub,map_eval₂Hom,show g.comp (C.comp f)=ψ.comp f by ext;simp [g],hx] at hz
  rw [show g («X» 0)=y by simp [g],show g (C x)=ψ x from eval₂Hom_C ..,hy,zero_dvd_iff] at hz
  rw [hs,hz,mul_zero]

theorem fresh_sq [Infinite K] (hs:Sketch f a H D N)
    (h:Bound D 7) (ht:Tops D) (h₂:(2:K)≠0) (h₃:(3:K)≠0) (hp:a.Fresh x) :
    ¬(«X» (0:Fin 4)-C x)^2∣eval₂Hom (C.comp f) ![«X» 0,«X» 1,«X» 2,0] N := by
  intro he
  apply Patch.fresh_thin f h ht h₂ h₃ hp
  apply hs.gone he (lift₁ (RingHom.id K)) (duo x 1)
  change (duo x 1-duo x 0)^2=0
  rw [duo_sub,pow_two,duo_mul];simp

theorem fresh_top [Infinite K] (hs:Sketch f a H D N)
    (h:Bound D 7) (h₂:(2:K)≠0) (h₃:(3:K)≠0) (hp:a.Fresh x)
    (he:(«X» (0:Fin 4)-C x)∣eval₂Hom (C.comp f) ![«X» 0,«X» 1,«X» 2,0] N) :
    brow D f (a.G.c.eval x) (-a.B.c.eval x)=0 := by
  apply Patch.fresh_brow (a:=a.map (Polynomial.evalRingHom x)) f h h₂ h₃ hp.den hp.vert hp.dir
  apply hs.gone (n:=1) (x:=x) (by rwa [pow_one]) (RingHom.id K) x
  simp
end Sketch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Sketch
variable {f:L→+*K} {a:Patch (Polynomial K)} {H D N:Terrain L} {x:K}
theorem two [Infinite K] (hs:Sketch f a H D N) (h:Bound D 7) (ht:Tops D)
    (h₂:(2:K)≠0) (h₃:(3:K)≠0) (hp:a.Fresh x) (hn:degreeOf 3 N=0) :
    («X» (0:Fin 4)-C x)^2∣gap H (C.comp f) («X» 0) («X» 1) («X» 2) := by
  let ψ : Polynomial K→+*Terrain K:=Polynomial.eval₂RingHom C («X» 0)
  let p:Terrain K:=«X» 0-C x
  have hd (P:Polynomial K) (hr:P.eval x=0) : p∣ψ P := by
    have hm:=map_dvd ψ (Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot P x from hr))
    simpa [p,ψ] using hm
  let B:Terrain K:=eval₂Hom (C.comp f) ![«X» 0,«X» 1,«X» 2,0] N
  let A:Terrain K:=gap H (C.comp f) («X» 0) («X» 1) («X» 2)
  have h0: p∣ψ a.E.c:=hd _ hp.den
  have h1:p^2∣2*(ψ a.E.c*(ψ a.G.c)^2)^2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left h0 _) 2) _
  have he:A*B=2*(ψ a.E.c*(ψ a.G.c)^2)^2*brow D (C.comp f) (ψ a.G.c) ((a.map ψ).lin («X» 1)):=by
    unfold A B
    rw [← gap_mul hn]
    unfold gap
    rw [map_mul,map_mul,map_mul,←hs,←hs,←hs]
    exact (a.map ψ).step_diff h (C.comp f) («X» 1) («X» 2)
  have hpr:Prime p:=prime_line x
  by_cases hj:p∣B
  · have hz:=hs.fresh_top h h₂ h₃ hp hj
    have hz':p∣ψ (brow D (Polynomial.C.comp f) a.G.c (-a.B.c)) := by
      apply hd
      simpa [brow] using hz
    have hb:p∣brow D (C.comp f) (ψ a.G.c) ((a.map ψ).lin («X» 1)) := by
      have hq:=dvd_add hz' (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h0 («X» 1)) (C (f (corner D 1))))
      suffices he':ψ (brow D (Polynomial.C.comp f) a.G.c (-a.B.c))+
        C (f (corner D 1))*(ψ a.E.c*«X» 1)=brow D (C.comp f) (ψ a.G.c) ((a.map ψ).lin («X» 1)) by
          rwa [←he']
      change _=brow D (C.comp f) (ψ a.G.c) (ψ a.E.c*«X» 1-ψ a.B.c)
      simp only [ψ,brow,map_add,map_mul,map_neg,RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      ring
    have h3:p^(2+1)∣A*B:=by
      rw [he,pow_succ]
      exact mul_dvd_mul h1 hb
    obtain ⟨l,hl⟩:=hj
    have hl':¬p∣l:=by
      intro hv
      apply hs.fresh_sq h ht h₂ h₃ hp
      change p^2∣B
      rw [hl,pow_two]
      exact mul_dvd_mul_left p hv
    rw [hl,pow_succ,←mul_assoc,mul_right_comm] at h3
    exact hpr.pow_dvd_of_dvd_mul_right _ hl' ((mul_dvd_mul_iff_right hpr.ne_zero).mp h3)
  apply hpr.pow_dvd_of_dvd_mul_right _ hj
  rw [he]
  exact dvd_mul_of_dvd_left h1 _
end Sketch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

open Polynomial
local notation "py" => Polynomial.X
local notation "pc" => Polynomial.C
variable {H:Terrain L}
theorem gap_short (f:L→+*K) (v w:K) (hd:H.totalDegree≤18) :
    (gap H (Polynomial.C.comp f) py (pc v) (pc w)).natDegree≤16 := by
  unfold gap
  rw [H.as_sum,map_sum,map_sum,map_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have ht: m 0+m 3≤18:=by
    have hu:=(MvPolynomial.le_totalDegree hm).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at hu
    omega
  let a:=pc (f (H.coeff m))
  let E:=a*(py^(m 0)*(pc v)^(m 1)*(pc w)^(m 2))
  have hc (r:Polynomial K) :
    eval₂Hom (Polynomial.C.comp f) ![py,pc v,pc w,r] (monomial m (H.coeff m))=E*r^(m 3):=by
    rw [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
    change a*(py^(m 0)*(pc v)^(m 1)*(pc w)^(m 2)*r^(m 3))=_
    rw [←mul_assoc]
  rw [hc,hc,hc]
  rcases (show m 3=0 ∨ m 3=1 ∨ 2≤ m 3 by omega) with h|h|h
  · rw [h,show E*2^0-2*(E*1^0)+E*0^0=0 by ring];simp
  · rw [h,show E*2^1-2*(E*1^1)+E*0^1=0 by ring];simp
  have hb:E.natDegree≤16:=by
    unfold E a
    refine (natDegree_mul_le ..).trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_mul_le ..).trans ?_
    rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
    refine (natDegree_mul_le ..).trans ?_
    simp only [natDegree_pow,natDegree_C,natDegree_X,mul_one,mul_zero,add_zero]
    omega
  rw [show (2:Polynomial K)=pc 2 by rw [map_ofNat],one_pow,zero_pow (by omega:m 3≠0),
    mul_one,mul_zero,add_zero,←Polynomial.C_pow]
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (by rw [natDegree_C,add_zero];exact hb))
    ((natDegree_mul_le ..).trans (by rw [natDegree_C,zero_add];exact hb)))

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
def Oil (a:Patch (Polynomial K)) : Prop :=
  ∃ I J:Finset K, J⊆I ∧ 17≤2*I.card+3*J.card ∧
    (∀x∈J,a.SimpleAt x) ∧ ∀x∈I,x∉J → a.Fresh x

private theorem exceed {P:Polynomial K} (hp:P≠0) (hd:P.natDegree≤16)
    (I J:Finset K) (hji:J⊆I) (hn:17≤2*I.card+3*J.card)
    (hm:∀x∈I,(Polynomial.X-Polynomial.C x)^(2+(if x∈J then 3 else 0))∣P) : False := by
  have hv : (∏ x∈I,(Polynomial.X-Polynomial.C x)^(2+(if x∈J then 3 else 0)))∣P := by
    apply Finset.prod_dvd_of_coprime _ hm
    intro i _ j _ h
    exact (Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K)) h).pow
  have he:=Polynomial.natDegree_le_of_dvd hv hp
  rw [Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at he
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one,Finset.sum_add_distrib,
    ← Finset.sum_filter,I.filter_mem_eq_inter,Finset.inter_eq_right.mpr hji,
    Finset.sum_const,smul_eq_mul] at he
  omega

theorem burn_oil [Infinite K] (a:Patch (Polynomial L)) (f:L→+*K)
    (h:(a.map (Polynomial.mapRingHom f)).Oil) (h2:(2:K)≠0) (h3:(3:K)≠0)
    {H D:Terrain L} (hs:Size H) (hd:Bound D 7) (ht:Tops D)
    {y v w:L} (hf:flash H y v w≠0) (hj:H∣a.shape D) : False := by
  obtain ⟨I,J,hji,hn,hp,hq⟩:=h
  obtain ⟨N,hN,hm⟩:=split_out hs.top (a.morph_degree D hd) hj
  have hh:Sketch f (a.map (Polynomial.mapRingHom f)) H D N:=a.sketch_of f hN
  refine exceed (gap_ne f h2 hf hs.top) (gap_short f _ _ hs.degree) I J hji hn ?_
  intro x hx
  have hv: («X» (0:Fin 4)-C x)^(2+(if x∈J then 3 else 0)) ∣ gap H (C.comp f) («X» 0) («X» 1) («X» 2) := by
    split
    · exact hh.five hd ht h2 (hp x ‹x∈J›) hm
    exact hh.two hd ht h2 h3 (hq x hx ‹x∉J›) hm
  let g:=eval₂Hom (Polynomial.C:K→+*Polynomial K)
    ![Polynomial.X,Polynomial.C (f v),Polynomial.C (f w),0]
  have hg:=map_dvd g hv
  have hi:g.comp (C.comp f)=Polynomial.C.comp f:=by ext z;simp [g]
  rw [map_pow,map_sub,gap_map,hi] at hg
  simpa [g] using hg

end Patch
end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

theorem no_mix [Infinite k]
    (hs:Seal A B) {a:Patch (Polynomial Fk)} (ht:Travels a A B)
    (he:a.E.c≠0) (hg:a.G.c≠0)
    [Infinite L] (f:Fk→+*L) (hp:(a.map (Polynomial.mapRingHom f)).Oil)
    (h2:(2:L)≠0) (h3:(3:L)≠0) : False := by
  letI : Infinite Fk:=Infinite.of_injective (RatFunc.C:k→+*Fk) (RatFunc.C:k→+*Fk).injective
  obtain ⟨D,hd,M,_,ι,ψ,x,y,s,t,v,w,u,hψ,ho,hid,hr⟩:=hs
  obtain ⟨c,p,q,hc,hf⟩:=pick_flash hd.top (a.E.c.roots.toFinset ∪ a.G.c.roots.toFinset)
  have hcE:a.E.c.eval c≠0:=fun h=>hc (mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots he).mpr h)))
  have hcG:a.G.c.eval c≠0:=fun h=>hc (mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h)))
  let m:=a.map (Polynomial.evalRingHom c)
  have h2':(2:Fk)≠0:=fun e=>h2 ((map_ofNat f 2).symm.trans (by rw [e,map_zero]))
  have hz:=m.canopy_tops h2' hd.top.le hcE hcG hf
  have hg' := axis_alive ψ hd.top hid hg
  have hj := hid _ (drive ht ι ψ hψ ho hd.bound hg' hr c hcE)
  exact a.burn_oil f hp h2 h3 hd (m.canopy_bound c hd.bound) hz hf hj

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}

variable {Q₀:Garden k}

theorem tie_split (hp:U≠0) (hd:D₀≠0)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k Q₀*fixedPlane k L₀))
    (c:k) (he:(pk D₀*P₀).eval (pk c)≠0) (hg:(Q₀*L₀).eval (pk c)≠0) :
    Tied c (pk D₀*P₀) (Q₀*L₀) R₀ A B := by
  have h : fixedPlane k (pk D₀*P₀)=pk (D₀.map (Cramer.incl k))*fixedPlane k P₀ := by
    simp [fixedPlane]
  have hD : D₀.map (Cramer.incl k) ≠0 := (Polynomial.map_ne_zero_iff (Cramer.incl k).injective).mpr hd
  refine ⟨he,hg,beam_tied (M:=U) hD ?_ c,beam_tied (M:=M) hp ?_ c⟩
  · rw [plant_polar,h,hb];ring
  simp only [tie,map_sub (Cramer.polar k),map_mul (Cramer.polar k),plant_polar,h,hb]
  rw [fixed_mul]
  linear_combination pk U*fixedPlane k P₀*ha

theorem coprime_split (h:IsRelPrime A B)
    (hdv:fixedPlane k Q₀∣fixedPlane k P₀) (hf:(fixedPlane k P₀).IsPrimitive) (hd:D₀≠0)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k Q₀*fixedPlane k L₀)) :
    IsRelPrime (fixedPlane k Q₀) (fixedPlane k R₀) := by
  have he : fixedPlane k P₀∣Cramer.polar k B := by rw [hb];exact dvd_mul_left (fixedPlane k P₀) (pk U)
  have hn : D₀.map (Cramer.incl k)≠0:=(Polynomial.map_ne_zero_iff (Cramer.incl k).injective).mpr hd
  have hr : IsRelPrime (fixedPlane k P₀) (pk (D₀.map (Cramer.incl k))*Cramer.polar k A) :=
    IsRelPrime.mul_right (prim_relConst hf hn) ((polar_prime h).symm.of_dvd_left he)
  intro Q hp hq
  apply hr (hp.trans hdv)
  rw [ha]
  obtain ⟨p,hp⟩:=hp
  obtain ⟨q,hq⟩:=hq
  refine ⟨pk U*q+pk M*(p*fixedPlane k L₀),?_⟩
  rw [hp,hq]
  ring


end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}


variable {Q₀ Z₀:Garden k}

theorem split_many [IsAlgClosed L]
    (f:Fk→+*L) {a:Patch (Polynomial (RatFunc k))}
    (hm:Model a (pk D₀*P₀) (Q₀*L₀) R₀)
    (hd:17≤2*P₀.natDegree+3*Q₀.natDegree)
    (hn:0<P₀.natDegree) (hq:0<Q₀.natDegree)
    (hD:D₀≠0) (hPQ:P₀=Q₀*Z₀)
    (hp:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hl:IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀))
    (hr:IsRelPrime (fixedPlane k Q₀) (fixedPlane k R₀)) :
    (a.map (Polynomial.mapRingHom f)).Oil := by
  let φ:=f.comp ν₀
  have hf:Function.Injective φ := f.injective.comp (RatFunc.algebraMap_injective k)
  have he:(P₀.map φ).natDegree=P₀.natDegree:=Polynomial.natDegree_map_eq_of_injective hf _
  have heq:(Q₀.map φ).natDegree=Q₀.natDegree:=Polynomial.natDegree_map_eq_of_injective hf _
  have hder:fixedPlane k P₀.derivative=(fixedPlane k P₀).derivative:=by
    simp [fixedPlane,Polynomial.derivative_map]
  rw [←hder] at hp
  have hs:=meadow φ hf hn hp
  rw [←Polynomial.derivative_map] at hs
  have hsep : (P₀.map φ).Separable := hs
  have hdiv:Q₀.map φ ∣ P₀.map φ:=by
    rw [hPQ,Polynomial.map_mul]
    exact dvd_mul_right (Q₀.map φ) (Z₀.map φ)
  have hQsep: (Q₀.map φ).Separable:=hsep.of_dvd hdiv
  let I:=(P₀.map φ).roots.toFinset
  let J:=(Q₀.map φ).roots.toFinset
  have hP (r:L) : r∈I ↔ (P₀.map φ).eval r=0 := by
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt
      (show 0<(P₀.map φ).natDegree by omega)))
  have hQ (r:L) : r∈J ↔ (Q₀.map φ).eval r=0 := by
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt
      (show 0<(Q₀.map φ).natDegree by omega)))
  have hji:J⊆I:=by
    intro r hr
    rw [hP,hPQ,Polynomial.map_mul,Polynomial.eval_mul,(hQ r).mp hr,zero_mul]
  have he' (r:L) (hr:r∈I) : (a.E.c.map f).eval r=0 := by
    rw [hm.den.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.eval_mul,(hP r).mp hr,mul_zero]
  refine ⟨I,J,hji,?_,?_,?_⟩
  · unfold I J
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      he,heq]
    exact hd
  · intro r hr'
    have hx:=(hQ r).mp hr'
    have hy:((Q₀*L₀).map φ).derivative.eval r≠0 := by
      rw [Polynomial.map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_mul,hx,zero_mul,add_zero]
      exact mul_ne_zero (meadow_ne hQsep hx) (meadow_ne (meadow φ hf hn hl) ((hP r).mp (hji hr')))
    have hg' : (a.G.c.map f).eval r=0 := by
      rw [hm.dir.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.eval_mul,hx,zero_mul]
    have hg'' : (a.G.c.map f).derivative.eval r≠0 := by
      rw [hm.dir.1,Polynomial.map_map];exact hy
    refine ⟨he' r (hji hr'),hg',?_,hg'',?_⟩
    · change (a.G.y.map f).eval r ≠0
      rw [hm.dir.2.1,←Polynomial.derivative_map]
      exact hg''
    change (a.B.c.map f).eval r≠0
    rw [hm.num.1,Polynomial.map_map]
    exact meadow_ne (meadow φ hf hq hr) hx
  intro r hr' hx
  have hz:=(hP r).mp hr'
  have hw : (a.E.c.map f).derivative.eval r≠0 := by
    rw [hm.den.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.map_C,Polynomial.derivative_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hz,mul_zero,zero_add,Polynomial.eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ hf).mpr hD) (meadow_ne hs hz)
  refine ⟨he' r hr',?_,hw,?_⟩
  · change (a.E.y.map f).eval r≠0
    rw [hm.den.2.1,←Polynomial.derivative_map]
    exact hw
  change (a.G.c.map f).eval r≠0
  rw [hm.dir.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.eval_mul]
  exact mul_ne_zero (mt (hQ r).mpr hx) (meadow_ne (meadow φ hf hn hl) hz)
end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}


variable {Q₀ Z₀:Garden k}

theorem split_obstruction [Infinite k] [CharP k 2130706433]
    (h:Firm Γ g S T I site value A B) (hs:Seal A B)
    (hp:0<(fixedPlane k P₀).natDegree) (hQ:0<(fixedPlane k Q₀).natDegree)
    (hw:17≤2*(fixedPlane k P₀).natDegree+3*(fixedPlane k Q₀).natDegree)
    (hPQ:P₀=Q₀*Z₀) (hf:(fixedPlane k P₀).IsPrimitive)
    (hq:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (hd:D₀≠0) (hn:L₀≠0) (hl:IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀))
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k Q₀*fixedPlane k L₀)) : False := by
  have hdv:fixedPlane k Q₀∣fixedPlane k P₀:=by
    rw [hPQ,fixed_mul]
    exact dvd_mul_right (fixedPlane k Q₀) (fixedPlane k Z₀)
  have hr:=coprime_split h.reduced hdv hf hd hb ha
  have hu:U≠0:=by
    have he:=(map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hb] at he
    exact Polynomial.C_ne_zero.mp (left_ne_zero_of_mul he)
  rw [lean_degree] at hp hQ
  rw [lean_degree,lean_degree] at hw
  have hP:=Polynomial.ne_zero_of_natDegree_gt (show 0<P₀.natDegree by omega)
  have hE:=mul_ne_zero (Polynomial.C_ne_zero.mpr hd) hP
  have hG:=mul_ne_zero (Polynomial.ne_zero_of_natDegree_gt hQ) hn
  obtain ⟨c,he,hg⟩:=choose_seed hE hG
  obtain ⟨a,hm⟩:=model_for (pk D₀*P₀) (Q₀*L₀) R₀
  have ht:Travels a A B:=(tie_split hu hd hb ha c he hg).travels hm
  let L:=AlgebraicClosure Fk
  let f:=algebraMap Fk L
  let i:=f.comp (RatFunc.C:k→+*Fk)
  letI : Infinite L:=Infinite.of_injective i i.injective
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂:(2:L)≠0:=by simpa [map_ofNat] using (map_ne_zero_iff _ i.injective).mpr h₂k
  have h₃k:(3:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 3).mp Dp
  have h₃:(3:L)≠0:=by simpa [map_ofNat] using (map_ne_zero_iff _ i.injective).mpr h₃k
  have hm':=split_many f hm hw hp hQ hd hPQ hq hl hr
  exact no_mix hs ht (by rw [hm.den.1];exact (Polynomial.map_ne_zero_iff
    (RatFunc.algebraMap_injective k)).mpr hE) (by rw [hm.dir.1];exact
    (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective k)).mpr hG) f hm' h₂ h₃

end Coal
end
end Aster71.Plane.Cubic.Grid.Generic
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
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
section
open Cubic.Grid.Generic
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_uniform_axis (h:Firm Γ g S T I site value A B) (hs:Coal.Seal A B)
    {Q:(Frozen k)[X][X]} (hp:(fixedPlane k P₀).natDegree=e)
    (hf:(fixedPlane k P₀).IsPrimitive) (hk:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hB:polar k B=C U*fixedPlane k P₀) (hq:Q∣fixedPlane k P₀)
    (hr:IsRelPrime (fixedPlane k P₀) L) (hh:Tensor.UniformAxis (Q*L) U A)
    (he:0<e) (hn:0<Q.natDegree) (hw:17≤2*e+3*Q.natDegree) : False := by
  have hu:U≠0:=by
    have hi := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hB] at hi
    exact C_ne_zero.mp (left_ne_zero_of_mul hi)
  obtain ⟨D,F,Q₀,Z₀,L₀,M,hD,_,hL,hs',hQ,hi,hA⟩ := Tensor.pane_split_line
    h.num.2 h.den.2 hp hf hB hu (h.angular_ne hp hB) hq hr hh
  exact Coal.split_obstruction h hs (by omega) (by omega) (by omega) hs' hf hk hB hD hL hi hA

end
section
set_option maxHeartbeats 650000
set_option maxRecDepth 25000
private theorem ebb_cut1 {L:Type} [Field L] {P D:L[X][X]}
    (h:IsRelPrime P P.derivative) (hn:overlap P D=1) :
    ∃ Q R, P=Q*R ∧ Q.natDegree=1 ∧ Q∣D ∧ IsRelPrime R D :=
  Tensor.split_quantity h hn

theorem Firm.ebb_1 (h : Firm Γ g S T I site value A B)
    (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤5)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hn : overlap (fixedPlane k P₀) (angular k A B e)=1) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨β,H,hpure,_⟩ := h.channel_lens hd (by omega) hu hp hB hU'
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := ebb_cut1 hk hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];omega
  let X₀ := if e=4 then Lens.Sieve.mesh I site 152 * Lens.Sieve.mesh I site 72
    else Lens.Sieve.mesh I site 201 * Lens.Sieve.mesh I site 85
  have hx : X₀≠0 := by
    unfold X₀
    split <;> exact mul_ne_zero (Lens.Sieve.mesh_ne _ _ _) (Lens.Sieve.mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_bank_line 132162 (by omega : 6≤e+2) (by omega) rfl hp hs hq h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hd 132162).2 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨q₀,_⟩ := h.sieve_data hd hμ
  have hw₀ : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hh' : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  dsimp only [X₀] at hh
  interval_cases e
  · exact (Lens.Sieve.River.copy_supply (hh 12243 132162)).tide61 ht hpure h.reduced h.live hw₀
      (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp)
      h.hits hcap ht₀ h.size hh' h₆
  exact (Lens.Sieve.River.copy_supply (hh 10465 132162)).tide71 ht hpure h.reduced h.live hw₀
    (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp)
    h.hits hcap ht₀ h.size hh' h₆

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
section
private theorem fee_tide62 (u : ℕ) (hu : u≤6) :
    fee 6 178 65 12268 90 u ≤ 49350203889 * Tensor.weirFee 6 u + 1747803916971 := by
  interval_cases u <;> decide +kernel

theorem rich_tide62 {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 178 65 12268 90 (26*(65-26-1)*(m*(12268-26+1)^2))
      (adjust 4 65 26 12268*(132162*178+H+I.card*90+1-90*178305)))
    (hr : Tensor.weirBill I μ 6 H 132162 m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_tide62 (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  norm_num [Tensor.weirBill,Tensor.weirT,Tensor.weirA,Tensor.weirB,Tensor.weirM,Tensor.weirHeight,Tensor.weirC,Tensor.weirCost] at hr
  omega

variable {β H : Four k} [CharP k 2130706433]

theorem Supply.tide62
    (hs : Supply P Q (mesh I site 178 * mesh I site 90) 4 12242 132162 m)
    (hc : Chart Γ g S T P Q 4) (hp : Pure Q β H 132162 4)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 6 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (178+26*4) 65 (12268+26))
    (ht' : Cuts Γ g S T (law P Q) (178+178) 65 12268)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤6) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 6*132162≤altitude 132162 (law P Q))
    (hr : Tensor.weirBill I μ 6 (altitude 132162 (law P Q)) 132162 m) : False := by
  have hx := hs.pureCurrent (D:=178) (B:=65) (L:=12268) (J:=26)
    (R:=132162*178+altitude 132162 (law P Q)+I.card*90)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=178) (B:=65) (L:=12268) (δ:=4+2) (n:=90)
    (gain:=26*(65-26-1)*(m*(12268-26+1)^2)) (extra:=adjust 4 65 26 12268)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_tide62 hi hμ hh hu hr

end
section
private theorem fee_tide72 (u : ℕ) (hu : u≤7) :
    fee 7 245 120 10426 96 u ≤ 13771048309 * Tensor.weirFee 7 u + 2430755602531 := by
  interval_cases u <;> decide +kernel

theorem rich_tide72 {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤7) (hh : 7*132162≤H)
    (h : Rich I μ H 7 245 120 10426 96 (8*(120-8-1)*(m*(10426-8+1)^2))
      (adjust 5 120 8 10426*(132162*245+H+I.card*96+1-96*178305)))
    (hr : Tensor.weirBill I μ 7 H 132162 m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_tide72 (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  norm_num [Tensor.weirBill,Tensor.weirT,Tensor.weirA,Tensor.weirB,Tensor.weirM,Tensor.weirHeight,Tensor.weirC,Tensor.weirCost] at hr
  omega

variable {β H : Four k} [CharP k 2130706433]

theorem Supply.tide72
    (hs : Supply P Q (mesh I site 245 * mesh I site 96) 5 10418 132162 m)
    (hc : Chart Γ g S T P Q 5) (hp : Pure Q β H 132162 5)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 7 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (245+8*5) 120 (10426+8))
    (ht' : Cuts Γ g S T (law P Q) (245+245) 120 10426)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤7) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 7*132162≤altitude 132162 (law P Q))
    (hr : Tensor.weirBill I μ 7 (altitude 132162 (law P Q)) 132162 m) : False := by
  have hx := hs.pureCurrent (D:=245) (B:=120) (L:=10426) (J:=8)
    (R:=132162*245+altitude 132162 (law P Q)+I.card*96)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=245) (B:=120) (L:=10426) (δ:=5+2) (n:=96)
    (gain:=8*(120-8-1)*(m*(10426-8+1)^2)) (extra:=adjust 5 120 8 10426)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_tide72 hi hμ hh hu hr

end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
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
section
set_option maxHeartbeats 650000
set_option maxRecDepth 25000
private theorem ebb_cut2 {L:Type} [Field L] {P D:L[X][X]}
    (h:IsRelPrime P P.derivative) (hn:overlap P D=2) :
    ∃ Q R, P=Q*R ∧ Q.natDegree=2 ∧ Q∣D ∧ IsRelPrime R D :=
  Tensor.split_quantity h hn

theorem Firm.ebb_2 (h : Firm Γ g S T I site value A B)
    (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤5)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hn : overlap (fixedPlane k P₀) (angular k A B e)=2) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨β,H,hpure,_⟩ := h.channel_lens hd (by omega) hu hp hB hU'
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := ebb_cut2 hk hn
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];omega
  let X₀ := if e=4 then Lens.Sieve.mesh I site 178 * Lens.Sieve.mesh I site 90
    else Lens.Sieve.mesh I site 245 * Lens.Sieve.mesh I site 96
  have hx : X₀≠0 := by
    unfold X₀
    split <;> exact mul_ne_zero (Lens.Sieve.mesh_ne _ _ _) (Lens.Sieve.mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_weir 132162 (by omega : 6≤e+2) (by omega) rfl hp hs hq h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hd 132162).2 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨q₀,_⟩ := h.sieve_data hd hμ
  have hw₀ : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hh' : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  dsimp only [X₀] at hh
  interval_cases e
  · exact (Lens.Sieve.River.copy_supply (hh 12242 132162)).tide62 ht hpure h.reduced h.live hw₀
      (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp)
      h.hits hcap ht₀ h.size hh' h₆
  exact (Lens.Sieve.River.copy_supply (hh 10418 132162)).tide72 ht hpure h.reduced h.live hw₀
    (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp)
    h.hits hcap ht₀ h.size hh' h₆

end
section
open Euler.Simple Cubic.Grid.Generic
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.low_tail (h : Firm Γ g S T I site value A B)
    (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤5)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀) :
    IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative ∧
    3≤overlap (fixedPlane k P₀) (angular k A B e) := by
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hb : (polar k B).natDegree=e := by
    rw [hB,natDegree_C_mul (C_ne_zero.mp (left_ne_zero_of_mul hn)),hp]
  have hv : fixedPlane k P₀ ∣ polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.square_low hl hu hd hb hv hf
  refine ⟨hk,?_⟩
  let q := overlap (fixedPlane k P₀) (angular k A B e)
  change 3≤q
  by_contra! hj
  rcases (by omega : q=0 ∨ q=1 ∨ q=2) with hq|hq|hq
  · exact h.no_channel hd (by omega) hp hB (empty_common hf hq) hk
  · exact h.ebb_1 hd hl hu hp hf hB hk hq
  exact h.ebb_2 hd hl hu hp hf hB hk hq

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q : ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem surf_item2 (u:ℕ) (hu:u≤7) :
    fee 7 465 229 10231 177 u ≤ 8130587163219+22214982477*surfFee 2 u := by
  interval_cases u <;> decide +kernel

private theorem surf_price2 (hw:Window I μ (fun _ => 177) H 7 465 229 10231 (177*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:surfBill 2 I μ H 132162) : False := by
  change H*5537116123539+167581362116287941822+5357125122280219485 ≤ 175358492921046729600+
    ∑i∈I,fee 7 465 229 10231 177 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>surf_item2 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,surfFee 2 (μ i))+60*(7*132162) ≤ 194*132162+60*H at hb
  omega

private theorem surf_item3 (u:ℕ) (hu:u≤7) :
    fee 7 465 229 10231 177 u ≤ 8131572613779+38757324859*surfFee 3 u := by
  interval_cases u <;> decide +kernel

private theorem surf_price3 (hw:Window I μ (fun _ => 177) H 7 465 229 10231 (177*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:surfBill 3 I μ H 132162) : False := by
  change H*5537116123539+167581362116287941822+5357125122280219485 ≤ 175358492921046729600+
    ∑i∈I,fee 7 465 229 10231 177 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>surf_item3 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,surfFee 3 (μ i))+36*(7*132162) ≤ 110*132162+36*H at hb
  omega

private theorem surf_item4 (u:ℕ) (hu:u≤7) :
    fee 7 465 229 10231 177 u ≤ 7917945930297+50984338059*surfFee 4 u := by
  interval_cases u <;> decide +kernel

private theorem surf_price4 (hw:Window I μ (fun _ => 177) H 7 465 229 10231 (177*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:surfBill 4 I μ H 132162) : False := by
  change H*5537116123539+167581362116287941822+5357125122280219485 ≤ 175358492921046729600+
    ∑i∈I,fee 7 465 229 10231 177 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>surf_item4 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,surfFee 4 (μ i))+28*(7*132162) ≤ 93*132162+28*H at hb
  omega

private theorem surf_item5 (u:ℕ) (hu:u≤7) :
    fee 7 465 229 10231 177 u ≤ 7936257579439+80240272468*surfFee 5 u := by
  interval_cases u <;> decide +kernel

private theorem surf_price5 (hw:Window I μ (fun _ => 177) H 7 465 229 10231 (177*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:surfBill 5 I μ H 132162) : False := by
  change H*5537116123539+167581362116287941822+5357125122280219485 ≤ 175358492921046729600+
    ∑i∈I,fee 7 465 229 10231 177 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>surf_item5 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,surfFee 5 (μ i))+18*(7*132162) ≤ 58*132162+18*H at hb
  omega

theorem surf_price (hlo:2≤q) (hu:q≤5)
    (hw:Window I μ (fun _ => 177) H 7 465 229 10231 (177*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:surfBill q I μ H 132162) : False := by
  interval_cases q
  · exact surf_price2 hw hi hl hm hb
  · exact surf_price3 hw hi hl hm hb
  · exact surf_price4 hw hi hl hm hb
  exact surf_price5 hw hi hl hm hb

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def pivotCost (u:ℕ) := [0,0,1,9,22,38,55,78].getD u 0

private theorem pivot_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3, ∀r : Fin 2,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    pivotCost u ≤ 4*floorDisc 3 w (cordV s w)+2*floorDisc 2 p (spokeV s u w p t)+
      spokeRate (u.val-w.val-r.val)+3*(p.val*r.val)+6*pivotFee r (u.val-w.val-r.val)+(12*t+(if cordLive s u w p t then 2 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem pivot_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hr:r≤1) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    pivotCost u ≤ 4*floorDisc 3 w (cordV s w)+2*floorDisc 2 p (spokeV s u w p t)+
      spokeRate (u-w-r)+3*(p*r)+6*pivotFee r (u-w-r)+(12*t+(if cordLive s u w p t then 2 else 0)) := by
  have h (b : Bool) := pivot_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [spokeV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def pivotTest (Q R L : (Polynomial K)[X]) (V «Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^4*(polarDisc 2 R)^2*V*(resultant R L 2 1)^3*«Z»^6

theorem pivot_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hV : resultant E D 2 2=G^2*V) (hZ : pivotMark L E D=G*«Z») (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*E))) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*D))) u) :
    («X»-C a)^(pivotCost u-(12*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 2 else 0))) ∣ pivotTest Q R L V «Z» := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨r,hl,hl'⟩ := pick_exact (moved_full a b hlp)
  rw [moved_natDegree,hL] at hl'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (spokeV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold spokeV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  rw [map_mul,map_mul] at hₑ hₓ
  have hₑ' := exact_cut hl (exact_cut hw hₑ)
  have hₓ' := exact_cut hl (exact_cut hw hₓ)
  have h₃ : («X»-C a)^spokeRate (u-w-r) ∣ V := by
    have hx := spoke_result (by rw [moved_natDegree,hE]) hₑ' hₓ'
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have h₄ : («X»-C a)^(p*r) ∣ resultant R L 2 1 := by
    have hx := order_resultant (q:=1) hp' hp.low hl.low
    have h₀ := moved_resultant (R:=R) a b hL.le
    rw [hR] at h₀
    rw [←xd_taylor,←h₀]
    exact hx
  have h₅ : («X»-C a)^pivotFee r (u-w-r) ∣ «Z» := by
    have hx := pivot_order hl.low hₑ' hₓ'
    rw [pivot_move hL hE.le hD,hZ,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero]
    exact hg
  have hfee := pivot_bound hu hw' hp' hl' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₆ := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 4)
    (pow_dvd_pow_of_dvd h₂ 2)) h₃) (pow_dvd_pow_of_dvd h₄ 3)) (pow_dvd_pow_of_dvd h₅ 6)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add,
    mul_comm (floorDisc 2 ..),mul_comm (floorDisc 3 ..),mul_comm (p*r),mul_comm (pivotFee ..)] at h₆
  apply dvd_trans _ h₆
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def pivotHeight (N x y v j l : ℕ) := 4 * (2*(3*N+2*x)) + 2*(1*(2*N+2*y)) + v + 3*j+6*l

theorem pivot_total {D:(Polynomial K)[X]} {V «Z»:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hV : resultant E D 2 2=G^2*V) (hv : V≠0) (hZ : pivotMark L E D=G*«Z») (hz : «Z»≠0) (hRL : resultant R L 2 1≠0)
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,pivotCost (μ i)) ≤ pivotHeight N x y V.natDegree (resultant R L 2 1).natDegree «Z».natDegree+
      12*(∑i∈I,U.rootMultiplicity (site i))+2*J.card := by
  have hn₁ := mul_ne_zero (pow_ne_zero 4 hdisc) (pow_ne_zero 2 hd')
  have hn₂ := mul_ne_zero hn₁ hv
  have hn₃ := mul_ne_zero hn₂ (pow_ne_zero 3 hRL)
  have hn : pivotTest Q R L V «Z»≠0 :=
    mul_ne_zero hn₃ (pow_ne_zero _ hz)
  let s (i : ι) := 12*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 2 else 0
  let f (i : ι) := pivotCost (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (pivotTest Q R L V «Z»).natDegree :=
    charge_length hn hi (fun i h =>
      pivot_point (hμ i h) hQ hR hL hlp hE hD hq hr he he' hU hV hZ (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [pivotTest,natDegree_mul hn₃ (pow_ne_zero _ hz),natDegree_mul hn₂ (pow_ne_zero _ hRL),
    natDegree_mul hn₁ hv,natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ pivotHeight N x y V.natDegree (resultant R L 2 1).natDegree «Z».natDegree :=
    hh.trans (by unfold pivotHeight;omega)
  have hs : ∑ i∈I,s i = 12*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 2*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D L R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def pivotBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,pivotCost (μ i))+28*(6*N) ≤ 50*N+28*H+2*m

theorem pivot_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(L*E)) N (H+G.natDegree)) (hD : weighted (Q*(L*D)) N (H+G.natDegree))
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hRL : resultant R L 2 1≠0)
    (hmk : pivotMark L E D≠0) (hmv : G∣pivotMark L E D)
    (hl : E.natDegree=2) (hd : D.natDegree≤2)
    (hne : resultant E D 2 2≠0) (hdiv : G^2∣resultant E D 2 2) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+2*G.natDegree) :
    pivotBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  have hr₀ := hr.ne_zero
  have hl₀:=hlp.ne_zero
  obtain ⟨«Z»,hZ⟩:=hmv
  rw [hZ] at hmk
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ (mul_ne_zero hl₀ hd₀),crest_mul hl₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ (mul_ne_zero hl₀ he₀),crest_mul hl₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨t,ht₀⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl₀)
  rw [hL] at ht₀
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have he₁ := crest_floor (N:=N) he₀
  rw [hl] at he₁
  have hw : weighted E N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have ht := pivot_total hQ hR hL hlp hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hV (right_ne_zero_of_mul hne) hZ (right_ne_zero_of_mul hmk) hRL hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  have hwL : weighted L N (1*N+t) := crest_weighted_iff.mp ht₀.le
  have hwR : weighted R N (2*N+y) := crest_weighted_iff.mp hy.le
  have hh₂ := degree_resultant hwR hwL
  have hh₃ := pivot_height hwL hw hw'
  rw [hZ,natDegree_mul (left_ne_zero_of_mul hmk) (right_ne_zero_of_mul hmk)] at hh₃
  dsimp only [pivotHeight] at ht
  unfold pivotBill
  omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D L : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_pivot [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*(L*E)) (hD : swing τ U (polar k A)=Q*(L*D))
    (hlp:L.IsPrimitive) (hld:L.natDegree=1) (hLr : IsRelPrime R L) (hmk : pivotMark L E D≠0)
    (he:E.natDegree=2) (hd:D.natDegree≤2) (hne : resultant E D 2 2≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      pivotBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  have hRL := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hld.le hLr
  rw [hrd] at hRL
  have hpr := hfq.mul hlp
  rw [←mul_assoc] at hE hD
  obtain ⟨J,hL,rfl⟩ := tile_trim hσ hpr hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hpr hU hD
  rw [mul_assoc] at hL hM
  rw [pivot_scale] at hmk
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he hd
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*(L*J)) (Q*(L*M)) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  rw [←mul_assoc,←mul_assoc] at hv
  have hwd := hv.strip hpr (right_ne_zero_of_mul hU)
  exact pivot_budget hqd hrd hfq hfr he₃ he₂ hU hw hH hW hZ hld hlp hRL
    (right_ne_zero_of_mul hmk) (pivot_strip hwd) he hd
    (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    (hwd.result he.le) hdq hdr hi' hμ
    (fun i _=>hg _) hc hM₁ hM₂ hu h₇

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
private theorem feePivot (u:ℕ) (hu:u≤7) :
    10 * (toll 309 69 12264 (437-u) + toll 139 69 12264 (97-u)) +
    1 * (toll 658 198 12060 (702-u) + toll 467 198 12060 (320-u)) ≤
    10 * ((toll 139 69 12264 (267-u) + toll 309 69 12264 (267-u)) + toll 309 69 12264 (97-u)) +
    1 * ((toll 467 198 12060 (511-u) + toll 658 198 12060 (511-u)) + toll 658 198 12060 (320-u)) +
    777615644355 * Tensor.pivotCost u + 2867883705837565 := by
  interval_cases u <;> decide +kernel

theorem endPivot (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs₁ : Supply P Q (mesh I site 170 * mesh I site 97) 5 12242 132162 m)
    (hs₂ : Supply P Q (mesh I site 191 * mesh I site 320) 5 12061 132162 m)
    (hc : (∑ i∈I,Tensor.pivotCost (μ i)) + 22203216 ≤
      6608100 + 28*altitude 132162 (law P Q) + 2*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx₁:=hs₁.pureCurrent (D:=145) (B:=70) (J:=23) (L:=12265)
    (R:=132162*145+altitude 132162 (law P Q)+I.card*97)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₁:=ha.river (p:=170) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 97 170 ht₀ hx₁ (le_refl _)
  have hx₂:=hs₂.pureCurrent (D:=473) (B:=199) (J:=0) (L:=12061)
    (R:=132162*473+altitude 132162 (law P Q)+I.card*320)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₂:=ha.river (p:=191) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 320 191 ht₀ hx₂ (le_refl _)
  change altitude 132162 (law P Q)*1110927211625 + 12452762999560422000 +
    (170*I.card+17295585)*74806720411 + I.card*788694663694432 +
    (∑ i∈I, (toll 139 69 12264 (267-μ i) + toll 309 69 12264 (267-μ i))) + 1058*(m*149891049) + I.card*31403668946100 + (∑ i∈I, toll 309 69 12264 (97-μ i)) ≤
    13807330687511307360 + I.card*212118186382332 + 170*I.card*100675947831 +
    I.card*299794943167552 + (∑ i∈I, toll 309 69 12264 (437-μ i)) + I.card*31545999145276 + (∑ i∈I, toll 139 69 12264 (97-μ i)) +
    166442835 * (19163490+altitude 132162 (law P Q)+I.card*97+1-17295585) at hz₁
  change altitude 132162 (law P Q)*10681840220751 + 393207914055165869646 +
    (191*I.card+57057600)*215498894849 + I.card*5370272878070884 +
    (∑ i∈I, (toll 467 198 12060 (511-μ i) + toll 658 198 12060 (511-μ i))) + 0*(m*145491844) + I.card*948866962297072 + (∑ i∈I, toll 658 198 12060 (320-μ i)) ≤
    405851957882950550400 + I.card*2549695244364884 + 191*I.card*244204728160 +
    I.card*2710895406286032 + (∑ i∈I, toll 658 198 12060 (702-μ i)) + I.card*950085020015040 + (∑ i∈I, toll 467 198 12060 (320-μ i)) +
    0 * (62512626+altitude 132162 (law P Q)+I.card*320+1-57057600) at hz₂
  have hsize := h.size
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feePivot (μ i) (hu i hi))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum] at hsum
  rw [sum_add_distrib] at hz₁ hz₂
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_pivot (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    {σ τ:Frozen k→+*Frozen k}
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*(L*E)) (hD : Tensor.swing τ U (polar k A)=Q*(L*D))
    (hlp:L.IsPrimitive) (hld:L.natDegree=1) (hLr : IsRelPrime R L)
    (hmk : Tensor.pivotMark L E D≠0)
    (he : E.natDegree=2) (hd' : D.natDegree≤2) (hne : resultant E D 2 2≠0) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 170 * mesh I site 97
  let X₁ := mesh I site 191 * mesh I site 320
  have hx₀ : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx₁ : X₁≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx : X₀*X₁≠0 := mul_ne_zero hx₀ hx₁
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_pivot 132162 hp hs hq h₀ ha h.num.2.1 h.den.2.1 hB h₁
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hσ hτ hE hD hlp hld hLr hmk he hd' hne (fun i _ => (hμ i).1)
  rw [Polynomial.map_mul] at h₅
  have hh₀ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_left
  have hh₁ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_right
  exact endPivot h hd hμ hpure (hh₀ 12242 132162) (hh₁ 12061 132162) h₆

theorem Firm.fork_flat (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R V W : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hF:Tensor.Fork P₀ A B U Q R L V W σ τ) : Tensor.pivotMark L V W=0 := by
  by_contra hm
  have hv:R∣fixedPlane k P₀:=by rw [hF.split];exact dvd_mul_left R Q
  have hr: IsRelPrime R L := fun _ hr hl => hF.coprime (hr.trans hv) (hl.trans (dvd_mul_right L V))
  rcases hF.cross with h₀ | h₀
  · exact h.no_pivot hd hp hf hB hF.split hF.cubic hF.share hF.free hF.left hF.right
      hF.front hF.back hF.prim hF.linear hr hm h₀.1 hF.high h₀.2
  exact h.no_pivot hd hp hf hB hF.split hF.cubic hF.share hF.free hF.right hF.left
    hF.back hF.front hF.prim hF.linear hr (by rw [Tensor.pivot_swap];exact neg_ne_zero.mpr hm)
    h₀.1 hF.low h₀.2

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
private theorem feeWeave (u:ℕ) (hu:u≤7) :
    23 * (toll 269 68 12268 (345-u) + toll 153 68 12268 (113-u)) +
    3 * (toll 363 127 12191 (326-u) + toll 311 127 12191 (222-u)) ≤
    23 * ((toll 153 68 12268 (229-u) + toll 269 68 12268 (229-u)) + toll 269 68 12268 (113-u)) +
    3 * ((toll 311 127 12191 (274-u) + toll 363 127 12191 (274-u)) + toll 363 127 12191 (222-u)) +
    668386016485 * Tensor.weaveFee u + 1534522424492310 := by
  interval_cases u <;> decide +kernel

theorem endWeave (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs₁ : Supply P Q (mesh I site 116 * mesh I site 113) 5 12249 132162 m)
    (hs₂ : Supply P Q (mesh I site 52 * mesh I site 222) 5 12191 132162 m)
    (hc : (∑ i∈I,Tensor.weaveFee (μ i)) + 50750208 ≤
      16388088 + 64*altitude 132162 (law P Q) + 5*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx₁:=hs₁.pureCurrent (D:=159) (B:=69) (J:=20) (L:=12269)
    (R:=132162*159+altitude 132162 (law P Q)+I.card*113)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₁:=ha.river (p:=116) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 113 116 ht₀ hx₁ (le_refl _)
  have hx₂:=hs₂.pureCurrent (D:=317) (B:=128) (J:=1) (L:=12192)
    (R:=132162*317+altitude 132162 (law P Q)+I.card*222)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₂:=ha.river (p:=52) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 222 52 ht₀ hx₂ (le_refl _)
  change altitude 132162 (law P Q)*1246374829080 + 15129385821303328590 +
    (116*I.card+20148465)*76232397420 + I.card*486355874098500 +
    (∑ i∈I, (toll 153 68 12268 (229-μ i) + toll 269 68 12268 (229-μ i))) + 960*(m*150062500) + I.card*43368870585600 + (∑ i∈I, toll 269 68 12268 (113-μ i)) ≤
    16627438194547068000 + I.card*177066018454500 + 116*I.card*93892943976 +
    I.card*210959541172800 + (∑ i∈I, toll 269 68 12268 (345-μ i)) + I.card*43531166611800 + (∑ i∈I, toll 153 68 12268 (113-μ i)) +
    146007050 * (21013758+altitude 132162 (law P Q)+I.card*113+1-20148465) at hz₁
  change altitude 132162 (law P Q)*4728095834112 + 115291249939790954496 +
    (52*I.card+39583710)*143200778622 + I.card*719494345367436 +
    (∑ i∈I, (toll 311 127 12191 (274-μ i) + toll 363 127 12191 (274-μ i))) + 126*(m*148644864) + I.card*306653518465344 + (∑ i∈I, toll 363 127 12191 (222-μ i)) ≤
    120886602550964677254 + I.card*483639204645378 + 52*I.card*151093886130 +
    I.card*490915821037683 + (∑ i∈I, toll 363 127 12191 (326-μ i)) + I.card*307118555876216 + (∑ i∈I, toll 311 127 12191 (222-μ i)) +
    15606400 * (41895354+altitude 132162 (law P Q)+I.card*222+1-39583710) at hz₂
  have hsize := h.size
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWeave (μ i) (hu i hi))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum] at hsum
  rw [sum_add_distrib] at hz₁ hz₂
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_weave (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    {σ τ:Frozen k→+*Frozen k}
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (he : E.natDegree=3) (hne : resultant E D 3 3≠0) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 116 * mesh I site 113
  let X₁ := mesh I site 52 * mesh I site 222
  have hx₀ : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx₁ : X₁≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx : X₀*X₁≠0 := mul_ne_zero hx₀ hx₁
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_weave 132162 hp hs hq h₀ ha h.num.2.1 h.den.2.1 hB h₁
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hσ hτ hE hD he hne (fun i _ => (hμ i).1)
  rw [Polynomial.map_mul] at h₅
  have hh₀ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_left
  have hh₁ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_right
  exact endWeave h hd hμ hpure (hh₀ 12249 132162) (hh₁ 12191 132162) h₆

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeSpoke61 (u:ℕ) (hu:u≤7) :
    toll 269 68 12268 (345-u) + toll 153 68 12268 (113-u) ≤
      (toll 153 68 12268 (229-u) + toll 269 68 12268 (229-u)) + toll 269 68 12268 (113-u) + 48716217470 * Tensor.spokeFee u + 98689669656149 := by
  interval_cases u <;> decide +kernel

theorem endSpoke61 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 116 * mesh I site 113) 5 12249 132162 m)
    (hc : (∑ i∈I,Tensor.spokeFee (μ i)) + 17445384 ≤
      6872424 + 22*altitude 132162 (law P Q) + 2*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=159) (B:=69) (J:=20) (L:=12269)
    (R:=132162*159+altitude 132162 (law P Q)+I.card*113)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=116) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 113 116 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeSpoke61 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*1246374829080 + 15129385821303328590 +
    (116*I.card+20148465)*76232397420 + I.card*486355874098500 +
    (∑ i∈I, (toll 153 68 12268 (229-μ i) + toll 269 68 12268 (229-μ i))) + 960*(m*150062500) + I.card*43368870585600 + (∑ i∈I, toll 269 68 12268 (113-μ i)) ≤
    16627438194547068000 + I.card*177066018454500 + 116*I.card*93892943976 +
    I.card*210959541172800 + (∑ i∈I, toll 269 68 12268 (345-μ i)) + I.card*43531166611800 + (∑ i∈I, toll 153 68 12268 (113-μ i)) +
    146007050 * (21013758+altitude 132162 (law P Q)+I.card*113+1-20148465) at hx'
  have := h.size
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_spoke (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    {σ τ:Frozen k→+*Frozen k}
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (he : E.natDegree=2) (hd₀ : D.natDegree≤2) (hne : resultant E D 2 2≠0) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 116 * mesh I site 113
  have hx : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_spoke 132162 hp hs hq h₀ ha h.num.2.1 h.den.2.1 hB h₁
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hσ hτ hE hD he hd₀ hne (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  exact endSpoke61 h hd hμ hpure (hh 12249 132162) h₆

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
def duplexFee (u:ℕ) := [0,0,0,4,6,13,20,27].getD u 0

def duplexV (s:Bool) (u w p t:ℕ) := if cordLive s u w p t then p+1 else p

private theorem duplex_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    duplexFee u ≤ 2*floorDisc 3 w (cordV s w)+1*floorDisc 2 p (duplexV s u w p t)+
      5*(u.val-2*w.val)+(8*t+(if cordLive s u w p t then 1 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem duplex_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    duplexFee u ≤ 2*floorDisc 3 w (cordV s w)+1*floorDisc 2 p (duplexV s u w p t)+
      5*(u-2*w)+(8*t+(if cordLive s u w p t then 1 else 0)) := by
  have h (b : Bool) := duplex_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [duplexV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A : (Polynomial K)[X]} {a b : K} {U G V : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def duplexTest (Q R : (Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc 3 Q)^2*(polarDisc 2 R)^1*V^5

theorem duplex_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*(Q*C V))) u) :
    («X»-C a)^(duplexFee u-(8*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 1 else 0))) ∣ duplexTest Q R V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (duplexV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold duplexV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  have h₃ : («X»-C a)^(u-2*w) ∣ V := by
    rw [map_mul,map_mul,moved_cast] at hₑ
    have hx := exact_cut hw (exact_cut hw hₑ)
    have hz := hx 0
    rw [coeff_C_zero,tsub_zero,Nat.sub_sub,←two_mul] at hz
    rw [←xd_taylor]
    exact hz
  have hfee := duplex_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 2)
    (pow_dvd_pow_of_dvd h₂ 1)) (pow_dvd_pow_of_dvd h₃ 5)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (u-2*w),
    mul_comm (floorDisc 2 ..),mul_comm (floorDisc 3 ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def duplexHeight (N x y v : ℕ) := 2 * (2*(3*N+2*x)) + 1*(1*(2*N+2*y)) + 5*v

theorem duplex_total {V:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hv : V≠0)
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(Q*C V))) (μ i))
    :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,duplexFee (μ i)) ≤ duplexHeight N x y V.natDegree+
      8*(∑i∈I,U.rootMultiplicity (site i))+1*J.card := by
  have hn : duplexTest Q R V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let s (i : ι) := 8*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 1 else 0
  let f (i : ι) := duplexFee (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (duplexTest Q R V).natDegree :=
    charge_length hn hi (fun i h =>
      duplex_point (hμ i h) hQ hR hq hr he he' hU
        (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [duplexTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ duplexHeight N x y V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇))
      (le_refl _))
  have hs : ∑ i∈I,s i = 8*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 1*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G V : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def duplexBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,duplexFee (μ i))+13*(6*N) ≤ 14*N+13*H+1*m

theorem duplex_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(Q*C V)) N (H+G.natDegree)) (hne:V≠0)
    (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(Q*C V))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+2*G.natDegree) :
    duplexBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have hr₀ := hr.ne_zero
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ (mul_ne_zero hq₀ (C_ne_zero.mpr hne)),crest_mul hq₀ (C_ne_zero.mpr hne)] at h₂
  have hv := crest_scalar N hne
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have ht := duplex_total hQ hR hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hne hdisc hdR hi hμ hc hm
  dsimp only [duplexHeight] at ht
  unfold duplexBill
  omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_duplex [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hneq:E≠0) (hdv:Q∣E)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      duplexBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  have hh : Q∣L := (prim_relConst hfq (left_ne_zero_of_mul hU)).dvd_of_dvd_mul_left hdv
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨V,hV⟩ := hh
  rw [hV] at hl hW hM₁ hneq
  have hv := right_ne_zero_of_mul (right_ne_zero_of_mul hneq)
  rw [natDegree_mul hfq.ne_zero hv] at hl
  have hc₀ := eq_C_of_natDegree_eq_zero (show V.natDegree=0 by omega)
  rw [hc₀] at hW hM₁ hv
  exact duplex_budget hqd hrd hfq hfr he₃ he₂ hU hw hH hW
    (C_ne_zero.mp hv) hdq hdr hi' hμ hc hM₁ hu h₇

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeDuplex61 (u:ℕ) (hu:u≤7) :
    toll 424 91 12238 (590-u) + toll 194 91 12238 (130-u) ≤
      (toll 194 91 12238 (360-u) + toll 424 91 12238 (360-u)) + toll 424 91 12238 (130-u) + 158469117893 * Tensor.duplexFee u + 658558122874075 := by
  interval_cases u <;> decide +kernel

theorem endDuplex61 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 230 * mesh I site 130) 5 12224 132162 m)
    (hc : (∑ i∈I,Tensor.duplexFee (μ i)) + 10308636 ≤
      1850268 + 13*altitude 132162 (law P Q) + 1*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=200) (B:=92) (J:=15) (L:=12239)
    (R:=132162*200+altitude 132162 (law P Q)+I.card*130)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=230) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 130 230 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeDuplex61 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*2060254586234 + 31964169125644189200 +
    (230*I.card+23179650)*99366117766 + I.card*1893225684729600 +
    (∑ i∈I, (toll 194 91 12238 (360-μ i) + toll 424 91 12238 (360-μ i))) + 1140*(m*149450625) + I.card*73663665926400 + (∑ i∈I, toll 424 91 12238 (130-μ i)) ≤
    34443110062846540800 + I.card*516850644441600 + 230*I.card*134342141406 +
    I.card*714019295462400 + (∑ i∈I, toll 424 91 12238 (590-μ i)) + I.card*73805393376000 + (∑ i∈I, toll 194 91 12238 (130-μ i)) +
    156053625 * (26432400+altitude 132162 (law P Q)+I.card*130+1-23179650) at hx'
  have := h.size
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_duplex (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    {σ:Frozen k→+*Frozen k}
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hneq:E≠0) (hdv:Q∣E) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 230 * mesh I site 130
  have hx : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_duplex 132162 hp hs hq h₀ ha h.num.2.1 h.den.2.1 hB h₁
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hσ hE hneq hdv (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  exact endDuplex61 h hd hμ hpure (hh 12224 132162) h₆

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeTile61 (u:ℕ) (hu:u≤7) :
    toll 219 69 12257 (294-u) + toll 116 69 12257 (88-u) ≤
      (toll 116 69 12257 (191-u) + toll 219 69 12257 (191-u)) + toll 219 69 12257 (88-u) + 34700912800 * Tensor.tileFee u + 86976585577440 := by
  interval_cases u <;> decide +kernel

theorem endTile61 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 103 * mesh I site 88) 5 12229 132162 m)
    (hc : (∑ i∈I,Tensor.tileFee (μ i)) + 19824300 ≤
      6079452 + 25*altitude 132162 (law P Q) + 5*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=122) (B:=70) (J:=29) (L:=12258)
    (R:=132162*122+altitude 132162 (law P Q)+I.card*88)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=103) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 88 103 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeTile61 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*867743207100 + 8346118753108463040 +
    (103*I.card+15690840)*71225482988 + I.card*336471044297115 +
    (∑ i∈I, (toll 116 69 12257 (191-μ i) + toll 219 69 12257 (191-μ i))) + 1160*(m*149572900) + I.card*24932413987143 + (∑ i∈I, toll 219 69 12257 (88-μ i)) ≤
    9445396297386476076 + I.card*107874848655691 + 103*I.card*86881407901 +
    I.card*141261437364489 + (∑ i∈I, toll 219 69 12257 (294-μ i)) + I.card*25540609615950 + (∑ i∈I, toll 116 69 12257 (88-μ i)) +
    199078040 * (16123764+altitude 132162 (law P Q)+I.card*88+1-15690840) at hx'
  have := h.size
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_tile (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (hq : Q.natDegree=3) (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    {σ τ:Frozen k→+*Frozen k}
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (hne : Tensor.tile R E D≠0) : False := by
  by_cases hj : Tensor.centralCubic Q
  · exact h.no_angle_central (e:=5) hd Dp Dp hp hf hB hs hq h₀ h₁ (Or.inl hj)
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 103 * mesh I site 88
  have hx : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_tile 132162 hp hs hq hj h₀ ha h.num.2.1 h.den.2.1 hB h₁
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hσ hτ hE hD hne (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  exact endTile61 h hd hμ hpure (hh 12229 132162) h₆

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cubic.Grid.Generic
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000
private theorem triple_cover {K:Type} [Field K] {P «Z»:(Polynomial K)[X]} (ho:3≤overlap P «Z») :
    ∃ W:(Polynomial K)[X], W∣P ∧ W∣«Z» ∧ 3≤W.natDegree :=
  ⟨gcd P «Z»,gcd_dvd_left P «Z»,gcd_dvd_right P «Z»,ho⟩

theorem Firm.triple_turn (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q : (Frozen k)[X][X]} (hi:Irreducible Q) (hq:Q∣fixedPlane k P₀)
    (he:Q.natDegree=3) : Q∣angularT k A B 5 := by
  obtain ⟨σ,hσ⟩ := flip23_lift k
  have hd' : 5+1=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  rcases h.flip_tensor.flat_late hd' Dp Dp hp hf (hσ.static hB)
    with bad|⟨_,ho⟩
  · have :=bad.1
    omega
  obtain ⟨W,hw,hz,hw'⟩:=triple_cover ho
  rw [←hσ.back]
  exact (Tensor.branch_grab hf hi hq hw (by omega) hσ.1).trans (Polynomial.map_dvd (mapRingHom σ) hz)


end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_canal (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hF:Tensor.Fork P₀ A B U Q R L E D σ τ)
    (hmo:Tensor.PlaneMoves σ) (hmv:Tensor.PlaneMoves τ)
    (hnp:¬ Tensor.InPencil (L*E) (L*D)) : False := by
  have hmk := h.fork_flat hd hp hf hB hF
  have hrel:IsRelPrime R (L*E):=fun _ h₁ h₂=>hF.coprime (h₁.trans
    (by rw [hF.split];exact dvd_mul_left R Q)) h₂
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) Dp hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  let X₀ := mesh I site 170 * mesh I site 97
  let X₁ := mesh I site 190 * mesh I site 320
  have hx₀ : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx₁ : X₁≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  have hx : X₀*X₁≠0 := mul_ne_zero hx₀ hx₁
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_canal 132162 hp hF.split hF.cubic hF.share ha h.num.2 h.den.2 hB hF.free
      (polar_prime h.reduced) hk hx hU' (resultant_altitude h.live hd 132162).2
      (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap hF.left hF.right hF.front hF.back hF.prim hF.linear hrel hmk
      hF.meet hnp hF.low hF.high hF.cross hF.irr hmo hmv (fun i _ => (hμ i).1)
  rw [Polynomial.map_mul] at h₅
  have hh₀ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_left
  have hh₁ := Gulf.grant hqn (by decide : 5≠0) hp hB ha hq' h₂ h₃ h₄ h₅.of_mul_left_right
  exact endWoven h hd hμ hpure (hh₀ 12242 132162) (hh₁ 12057 132162) h₆

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cubic.Grid.Generic
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000
private theorem canal_pick {K:Type} [Field K] {P «Z»:(Polynomial K)[X]}
    (h:IsRelPrime P P.derivative) (ho:overlap P «Z»=3) :
    ∃ Q R,P=Q*R ∧ Q.natDegree=3 ∧ Q∣«Z» ∧ IsRelPrime R «Z» :=
  Tensor.split_quantity h ho

theorem Firm.no_triple (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (ho:overlap (fixedPlane k P₀) (angular k A B 5)=3) (hs:Coal.Seal A B) :
    False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : fixedPlane k P₀ ∣ polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hu := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨Q,R,hqr,hq,h₀,h₁⟩ := canal_pick hk ho
  have hi : Irreducible Q := by
    by_contra hn
    exact h.no_angle_weft hd hp hf hB hqr h₀ h₁ (Or.inr ⟨rfl,by omega,by omega,hn⟩)
  have hq' : Q∣fixedPlane k P₀ := by rw [hqr];exact dvd_mul_right ..
  have hr : R.IsPrimitive := fun g hg=>hf _ (hg.trans (by rw [hqr];exact dvd_mul_left R Q))
  have hr' : R.natDegree=2 := by
    rw [hqr,natDegree_mul hi.ne_zero hr.ne_zero,hq] at hp
    omega
  have ht := h.triple_turn hd hp hf hB hi hq' hq
  obtain ⟨σ,E,hσ,hm,hE,hen,he⟩:=Tensor.canal_lead hp hf hB (h.angular_ne hp hB) hqr h₀ h₁
  have hrel : IsRelPrime (fixedPlane k P₀) E := by
    rw [hqr]
    exact (hi.isRelPrime_iff_not_dvd.mpr (h.no_duplex hd hp hf hB hqr hq h₀ h₁ hσ hE hen)).mul_left he
  have hn : ¬Tensor.UniformAxis (Q*E) U A := fun hh =>
    h.no_uniform_axis hs hp hf hk hB hq' hrel hh Dp (by omega) (by omega)
  obtain ⟨τ,D,hτ,hmo,hD,hx⟩:=Tensor.canal_next h.num.2 h.den.2 hp hf hB hu hi hq' hq h₀ ht hσ hm hE hn
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hb₀:=Tensor.branch_degrees ha hq hE
  have hb₁:=Tensor.branch_degrees ha hq hD
  have ht₀ : Tensor.tile R E D=0 :=
    Classical.byContradiction fun hne=>h.no_tile hd hp hf hB hqr hq h₀ h₁ hσ hτ hE hD hne
  have ht₁ : Tensor.brokenPair E D := by
    refine ⟨⟨fun a=>?_,fun b=>?_⟩,⟨fun a b=>?_,fun a b=>?_⟩⟩
    · by_contra he
      exact h.no_weave hd hp hf hB hqr hq h₀ h₁ hσ hτ hE hD a he
    · by_contra he
      exact h.no_weave hd hp hf hB hqr hq h₀ h₁ hτ hσ hD hE b he
    · by_contra he
      exact h.no_spoke hd hp hf hB hqr hq h₀ h₁ hσ hτ hE hD a b he
    by_contra he
    exact h.no_spoke hd hp hf hB hqr hq h₀ h₁ hτ hσ hD hE a b he
  obtain ⟨L,V,W,hl,hl',rfl,rfl,_,hv',hw',hcross⟩:=Tensor.tip_linear hr' hr hb₀ hb₁ he ht₀ hx ht₁
  have hF:Tensor.Fork P₀ A B U Q R L V W σ τ :=
    ⟨hqr,hq,hr',hi,h₀,h₁,ht,hσ,hτ,hE,hD,hl,hl',hrel,hv',hw',hcross,ht₀⟩
  exact h.no_canal hd hp hf hB hF (Tensor.left_moves hm) hmo hx

theorem triple_limit (k:Type) [Field k] [CharP k 2130706433] [Infinite k] : TripleLimit k := by
  intro α Γ g S T I site value A B P₀ U h hd hp hf hB ho hs
  exact h.no_triple hd hp hf hB ho hs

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
section
theorem Firm.no_surf (h : Firm Γ g S T I site value A B)
    {q:ℕ} {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hd:7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hl₀:2≤q) (hu₀:q≤5) (hsplit:fixedPlane k P₀=Q*R) (hqd:Q.natDegree=q)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:Tensor.swing σ U (polar k A)=Q*E) (hD:Tensor.swing τ U (polar k A)=Q*D)
    (he:E.natDegree=7-q) (hne:resultant E D (7-q) (7-q)≠0) : False := by
  have hk := (h.low_tail hd Dp Dp hp hf hB).1
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have hb : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) hb h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  have hH := (resultant_altitude h.live hd 132162).2
  have hx := Tensor.surf_main 132162 hl₀ hu₀ hp hsplit hqd ha hB hk hU hH (polar_weights A B 132162).2
    h.sites hcap hσ hτ hE hD he hne (fun i _ => (hμ i).1)
  apply Lens.surf_price hl₀ hu₀ _ h.size hH hcap hx
  exact h.lens_window hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp h.large)
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

theorem Firm.static_high (h : Firm Γ g S T I site value A B) (hs:Cubic.Grid.Generic.Coal.Seal A B)
    (hd:e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤6)
    (he:degreeOf 1 B=e) (hflat:Cross.Flat B) : False :=
  h.no_static_high (triple_limit k) hs hd hl hu he hflat

end
section
private theorem third_cut {L:Type} [Field L] {P D:L[X][X]}
    (h:IsRelPrime P P.derivative) (hn:overlap P D=3) :
    ∃ Q R,P=Q*R ∧ Q.natDegree=3 ∧ Q∣D ∧ IsRelPrime R D :=
  Tensor.split_quantity h hn

theorem Firm.no_third (h:Firm Γ g S T I site value A B)
    (hd:7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hflat:Cross.Flat B)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn₀:overlap (fixedPlane k P₀) (angular k A B 5)=3) : False := by
  have hk := (h.low_tail hd Dp Dp hp hf hB).1
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have hb : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) hb h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  have hH := (resultant_altitude h.live hd 132162).2
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩:=third_cut hk hn₀
  have hx:=Tensor.third_main 132162 (by decide:7≤7) Dp rfl hp hs hq h₀ ha
    h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hU hH (polar_weights A B 132162).2
    h.sites hcap (fun i _=>(hμ i).1)
  apply Lens.third_price _ h.size hH hcap hx
  exact h.lens_wide hflat hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

end
section
theorem Firm.no_sliver (h : Firm Γ g S T I site value A B)
    (hflat:Cross.Flat B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R*L)
    (hq:Q.natDegree=3) (hr:R.natDegree=1) (hl:L.natDegree=1) : False := by
  have hk := (h.low_tail (e:=5) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i _ => center_contact_pow (hμ i).1
  have hv := polar_prime h.reduced
  have hw := polar_weights A B 132162
  have hh' : 7*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [hB,hs] at hc hv hw
  rw [hs] at hk hf
  have h₂ : ((3:ℕ):Frozen k)≠0 := Tensor.small_degree Dp Dp
  have hfee := Tensor.sliver_total hq hr hl ha hf h₂ hU' hh' hw.1 hw.2 hk hv hi hcap hc
  apply Lens.sliver_price _ h.size hh' hcap hfee
  exact h.lens_wide hflat hd he hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

theorem Firm.no_gem (h : Firm Γ g S T I site value A B)
    (hflat:Cross.Flat B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R*L)
    (hq:Q.natDegree=2) (hr:R.natDegree=2) (hl:L.natDegree=1) : False := by
  have hk := (h.low_tail (e:=5) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i _ => center_contact_pow (hμ i).1
  have hv := polar_prime h.reduced
  have hw := polar_weights A B 132162
  have hh' : 7*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [hB,hs] at hc hv hw
  rw [hs] at hk hf
  have h₂ : ((2:ℕ):Frozen k)≠0 := Tensor.small_degree Dp Dp
  have hfee := Tensor.gem_total hq hr hl ha hf h₂ hU' hh' hw.1 hw.2 hk hv hi hcap hc
  apply Lens.gem_price _ h.size hh' hcap hfee
  exact h.lens_wide hflat hd he hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))


end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
theorem idle_rich (h : Data Γ g S T I site value F δ 1 132162 μ)
    (w : Room δ 1 D B L) (ho : 2*B≤D) (hi : 2*(B-1)≤D-δ)
    (hc : Cuts Γ g S T F (D+D) B L)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤n) (ha : 178305≤I.card) :
    Rich I μ (altitude 132162 F) δ D B L n 0 0 := by
  have h₁ := rich (extra:=0) (gain:=0) h w ho hi hc hit hμ ha
  rw [zero_mul] at h₁
  apply h₁
  obtain ⟨Δ,hΔ,hk,_,hs⟩ := h.picked w
  refine ⟨Δ,hΔ,hk,⊥,inferInstance,Nat.zero_le _,?_,?_⟩
  · intro f hf z
    have h₀ : f=0 := by simpa using hf
    simp [h₀]
  intro h' f hf G hG heq
  have h₀ : f=0 := by simpa using hf
  refine ⟨h₀,hs _ hG ?_⟩
  intro z hz
  simpa [h₀] using (heq ⟨z,hz⟩).symm

private theorem fee_low (u : ℕ) (hu : u≤6) :
    fee 6 641 188 12026 354 u ≤ 1366182539366 * Tensor.lowCost u + 19267824180267 := by
  interval_cases u <;> decide +kernel

theorem rich_low {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 641 188 12026 354 0 0)
    (hr : Tensor.lowBill I μ H 132162) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_low (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight at h
  norm_num [size] at h
  unfold Tensor.lowBill at hr
  omega

end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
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
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
theorem Firm.no_low_split (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R*L)
    (hq:Q.natDegree=2) (hr:R.natDegree=1) (hl:L.natDegree=1) : False := by
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => h.sites ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : Tensor.gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i _ => center_contact_pow (hμ i).1
  have hv := polar_prime h.reduced
  have hw := polar_weights A B 132162
  have hh' : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [hB,hs] at hc hv hw
  rw [hs] at hk hf
  have h₂ : ((2:ℕ):Frozen k)≠0 := Tensor.small_degree Dp Dp
  have hfee := Tensor.low_total hq hr hl ha hf h₂ hU' hh' hw.1 hw.2 hk hv hi hcap hc
  obtain ⟨q₀,_⟩ := h.sieve_data hd hμ
  have hw₀ : Lens.Sieve.Data Γ g S T I site value (law A B) 6 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hw₁ := Lens.Sieve.River.idle_rich (D:=641) (B:=188) (L:=12026) (n:=354) hw₀
    ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp Dp
    (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) h.hits
    (fun i hi => (hcap i hi).trans Dp) ht₀
  exact Lens.Sieve.River.rich_low h.size hcap hh' hw₁ hfee

theorem Firm.low_irreducible (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q : (Frozen k)[X][X]} (hq' : Q∣fixedPlane k P₀)
    (hq:Q.natDegree=3) : Irreducible Q := by
  by_contra hn
  have hqf : Q.IsPrimitive := fun _ h => hf _ (h.trans hq')
  obtain ⟨R,hs⟩ := hq'
  have hp' := hf.ne_zero
  rw [hs] at hp'
  have hdg := hp
  rw [hs,natDegree_mul hqf.ne_zero (right_ne_zero_of_mul hp')] at hdg
  obtain ⟨W,V,hw,h₀,h₁⟩ := Tensor.Weft.bisect hqf (by omega) hn
  have hh := hqf.ne_zero
  rw [hw] at hh
  have h₃ := hq
  rw [hw,natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at h₃
  exact h.no_low_split hd hp hf hB (show fixedPlane k P₀=V*W*R by rw [hs,hw,mul_comm W])
    (by omega) (by omega) (by omega)

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cubic.Grid.Generic
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000
private theorem low_cover {K:Type} [Field K] {P «Z»:(Polynomial K)[X]} (ho:3≤overlap P «Z») :
    ∃ W:(Polynomial K)[X], W∣P ∧ W∣«Z» ∧ 3≤W.natDegree :=
  ⟨gcd P «Z»,gcd_dvd_left P «Z»,gcd_dvd_right P «Z»,ho⟩

theorem Firm.low_turn (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q : (Frozen k)[X][X]} (hq:Q∣fixedPlane k P₀)
    (he:Q.natDegree=3) : Q∣angularT k A B 4 := by
  obtain ⟨σ,hσ⟩ := flip23_lift k
  have hd' : 4+2=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  obtain ⟨_,ho⟩:=h.flip_tensor.low_tail hd' Dp Dp hp hf (hσ.static hB)
  obtain ⟨W,hw,hz,hw'⟩:=low_cover ho
  have hi := h.low_irreducible hd hp hf hB hq he
  rw [←hσ.back]
  exact (Tensor.branch_grab hf hi hq hw (by omega) hσ.1).trans (Polynomial.map_dvd (mapRingHom σ) hz)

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
section
theorem Firm.crest_irreducible (h : Firm Γ g S T I site value A B)
    (hflat:Cross.Flat B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q : (Frozen k)[X][X]} (hq' : Q∣fixedPlane k P₀)
    (hq:Q.natDegree=4) : Irreducible Q := by
  by_contra hn
  have hqf : Q.IsPrimitive := fun _ h => hf _ (h.trans hq')
  obtain ⟨R,hs⟩ := hq'
  have hp' := hf.ne_zero
  rw [hs] at hp'
  have hdg := hp
  rw [hs,natDegree_mul hqf.ne_zero (right_ne_zero_of_mul hp')] at hdg
  obtain ⟨W,V,hw,h₀,h₁⟩ := Tensor.Weft.bisect hqf (by omega) hn
  have hh := hqf.ne_zero
  rw [hw] at hh
  have h₃ := hq
  rw [hw,natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at h₃
  by_cases hwp:W.natDegree=1
  · exact h.no_sliver hflat hd hp hf hB (show fixedPlane k P₀=V*W*R by rw [hs,hw,mul_comm W])
      (by omega) (by omega) (by omega)
  exact h.no_gem hflat hd hp hf hB (show fixedPlane k P₀=V*W*R by rw [hs,hw,mul_comm W])
    (by omega) (by omega) (by omega)

private theorem crest_cover {K:Type} [Field K] {P «Z»:(Polynomial K)[X]} (ho:3≤overlap P «Z») :
    ∃ W:(Polynomial K)[X], W∣P ∧ W∣«Z» ∧ 3≤W.natDegree :=
  ⟨gcd P «Z»,gcd_dvd_left P «Z»,gcd_dvd_right P «Z»,ho⟩

theorem Firm.crest_turn (h : Firm Γ g S T I site value A B)
    (hflat:Cross.Flat B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q : (Frozen k)[X][X]} (hq:Q∣fixedPlane k P₀)
    (he:Q.natDegree=4) : Q∣angularT k A B 5 := by
  obtain ⟨σ,hσ⟩ := flip23_lift k
  have hd' : 5+2=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  obtain ⟨_,ho⟩:=h.flip_tensor.low_tail hd' Dp Dp hp hf (hσ.static hB)
  obtain ⟨W,hw,hz,hw'⟩:=crest_cover ho
  have hi := h.crest_irreducible hflat hd hp hf hB hq he
  rw [←hσ.back]
  exact (Tensor.branch_grab hf hi hq hw (by omega) hσ.1).trans (Polynomial.map_dvd (mapRingHom σ) hz)

private theorem crest_cut {L:Type} [Field L] {P D:L[X][X]}
    (h:IsRelPrime P P.derivative) (hn:overlap P D=4) :
    ∃ Q R,P=Q*R ∧ Q.natDegree=4 ∧ Q∣D ∧ IsRelPrime R D :=
  Tensor.split_quantity h hn


theorem Firm.crest_start (h:Firm Γ g S T I site value A B) (hs:Cubic.Grid.Generic.Coal.Seal A B)
    (hd:7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hflat:Cross.Flat B)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn₀:overlap (fixedPlane k P₀) (angular k A B 5)=4) :
    ∃ (Q R E D:(Frozen k)[X][X]) (σ τ:Frozen k→+*Frozen k),
      fixedPlane k P₀=Q*R ∧ Q.natDegree=4 ∧ IsRelPrime (fixedPlane k P₀) E ∧
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ (∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      Tensor.swing σ U (polar k A)=Q*E ∧ Tensor.swing τ U (polar k A)=Q*D ∧
      E≠0 ∧ E.natDegree≤3 ∧ D.natDegree≤3 ∧ ¬Tensor.InPencil E D := by
  have hk := (h.low_tail hd Dp Dp hp hf hB).1
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  obtain ⟨Q,R,hqr,hq,h₀,h₁⟩:=crest_cut hk hn₀
  have hq' : Q∣fixedPlane k P₀ := by rw [hqr];exact dvd_mul_right ..
  have hi:=h.crest_irreducible hflat hd hp hf hB hq' hq
  have ht:=h.crest_turn hflat hd hp hf hB hq' hq
  obtain ⟨σ,E,hσ,hE,hen,he⟩:=Tensor.branch_lead hp hf hB (h.angular_ne hp hB) hqr h₀ h₁
  have ha:(polar k A).natDegree≤7:=by rw [polar_natDegree];omega
  have hdeg (V:(Frozen k)[X][X]) (ρ:Frozen k→+*Frozen k)
      (hv:Tensor.swing ρ U (polar k A)=Q*V) : V.natDegree≤3:=by
    by_cases hz:V=0
    · simp [hz]
    have hh:(Tensor.swing ρ U (polar k A)).natDegree≤7:=
      (natDegree_sub_le ..).trans (max_le
        ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
        ((natDegree_C_mul_le ..).trans ha))
    rw [hv,natDegree_mul hi.ne_zero hz,hq] at hh
    omega
  have hv:=hdeg E σ hE
  have hrel:IsRelPrime (fixedPlane k P₀) E:=by
    rw [hqr]
    have h₃:¬Q∣E:=fun hz=>by have :=natDegree_le_of_dvd hz hen;omega
    have hx:IsRelPrime Q E:=hi.isRelPrime_iff_not_dvd.mpr h₃
    exact IsRelPrime.mul_left (x:=Q) (y:=R) (z:=E) hx he
  have hnp:¬Tensor.UniformAxis (Q*E) U A:=fun hh=>
    h.no_uniform_axis hs hp hf hk hB hq' hrel hh Dp (by omega) (by omega)
  unfold Tensor.UniformAxis at hnp
  push Not at hnp
  obtain ⟨τ,hτ,hbad⟩:=hnp
  obtain ⟨D,hD⟩:=Tensor.branch_spread h.num.2 h.den.2 hp hf hB hU hi hq' (by omega) h₀ ht hτ
  refine ⟨Q,R,E,D,σ,τ,hqr,hq,hrel,hσ,hτ,hE,hD,hen,hv,hdeg D τ hD,?_⟩
  rintro ⟨a,ha,b,h⟩
  apply hbad
  exact ⟨a,ha,b,by rw [hD,mul_left_comm,h,mul_left_comm]⟩

end
section
theorem Firm.no_swell (h:Firm Γ g S T I site value A B)
    {l:ℕ} {Q R E D:(Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hd:7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hflat:Cross.Flat B)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hsplit:fixedPlane k P₀=Q*R) (hqd:Q.natDegree=4)
    (hfp:L.IsPrimitive) (hrel:IsRelPrime (fixedPlane k P₀) L) (hp₀:L.natDegree=l)
    (hlo:1≤e) (hll:l+e≤3)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:Tensor.swing σ U (polar k A)=Q*L*E) (hD:Tensor.swing τ U (polar k A)=Q*L*D)
    (he:E.natDegree=e) (hde:D.natDegree≤e) (hne:resultant E D e e≠0) : False := by
  by_cases hhi:e≤2
  swap
  · have h₀:l=0:=by omega
    have hul:=Tensor.swell_untrim hfp (hp₀.trans h₀) hne
    rw [mul_assoc] at hE hD
    exact h.no_surf (q:=4) hd hp hf hB Dp Dp hsplit hqd
      hσ hτ hE hD (by rw [natDegree_mul hfp.ne_zero (ne_zero_of_natDegree_gt
        (by omega:0<E.natDegree))];omega) (by rw [show 7-4=e by omega];exact hul)
  have hk := (h.low_tail hd Dp Dp hp hf hB).1
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have hb : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) hb h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  have hH := (resultant_altitude h.live hd 132162).2
  have hx:=Tensor.swell_main 132162 hlo hhi hll hp hsplit hqd hp₀ hfp hrel ha hB hk hU hH
    (polar_weights A B 132162).2 h.sites hcap hσ hτ hE hD he hde hne (fun i _=>(hμ i).1)
  apply Lens.swell_price hlo hhi hll _ h.size hH hcap hx
  exact h.lens_wide hflat hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

theorem Firm.no_quartet (h:Firm Γ g S T I site value A B) (hs:Cubic.Grid.Generic.Coal.Seal A B)
    (hd:7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hflat:Cross.Flat B)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn₀:overlap (fixedPlane k P₀) (angular k A B 5)=4) : False := by
  obtain ⟨Q,R,E,D,σ,τ,hqr,hq,hrel,hσ,hτ,hE,hD,hen,hv,hw,hn⟩:=
    h.crest_start hs hd hflat hp hf hB hn₀
  obtain ⟨L,V,W,m,hL,h₀,h₁,hl,hu,hx⟩:=Tensor.swell_cut hen hn hv hw
  have hr:=hrel.of_dvd_right (show L∣E from ⟨V,h₀⟩)
  rw [h₀,←mul_assoc] at hE
  rw [h₁,←mul_assoc] at hD
  rcases hx with ⟨he,hde,hne⟩|⟨he,hde,hne⟩
  · exact h.no_swell hd hflat hp hf hB hqr hq hL hr rfl hl hu hσ hτ hE hD he hde hne
  exact h.no_swell hd hflat hp hf hB hqr hq hL hr rfl hl hu hτ hσ hD hE he hde hne

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def slate (Q E D : (Polynomial K)[X]) (i j k:ℕ) :=
  Q.coeff i*tilePair E D j k-Q.coeff j*tilePair E D i k+Q.coeff k*tilePair E D i j

def slateTest (Q E D : (Polynomial K)[X]) :=
  slate Q E D 0 2 3 ^ 2 - slate Q E D 1 2 3 * slate Q E D 0 1 3

theorem slate_factor (h:Flux.Wedge E D G) : G^2∣slateTest Q E D := by
  have h₀ (i j k:ℕ) : G∣slate Q E D i j k :=
    dvd_add (dvd_sub (dvd_mul_of_dvd_right (h j k) _)
      (dvd_mul_of_dvd_right (h i k) _)) (dvd_mul_of_dvd_right (h i j) _)
  exact dvd_sub (pow_dvd_pow_of_dvd (h₀ ..) 2) (by
    rw [pow_two]
    exact mul_dvd_mul (h₀ ..) (h₀ ..))

theorem slate_scale (Q E D : (Polynomial K)[X]) (f:(Polynomial K)) :
    slateTest Q (C f*E) (C f*D)=f^4*slateTest Q E D := by
  have h (i j k:ℕ) : slate Q (C f*E) (C f*D) i j k=f^2*slate Q E D i j k := by
    simp only [slate,tilePair,coeff_C_mul]
    ring
  rw [slateTest,slateTest,h,h,h]
  ring

end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
private theorem slate_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤3) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+3*taylor a (P.coeff 3)*(C b)^2 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3) := by
  have hx : P=∑ j∈range 4,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem slate_move (hQ:Q.natDegree≤3) (hE:E.natDegree≤3) (hD:D.natDegree≤3) (a b:K) :
    slateTest (moved a b Q) (moved a b E) (moved a b D)=taylor a (slateTest Q E D) := by
  obtain ⟨q₀,q₁,q₂,q₃⟩ := slate_coeff hQ a b
  obtain ⟨e₀,e₁,e₂,e₃⟩ := slate_coeff hE a b
  obtain ⟨d₀,d₁,d₂,d₃⟩ := slate_coeff hD a b
  let H := slate (moved a b Q) (moved a b E) (moved a b D)
  have h₀ : H 1 2 3=taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₁,q₂,q₃,e₁,e₂,e₃,d₁,d₂,d₃,taylor_mul,map_add,map_sub]
    ring
  have h₁ : H 0 2 3=taylor a (slate Q E D 0 2 3)+C b*taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₀,q₂,q₃,e₀,e₂,e₃,d₀,d₂,d₃,taylor_mul,map_add,map_sub]
    ring
  have h₂ : H 0 1 3=taylor a (slate Q E D 0 1 3)+2*C b*taylor a (slate Q E D 0 2 3)+
      (C b)^2*taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₀,q₁,q₃,e₀,e₁,e₃,d₀,d₁,d₃,taylor_mul,map_add,map_sub]
    ring
  change H 0 2 3 ^ 2 - H 1 2 3 * H 0 1 3=_
  rw [h₀,h₁,h₂,slateTest,map_sub,pow_two (slate ..),taylor_mul,taylor_mul]
  ring

end
section
variable {N z x:ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem slate_degree (hQ:weighted Q N (3*N+x)) (hE:weighted E N (3*N+z))
    (hD:weighted D N (3*N+z)) {i j k r:ℕ} (hi:i≤3) (hj:j≤3) (hk:k≤3)
    (hr:i+j+k+r=9) : (slate Q E D i j k).natDegree ≤ r*N+x+2*z := by
  have hh {F:(Polynomial K)[X]} {i x:ℕ} (hf:weighted F N (3*N+x)) (hi:i≤3) :
      (F.coeff i).natDegree+i*N ≤ 3*N+x := by
    by_cases hx:F.coeff i=0
    · rw [hx,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right N hi).trans (Nat.le_add_right ..)
    have := hf i hx
    omega
  have h (a b c:ℕ) (ha:a≤3) (hb:b≤3) (hc:c≤3) (ht:a+b+c+r=9) :
      (Q.coeff a * tilePair E D b c).natDegree ≤ r*N+x+2*z := by
    have h₁ := hh hE hb
    have h₂ := hh hE hc
    have h₃ := hh hD hb
    have h₄ := hh hD hc
    have h₅ := hh hQ ha
    have h₆ := congrArg (fun n:ℕ=>n*N) ht
    simp only [add_mul] at h₆
    have h₇ := natDegree_mul_le (p:=E.coeff b) (q:=D.coeff c)
    have h₈ := natDegree_mul_le (p:=D.coeff b) (q:=E.coeff c)
    have h₉ := natDegree_sub_le (E.coeff b*D.coeff c) (D.coeff b*E.coeff c)
    unfold tilePair
    exact natDegree_mul_le.trans (by omega)
  unfold slate
  exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
    (max_le (h i j k hi hj hk hr) (h j i k hj hi hk (by omega)))) (h k i j hk hi hj (by omega)))

theorem slate_height (hQ:weighted Q N (3*N+x)) (hE:weighted E N (3*N+z))
    (hD:weighted D N (3*N+z)) : (slateTest Q E D).natDegree ≤ 8*N+2*x+4*z := by
  have h₀ := slate_degree hQ hE hD (by decide:1≤3) (by decide:2≤3) (by decide:3≤3)
    (r:=3) Dp
  have h₁ := slate_degree hQ hE hD (by decide:0≤3) (by decide:2≤3) (by decide:3≤3)
    (r:=4) Dp
  have h₂ := slate_degree hQ hE hD (by decide:0≤3) (by decide:1≤3) (by decide:3≤3)
    (r:=5) Dp
  unfold slateTest
  refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · rw [natDegree_pow]
    omega
  exact natDegree_mul_le.trans (by omega)

end
section
variable {w v:ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def slateMin (w v i j k:ℕ) :=
  min (min (w-i+(v-j)+(v-k)) (w-j+(v-i)+(v-k))) (w-k+(v-i)+(v-j))
def slateRate (w v:ℕ) :=
  min (slateMin w v 0 2 3*2) (slateMin w v 1 2 3+slateMin w v 0 1 3)

theorem slate_ord (hQ:Koala29.Contact.Syl.ordinary Q w) (hE:Koala29.Contact.Syl.ordinary E v) (hD:Koala29.Contact.Syl.ordinary D v)
    (i j k:ℕ) : «X»^(slateMin w v i j k) ∣ slate Q E D i j k := by
  have h (a b c:ℕ) (ht:slateMin w v i j k≤w-a+(v-b)+(v-c)) :
      «X»^(slateMin w v i j k) ∣ Q.coeff a * tilePair E D b c := by
    refine (pow_dvd_pow _ ht).trans ?_
    rw [add_assoc,pow_add,pow_add]
    exact mul_dvd_mul (hQ a) (dvd_sub (mul_dvd_mul (hE b) (hD c)) (mul_dvd_mul (hD b) (hE c)))
  exact dvd_add (dvd_sub (h i j k (by unfold slateMin;omega))
    (h j i k (by unfold slateMin;omega))) (h k i j (by unfold slateMin;omega))

theorem slate_order (hQ:Koala29.Contact.Syl.ordinary Q w) (hE:Koala29.Contact.Syl.ordinary E v) (hD:Koala29.Contact.Syl.ordinary D v) :
    «X»^(slateRate w v) ∣ slateTest Q E D := by
  unfold slateRate slateTest
  refine dvd_sub ((pow_dvd_pow _ (min_le_left ..)).trans ?_)
    ((pow_dvd_pow _ (min_le_right ..)).trans ?_)
  · rw [pow_mul]
    exact pow_dvd_pow_of_dvd (slate_ord hQ hE hD ..) _
  rw [pow_add]
  exact mul_dvd_mul (slate_ord hQ hE hD ..) (slate_ord hQ hE hD ..)

end
end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def slateCost (u:ℕ) := [0,0,32,76,164,252,368].getD u 0



end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def slateCharge (Q R L : (Polynomial K)[X]) (V «Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^22*(resultant R L 1 3)^15*V^3*«Z»^14


end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
end
section
variable {K : Type} [Field K] {E D R Q A L : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def slateBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,slateCost (μ i))+141*(6*N) ≤ 368*N+141*H


end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
end
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def flint (a b c d : (Polynomial K)) := a*d^2-2*(b*c)*d+c^3

def flintTest (Q E D : (Polynomial K)[X]) :=
  flint (slate Q E D 1 2 3) (slate Q E D 0 2 3) (slate Q E D 0 1 3) (slate Q E D 0 1 2)

theorem flint_factor (h:Flux.Wedge E D G) : G^3∣flintTest Q E D := by
  have h₀ (i j k:ℕ) : G∣slate Q E D i j k :=
    dvd_add (dvd_sub (dvd_mul_of_dvd_right (h j k) _)
      (dvd_mul_of_dvd_right (h i k) _)) (dvd_mul_of_dvd_right (h i j) _)
  refine dvd_add (dvd_sub ?_ ?_) (pow_dvd_pow_of_dvd (h₀ ..) _)
  · rw [pow_succ']
    exact mul_dvd_mul (h₀ ..) (pow_dvd_pow_of_dvd (h₀ ..) _)
  rw [pow_succ,pow_two]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (mul_dvd_mul (h₀ ..) (h₀ ..)) _) (h₀ ..)

theorem flint_scale (Q E D : (Polynomial K)[X]) (f:(Polynomial K)) :
    flintTest Q (C f*E) (C f*D)=f^6*flintTest Q E D := by
  have h (i j k:ℕ) : slate Q (C f*E) (C f*D) i j k=f^2*slate Q E D i j k := by
    simp only [slate,tilePair,coeff_C_mul]
    ring
  rw [flintTest,flintTest,h,h,h,h,flint,flint]
  ring

theorem flint_shift (a b c d t:(Polynomial K)) (h:b^2-a*c=0) :
    flint a (b+t*a) (c+2*t*b+t^2*a) (d+3*t*c+3*t^2*b+t^3*a) = flint a b c d := by
  calc
    _ = flint a b c d - t*(b^2-a*c)*(a*t^3+4*b*t^2+6*c*t+4*d) := by unfold flint;ring
    _ = _ := by rw [h,mul_zero,zero_mul,sub_zero]

end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
private theorem flint_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤3) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+3*taylor a (P.coeff 3)*(C b)^2 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3) := by
  have hx : P=∑ j∈range 4,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem flint_move (hz:slateTest Q E D=0) (hQ:Q.natDegree≤3) (hE:E.natDegree≤3) (hD:D.natDegree≤3) (a b:K) :
    flintTest (moved a b Q) (moved a b E) (moved a b D)=taylor a (flintTest Q E D) := by
  obtain ⟨q₀,q₁,q₂,q₃⟩ := flint_coeff hQ a b
  obtain ⟨e₀,e₁,e₂,e₃⟩ := flint_coeff hE a b
  obtain ⟨d₀,d₁,d₂,d₃⟩ := flint_coeff hD a b
  let H := slate (moved a b Q) (moved a b E) (moved a b D)
  have h₀ : H 1 2 3=taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₁,q₂,q₃,e₁,e₂,e₃,d₁,d₂,d₃,taylor_mul,map_add,map_sub]
    ring
  have h₁ : H 0 2 3=taylor a (slate Q E D 0 2 3)+C b*taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₀,q₂,q₃,e₀,e₂,e₃,d₀,d₂,d₃,taylor_mul,map_add,map_sub]
    ring
  have h₂ : H 0 1 3=taylor a (slate Q E D 0 1 3)+2*C b*taylor a (slate Q E D 0 2 3)+
      (C b)^2*taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₀,q₁,q₃,e₀,e₁,e₃,d₀,d₁,d₃,taylor_mul,map_add,map_sub]
    ring
  have h₃ : H 0 1 2=taylor a (slate Q E D 0 1 2)+3*C b*taylor a (slate Q E D 0 1 3)+
      3*(C b)^2*taylor a (slate Q E D 0 2 3)+(C b)^3*taylor a (slate Q E D 1 2 3) := by
    simp only [H,slate,tilePair,q₀,q₁,q₂,e₀,e₁,e₂,d₀,d₁,d₂,taylor_mul,map_add,map_sub]
    ring
  have ht := congrArg (taylor a) hz
  rw [slateTest,map_sub,pow_two,taylor_mul,taylor_mul,map_zero,←pow_two] at ht
  change flint (H 1 2 3) (H 0 2 3) (H 0 1 3) (H 0 1 2)=_
  rw [h₀,h₁,h₂,h₃,flint_shift _ _ _ _ _ ht,flintTest,flint,flint]
  simp only [pow_succ _ 2,pow_two,taylor_mul,map_add,map_sub,two_mul]

end
section
variable {N z x:ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem flint_height (hQ:weighted Q N (3*N+x)) (hE:weighted E N (3*N+z))
    (hD:weighted D N (3*N+z)) : (flintTest Q E D).natDegree ≤ 15*N+3*x+6*z := by
  have h₀ := slate_degree hQ hE hD (by decide:1≤3) (by decide:2≤3) (by decide:3≤3)
    (r:=3) Dp
  have h₁ := slate_degree hQ hE hD (by decide:0≤3) (by decide:2≤3) (by decide:3≤3)
    (r:=4) Dp
  have h₂ := slate_degree hQ hE hD (by decide:0≤3) (by decide:1≤3) (by decide:3≤3)
    (r:=5) Dp
  have h₃ := slate_degree hQ hE hD (by decide:0≤3) (by decide:1≤3) (by decide:2≤3)
    (r:=6) Dp
  unfold flintTest flint
  refine (natDegree_add_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    omega
  · refine natDegree_mul_le.trans ?_
    rw [two_mul]
    have h₄:=natDegree_mul_le (p:=slate Q E D 0 2 3) (q:=slate Q E D 0 1 3)
    have h₅:=natDegree_add_le (slate Q E D 0 2 3*slate Q E D 0 1 3)
      (slate Q E D 0 2 3*slate Q E D 0 1 3)
    omega
  rw [natDegree_pow]
  omega

def flintRate (w v:ℕ) :=
  min (min (slateMin w v 1 2 3+slateMin w v 0 1 2*2)
    (slateMin w v 0 2 3+slateMin w v 0 1 3+slateMin w v 0 1 2))
    (slateMin w v 0 1 3*3)

theorem flint_order {w v:ℕ} (hQ:Koala29.Contact.Syl.ordinary Q w) (hE:Koala29.Contact.Syl.ordinary E v) (hD:Koala29.Contact.Syl.ordinary D v) :
    «X»^(flintRate w v) ∣ flintTest Q E D := by
  unfold flintRate flintTest flint
  refine dvd_add ((pow_dvd_pow _ (min_le_left ..)).trans
    (dvd_sub ((pow_dvd_pow _ (min_le_left ..)).trans ?_)
     ((pow_dvd_pow _ (min_le_right ..)).trans ?_)))
    ((pow_dvd_pow _ (min_le_right ..)).trans ?_)
  · rw [pow_add,pow_mul]
    exact mul_dvd_mul (slate_ord hQ hE hD ..) (pow_dvd_pow_of_dvd (slate_ord hQ hE hD ..) _)
  · rw [pow_add,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (mul_dvd_mul
      (slate_ord hQ hE hD ..) (slate_ord hQ hE hD ..)) _) (slate_ord hQ hE hD ..)
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (slate_ord hQ hE hD ..) _

end
end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def flintCost (u:ℕ) := [0,0,40,90,193,303,435].getD u 0

private theorem flint_table (s b : Bool) :
    ∀u : Fin 7, ∀w : Fin 4, ∀p : Fin 2,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val≤w.val+p.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    let a := u.val-w.val
    flintCost u ≤ floorDisc 3 w (cordV s w)*20+u.val*p.val*7+
      flintRate w a*15+48*t := by
  cases s <;> cases b <;> decide +kernel

theorem flint_bound (hu : u≤6) (hw : w≤3)
    (hp : p≤1) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : s=true → t=0 → u≤w+p) :
    flintCost u ≤ floorDisc 3 w (cordV s w)*20+u*p*7+
      flintRate w (u-w)*15+48*t := by
  have h (b : Bool) := flint_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ => hv a rfl)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def flintCharge (Q R A : (Polynomial K)[X]) («Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^20*(resultant R A 1 6)^7*«Z»^15

theorem flint_point (hu : u≤6)
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hE : E.natDegree≤3) (hD : D.natDegree≤3) (ha:A.natDegree≤6)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hV : slateTest Q E D=0) (hZ : flintTest Q E D=G^3*«Z») (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(flintCost u-48*U.rootMultiplicity a) ∣ flintCharge Q R A «Z» := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  rw [map_mul] at hₑ hₓ
  have h₂ := low_line hR (D:=Q) (by omega) ha hp hp'
    (U:=U) (u:=u) (by rw [mul_comm R];exact hc)
  have h₄ : («X»-C a)^flintRate w (u-w) ∣ «Z» := by
    have hx := flint_order hw.low (exact_cut hw hₑ) (exact_cut hw hₓ)
    rw [flint_move hV hQ.le hE hD,hZ,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have hfee := flint_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (by
      intro hx ht'
      by_contra! hh
      have hm := hv ⟨hx,ht',by omega⟩
      omega)
  have h₅ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 20)
    (pow_dvd_pow_of_dvd h₂ 7)) (pow_dvd_pow_of_dvd h₄ 15)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add] at h₅
  exact dvd_trans (pow_dvd_pow _ (by omega)) h₅

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
theorem flint_total {D:(Polynomial K)[X]} {«Z»:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hE : E.natDegree≤3) (hD : D.natDegree≤3) (ha:A.natDegree≤6)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x))
    (hV : slateTest Q E D=0)
    (hZ : flintTest Q E D=G^3*«Z») (hz:«Z»≠0)
    (hdisc : polarDisc 3 Q≠0) (hl : resultant R A 1 6≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    (∑i∈I,flintCost (μ i)) ≤ 20*(2*(3*N+2*x))+7*(resultant R A 1 6).natDegree+
      15*«Z».natDegree+48*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn₁ := mul_ne_zero (pow_ne_zero 20 hdisc) (pow_ne_zero 7 hl)
  have hn : flintCharge Q R A «Z»≠0 := mul_ne_zero hn₁ (pow_ne_zero _ hz)
  let s (i:ι):=48*U.rootMultiplicity (site i)
  let f (i:ι):=flintCost (μ i)-s i
  have hh : (∑i∈I,f i) ≤ (flintCharge Q R A «Z»).natDegree :=
    charge_length hn hi (fun i h =>
      flint_point (hμ i h) hQ hR hE hD ha hq hr he hU hV hZ (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [flintCharge,natDegree_mul hn₁ (pow_ne_zero _ hz),
    natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hl),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have hs : (∑i∈I,flintCost (μ i)) ≤ (∑i∈I,f i)+48*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold f s;omega
  omega

end
section
variable {K : Type} [Field K] {E D R Q A L : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def flintBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,flintCost (μ i))+145*(6*N) ≤ 435*N+145*H

theorem flint_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree≤3) (hd : D.natDegree≤3)
    (hne : slateTest Q E D=0) (hW : Flux.Wedge E D G) (hdisc : polarDisc 3 Q≠0)
    (hz:flintTest Q E D≠0) (ha:A.natDegree≤6) (hrl:IsRelPrime R A)
    (hwa:weighted A N H)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    flintBill I μ H N := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by
    intro h
    apply hz
    simp [flintTest,flint,slate,tilePair,h]
  have hd₀ : D≠0 := by
    intro h
    apply hz
    simp [flintTest,flint,slate,tilePair,h]
  have hr₀ := hr.ne_zero
  have hrl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hrl
  rw [hR] at hrl'
  obtain ⟨«Z»,hZ⟩ := flint_factor (Q:=Q) hW
  rw [hZ] at hz
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le hH
  have hf : («X»:(Polynomial K))^x≠0 := pow_ne_zero x X_ne_zero
  have hcf : Aster71.Plane.Cramer.crest N (C ((«X»:(Polynomial K))^x))≤x := by
    apply crest_weighted_iff.mpr
    intro i hi
    by_cases h:i=0
    · rw [h,coeff_C_zero,natDegree_X_pow];omega
    simp only [coeff_C,h,if_false,ne_eq,not_true_eq_false] at hi
  have hw : weighted (C («X»^x)*E) N (3*N+(z+G.natDegree)) := by
    apply crest_weighted_iff.mp
    rw [crest_mul (C_ne_zero.mpr hf) he₀]
    omega
  have hw' : weighted (C («X»^x)*D) N (3*N+(z+G.natDegree)) := by
    apply crest_weighted_iff.mp
    rw [crest_mul (C_ne_zero.mpr hf) hd₀]
    omega
  have ht := flint_total hQ hR hl hd ha hq hr he hU (crest_weighted_iff.mp hx.le)
    hne hZ (right_ne_zero_of_mul hz) hdisc hrl' hi hμ hg hc hm hn
  rw [hz'] at hwa
  have hh₁ := degree_resultant (crest_weighted_iff.mp hy.le) hwa
  have hh₂ := flint_height (crest_weighted_iff.mp hx.le) hw hw'
  rw [flint_scale,hZ,natDegree_mul (pow_ne_zero _ hf) hz,natDegree_pow,natDegree_X_pow,
    natDegree_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),natDegree_pow] at hh₂
  unfold flintBill
  omega

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
private theorem fee_flint (u : ℕ) (hu : u≤6) :
    fee 6 790 242 11920 418 u ≤ 89683643985 * Tensor.flintCost u + 30119901403533 := by
  interval_cases u <;> decide +kernel

theorem rich_flint {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 790 242 11920 418 0 0)
    (hr : Tensor.flintBill I μ H 132162) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_flint (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight at h
  norm_num [size] at h
  unfold Tensor.flintBill at hr
  omega

end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_flint [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3) (hrd:R.natDegree=1)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (ha : (polar k A).natDegree≤6)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwa : weighted (polar k A) N (altitude N (law A B)))
    (hrel : IsRelPrime (polar k A) (polar k B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (hne:slateTest Q E D=0) (hz:flintTest Q E D≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    flintBill I μ (altitude N (law A B)) N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks
  have hfr:R.IsPrimitive := fun g h=> hf _ (h.trans (by rw [hsplit];exact dvd_mul_left ..))
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw hrel
  have hra : IsRelPrime R (polar k A) :=
    fun _ h h' => hrel h' (h.trans (dvd_mul_of_dvd_right (dvd_mul_left R Q) (C (F.map (Aster71.Plane.Cramer.incl k)*G))))
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [slate_scale] at hne
  have hv₀ := (mul_eq_zero.mp hne).resolve_left (pow_ne_zero _ (left_ne_zero_of_mul hU))
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*L) (Q*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  rw [flint_scale] at hz
  exact flint_budget hqd hrd hfq hfr he₃ hU hw hH hW hZ hl hm hv₀
    (hv.strip hfq (right_ne_zero_of_mul hU)) hdq (right_ne_zero_of_mul hz)
    ha hra hwa hi' hμ (fun i _=>hg _) hc hM₁ hM₂ hu

end
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def chalkTest (E D:(Polynomial K)[X]) :=
  (tilePair E D 3 1)^2-4*(tilePair E D 3 0*tilePair E D 3 2)



def chalkRate (_ v:ℕ) := (v-1)*2



end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
private theorem chalk_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤3) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+3*taylor a (P.coeff 3)*(C b)^2 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3) := by
  have hx : P=∑ j∈range 4,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem chalk_move (hE:E.natDegree≤3) (hD:D.natDegree≤3) (a b:K) :
    chalkTest (moved a b E) (moved a b D)=taylor a (chalkTest E D) := by
  obtain ⟨e₀,e₁,e₂,e₃⟩ := chalk_coeff hE a b
  obtain ⟨d₀,d₁,d₂,d₃⟩ := chalk_coeff hD a b
  have h : taylor a (4:(Polynomial K))=4 := by
    simp only [show (4:(Polynomial K))=C ((4:ℕ):K) by rw [map_natCast];rfl,taylor_C]
  simp only [chalkTest,tilePair,e₀,e₁,e₂,e₃,d₀,d₁,d₂,d₃,pow_two,taylor_mul,map_sub,h]
  ring

end
end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def chalkCost (u:ℕ) := [0,0,4,18,40,64,90].getD u 0

private theorem chalk_table (s b : Bool) :
    ∀u : Fin 7, ∀w : Fin 4, ∀p : Fin 2,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val≤w.val+p.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    let a := u.val-w.val
    chalkCost u ≤ floorDisc 3 w (cordV s w)*6+u.val*p.val*2+
      chalkRate w a*7+14*t := by
  cases s <;> cases b <;> decide +kernel

theorem chalk_bound (hu : u≤6) (hw : w≤3)
    (hp : p≤1) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : s=true → t=0 → u≤w+p) :
    chalkCost u ≤ floorDisc 3 w (cordV s w)*6+u*p*2+
      chalkRate w (u-w)*7+14*t := by
  have h (b : Bool) := chalk_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ => hv a rfl)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def chalkCharge (Q R A : (Polynomial K)[X]) («Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^6*(resultant R A 1 6)^2*«Z»^7


end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
end
section
variable {K : Type} [Field K] {E D R Q A L : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def chalkBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,chalkCost (μ i))+44*(6*N) ≤ 90*N+44*H


end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
private theorem fee_chalk (u : ℕ) (hu : u≤6) :
    fee 6 734 225 11955 393 u ≤ 362307333375 * Tensor.chalkCost u + 27391978150641 := by
  interval_cases u <;> decide +kernel

theorem rich_chalk {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 734 225 11955 393 0 0)
    (hr : Tensor.chalkBill I μ H 132162) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_chalk (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight at h
  norm_num [size] at h
  unfold Tensor.chalkBill at hr
  omega

end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
end
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
def amber {R:Type} [CommRing R] (a b c d e p q r:R) :=
  (8*c*e-3*d*d)*(q*q*r)+
  (2*c*d-12*b*e)*(q*q*q+p*q*r)+
  (7*b*d+32*a*e-4*c*c)*(p*q*q)+
  (16*a*e-b*d)*(p*p*r)+
  (4*b*c-24*a*d)*(p*p*q)+
  (8*a*c-3*b*b)*(p*p*p)

def amberTest (Q E D:(Polynomial K)[X]) :=
  amber (Q.coeff 0) (Q.coeff 1) (Q.coeff 2) (Q.coeff 3) (Q.coeff 4)
    (tilePair E D 1 2) (tilePair E D 0 2) (tilePair E D 0 1)




end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
end
section
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
def amberPrice (f:ℕ→ℕ→ℕ) (a b c d e p q r:ℕ) :=
  (f (f (f (f (f ((f (c+e) (d+d))+((q+q)+r)) ((f (c+d) (b+e))+(f ((q+q)+q) ((p+q)+r)))) ((f (f (b+d) (a+e)) (c+c))+((p+q)+q))) ((f (a+e) (b+d))+((p+p)+r))) ((f (b+c) (a+d))+((p+p)+q))) ((f (a+c) (b+b))+((p+p)+p)))


def amberSide (w t i:ℕ) := max (w-i) (if i<t then 1 else 0)

def amberRate (w t v:ℕ) := amberPrice min (amberSide w t 0) (amberSide w t 1)
  (amberSide w t 2) (amberSide w t 3) (amberSide w t 4) ((v-1)+(v-2))
  (v+(v-2)) (v+(v-1))


end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
end
end
end Aster71.Plane.Cramer.Tensor
end
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
def amberCost (u:ℕ) := [0,0,8,22,48,74,108].getD u 0



end Aster71.Plane.Cramer.Tensor
end
