import ProximityPrize.SubmissionLower.Elim18
import ProximityPrize.SubmissionLower.Arc027
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace aaa.Plane
open Gauge Polynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {v:abn Φ}{μ:ℚ}{f:Polynomial Φ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{u:Fin 4→E}
local notation "ι" => algebraMap E Φ
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
/-- Two identities for the eliminant allow the same estimate in either affine chart. -/
private theorem f2j{a b c d U V P Q x y W:Φ}{s:ℚ}
  (ha:aMy v a 0)(hb:aMy v b 0)(hc:aMy v c 0)(hd:aMy v d 0)
  (hU:aMy v U 0)(hV:aMy v V 0)(hP:aMy v P 0)(hQ:aMy v Q 0)
  (hx:x≠0)(hy:y≠0)(hxy:v.val y=v.val x)
  (hm:y*(c*x+d)=a*x+b)
  (hF:aMy v (U*x+V) s)(hG:aMy v (P*y+Q) s)
  (hw:W=P*(b*U-a*V)+Q*(d*U-c*V))(hn:W≠0)(hv:v.val W=0):
  s≤ min (v.val x) 0:=by
 let r:=min (v.val x) 0
 have hxr:aMy v x r:=(aMy.self _ _).mono (min_le_left _ _)
 have hyr:aMy v y r:=fun _=>hxy.symm ▸ min_le_left _ _
 have hlin {e g:Φ} (he:aMy v e 0) (hg:aMy v g 0):aMy v (e*x+g) r:=
  ((he.mul hxr).mono (zero_add r).ge).add (hg.mono (min_le_right _ _))
 have hlin' {e g:Φ} (he:aMy v e 0) (hg:aMy v g 0):aMy v (e*P+g*Q) 0:=by
  simpa only[zero_add] using (he.mul hP).add (hg.mul hQ)
 rcases le_total 0 (v.val x) with h | h
 · have he:W=U*(c*x+d)*(P*y+Q)-(a*P+c*Q)*(U*x+V):=by
    rw[hw]
    linear_combination -U*P*hm
   have hW:aMy v W (r+s):=by
    rw[he]
    apply aMy.sub
    · simpa only[zero_add] using (hU.mul (hlin hc hd)).mul hG
    exact((hlin' ha hc).mul hF).mono (add_le_add_left (min_le_right _ _) _)
   have ht:=hW hn
   rw[hv,show r=0 from min_eq_right h,zero_add] at ht
   rwa[min_eq_right h]
 have he:W*x*y=(b*P+d*Q)*y*(U*x+V)-V*(a*x+b)*(P*y+Q):=by
  rw[hw]
  linear_combination -V*Q*hm
 have hW:aMy v (W*x*y) (r+s):=by
  rw[he]
  simpa only[zero_add] using
   (((hlin' hb hd).mul hyr).mul hF).sub ((hV.mul (hlin ha hb)).mul hG)
 have ht:=hW (mul_ne_zero (mul_ne_zero hn hx) hy)
 rw[v.times _ _ (mul_ne_zero hn hx) hy,v.times _ _ hn hx,hv,hxy,zero_add,
  show r=v.val x from min_eq_left h] at ht
 rw[min_eq_left h]
 exact le_of_add_le_add_left ht
/-- A label where the eliminant is nonzero cannot give positive lift. -/
theorem f2i
  (hv:Gauge.Local v φ.toRingHom u)(σ:E ≃+* E)(θ:Φ ≃+* Φ)
  (hθ:∀c:E,θ (ι c)=ι (σ c))(hs:∀x,v.val (θ x)=v.val x)
  («Z» : E) (hz : σ «Z» = «Z»^2130706433) (hμ : 0 < μ) (hmon : f.Monic)
  (A B:Polynomial E)(x:Φ)(hx:x≠0)
  (hf:∀i,f.coeff i=ι (A.coeff i)*x+ι (B.coeff i))
  (hi:∃i,f.coeff i=x)(a b c d:E)
  (hm:θ x*(ι c*x+ι d)=ι a*x+ι b)
  (hne : (f2e σ.toRingHom A B a b c d).eval «Z» ≠ 0) :
  Gauge.lift v μ (ι «Z») f ≤ 0 := by
 have hbase:min (v.val x) 0≤ score v 0 f:=by
  refine aMZ hmon.ne_zero fun i=> ?_
  rw[zero_mul,sub_zero,hf]
  exact(((hv.constant _).mul (aMy.self v x)).mono (by rw[zero_add];exact min_le_left _ _)).add
   ((hv.constant _).mono (min_le_right _ _))
 have hrep:f=A.map ι*C x+B.map ι:=by
  ext i
  rw[coeff_add,coeff_mul_C,coeff_map,coeff_map,hf]
 have heval : f.eval (ι «Z») = ι (A.eval «Z»)*x + ι (B.eval «Z») := by
  rw[hrep,eval_add,eval_mul,eval_C,eval_map_apply,eval_map_apply]
 let s := score v μ (taylor (ι «Z») f)
 have hF : aMy v (ι (A.eval «Z»)*x + ι (B.eval «Z»)) s := by
  have h := v.coeff μ (taylor (ι «Z») f) 0
  rw[taylor_coeff_zero,heval,Nat.cast_zero,mul_zero,sub_zero] at h
  exact h
 have hG : aMy v (ι (σ (A.eval «Z»))*θ x + ι (σ (B.eval «Z»))) s := by
  rw[←hθ,←hθ,←map_mul,←map_add]
  intro h
  rw[hs]
  exact hF ((map_ne_zero_iff _ θ.injective).mp h)
 have hmap (R : Polynomial E) : (R.map σ.toRingHom).eval («Z»^2130706433) = σ (R.eval «Z») := by
  rw [← show σ.toRingHom «Z» = «Z»^2130706433 from hz,eval_map_apply]
  rfl
 let W := (f2e σ.toRingHom A B a b c d).eval «Z»
 have hw:ι W =
   ι (σ (A.eval «Z»))*(ι b*ι (A.eval «Z»)-ι a*ι (B.eval «Z»)) +
   ι (σ (B.eval «Z»))*(ι d*ι (A.eval «Z»)-ι c*ι (B.eval «Z»)) := by
  simp only[W,f2h,hmap,map_add,map_mul,map_sub]
 have hbound:s≤ min (v.val x) 0:=
  f2j (hv.constant a) (hv.constant b) (hv.constant c) (hv.constant d)
   (hv.constant _) (hv.constant _) (hv.constant _) (hv.constant _) hx
   ((map_ne_zero_iff _ θ.injective).mpr hx) (hs x) hm hF hG hw
   ((map_ne_zero_iff _ (ι).injective).mpr hne) (hv.scalar hne)
 exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound.trans hbase)) hμ.le
end aaa.Plane
end
