import ProximityPrize.SubmissionLower.RevisedSky073
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedChoose -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
open Sheet
namespace Shared
section
open Forced
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
theorem prelarge(hg:GridData A f Γ)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+100*E ∧
   ∀z∈Δ,sample 0 (label z) (crown P)≠0∧sample (f z) (label z) (tip P)≠0:=by
 let Q:=crown P*tip P
 let Δ:=Γ.filter fun z=> ¬ sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=>sample (f z) (label z) Q=0
 have hs:Ω⊆Γ:=filter_subset ..
 have hsize:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 have ht:tip P≠0:=fun hz=>crown_ne hb (by rw[crown,hz,map_zero])
 have h₀:degreeOf 0 Q≤2:=by
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(degree0 _).trans (crown_fixed hu).le
  have h₁:=tip_exact hu hb
  omega
 have h₁:degreeOf 1 Q=0:=by
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(degree1 _).trans (crown_fixed hu).le
  rw[tip_low hv]
  omega
 have h₂:degreeOf 3 Q≤2*E:=by
  have hh:=crown_seed P
  have hn:degreeOf 3 (tip P)≤E:=(degreeOf_pderiv_le ..).trans
   ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans he))
  exact(degreeOf_mul_le ..).trans (by omega)
 have hc:=hg.values hs (mul_ne_zero (crown_ne hb) ht) h₁ h₀ h₂
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 refine⟨Δ,filter_subset ..,by clear * - hE hsize hc; omega,?_⟩
 intro z hz
 have ha:=(mem_filter.mp hz).2
 change sample (f z) (label z) (crown P*tip P)≠0 at ha
 rw[map_mul,sample_fixed (crown_fixed hu) (f z) 0] at ha
 exact⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
theorem keep(D:Standard P)(hg:GridData A f Γ)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hx:ht P-4*d₀≤305835):
  ∃Δ⊆Γ,Γ.card≤Δ.card+500*E ∧
   ∀z∈Δ,D.regular z∧sample (f z) (label z) (tip P)≠0:=by
 obtain⟨Λ,hΛ,hs,hg'⟩:=prelarge hg hu hv hb he hE
 let Δ:=Λ.filter fun z=>IsRelPrime D.Q (D.N (label z))
 have ht:Δ.card+(Λ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))).card=Λ.card:=
  card_filter_add_card_filter_not _
 have he':=(D.thin Λ).trans D.degQ
 refine⟨Δ,Subset.trans (filter_subset ..) hΛ,by omega,?_⟩
 intro z hz
 obtain⟨hz,hd⟩:=mem_filter.mp hz
 exact⟨⟨hd,(hg' z hz).1⟩,(hg' z hz).2⟩
theorem chosen(D:Standard P)(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:Solves f Γ P)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204896*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hx:cnt q 4≤Pressure.ht P-4*d₀)(hm:Frequent A f Γ q E):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),
   W.Q=D.Q∧W.N=D.N (label z)∧W.I₀≠0∧W.flow≠0∧sample (f z) (label z) (tip P)≠0:=by
 have hlim:Pressure.ht P-4*d₀≤305835:=by
  have ht₁:=cnt_le q 3
  have ht₂:=cnt_le q 4
  have ht₃:=cnt_le q 5
  unfold sites d₀ at *
  omega
 obtain⟨Δ,hΔ,hsize,hlarge⟩:=keep D hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE hlim
 obtain⟨i,h₄,hm⟩:=hm Δ hΔ hsize
 have hd:=(pow_dvd_pow _ h₄).trans (hh.vanish i)
 have hr:=Flank.ready hi hu.le hv hd
 obtain⟨z,hz,hmiss,hline⟩:=line_at P hu.le he (fun z hz=>hf z (hΔ hz)) i hr hm
 obtain⟨hcrown,htip⟩:=hlarge z hz
 obtain⟨W,hQ,hN⟩:=D.get_root hcrown
 have hflow:W.flow≠0:=fun h0=>htip (W.same hu.le hv.le hlim hd hr h0
  (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
 refine⟨z,hΔ hz,W,hQ,hN,?_,hflow,htip⟩
 intro h0
 have hn:sample 0 (label z) (erase P (negBias P))≠0:=by
  intro hn
  exact hflow (by rw[Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
end
/- QuartzSharedFinish -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
def EqualMoments(h:Input r g t B V F a w)(P:Panel):Prop:=
 ∀{z y:K} (hz:z∈t) (hy:y∈t) (hw:wedge B V F w P z y=0)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q),
   (Link.join h hs hw).form 0 0=0
end
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
/- QuartzSharedTangent -/
section
def tangent(u v:Poly):=
 J.b*(J.f^2*J.Y₀.R*(2*sample u (label z) (mixed P)) -
  J.g^2*J.W.R*(2*sample v (label y) (mixed P))) -
 J.drift u v*((J.W.R*J.up u)*J.Y₀.R+(J.Y₀.R*J.down v)*J.W.R)
def central(W:Root P (label z)):=
 2*W.Q*sample 0 (label z) (mixed P)-W.R*W.N^2
theorem central_eq(W:Root P (label z))(hu:jdeg P≤4)
  (hv:degreeOf 1 P≤1)(u:Poly):
  central W=2*W.Q*sample u (label z) (mixed P)-W.R*(W.adjust u)^2:=by
 unfold central Root.adjust
 linear_combination -W.Q*(W.mixed_eq hu hv u)
def other:=J.b*(J.f^2*J.Y₀.R*(central J.W)-J.g^2*J.W.R*(central J.Y₀))
theorem other_eq(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.W.Q*J.tangent u v=J.other:=by
 unfold other tangent
 rw[central_eq J.W hu hv u,central_eq J.Y₀ hu hv v,J.same]
 have he:=J.agree u v
 have h:=congrArg (fun t=>J.W.R*J.Y₀.R*(J.up u+J.down v)*t) he
 dsimp only[up,down] at h ⊢
 linear_combination h
theorem tangent_at(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.tangent 0 0=J.tangent u v:=by
 apply mul_left_cancel₀ J.W.q_ne
 rw[J.other_eq hu hv,J.other_eq hu hv]
def initial(u v:Poly):=
 6*J.b*(J.f^3*J.Y₀.R*sample u (label z) (slope P) -
  J.g^3*J.W.R*sample v (label y) (slope P)) -
 6*J.drift u v*J.g^2*J.W.R*sample v (label y) (mixed P)
theorem expanded(u v:Poly):
  J.b*(J.form u v+3*J.up u*J.tangent u v) =
   J.W.Q*(J.b*J.initial u v -
    J.drift u v^2*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v)):=by
 unfold form tangent blend initial
 rw[J.same]
 linear_combination (-6*J.b*J.g^2*J.W.R*sample v (label y) (mixed P) -
  J.drift u v*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v))*(J.agree u v)
end
/- QuartzSharedDen -/
section
structure Balance where
 Z₀:Poly
 T:Poly
 divisor:J.b*Z₀=J.W.R*J.Y₀.R
 first:J.W.Q*T=3*J.f*J.tangent 0 0
 second:∀u v,J.W.adjust u*T =
  J.initial u v-J.drift u v^2*Z₀*(J.up u+2*J.down v)
theorem balance(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:J.form 0 0=0)(hd:J.b∣J.W.R*J.Y₀.R):
  Nonempty J.Balance:=by
 obtain⟨Z₀,hz⟩:=hd
 have hc (u v:Poly):J.W.adjust u*(3*J.f*J.tangent 0 0) =
   J.W.Q*(J.initial u v-J.drift u v^2*Z₀*(J.up u+2*J.down v)):=by
  apply mul_left_cancel₀ J.bn
  have hv':=J.expanded u v
  rw[←J.offset hu hv,←J.tangent_at hu hv,h,hz] at hv'
  unfold up at *
  linear_combination hv'
 have hd:J.W.Q∣3*J.f*J.tangent 0 0:=by
  have he:=hc 0 0
  rw[Root.adjust,mul_zero,add_zero] at he
  exact(isRelPrime_iff_isCoprime.mp J.W.primitive).dvd_of_dvd_mul_left
   (he.symm ▸ dvd_mul_right _ _)
 obtain⟨T,ht⟩:=hd
 refine⟨⟨Z₀,T,hz.symm,ht.symm,?_⟩⟩
 intro u v
 apply mul_left_cancel₀ J.W.q_ne
 rw[mul_left_comm,←ht,hc]
theorem three_ne:(3:Poly)≠0:=by
 have hs:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
 exact Polynomial.C_ne_zero.mpr hs
theorem Balance.nonzero{J:Link P z y}(K₀:J.Balance)
  (hf:J.f≠0)(ht:J.tangent 0 0≠0):K₀.T≠0:=by
 have hh:=mul_ne_zero (mul_ne_zero three_ne hf) ht
 rw[←K₀.first] at hh
 exact right_ne_zero_of_mul hh
end
section
variable{J}(C₀:J.Balance){u:ℕ}
/- QuartzSharedRadius -/
section
def radius(W:Root P (label z)):=max W.Q.natDegree (W.N.natDegree-d₀)
theorem radius_le(W:Root P (label z)):
  W.R.natDegree+radius W≤ht P-4*d₀:=by
 have h₁:=W.degQ
 have h₂:=W.degN
 unfold radius
 omega
theorem radius_eq(W:Root P (label z)):
  W.N.natDegree≤d₀+radius W∧W.Q.natDegree≤radius W:=by
 unfold radius
 omega
theorem radius_right(h:J.Size a b)(hf:J.f≠0)(he:J.f.natDegree=a):
  J.Y₀.R.natDegree+radius J.W≤ht P-4*d₀:=by
 have h₁:=J.Y₀.degQ
 rw[J.same] at h₁
 unfold radius
 by_cases hn:J.W.N=0
 · rw[hn,Polynomial.natDegree_zero]
   omega
 have h₂:=(terms h).2.2.1
 rw[J.up_zero,Polynomial.natDegree_mul J.Y₀.r_ne (mul_ne_zero hf hn),
  Polynomial.natDegree_mul hf hn,he] at h₂
 omega
theorem tangent_deg(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.tangent 0 0).natDegree≤2*d₀+2*(ht P-4*d₀)+2*a+b-u:=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 obtain⟨h₁,h₃,_,_⟩:=terms h
 unfold tangent
 rw[J.drift_zero]
 apply deg_both
 · exact(deg_mul h.base.le (deg_both
    (deg_mul (deg_mul (deg_pow h.up 2) hv) (deg_mul h₂ (coeff_mixed hh (label z))))
    (deg_mul (deg_mul (deg_pow h.down 2) hu) (deg_mul h₂ (coeff_mixed hh (label y)))))).trans
     (by clear * - hh hs h₃; omega)
 · exact(deg_mul h.bias (deg_more (deg_mul h₁ hv) (deg_mul h₃ hu))).trans (by clear * - hh hs h₃; omega)
theorem initial_deg(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.initial 0 0).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b-u:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 unfold initial
 rw[J.drift_zero]
 apply deg_both
 · exact(deg_mul (deg_mul h₆ h.base.le) (deg_both
    (deg_mul (deg_mul (deg_pow h.up 3) hv) (coeff_slope hh (label z)))
    (deg_mul (deg_mul (deg_pow h.down 3) hu) (coeff_slope hh (label y))))).trans
     (by clear * - hh hs; omega)
 · exact(deg_mul (deg_mul (deg_mul (deg_mul h₆ h.bias) (deg_pow h.down 2)) hu)
    (coeff_mixed hh (label y))).trans (by clear * - hh hs; omega)
end
/- QuartzSharedBound -/
section
theorem Balance.alt(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.W.N*C₀.T).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b-u:=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 obtain⟨h₁,h₃,_,_⟩:=terms h
 have he:=C₀.second 0 0
 rw[Root.adjust,mul_zero,add_zero,J.drift_zero,mul_assoc] at he
 rw[he]
 apply deg_both (initial_deg h hh hs hr)
 by_cases hz:C₀.Z₀*(J.up 0+2*J.down 0)=0
 · rw[hz,mul_zero,Polynomial.natDegree_zero]
   omega
 have hd:(J.b*(C₀.Z₀*(J.up 0+2*J.down 0))).natDegree ≤
   (a+(d₀+(ht P-4*d₀)))+(ht P-4*d₀-u):=by
  rw[←mul_assoc,C₀.divisor,
   show(J.W.R*J.Y₀.R)*(J.up 0+2*J.down 0) =
    (J.W.R*J.up 0)*J.Y₀.R+2*((J.Y₀.R*J.down 0)*J.W.R) by ring]
  exact deg_more (deg_mul h₁ hv) ((deg_mul h₂ (deg_mul h₃ hu)).trans (by omega))
 rw[Polynomial.natDegree_mul J.bn hz,h.base] at hd
 exact(deg_mul (deg_pow h.bias 2) (le_refl _)).trans (by unfold d₀ at *;clear * - hh hs h₃ hd; omega)
theorem Balance.bound(h:J.Size a b)(hh:4*d₀≤ht P)
  (hf:J.f≠0)(he:J.f.natDegree=a)(hT:C₀.T≠0):
  C₀.T.natDegree+2*radius J.W≤2*d₀+2*(ht P-4*d₀)+3*a+b:=by
 have hs:=radius_right h hf he
 have hr:=radius_le J.W
 have h₃:(3:Poly).natDegree≤0:=by simp
 have h₁:=deg_mul (deg_mul h₃ h.up) (tangent_deg h hh hs hr)
 rw[←C₀.first,Polynomial.natDegree_mul J.W.q_ne hT] at h₁
 have h₂:=C₀.alt h hh hs hr
 unfold radius at *
 by_cases hn:J.W.N=0
 · rw[hn,Polynomial.natDegree_zero] at *
   clear * - he hs hr h₁; omega
 rw[Polynomial.natDegree_mul hn hT] at h₂
 clear * - he hs hr h₁ h₂; omega
end
end
section
variable(W:Root P (label z))
/- QuartzSharedBias -/
section
def cleared(Q:Panel):Poly:=
 ∑d∈Q.support,Polynomial.C (Q.coeff d)*(-W.N)^(d 0)*Polynomial.X^(d 2)*
  Polynomial.C (label z)^(d 3)*W.Q^(4-d 0)
theorem clear_factor{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  sample 0 (label z) (erase P Q)=W.R^4*cleared W Q:=by
 unfold erase Map2.lift cleared
 rw[map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have hh:sample 0 (label z) (stem P)=W.R*(-W.N):=by
  rw[stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 rw[erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.lead,
  mul_pow,mul_pow,show W.R^4=W.R^(d 0)*W.R^(4-d 0) by rw[←pow_add,Nat.add_sub_of_le hx]]
 simp only[sample,insert_C,insert_X,insert_Z]
 ring
theorem clear_degree{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  (cleared W Q).natDegree≤ht Q+4*radius W:=by
 unfold cleared
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have he:=height_index hd
 rw[grade,hz,add_zero] at he
 have hN:=(radius_eq W).1
 have hQ:=(radius_eq W).2
 have hn:(-W.N).natDegree≤d₀+radius W:=by rwa[Polynomial.natDegree_neg]
 have h:=deg_mul (deg_mul (deg_mul
  ((Polynomial.natDegree_C_mul_le (Q.coeff d) _).trans (deg_pow hn (d 0)))
  (Polynomial.natDegree_X_pow (R:=L) (d 2)).le)
  (deg_pow (Polynomial.natDegree_C (label z)).le (d 3))) (deg_pow hQ (4-d 0))
 refine h.trans ?_
 rw[Nat.mul_add,Nat.mul_zero,add_zero,Nat.mul_comm (d 0) d₀]
 have hi:d 0*radius W+(4-d 0)*radius W=4*radius W:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hx]
 omega
def force:=W.I₀*W.velocity-6*cleared W (negBias P)
theorem force_eq(hu:jdeg P≤4)(hv:degreeOf 1 P≤1):
  W.flow=W.R^4*force W:=by
 rw[Root.flow,clear_factor W ((bias_degree Dp P).trans ((degree0 _).trans hu))
  (bias_low hv),force]
 ring
end
/- QuartzSharedForce -/
section
theorem force_degree(hu:jdeg P=4)(hv:degreeOf 1 P≤1):
  (force W).natDegree≤4*d₀+(ht P-4*d₀)+4*radius W:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hN:=(radius_eq W).1
 have hQ:=(radius_eq W).2
 have hR:=radius_le W
 have hh:=quartic_ht hu
 have hI:W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*radius W:=by
  unfold Root.I₀
  apply deg_more
  · exact deg_both
     ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label z))).trans (by omega))
     ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label z))).trans (by omega))
  · exact(deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
 have hV:W.velocity.natDegree≤d₀+2*radius W:=by
  unfold Root.velocity
  apply deg_both
  · exact(deg_mul hN ((Polynomial.natDegree_derivative_le W.Q).trans
     ((Nat.sub_le ..).trans hQ))).trans (by omega)
  · exact(deg_mul hQ ((Polynomial.natDegree_derivative_le W.N).trans
     ((Nat.sub_le ..).trans hN))).trans (by omega)
 have hb:=clear_degree W ((bias_degree Dp P).trans ((degree0 _).trans hu.le)) (bias_low hv)
 have hx:=neg_weight P (by omega)
 exact deg_both ((deg_mul hI hV).trans (by omega)) ((deg_mul h₆ hb).trans (by omega))
theorem fourth_order{f:Poly}(hf:f≠0)(s:L):
  (f^4).rootMultiplicity s=4*f.rootMultiplicity s:=by
 rw[show f^4=(f*f)*(f*f) by ring]
 have hh:=mul_ne_zero hf hf
 rw[Polynomial.rootMultiplicity_mul (mul_ne_zero hh hh),
  Polynomial.rootMultiplicity_mul hh]
 omega
theorem force_good(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  {A:Frame}{n:ℕ}(hg:W.Good A)(ht:xVar^n∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^n∣force W:=by
 by_cases hn:force W=0
 · rw[hn];exact dvd_zero _
 have hd:=W.flow_good A hu hv hg ht (Polynomial.pow_rootMultiplicity_dvd W.R A.α)
 have hs:=mul_ne_zero (pow_ne_zero 4 W.r_ne) hn
 rw[force_eq W hu hv,←Polynomial.le_rootMultiplicity_iff hs,
  Polynomial.rootMultiplicity_mul hs,fourth_order W.r_ne] at hd
 rw[←Polynomial.le_rootMultiplicity_iff hn]
 omega
end
end
section
variable{J}(C₀:J.Balance){u:ℕ}
section
variable{A:Frame}{n s r m:ℕ}
/- QuartzSharedOrder -/
section
theorem Balance.good(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hg:J.W.Good A)
  (hq:xVar^(n+1+1)∣A.shift P)(ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)(hs:s≤r+1)
  (hm:m≤r+n)(hm':m≤1+(s+r)):
  knot A^m∣C₀.T:=by
 obtain⟨h₁,h₂,_,_⟩:=local_terms hat hb hu hv ht hr hr' hs
 have h₆ (z:K):knot A^n∣sample (near A z) (label z) (mixed P):=
  A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
 have hc:IsCoprime (knot A) J.W.Q:=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>J.W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd))
 apply hc.pow_left.dvd_of_dvd_mul_left
 rw[C₀.first,J.tangent_at hu hv (near A z) (near A y),tangent]
 apply dvd_mul_of_dvd_right
 apply dvd_sub
 · refine(pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
   · exact product (dvd_mul_of_dvd_right hr' _) (dvd_mul_of_dvd_right (h₆ z) _)
   · exact product (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (h₆ y) _)
 · exact(pow_dvd_pow _ hm').trans (product (by rw[pow_one];exact hat)
    (dvd_add (product h₁ hr') (product h₂ hr)))
theorem back(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hf:IsCoprime (knot A) J.f)(hg:¬J.W.Good A):¬J.Y₀.Good A:=by
 intro hy
 have hs:knot A∣J.down (near A y):=
  dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hy) _
 have ht:knot A∣J.up (near A z)-J.down (near A y):=by
  apply hb.dvd_of_dvd_mul_left
  rw[J.agree]
  exact dvd_mul_of_dvd_right hat _
 exact hg (Polynomial.dvd_iff_isRoot.mp (hf.dvd_of_dvd_mul_left ((dvd_sub_left hs).mp ht)))
theorem Balance.bad(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hv:degreeOf 1 P≤1)(hg:¬J.W.Good A)
  (hq:xVar^(n+1+1)∣A.shift P)
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)
  (hm:m≤r+(n+1))(hm':m≤2+(r+r)):
  knot A^m∣C₀.T:=by
 have h₅ (z:K):knot A^(n+1)∣sample (near A z) (label z) (slope P):=
  A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
 have h₆ (z:K):knot A^n∣sample (near A z) (label z) (mixed P):=
  A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
 have hc:IsCoprime (knot A) (J.W.adjust (near A z)):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>hg (Polynomial.dvd_iff_isRoot.mp hd))
 have hZ:knot A^(r+r)∣C₀.Z₀:=by
  apply hb.pow_left.dvd_of_dvd_mul_left
  rw[C₀.divisor]
  exact product hr hr'
 apply hc.pow_left.dvd_of_dvd_mul_left
 rw[C₀.second _ (near A y),initial]
 apply dvd_sub
 · refine(pow_dvd_pow _ hm).trans (dvd_sub ?_ ?_)
   · exact dvd_mul_of_dvd_right (dvd_sub
      (product (dvd_mul_of_dvd_right hr' _) (h₅ z))
      (product (dvd_mul_of_dvd_right hr _) (h₅ y))) _
   · rw[show r+(n+1)=1+r+n by omega]
     have hd:knot A^1∣6*J.drift (near A z) (near A y)*J.g^2:=by
      rw[pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hat _) _
     exact product (product hd hr) (h₆ y)
 · exact(pow_dvd_pow _ hm').trans
    (dvd_mul_of_dvd_left (product (pow_dvd_pow_of_dvd hat 2) hZ) _)
end
/- QuartzSharedJoint -/
section
def Balance.joint:=C₀.T^2*force J.W
theorem Balance.joint_bound(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hf:IsCoprime (knot A) J.f)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^(n+1+1)∣A.shift P)(ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)
  (hs:s≤r+1)(hn:n≤1+s)
  (hm:m≤(r+n)*2+(n+1+1))(hm':m≤(s+(n+1))*2):
  knot A^m∣C₀.joint:=by
 by_cases hg:J.W.Good A
 · have hd:=C₀.good hat hb hu hv hg hq ht hr hr' hs le_rfl (by omega:r+n≤1+(s+r))
   exact(pow_dvd_pow _ hm).trans (product
    (by rw[pow_mul];exact pow_dvd_pow_of_dvd hd _) (force_good J.W hu hv hg hq))
 · have hy:=back hat hb hf hg
   have hd:=C₀.bad hat hb hv hg hq (J.W.irregular A hu hv ht hg) (J.Y₀.irregular A hu hv ht hy)
    le_rfl (by omega:s+(n+1)≤2+(s+s))
   refine(pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_left ?_ _)
   rw[pow_mul]
   exact pow_dvd_pow_of_dvd hd _
def mass(n:ℕ):=(if 2≤n then 2 else 0)+(if 3≤n then 3 else 0)+
  (if 4≤n then 3 else 0)+(if 5≤n then 4 else 0)
theorem mass_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,mass (q i)=2*(univ.filter fun i=>2≤q i).card +
   3*(univ.filter fun i=>3≤q i).card+3*(univ.filter fun i=>4≤q i).card +
   4*(univ.filter fun i=>5≤q i).card:=by
 simp only[mass,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,
  mul_comm 2,mul_comm 3,mul_comm 4]
theorem Balance.joint_point(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hf:IsCoprime (knot A) J.f)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^n∣A.shift P):knot A^mass n∣C₀.joint:=by
 have h₀ (h₄:4≤n):=(pow_dvd_pow _ h₄).trans hq
 have h₁ (h₄:4≤n):knot A^1∣J.W.R:=by
  rw[pow_one];exact J.W.trace₄ A hu hv (h₀ h₄)
 have h₂ (h₄:4≤n):knot A^1∣J.Y₀.R:=by
  rw[pow_one];exact J.Y₀.trace₄ A hu hv (h₀ h₄)
 by_cases h₅:5≤n
 · have he:mass n=12:=by unfold mass;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₅).trans hq
   rw[he]
   exact C₀.joint_bound (n:=3) hat hb hf hu hv ht (A.tip_dvd₅ hv ht)
    (h₁ (by omega)) (h₂ (by omega)) Dp Dp Dp Dp
 by_cases h₄:4≤n
 · have he:mass n=8:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact C₀.joint_bound (n:=2) hat hb hf hu hv (h₀ h₄)
    (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans (h₀ h₄)))
    (h₁ h₄) (h₂ h₄) Dp Dp Dp Dp
 have h₃ (d:Poly):knot A^0∣d:=by rw[pow_zero];exact one_dvd _
 by_cases h₃':3≤n
 · have he:mass n=5:=by unfold mass;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₃').trans hq
   rw[he]
   exact C₀.joint_bound (n:=1) hat hb hf hu hv ht
    (A.tip_dvd₃ hv ht) (h₃ _) (h₃ _) Dp Dp Dp Dp
 by_cases h₂':2≤n
 · have he:mass n=2:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact C₀.joint_bound (n:=0) (s:=0) hat hb hf hu hv ((pow_dvd_pow _ h₂').trans hq)
    (by rw[pow_zero];exact one_dvd _) (h₃ _) (h₃ _)
    Dp Dp Dp Dp
 · have he:mass n=0:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact h₃ _
end
end
/- QuartzSharedLimit -/
section
include C₀ in
theorem Balance.limit{A:I→Frame}{q:I→ℕ}(hh:Exact A P q)
  (ha:Function.Injective fun i=>(A i).α)(hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (h:J.Size a b)(hat:∀i,J.At (A i))(hb:∀i,IsCoprime (knot (A i)) J.b)
  (hf:∀i,IsCoprime (knot (A i)) J.f)(hfn:J.f≠0)(he:J.f.natDegree=a)
  (hn:J.tangent 0 0≠0)(hw:J.W.flow≠0):
  2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5≤8*d₀+5*(ht P-4*d₀)+6*a+2*b:=by
 have hT:=C₀.nonzero hfn hn
 rw[force_eq J.W hu.le hv] at hw
 have hJ:C₀.joint≠0:=mul_ne_zero (pow_ne_zero _ hT) (right_ne_zero_of_mul hw)
 unfold cnt
 rw[←mass_sum]
 refine(divisibility_bound ha hJ _ (fun i=>
  C₀.joint_point (hat i) (hb i) (hf i) hu.le hv (hh.vanish i))).trans ?_
 have ht':=C₀.bound h (quartic_ht hu) hfn he hT
 exact(deg_mul (deg_pow (le_refl _) 2) (force_degree J.W hu hv)).trans (by omega)
end
end
end Link
end Shared
end Axis
section
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable(d:Stage)
/- QuartzSharedExtra -/
section
def Extra:Prop:=d.F+d.v≤area (d.B-4) (d.w-1) (d.m-1)
def offset (q : I → ℕ) := cnt q 3-(sites-cnt q 2)
theorem extra_at(hm:d.Match)(he:d.Extra){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0)+(if i=4 then d.p₄ else 0)+d.v ≤
  area (d.B-4) (d.w-1) (need i d.m d.u d.l-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0) +
   (if 2≤ i then d.v else 0):=by
 by_cases h:2≤ i
 · rw[if_pos h];exact Nat.add_le_add_right (d.sub_at hm hi) _
 have hx:d.F+d.v≤area (d.B-4) (d.w-1) (d.m-i):=
  he.trans (Plan.area_mono (by omega))
 have hn:need i d.m d.u d.l=d.m:=by simp[need,alt,show i≠4 by omega,show ¬ 5≤ i by omega]
 rw[hn]
 split_ifs<;>omega
theorem extra_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=sites)(hm:d.Match)(he:d.Extra)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  sites*d.F+(univ.filter fun i=>5≤q i).card*d.p +
   (univ.filter fun i=>q i=4).card*d.p₄+sites*d.v ≤
   (∑i,area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y+(univ.filter fun i=>2≤q i).card*d.v:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.extra_at hm he (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem extra_small(hm:d.Match)(he:d.Extra){q:I→ℕ}(hq:∀i,q i≤5):
  d.subFees (cnt q 5) (quartic q)≤(d.scheme q).subFee q+offset q*d.v+cnt q 4*d.y:=by
 have hx:d.subFees (cnt q 5) (quartic q)+sites*d.v ≤
   (d.scheme q).subFee q+cnt q 3*d.v+cnt q 4*d.y+cnt q 2*d.v:=by
  simp only[subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
  exact d.extra_generic (by rw[IRSProfile.card_index]) hm he hq
 have h₀:cnt q 3+cnt q 2≤offset q+sites:=by have:=cnt_le q 2;unfold offset;omega
 have h₁:=Nat.mul_le_mul_right d.v h₀
 rw[add_mul,add_mul] at h₁
 omega
theorem extra_interior(hs:d.Safe)(hm:d.Match)(he:d.Extra)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.Budget r a (offset q) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).fullFee+a*d.upper)+(d.s+d.B)*(quartic q*d.miss) +
   r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*((d.scheme q).subFee q+a*d.lower)+quartic q*d.saved:=by
 have hc:=layers_cut hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=layer_floor d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.extra_small hm he hq
 rw[d.full hm]
 unfold Budget at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
end
/- QuartzSharedCoupon -/
section
theorem extra_budget(hs:d.Safe)(hm:d.Match)(hex:d.Extra){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (Miss.fee q d.B d.w (d.s*E) d.l E):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).fullFee+Congruence.fee d.k d.w (d.s*E+d.B) a +
  Miss.fee q d.B d.w (d.s*E) d.l E <
  d.s*E*layers d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
  Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.fee_eq hm,d.rebate_eq hm,Miss.fee,Fibre.charge,hm.rank,hm.saved]
 have hg:=Fibre.card d.B d.w 0 1 d.l
 rw[hm.rank,hm.saved,one_mul,zero_add,mul_one] at hg
 have hcost:quartic q*d.saved≤d.B*(quartic q*d.miss):=by
  rw[mul_left_comm d.B]
  exact Nat.mul_le_mul_left _ (by omega)
 exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE) hcost
  (d.extra_interior hs hm hex hq hc.1 hh hc.2.1) (d.extra_interior hs hm hex hq hc.1 hh hc.2.2)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem extra_price(hs:d.Safe)(hm:d.Match)(hex:d.Extra)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hq:∀i,q i≤5)(hk:cnt q 5≤d.hi)(hx:ht P≤900000)
  (hfour:cnt q 4≤d.fourthCap)
  (hc:d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q)
   (ht P-4*d₀) (d.altitude q a)):Γ.card≤391972*E:=by
 obtain⟨Δ,hΔ,hcost,hl,hr⟩:=d.retain hprofile hi hu.le hv he hz hk hfour
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hd:=d.extra_budget hs hm hex hq ha hE (show degreeOf 3 P≤E by omega) (quartic_ht hu) hc
 have ht:=reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end
/- QuartzSharedSchedule -/
section
def motionJoint:Stage:=⟨⟨85,23,62,76,255,25,0,262144,1788,85696,1633,74612,34084,126964,30705,1127,1104,114103⟩,2,50,150,2495,2231,49,30600,24863,576⟩
theorem motionJoint_safe:motionJoint.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionJoint_match:motionJoint.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionJoint_extra:motionJoint.Extra:=by unfold Extra;decide+kernel
theorem joint_count{x m v n j a b:ℕ}(hb:a+953≤b)
  (hm:m≤ sites)(hn:n≤ sites)(hj:j≤n)(hx:n+b≤x)
  (hi:2*v+3*m+3*n+4*j≤8*d₀+5*x+6*a+2*b):
  2*sites+3*(m-(sites-v))+3*n+4*j≤8*d₀+5*x+6*a+2*b:=by
 unfold sites d₀ at *
 clear * - hb hn hj hx hi; omega
theorem motionJoint_valid{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+953≤b)(hb':b≤a+5547)
  (hm:m≤ sites)(hn:n≤ sites)(hj:j≤n)(ht:t+j=n)(hx:n+b≤x)
  (ho:d₀+3*x<sites+j+n+n)
  (hi:2*sites+3*m+3*n+4*j≤8*d₀+5*x+6*a+2*b)
  (hh:motionJoint.m*target+motionJoint.u*j+motionJoint.l*t+motionJoint.k*a ≤
   h+motionJoint.u*motionJoint.μ+motionJoint.l*motionJoint.ν):
  motionJoint.Accounts a m n j t x h:=by
 simp only[Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionJoint] at *
 have h₁:131071*85+x≤h+131071+131071:=by linarith
 by_cases hc:131071*85+x≤h
 · rw[Nat.sub_eq_zero_of_le hc,Nat.zero_sub]
   exact⟨h₁,by linarith,by linarith⟩
 have hd:(131071*85+x-h)+h=131071*85+x:=Nat.sub_add_cancel (le_of_not_ge hc)
 by_cases he:131071*85+x-h≤131071
 · rw[Nat.sub_eq_zero_of_le he]
   exact⟨h₁,by linarith,by linarith⟩
 have hf:(131071*85+x-h-131071)+131071=131071*85+x-h:=
  Nat.sub_add_cancel (le_of_not_ge he)
 exact⟨h₁,by linarith,by linarith⟩
end
end Stage
end Miss
end
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzSharedRank -/
section
variable{f:Decoders}
open Miss.Stage
theorem joint_price(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact (frame r B V F w) P q)(hp:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (ht:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4+B.natDegree≤Pressure.ht P-4*d₀)
  (hr:2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hm:=Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
 have hj:cnt q 5≤cnt q 4:=by have:=Miss.count_four q;omega
 have hs:=joint_count (show a+953≤B.natDegree by have:=h.lower;omega) (cnt_le q 3) (cnt_le q 4) hj hn hr
 have hm':offset q≤ sites:=(Nat.sub_le ..).trans (cnt_le q 3)
 have ht':=lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
  (Nat.add_le_add_right (cnt_le q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
 exact motionJoint.extra_price motionJoint_safe motionJoint_match motionJoint_extra h ho hΓ hg hi hu hv hh hp he hE
  hq (cnt_le q 5) hm (cnt_le q 4) (motionJoint_valid ha (show a+953≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) hm' (cnt_le q 4) hj
   (Miss.count_four q) hn ht' hs (motionJoint.lower_bound q a))
theorem tangent_zero(h:Input r g t B V F a w)
  (hh:Exact (frame r B V F w) P q)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (hc:¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q)
  (hf:U.flow≠0)(hm:EqualMoments h P)(hd:Sheet.lift B∣U.R*T.R):
  (Link.join h hs hw).tangent 0 0=0:=by
 obtain⟨C₀⟩:=(Link.join h hs hw).balance hu.le hv (hm hz hy hw U T hs) hd
 have hf':Sheet.lift (F y)≠0:=by
  intro hs
  have he:=lift_clean (h.safe y hy) 0
  rw[hs,Polynomial.eval_zero] at he
  exact he rfl
 have he:(Sheet.lift (F y)).natDegree=a:=by rw[lift_degree,h.height y hy]
 by_contra hn
 refine hc (C₀.limit hh hg.injective hu hv (Link.join_size h hs hw hz hy)
  (Link.at_join h hs hw) (Link.base_at h hs hw) ?_ hf' he hn hf)
 intro i
 exact(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  (fun hd=>lift_clean (h.safe y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
end
/- QuartzSharedAvoid -/
section
theorem no_common_root{Q R:Poly}(hh:∀x:L,Q.eval x=0→R.eval x≠0):
  IsCoprime Q R:=by
 rw[←isRelPrime_iff_isCoprime]
 intro d hd hd'
 rw[Polynomial.isUnit_iff_degree_eq_zero]
 by_contra he
 obtain⟨x,hx⟩:=IsAlgClosed.exists_root d he
 have h:Polynomial.X-Polynomial.C x∣d:=Polynomial.dvd_iff_isRoot.mpr hx
 exact hh x (Polynomial.dvd_iff_isRoot.mp (h.trans hd))
  (Polynomial.dvd_iff_isRoot.mp (h.trans hd'))
theorem regular_at{Q R:Poly}(hc:IsCoprime Q R){x:L}(hx:Q.eval x=0):
  R.eval x≠0:=by
 intro h
 exact Polynomial.not_isUnit_X_sub_C _
  (hc.isRelPrime (Polynomial.dvd_iff_isRoot.mpr hx) (Polynomial.dvd_iff_isRoot.mpr h))
theorem few{Q:Poly}{R:K→ Poly}(Γ:Finset K)(hn:Q≠0)
  (hc:IsCoprime Q (R z))
  (hd:∀x:L, ∃f:Poly,f.natDegree≤2∧ ∀y,f.eval (label y)=(R y).eval x):
  (Γ.filter fun y=> ¬IsCoprime Q (R y)).card≤2*Q.natDegree:=by
 let S:=Q.roots.toFinset
 let T:=fun x:L=>Γ.filter fun y=>(R y).eval x=0
 have he:(Γ.filter fun y=> ¬IsCoprime Q (R y))⊆S.biUnion T:=by
  intro y hy
  obtain⟨hy,hb⟩:=mem_filter.mp hy
  by_contra h
  apply hb
  apply no_common_root
  intro x hx ht
  exact h (mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr
   ((Polynomial.mem_roots hn).mpr hx),mem_filter.mpr ⟨hy,ht⟩⟩)
 have hl (x:L) (hx:x∈S):(T x).card≤2:=by
  obtain⟨f,hf,hh⟩:=hd x
  have hn':f≠0:=by
   intro h
   apply regular_at hc ((Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
   rw[←hh,h,Polynomial.eval_zero]
  refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn'
   label.injective.injOn ?_).trans hf
  intro y hy
  rw[hh];exact(mem_filter.mp hy).2
 have hS:S.card≤Q.natDegree:=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
 exact((card_le_card he).trans card_biUnion_le).trans
  ((sum_le_sum hl).trans (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
def line(f:K→ Poly)(x:L):Poly:=
 Polynomial.C ((f 0).eval x)+Polynomial.X*Polynomial.C ((f 1-f 0).eval x)
theorem line_at(f:K→ Poly)(hf:∀y,f y=f 0+Polynomial.C (label y)*(f 1-f 0))
  (x:L)(y:K):(line f x).eval (label y)=(f y).eval x:=by
 conv_rhs=>rw[hf y]
 rw[line,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
  Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
theorem line_deg(f:K→ Poly)(x:L):(line f x).natDegree≤1:=by
 exact Link.deg_more (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
end
/- QuartzSharedTriangle -/
section
def trinomial(u v:Poly):=u^2+u*v+v^2
def triangle(D:Standard P)(F:Decoders)(z y:K):=
 trinomial (Sheet.lift (F y)*D.N (label z)) (Sheet.lift (F z)*D.N (label y))
theorem degree_two(D:Standard P)(h:Input r g t B V F a w)(z:K)(x:L):
  ∃f:Poly,f.natDegree≤2∧ ∀y,f.eval (label y)=(triangle D F z y).eval x:=by
 let U:=fun y=>Sheet.lift (F y)*D.N (label z)
 let W:=fun y=>Sheet.lift (F z)*D.N (label y)
 have hu (y:K):U y=U 0+Polynomial.C (label y)*(U 1-U 0):=by
  unfold U
  conv_lhs=>rw[h.affine y,map_add,map_mul,lift_C,map_sub]
  change (Sheet.lift (F 0)+Polynomial.C (label y)*_)*_=_
  ring
 have hw (y:K):W y=W 0+Polynomial.C (label y)*(W 1-W 0):=by
  unfold W
  conv_lhs=>rw[D.affine]
  rw[show label (0:K)=0 from map_zero _,show label (1:K)=1 from map_one _]
  ring
 refine⟨trinomial (line U x) (line W x),?_,?_⟩
 · exact Link.deg_more (Link.deg_more (Link.deg_pow (line_deg U x) 2)
    (Link.deg_mul (line_deg U x) (line_deg W x))) (Link.deg_pow (line_deg W x) 2)
 · intro y
   change _=(trinomial (U y) (W y)).eval x
   simp only[trinomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    line_at _ hu,line_at _ hw]
theorem triangle_few(D:Standard P)(h:Input r g t B V F a w)
  (hz:z∈t)(hQ:Sheet.lift B∣D.Q)(hc:IsRelPrime D.Q (D.N (label z)))
  (Γ:Finset K):
  (Γ.filter fun y=> ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card ≤
  2*B.natDegree:=by
 have hd:IsCoprime (Sheet.lift B) (D.N (label z)):=
  (isRelPrime_iff_isCoprime.mp hc).of_isCoprime_of_dvd_left hQ
 have hh:=((h.clean z hz).map Sheet.lift).mul_right hd
 have h₃:IsUnit (3:Poly):=by
  have hs:(3:L)≠0:=by
   change ((3:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 rw[←lift_degree B]
 refine few (z:=z) Γ ((map_ne_zero_iff _ lift_inj).mpr h.nonzero) ?_
  (degree_two D h z)
 rw[triangle,show ∀u,trinomial u u=3*u^2 by intro u;unfold trinomial;ring]
 exact((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hh.pow_right
end
/- QuartzSharedFactor -/
section
namespace Link
variable{U:Root P (label z)}{T:Root P (label y)}
theorem prime_join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y):
  IsCoprime (join h hs hw).b (join h hs hw).d:=by
 dsimp only[join]
 convert (datum_pair h hne).neg_right using 1
 ring
theorem root_divides(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y):
  Sheet.lift B∣U.Q:=by
 have hc:=prime_join h hs hw hne
 apply hc.dvd_of_dvd_mul_right
 change (join h hs hw).b∣(join h hs hw).W.Q*(join h hs hw).d
 rw[←gluing]
 exact dvd_mul_right _ _
theorem factors{J:Link P z y}(hd:IsCoprime J.b J.d)
  (ht:IsCoprime J.b (trinomial (J.up 0) (J.down 0)))(hf:J.form 0 0=0):
  J.b∣J.W.R*J.Y₀.R:=by
 have h₂:IsUnit (2:Poly):=by
  have hs:(2:L)≠0:=by
   change ((2:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (2:L)=2 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 have hb:J.b∣6*J.b:=dvd_mul_left _ _
 have hh:J.b∣2*J.drift 0 0*J.blend 0 0:=by
  have hl:J.b∣J.form 0 0:=by rw[hf];exact dvd_zero _
  unfold form at hl
  exact(dvd_add_right (dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hb _))).mp hl
 rw[J.drift_zero] at hh
 have hu:IsCoprime J.b 2:=(isCoprime_zero_left.mpr h₂).of_isCoprime_of_dvd_left (dvd_zero _)
 have hp:=(hu.mul_right hd).dvd_of_dvd_mul_left hh
 apply ht.dvd_of_dvd_mul_right
 rw[show J.W.R*J.Y₀.R*trinomial (J.up 0) (J.down 0)=J.blend 0 0 by
  unfold trinomial blend;ring]
 exact hp
theorem factors_join(D:Standard P)(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y)(hz:z∈t)(hy:y∈t)
  (hu:U.N=D.N (label z))(ht:T.N=D.N (label y))
  (hc:IsCoprime (Sheet.lift B) (triangle D F z y))(hm:EqualMoments h P):
  Sheet.lift B∣U.R*T.R:=by
 refine factors (prime_join h hs hw hne) ?_ (hm hz hy hw U T hs)
 rw[up_zero,down_zero]
 dsimp only[join]
 rw[hu,ht]
 exact hc
end Link
end
/- QuartzSharedSet -/
section
variable{f:Decoders}
def Paired(h:Input r g t B V F a w)(D:Standard P)(U:Root P (label z))
  (y:K):Prop:=
 y∈t∧z≠y∧ ∃(T:Root P (label y)) (_:T.N=D.N (label y)) (hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0),
  (Link.join h hs hw).form 0 0=0∧(Link.join h hs hw).tangent 0 0=0
theorem many(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hg:GridData (frame r B V F w) (raw f) Γ)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Exact (frame r B V F w) P q)(hx:ht P-4*d₀≤305835)
  (hc:¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0)(hm:EqualMoments h P)
  (D:Standard P)(hz:z∈Γ)(U:Root P (label z))
  (hQ:U.Q=D.Q)(hN:U.N=D.N (label z))(hf:U.flow≠0)
  (hl:391972*E<Γ.card):
  Sheet.lift B∣D.Q∧ ∃Δ⊆Γ,Γ.card≤Δ.card+501*E∧ ∀y∈Δ,Paired h D U y:=by
 obtain⟨Λ,hΛ,hL,hg'⟩:=keep D hg hu.le hv.le hb (by omega:degreeOf 3 P≤E) hE hx
 have hD:Sheet.lift B∣D.Q:=by
  obtain⟨y,hy⟩:=card_pos.mp (show 0<(Λ.erase z).card by
   by_cases ht:z∈Λ
   · rw[card_erase_of_mem ht];clear * - hE hl hL; omega
   rw[erase_eq_of_notMem ht];omega)
  obtain⟨hne,hy⟩:=mem_erase.mp hy
  obtain⟨T,ht,_⟩:=D.get_root (hg' y hy).1
  rw[←hQ]
  exact Link.root_divides h (U:=U) (T:=T) (ht.trans hQ.symm)
   (hw z (hΓ hz) y (hΓ (hΛ hy))) hne.symm
 have hu':=U.primitive
 rw[hQ,hN] at hu'
 let S:=Λ.filter fun y=>IsCoprime (Sheet.lift B) (triangle D F z y)
 have hS:S.card+(Λ.filter fun y=> ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card =
   Λ.card:=card_filter_add_card_filter_not _
 have hl':=triangle_few D h (hΓ hz) hD hu' Λ
 have hx':S.card≤(S.erase z).card+1:=by
  by_cases h:z∈S
  · rw[card_erase_of_mem h];omega
  rw[erase_eq_of_notMem h];omega
 refine⟨hD,S.erase z,Subset.trans (erase_subset ..) (Subset.trans (filter_subset ..) hΛ),
  by have:=h.cap;clear * - hE hL hS hl' hx' this; omega,?_⟩
 intro y hy
 obtain⟨hne,hy⟩:=mem_erase.mp hy
 obtain⟨hy,ht⟩:=mem_filter.mp hy
 obtain⟨T,hq,hn⟩:=D.get_root (hg' y hy).1
 have hs:=hq.trans hQ.symm
 have hw':=hw z (hΓ hz) y (hΓ (hΛ hy))
 have hd:=Link.factors_join D h hs hw' hne.symm (hΓ hz) (hΓ (hΛ hy)) hN hn ht hm
 exact⟨hΓ (hΛ hy),hne.symm,T,hn,hs,hw',hm (hΓ hz) (hΓ (hΛ hy)) hw' U T hs,
  tangent_zero h hh hg hu hv.le hc hw' (hΓ hz) (hΓ (hΛ hy)) U T hs hf hm hd⟩
end
end Shared
end Axis
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedFixed -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
structure Fixed(h:Input r g t B V F a w) (E:ℕ) where
 f:Decoders
 Γ:Finset K
 P:Panel
 q:I→ℕ
 out:Output B V F g f w t
 sub:Γ⊆t
 grid:GridData (frame r B V F w) (raw f) Γ
 solves:Solves (raw f) Γ P
 irr:Irreducible P
 jet:jdeg P=4
 slope_deg:degreeOf 1 P=1
 cubic:degreeOf 0 (slope P)=3
 seed:degreeOf 3 P+4≤E
 max:∀i,q i≤5
 exact_order:Exact (frame r B V F w) P q
 ordered:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4
 high:5903<cnt q 4
 height_lower:cnt q 4+B.natDegree≤ht P-4*d₀
 range:204896*1476+2052*min (ht P-4*d₀) 268700 <
  cnt q 3*1476+cnt q 4*1452+cnt q 5*1428
 moment:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀)
 flow:3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(ht P-4*d₀)
 height:32000<ht P-4*d₀
 cost:3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree<2*cnt q 3+cnt q 4+2*cnt q 5
 joint:8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree <
  2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5
 match_all:∀z∈t, ∀y∈t,wedge B V F w P z y=0
 moments:EqualMoments h P
 frequent:Forced.Frequent (frame r B V F w) (raw f) Γ q E
 D:Standard P
 z:K
 chosen:z∈Γ
 U:Root P (label z)
 sameQ:U.Q=D.Q
 sameN:U.N=D.N (label z)
 nonzero:U.I₀≠0
 force:U.flow≠0
 tip_ne:sample (raw f z) (label z) (tip P)≠0
 denominator:Sheet.lift B∣D.Q
 Δ:Finset K
 subset:Δ⊆Γ
 reduction:Γ.card≤Δ.card+501*E
 pairs:∀y∈Δ,Paired h D U y
 lower:2130706434≤E
 size:391972*E<Γ.card
end
/- QuartzFixedCubic -/
section
namespace Four
variable{d:Poly}{f g:K→ Poly}{S:Finset K}{A B C D:Poly}
def L₂(A B f g:Poly):=A*f+B*g
def L₃(A B C f g:Poly):=A*f^2+B*f*g+C*g^2
def L₄(A B C D f g:Poly):=A*f^3+B*f^2*g+C*f*g^2+D*g^3
structure Spread(d:Poly) (f g:K→ Poly) (S:Finset K):Prop where
 unit:∀i∈S,IsCoprime d (f i)
 prime:∀i∈S, ∀j∈S,j≠i→IsCoprime d (f i*g j-f j*g i)
theorem Spread.mono(hs:Spread d f g S)(i:K):Spread d f g (S.erase i):=
 ⟨fun j h=>hs.unit j (mem_of_mem_erase h),fun j h k e=>
  hs.prime j (mem_of_mem_erase h) k (mem_of_mem_erase e)⟩
theorem two(hs:Spread d f g S)(hl:2≤S.card)
  (hh:∀i∈S,d∣L₂ A B (f i) (g i)):d∣A∧d∣B:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 obtain⟨j,hj⟩:=card_pos.mp (show 0<(S.erase i).card by rw[card_erase_of_mem hi];omega)
 obtain⟨hne,hj⟩:=mem_erase.mp hj
 constructor
 · apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
   convert dvd_sub (dvd_mul_of_dvd_left (hh i hi) (g j))
    (dvd_mul_of_dvd_left (hh j hj) (g i)) using 1
   unfold L₂;ring
 · apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
   convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i))
    (dvd_mul_of_dvd_left (hh i hi) (f j)) using 1
   unfold L₂;ring
theorem three(hs:Spread d f g S)(hl:3≤S.card)
  (hh:∀i∈S,d∣L₃ A B C (f i) (g i)):d∣B∧d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₂ (B*f i+C*g i) (C*f i) (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
   (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
  unfold L₂ L₃;ring
 obtain⟨h₁,h₂⟩:=two (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hc:=(hs.unit i hi).dvd_of_dvd_mul_right h₂
 exact⟨(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁),hc⟩
theorem four(hs:Spread d f g S)(hl:4≤S.card)
  (hh:∀i∈S,d∣L₄ A B C D (f i) (g i)):d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
    (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
   (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
  unfold L₃ L₄;ring
 obtain⟨h₁,h₂⟩:=three (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hd:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
 apply(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
 exact(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁
end Four
end
/- QuartzFixedIdentity -/
section
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
def control(b k:Poly)(U:Root P (label z))(f d:Poly):=
 Four.L₄ (6*b^2*sample 0 (label z) (slope P)) (-6*b*sample 0 (label z) (mixed P))
  (3*U.R*U.N) (-U.R*k) f d
theorem cubic{k:Poly}(hk:J.W.Q=J.b*k)(hf:J.form 0 0=0)
  (ht:J.tangent 0 0=0):
  J.Y₀.R*control J.b k J.W J.f J.d =
   J.b^2*J.W.R*(6*J.g^3*sample 0 (label y) (slope P)):=by
 have he:=J.expanded 0 0
 rw[hf,ht,mul_zero,add_zero,mul_zero,eq_comm,mul_eq_zero] at he
 replace he:=he.resolve_left J.W.q_ne
 have ha:J.up 0-J.down 0=k*J.d:=by
  apply mul_left_cancel₀ J.bn
  rw[J.agree,hk,J.drift_zero,mul_assoc]
 unfold tangent at ht
 unfold initial at he
 have hd:J.down 0=J.up 0-k*J.d:=by linear_combination -ha
 rw[hd,J.up_zero,J.drift_zero] at ht he
 unfold control Four.L₄
 linear_combination he-3*J.d*ht
end Link
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzFixedSpread -/
section
def drift(y:K):Poly:=
 Sheet.lift (F C₀.z)*datum B V w y-Sheet.lift (F y)*datum B V w C₀.z
def factor(y:K):Poly:=sample 0 (label y) (crown C₀.P)/C₀.D.Q
theorem factor_eq(T:Root C₀.P (label y))(ht:T.Q=C₀.U.Q):C₀.factor y=T.R:=by
 rw[factor,←T.lead,ht,C₀.sameQ]
 exact mul_div_cancel_right₀ _ C₀.D.nonzero
theorem factor_ne(hy:y∈C₀.Δ):C₀.factor y≠0:=by
 obtain⟨_,_,T,_,ht,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T ht]
 exact T.r_ne
theorem spread{d:Poly}(hd:d∣Sheet.lift B){S:Finset K}(hs:S⊆C₀.Δ)(n:ℕ):
  Four.Spread (d^n) (fun y=>Sheet.lift (F y)) C₀.drift S:=by
 have hc (y:K) (hy:y∈t):IsCoprime d (Sheet.lift (F y)):=
  ((h.clean y hy).map Sheet.lift).of_isCoprime_of_dvd_left hd
 refine⟨fun y hy=>(hc y (C₀.pairs y (hs hy)).1).pow_left,?_⟩
 intro i hi j hj hne
 have ha:=(datum_pair h hne).of_isCoprime_of_dvd_left hd
 have hh:=((hc C₀.z (C₀.sub C₀.chosen)).mul_right ha).pow_left (m:=n)
 convert hh using 1
 unfold drift
 ring
theorem cubic_at{k:Poly}(hk:C₀.U.Q=Sheet.lift B*k)(hy:y∈C₀.Δ):
  Sheet.lift B^2*C₀.U.R ∣
   C₀.factor y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y):=by
 obtain⟨_,_,T,_,hs,hw,hf,ht⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hs]
 exact⟨_,(Link.join h hs hw).cubic hk hf ht⟩
end
/- QuartzFixedOrder -/
section
theorem forced_power{b r f l:Poly}{x:L}
  (he:f≠0)(hf:f.rootMultiplicity x<b.rootMultiplicity x)(hd:b*r∣f*l):
  (Polynomial.X-Polynomial.C x)^(r.rootMultiplicity x+1)∣l:=by
 by_cases hn:l=0
 · rw[hn];exact dvd_zero _
 have hh:=Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero he hn) hd x
 rw[Polynomial.rootMultiplicity_mul (ne_zero_of_dvd_ne_zero (mul_ne_zero he hn) hd),
   Polynomial.rootMultiplicity_mul (mul_ne_zero he hn)] at hh
 rw[←Polynomial.le_rootMultiplicity_iff hn]
 omega
theorem control_prime{d:Poly}(hd:d∣Sheet.lift B):
  IsCoprime d (3*C₀.U.N):=by
 have hc:d∣C₀.U.Q:=hd.trans (C₀.sameQ.symm ▸ C₀.denominator)
 have hn:=C₀.U.primitive.isCoprime.of_isCoprime_of_dvd_left hc
 have h₃:IsUnit (3:Poly):=by
  have hs:(3:L)≠0:=by
   change ((3:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 exact((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hn
theorem limit_at{x:L}(hx:x∈(Sheet.lift B).roots.toFinset):
  (C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x).card≤3:=by
 let d:=Polynomial.X-Polynomial.C x
 have hb:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hd:d∣Sheet.lift B:=
  Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
 let S:=C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x
 obtain⟨k,hk⟩:Sheet.lift B∣C₀.U.Q:=by rw[C₀.sameQ];exact C₀.denominator
 have hl (y:K) (hy:y∈S):
   d^(C₀.U.R.rootMultiplicity x+1)∣Link.control (Sheet.lift B) k C₀.U
    (Sheet.lift (F y)) (C₀.drift y):=by
  obtain⟨hy,hf⟩:=mem_filter.mp hy
  exact forced_power (C₀.factor_ne hy) hf (C₀.cubic_at hk hy)
 by_contra hm
 have he:4≤S.card:=Nat.succ_le_of_lt (lt_of_not_ge hm)
 have hc:=Four.four (C₀.spread hd (S:=S) (filter_subset ..) _) he hl
 apply Polynomial.pow_rootMultiplicity_not_dvd C₀.U.r_ne x
 apply(C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
 convert hc using 1
 ring
end
/- QuartzFixedSquare -/
section
def Ω:=C₀.Δ.filter fun y=>Sheet.lift B^2∣C₀.factor y
theorem many_squares:C₀.Δ.card≤C₀.Ω.card+3*B.natDegree:=by
 let S:=(Sheet.lift B).roots.toFinset
 let T (x:L):=C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x
 have hb:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have he:C₀.Δ⊆C₀.Ω ∪ S.biUnion T:=by
  intro y hy
  rw[mem_union]
  by_cases hs:y∈S.biUnion T
  · exact Or.inr hs
  refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
  rw[IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.factor_ne hy),
   Multiset.le_iff_count]
  intro x
  rw[Polynomial.count_roots,Polynomial.count_roots]
  by_cases hx:x∈S
  · exact le_of_not_gt (fun hh=>hs
     (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
  · have hh:¬ (Sheet.lift B^2).IsRoot x:=by
     intro he
     apply hx
     refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
     rw[Polynomial.IsRoot.def,Polynomial.eval_pow] at he
     exact sq_eq_zero_iff.mp he
    rw[Polynomial.rootMultiplicity_eq_zero hh]
    exact Nat.zero_le _
 have hS:S.card≤B.natDegree:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
 refine(card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
 exact card_biUnion_le.trans ((sum_le_sum (fun x hx=>C₀.limit_at hx)).trans
  (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
theorem paid(hy:y∈C₀.Ω):
  ∃(T:Root C₀.P (label y)),T.Q=C₀.U.Q∧T.N=C₀.D.N (label y)∧Sheet.lift B^2∣T.R:=by
 obtain⟨hy,hb⟩:=mem_filter.mp hy
 obtain⟨_,_,T,hN,hQ,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hQ] at hb
 exact⟨T,hQ,hN,hb⟩
theorem square_cost:C₀.Γ.card≤C₀.Ω.card+502*E:=by
 have h₁:=C₀.many_squares
 have h₂:=C₀.reduction
 have h₃:=C₀.lower
 have h₄:=h.cap
 omega
end
end Fixed
end
/- QuartzFixedAll -/
section
namespace Four
variable{d:Poly}{f g:K→ Poly}{S:Finset K}{A B C D:Poly}
theorem all_three(hs:Spread d f g S)(hl:3≤S.card)
  (hh:∀i∈S,d∣L₃ A B C (f i) (g i)):d∣A∧d∣B∧d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₂ (B*f i+C*g i) (C*f i) (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
   (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
  unfold L₂ L₃;ring
 obtain⟨h₁,h₂⟩:=two (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hc:=(hs.unit i hi).dvd_of_dvd_mul_right h₂
 have hb:=(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁)
 refine⟨?_,hb,hc⟩
 exact(hs.unit i hi).pow_right.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
  ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp (hh i hi)))
theorem complete(hs:Spread d f g S)(hl:4≤S.card)
  (hh:∀i∈S,d∣L₄ A B C D (f i) (g i)):d∣A∧d∣B∧d∣C∧d∣D:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
    (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
   (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
  unfold L₃ L₄;ring
 obtain⟨h₀,h₁,h₂⟩:=all_three (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hd:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
 have hc:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁)
 have hb:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp h₀))
 refine⟨?_,hb,hc,hd⟩
 exact(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (hh i hi))))
end Four
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzFixedPhase -/
section
def phase(y:K):Poly:=
 6*C₀.D.Q^2*sample 0 (label y) (slope C₀.P)-6*C₀.D.Q*C₀.D.N (label y) *
  sample 0 (label y) (mixed C₀.P)+2*C₀.factor y*C₀.D.N (label y)^3
theorem phase_eq(T:Root C₀.P (label y))(ht:T.Q=C₀.U.Q)
  (hn:T.N=C₀.D.N (label y)):C₀.phase y=T.I₀:=by
 rw[phase,Root.I₀,C₀.factor_eq T ht,hn,ht,C₀.sameQ]
theorem scale(hy:y∈C₀.Δ):
  Sheet.lift (F y)^3*C₀.factor y*C₀.U.I₀ =
   Sheet.lift (F C₀.z)^3*C₀.U.R*C₀.phase y:=by
 obtain⟨_,_,T,hN,hs,hw,hf,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hs,C₀.phase_eq T hs hN]
 exact(Link.join h hs hw).phase_of_form C₀.jet.le C₀.slope_deg.le hf
theorem phase_ne(hy:y∈C₀.Δ):C₀.phase y≠0:=by
 have he:Sheet.lift (F y)≠0:=by
  intro he
  have hh:=lift_clean (h.safe y (C₀.pairs y hy).1) 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have hs:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 he) (C₀.factor_ne hy)) C₀.nonzero
 rw[C₀.scale hy] at hs
 exact right_ne_zero_of_mul hs
theorem phase_cubic{k:Poly}(hk:C₀.U.Q=Sheet.lift B*k)(hy:y∈C₀.Δ):
  Sheet.lift B^2*C₀.U.I₀ ∣
   C₀.phase y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y):=by
 refine⟨6*Sheet.lift (F y)^3*sample 0 (label y) (slope C₀.P),?_⟩
 apply mul_left_cancel₀ (C₀.factor_ne hy)
 have hs:=C₀.scale hy
 obtain⟨_,_,T,hN,ht,hw,hf,ht'⟩:=C₀.pairs y hy
 have he:=(Link.join h ht hw).cubic (k:=k) hk hf ht'
 change T.R*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) =
  Sheet.lift B^2*C₀.U.R*(6*Sheet.lift (F C₀.z)^3*sample 0 (label y) (slope C₀.P)) at he
 rw[←C₀.factor_eq T ht] at he
 linear_combination C₀.phase y*he-6*Sheet.lift B^2*sample 0 (label y) (slope C₀.P)*hs
end
/- QuartzFixedPhases -/
section
theorem phase_limit{x:L}(hx:x∈(Sheet.lift B).roots.toFinset):
  (C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x).card≤3:=by
 let d:=Polynomial.X-Polynomial.C x
 have hb:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hd:d∣Sheet.lift B:=
  Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
 let S:=C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x
 obtain⟨k,hk⟩:Sheet.lift B∣C₀.U.Q:=by rw[C₀.sameQ];exact C₀.denominator
 have hl (y:K) (hy:y∈S):
   d^(C₀.U.I₀.rootMultiplicity x+1)∣Link.control (Sheet.lift B) k C₀.U
    (Sheet.lift (F y)) (C₀.drift y):=by
  obtain⟨hy,hf⟩:=mem_filter.mp hy
  exact forced_power (C₀.phase_ne hy) hf (C₀.phase_cubic hk hy)
 by_contra hm
 have he:4≤S.card:=Nat.succ_le_of_lt (lt_of_not_ge hm)
 obtain⟨h₀,h₁,h₂,_⟩:=Four.complete (C₀.spread hd (S:=S) (filter_subset ..) _) he hl
 have hr:d^(C₀.U.I₀.rootMultiplicity x+1)∣C₀.U.R:=by
  apply(C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
  convert h₂ using 1
  ring
 apply Polynomial.pow_rootMultiplicity_not_dvd C₀.nonzero x
 convert dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ (k^2))
   (dvd_mul_of_dvd_left h₁ (k*C₀.U.N))) (dvd_mul_of_dvd_left hr (2*C₀.U.N^3)) using 1
 rw[Root.I₀,hk]
 ring
def Φ:=C₀.Δ.filter fun y=>Sheet.lift B^2∣C₀.phase y
theorem many_phases:C₀.Δ.card≤C₀.Φ.card+3*B.natDegree:=by
 let S:=(Sheet.lift B).roots.toFinset
 let T (x:L):=C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (Sheet.lift B^2).rootMultiplicity x
 have hb:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have he:C₀.Δ⊆C₀.Φ ∪ S.biUnion T:=by
  intro y hy
  rw[mem_union]
  by_cases hs:y∈S.biUnion T
  · exact Or.inr hs
  refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
  rw[IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.phase_ne hy),
   Multiset.le_iff_count]
  intro x
  rw[Polynomial.count_roots,Polynomial.count_roots]
  by_cases hx:x∈S
  · exact le_of_not_gt (fun hh=>hs
     (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
  · have hh:¬ (Sheet.lift B^2).IsRoot x:=by
     intro he
     apply hx
     refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
     rw[Polynomial.IsRoot.def,Polynomial.eval_pow] at he
     exact sq_eq_zero_iff.mp he
    rw[Polynomial.rootMultiplicity_eq_zero hh]
    exact Nat.zero_le _
 have hS:S.card≤B.natDegree:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
 refine(card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
 exact card_biUnion_le.trans ((sum_le_sum (fun x hx=>C₀.phase_limit hx)).trans
  (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
end
/- QuartzFixedDebit -/
section
theorem debit{R:Poly}{n:ℕ}(hn:R≠0)(hd:Sheet.lift B^n∣R)
  (m:I→ℕ)(hm:∀i,Link.knot (frame r B V F w i)^m i∣R)
  (hs:Function.Injective fun i=>(frame r B V F w i).α)
  (hc:(i:I)→(Sheet.lift B).eval (frame r B V F w i).α≠0):
  (∑i,m i)+n*B.natDegree≤R.natDegree:=by
 obtain⟨S,he⟩:=hd
 have hS:=right_ne_zero_of_mul (he.symm.trans_ne hn)
 have ho:=left_ne_zero_of_mul (he.symm.trans_ne hn)
 have hm' (i:I):Link.knot (frame r B V F w i)^m i∣S:=by
  have h₁:IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift B):=
   (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hd=>hc i (Polynomial.dvd_iff_isRoot.mp hd))
  exact h₁.pow.dvd_of_dvd_mul_left (he ▸ hm i)
 have ht:=divisibility_bound hs hS m hm'
 rw[he,Polynomial.natDegree_mul ho hS,Polynomial.natDegree_pow,lift_degree]
 omega
theorem secure:
  ∃y∈C₀.Δ, ∃(T:Root C₀.P (label y)),T.Q=C₀.U.Q∧Sheet.lift B^2∣T.R ∧
   Sheet.lift B^2∣T.I₀∧T.I₀≠0:=by
 have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
 have hi:0<(C₀.Ω ∩ C₀.Φ).card:=by
  have h₀:=card_le_card hu
  have h₁:=card_union_add_card_inter C₀.Ω C₀.Φ
  have h₂:=C₀.many_squares
  have h₃:=C₀.many_phases
  have h₄:=C₀.reduction
  have h₅:=C₀.lower
  have h₆:=C₀.size
  have h₇:=h.cap
  clear * - h h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇; omega
 obtain⟨y,hy⟩:=card_pos.mp hi
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.paid hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.phase_ne hy
 rw[C₀.phase_eq T hT hN] at hp hn
 exact⟨y,hy,T,hT,hd,hp,hn⟩
theorem height_paid:cnt C₀.q 4+2*B.natDegree+Link.radius C₀.U≤ht C₀.P-4*d₀:=by
 obtain⟨y,hy,T,hT,hd,_,_⟩:=C₀.secure
 have hs: ∑i,(if 4≤C₀.q i then 1 else 0)=cnt C₀.q 4:=by
  simp only[cnt,Finset.card_filter]
 have hc (i:I):Link.knot (frame r B V F w i)^(if 4≤C₀.q i then 1 else 0)∣T.R:=by
  split
  · rename_i hi
    rw[pow_one]
    exact T.trace₄ _ C₀.jet.le C₀.slope_deg.le ((pow_dvd_pow _ hi).trans (C₀.exact_order.vanish i))
  · rw[pow_zero]
    exact one_dvd _
 have h₀:=debit T.r_ne hd _ hc C₀.grid.injective (lift_clean h.sites)
 rw[hs] at h₀
 have hz:=C₀.sub C₀.chosen
 have hy':=(C₀.pairs y hy).1
 have h₁:=Link.join_size h hT (C₀.match_all C₀.z hz y hy') hz hy'
 have hf:Sheet.lift (F y)≠0:=by
  intro he
  have hh:=lift_clean (h.safe y hy') 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(Sheet.lift (F y)).natDegree=a:=by rw[lift_degree,h.height _ hy']
 exact(Nat.add_le_add_right h₀ _).trans (Link.radius_right h₁ hf he)
theorem triple_height:cnt C₀.q 4+3*B.natDegree≤ht C₀.P-4*d₀:=by
 have h₀:=Polynomial.natDegree_le_of_dvd C₀.denominator C₀.D.nonzero
 rw[lift_degree,←C₀.sameQ] at h₀
 have h₁:=(Link.radius_eq C₀.U).2
 have h₂:=C₀.height_paid
 omega
end
/- QuartzFixedMoment -/
section
open Root
theorem local_test{A:I→Frame}{q:I→ℕ}(W:Root P (label z))
  (hh:Exact A P q)(hu:jdeg P=4)(hv:degreeOf 1 P≤1):
  ∀i,Link.knot (A i)^Root.stars (q i)∣W.test:=by
 intro i
 by_cases h₅:5≤q i
 · have he:stars (q i)=6:=by unfold stars;split_ifs<;>omega
   rw[he]
   exact W.test_six (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
 by_cases h₄:4≤q i
 · have he:stars (q i)=3:=by unfold stars;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
 by_cases h₃:3≤q i
 · have he:stars (q i)=2:=by unfold stars;split_ifs;omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
 · have he:stars (q i)=0:=by unfold stars;split_ifs;omega
   rw[he,pow_zero]
   exact one_dvd _
theorem moment_paid:
  2*cnt C₀.q 3+cnt C₀.q 4+3*cnt C₀.q 5+6*B.natDegree ≤
  3*d₀+3*(ht C₀.P-4*d₀):=by
 obtain⟨y,hy,T,hT,hd,hp,hn⟩:=C₀.secure
 have hh:Sheet.lift B^6∣T.test:=by
  rw[show 6=2*2+2 by decide,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hp
 unfold cnt
 rw[←Root.star_sum]
 exact(debit (T.test_ne hn) hh _ (local_test T C₀.exact_order C₀.jet C₀.slope_deg.le)
  C₀.grid.injective (lift_clean h.sites)).trans (T.degree_test (quartic_ht C₀.jet))
theorem local_flow{A:Frame}{n:ℕ}(W:Root P (label z))(T:Root P (label y))
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hh:xVar^n∣A.shift P)(hg:¬ W.Good A→ ¬ T.Good A):
  Link.knot A^charge n∣T.R^4*Link.force W:=by
 have hd (h₀:4≤n):=(pow_dvd_pow _ h₀).trans hh
 have hr (h₀:4≤n):Link.knot A∣T.R:=T.trace₄ A hu hv (hd h₀)
 by_cases h₅:5≤n
 · have he:charge n=8:=by unfold charge;split_ifs<;>omega
   rw[he]
   by_cases h₀:W.Good A
   · rw[show 8=4+4 by decide,pow_add]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd (hr (by omega)) _)
      (Link.force_good W hu hv h₀ (hd (by omega)))
   have ht:=T.irregular A hu hv (A.tip_dvd₅ hv ((pow_dvd_pow _ h₅).trans hh)) (hg h₀)
   rw[show 8=2*4 by decide,pow_mul]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
 by_cases h₄:4≤n
 · have he:charge n=4:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hr h₄) _) _
 by_cases h₃:3≤n
 · have he:charge n=3:=by unfold charge;split_ifs;omega
   rw[he]
   have ht:=(pow_dvd_pow _ h₃).trans hh
   by_cases h₀:W.Good A
   · exact dvd_mul_of_dvd_right (Link.force_good W hu hv h₀ ht) _
   have hx:=T.irregular A hu hv (A.tip_dvd₃ hv ht) (hg h₀)
   rw[pow_one] at hx
   exact(pow_dvd_pow _ (by decide:3≤4)).trans
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)
 · have he:charge n=0:=by unfold charge;split_ifs;omega
   rw[he,pow_zero]
   exact one_dvd _
theorem flow_paid:
  3*cnt C₀.q 3+cnt C₀.q 4+4*cnt C₀.q 5+8*B.natDegree ≤
  4*d₀+5*(ht C₀.P-4*d₀):=by
 obtain⟨y,hy,T,hT,hd,_,_⟩:=C₀.secure
 have hz:=C₀.sub C₀.chosen
 have hy':=(C₀.pairs y hy).1
 have hw:=C₀.match_all C₀.z hz y hy'
 have h₁:=Link.join_size h hT hw hz hy'
 have hf:Sheet.lift (F y)≠0:=by
  intro he
  have hh:=lift_clean (h.safe y hy') 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(Sheet.lift (F y)).natDegree=a:=by rw[lift_degree,h.height _ hy']
 have ht:T.R.natDegree+Link.radius C₀.U≤ht C₀.P-4*d₀:=
  Link.radius_right h₁ hf he
 have hq:=C₀.force
 rw[Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
 have hn:=mul_ne_zero (pow_ne_zero 4 T.r_ne) (right_ne_zero_of_mul hq)
 have hh:Sheet.lift B^8∣T.R^4*Link.force C₀.U:=by
  rw[show 8=2*4 by decide,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
 unfold cnt
 rw[←Root.charge_sum]
 refine(debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
 · intro i
   refine local_flow C₀.U T C₀.jet.le C₀.slope_deg.le (C₀.exact_order.vanish i) ?_
   have hl:IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F y)):=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
     (fun hd=>lift_clean (h.safe y hy') i (Polynomial.dvd_iff_isRoot.mp hd))
   have hb:=Link.back (Link.at_join h hT hw i) (Link.base_at h hT hw i) hl
   exact hb
 · exact(Link.deg_mul (Link.deg_pow (le_refl _) 4)
    (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end
end Fixed
end
end Shared
end Axis
namespace Projection
open Module Miss
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
/- QuartzProjectGap -/
section
abbrev Window(l r:ℕ):=Fin 5×Fin 2×Fin l×Fin r
def exp(k:ℕ)(i:Window l r):Exp:=
 vector i.1.val i.2.1.val i.2.2.1.val (k+i.2.2.2.val)
def block(P:Panel)(l r k:ℕ):Polynomial.degreeLT L k →ₗ[L] (Window l r→ L) where
 toFun a i:=(zp a.val*P).coeff (exp k i)
 map_add' a b:=by
  funext i
  simp only[Submodule.coe_add,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply]
 map_smul' c a:=by
  funext i
  simp only[Submodule.coe_smul_of_tower,RingHom.id_apply,Pi.smul_apply]
  rw[←Polynomial.C_mul',map_mul,zp_C,mul_assoc,C_mul',coeff_smul]
theorem gap(P:Panel)(hk:5*(2*(l*r))<k):
  ∃A:Polynomial L,A≠0∧A.natDegree<k ∧
   ∀i:Window l r,(zp A*P).coeff (exp k i)=0:=by
 have hd:finrank L (Window l r→ L)<finrank L (Polynomial.degreeLT L k):=by
  rw[(Polynomial.degreeLTEquiv L k).finrank_eq,finrank_pi,finrank_pi]
  simpa only[Window,Fintype.card_prod,Fintype.card_fin] using hk
 obtain⟨a,ha,hna⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=block P l r k) hd)
 have hn:a.val≠0:=fun hh=>hna (Subtype.ext hh)
 exact⟨a.val,hn,(Polynomial.natDegree_lt_iff_degree_lt hn).mpr
  (Polynomial.mem_degreeLT.mp a.property),fun i=>congrFun (LinearMap.mem_ker.mp ha) i⟩
theorem zp_ne{A:Polynomial L}(ha:A≠0):zp A≠0:=by
 intro he
 apply ha
 apply Polynomial.funext
 intro z
 have hx:=insert_zp 0 0 z A
 rw[he,map_zero] at hx
 rw[Polynomial.eval_zero]
 exact Polynomial.C_eq_zero.mp hx.symm
theorem zp_caps(A:Polynomial L):
  jdeg (zp A)=0∧degreeOf 1 (zp A)=0∧ht (zp A)=0:=by
 refine⟨zp_jdeg _,Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg A).le),?_⟩
 exact zp_wt _ Dp _
theorem blank(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hl:ht P<l)
  {A:Polynomial L}(hc:∀i:Window l r,(zp A*P).coeff (exp k i)=0)
  (hd:d∈(zp A*P).support):d 3<k∨k+r≤d 3:=by
 by_contra! he
 obtain⟨h₀,h₁,h₂⟩:=zp_caps A
 have h₃:=(le_degreeOf_of_mem_support 0 hd).trans ((degree0 _).trans
  (show jdeg (zp A*P)≤4 from (weightedTotalDegree_mul_le ..).trans
   (show jdeg (zp A)+jdeg P≤4 by omega)))
 have h₄:=(le_degreeOf_of_mem_support 1 hd).trans ((degreeOf_mul_le ..).trans
  (show degreeOf 1 (zp A)+degreeOf 1 P≤1 by omega))
 have h₅:=(height_index hd).trans_lt ((weightedTotalDegree_mul_le ..).trans_lt
  (show ht (zp A)+ht P<l by omega))
 unfold grade at h₅
 let i:Window l r:=
  (⟨d 0,by omega⟩,⟨d 1,by omega⟩,⟨d 2,by omega⟩,⟨d 3-k,by omega⟩)
 have ei:exp k i=d:=by
  dsimp only[exp,i]
  rw[Nat.add_sub_of_le he.1,←vector_repr d]
 exact(mem_support_iff.mp hd) (ei ▸ hc i)
end
/- QuartzProjectCut -/
section
def part(P:Panel)(s:Exp→ Prop):Panel:=
 ∑d∈P.support.filter s,monomial d (P.coeff d)
theorem slice_mem{s:Exp→ Prop}(hd:d∈(part P s).support):d∈P.support∧s d:=by
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rw[support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · rw[mem_singleton.mp hm]
   exact mem_filter.mp he
theorem parts(P:Panel)(s:Exp→ Prop):
  P=part P s+part P (fun d=> ¬ s d):=by
 rw[part,part,sum_filter_add_sum_filter_not]
 exact P.as_sum
theorem zdiv:zVar^n∣P↔ ∀d∈P.support,n≤d 3:=by
 constructor
 · rintro ⟨Q,rfl⟩ d hd
   obtain⟨a,ha,b,_,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
   rw[zVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
   rw[ha,Finsupp.add_apply,Finsupp.single_eq_same]
   exact Nat.le_add_right ..
 · intro h
   rw[P.as_sum]
   refine Finset.dvd_sum fun d hd=> ?_
   rw[monomial4]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (h d hd)) _) _
theorem zsmall(hk:0<k):
  degreeOf 3 (part P (fun d=>d 3<k))<k:=by
 have h:degreeOf 3 (part P (fun d=>d 3<k))≤k-1:=by
  apply degreeOf_le_iff.mpr
  intro d hd
  have hd':d 3<k:=(slice_mem hd).2
  omega
 omega
theorem sub_caps(hs:Q.support⊆P.support):
  ht Q≤ht P∧jdeg Q≤jdeg P∧degreeOf 1 Q≤degreeOf 1 P ∧
  degreeOf 3 Q≤degreeOf 3 P:=by
 exact⟨ht_le.mpr fun _ hd=>height_index (hs hd),jdeg_le.mpr fun _ hd=>jdeg_index (hs hd),
  degreeOf_le_iff.mpr fun _ hd=>le_degreeOf_of_mem_support _ (hs hd),
  degreeOf_le_iff.mpr fun _ hd=>le_degreeOf_of_mem_support _ (hs hd)⟩
theorem cut(hk:0<k)(hb:∀d∈P.support,d 3<k∨k+r≤d 3):
  ∃R Q,P=R+zVar^(k+r)*Q∧degreeOf 3 R<k ∧
  R.support⊆P.support∧(zVar^(k+r)*Q).support⊆P.support:=by
 let s:=fun d:Exp=>d 3<k
 have hh:zVar^(k+r)∣part P (fun d=> ¬ s d):=by
  refine zdiv.mpr fun d hd=> ?_
  exact(hb d (slice_mem hd).1).resolve_left (slice_mem hd).2
 obtain⟨Q,hQ⟩:=hh
 refine⟨part P s,Q,?_,zsmall hk,fun _ hd=>(slice_mem hd).1,?_⟩
 · rw[←hQ]
   exact parts _ _
 rw[←hQ]
 exact fun _ hd=>(slice_mem hd).1
end
/- QuartzProjectContact -/
section
theorem seed_scale(P:Panel):degreeOf 3 (scale P)≤degreeOf 3 P:=by
 rw[←weightedTotalDegree_piSingle]
 unfold scale
 apply wt_subst
 intro d hd
 let w:Fin 4→ℕ:=Pi.single 3 1
 have hs:weightedTotalDegree w (xVar*uVar)≤0:=by
  refine(weightedTotalDegree_mul_le ..).trans ?_
  rw[wt_var,wt_var]
  decide
 have hv:weightedTotalDegree w (uVar+xVar*vVar)≤0:=by
  refine(wt_add ..).trans (max_le ?_ ((weightedTotalDegree_mul_le ..).trans ?_))
  · rw[wt_var];decide
  · rw[wt_var,wt_var];decide
 change d 0*weightedTotalDegree w (xVar*uVar)+d 1*weightedTotalDegree w (uVar+xVar*vVar) +
  d 2*weightedTotalDegree w xVar+d 3*weightedTotalDegree w zVar≤degreeOf 3 P
 rw[Nat.eq_zero_of_le_zero hs,Nat.eq_zero_of_le_zero hv,wt_var,wt_var]
 simpa[w] using (le_degreeOf_of_mem_support 3 hd)
theorem divide_split(hn:xVar^n∣P+zVar^k*Q)(he:degreeOf 3 P<k):
  xVar^n∣Q:=by
 have hh:xVar^n∣zVar^k*Q:=by
  refine divide_iff.mpr fun d hd=> ?_
  have hm:d∉P.support:=fun hh=>he.not_ge
   ((zdiv.mp (dvd_mul_right ..) _ hd).trans (le_degreeOf_of_mem_support 3 hh))
  apply divide_iff.mp hn
  rw[add_comm]
  exact support_sdiff_support_subset_support_add _ _ (mem_sdiff.mpr ⟨hd,hm⟩)
 have hz:¬ xVar^(0+1)∣zVar^k:=by
  rw[pow_one]
  intro hd
  have h:=deg_dvd 2 hd (pow_ne_zero k (X_ne_zero _))
  rw[xVar,zVar,degreeOf_X_self,degreeOf_pow_eq _ _ _ (X_ne_zero _)] at h
  simp[degreeOf_X] at h
 exact divide_product (n:=0) (m:=n) (by rw[pow_zero];exact one_dvd _) hz hh
theorem inherits{b:Polynomial L}(h:zp b*P=R+zVar^(k+4)*Q)
  (he:degreeOf 3 R<k)(hj:jdeg R≤4)(A:Frame)
  (hd:xVar^n∣A.shift P):xVar^n∣A.shift Q:=by
 have hh:=congrArg A.shift h
 rw[map_mul,map_add,map_mul,map_pow,A.shift_z] at hh
 have hl:=dvd_mul_of_dvd_right hd (A.shift (zp b))
 rw[hh] at hl
 refine divide_split hl ?_
 rw[A.shift_scale]
 exact(seed_scale _).trans_lt ((A.move_seed _).trans_lt (by omega))
end
/- QuartzProjectLaw -/
section
structure Companion(P:Panel) where
 Q:Panel
 independent:¬ P∣Q
 jet:jdeg Q≤4
 slope:degreeOf 1 Q≤1
 seed:degreeOf 3 Q<degreeOf 3 P
 height:ht Q≤ht P
 contact:∀(A:Frame) (n:ℕ),xVar^n∣A.shift P→xVar^n∣A.shift Q
theorem companion(hn:P≠0)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hh:ht P<900001)(he:40000004≤degreeOf 3 P):
  Nonempty (Companion P):=by
 obtain⟨b,hb,hl,hg⟩:=gap P (l:=900001) (r:=4) (k:=40000000) Dp
 have h₀:zp b*P≠0:=mul_ne_zero (zp_ne hb) hn
 have hd:∀d∈(zp b*P).support,d 3<40000000∨40000000+4≤d 3:=fun _=>blank hu hv hh hg
 obtain⟨R,Q,hq,hR,h₁,h₂⟩:=cut (by decide:0<40000000) hd
 obtain⟨hr,hr',hrv,hrs⟩:=sub_caps h₁
 obtain⟨htt,hj,hv',hs⟩:=sub_caps h₂
 obtain⟨h₃,h₄,h₅⟩:=zp_caps b
 have hj':jdeg (zp b*P)=jdeg P:=by
  rw[jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b)=0 from h₃,zero_add]
  rfl
 have ht':ht (zp b*P)=ht P:=by
  rw[ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b)=0 from h₅,zero_add]
  rfl
 have hQ:Q≠0:=by
  intro hz
  rw[hz,mul_zero,add_zero] at hq
  rw[←hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
  omega
 have hd':degreeOf 3 Q<degreeOf 3 P:=by
  rw[degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
   degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
  have hs':=zp_degree b
  omega
 have hpn:zVar^(40000000+4)*Q≠0:=mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
 refine⟨⟨Q,fun hd=>hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩⟩
 · have hs:jdeg Q≤jdeg (zVar^(40000000+4)*Q):=by
    rw[jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (hj.trans (hj'.le.trans hu))
 · exact(deg_dvd 1 (dvd_mul_left ..) hpn).trans
    (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
 · have hs:ht Q≤ht (zVar^(40000000+4)*Q):=by
    rw[ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (htt.trans ht'.le)
 · exact fun A _=>inherits hq hR (hr'.trans (hj'.le.trans hu)) A
end
end Projection
end Pressure
end
/- QuartzIntersect -/
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H J:Law}{i:Fin 4}{d:Exp4}{x y u v s q D E:ℕ}
theorem Input.pair(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hir:Irreducible H)
  (hv:degreeOf 1 H=1)(hw:degreeOf 1 J≤1)(hnd:¬ H∣J)
  (hx:jetDegree H≤x)(hy:jetDegree J≤y)
  (hp:1≤x)(hq:1≤y)(hD:x+y-1≤D)(hlo:2≤D)(hhi:D≤448)
  (hm:degreeOf 2 H+degreeOf 2 J<p)(he:seedDegree H+seedDegree J≤E)
  (hH:Counts g Γ H)(hJ:Counts g Γ J):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=
 h.value_small hΓ (eliminate_ne hir hv hnd) ((eliminate_degree0 hx hy hp hq).trans hD)
  (eliminate_omit hv.le hw) ((eliminate_degree H J 2).trans_lt hm)
  ((eliminate_height H J).trans he) hlo hhi (eliminate_counts hH hJ)
theorem Input.critical(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hir:Irreducible H)
  (hv:degreeOf 1 H=1)(hp:0<degreeOf i H)(hq:degreeOf i H<p)
  (hx:jetDegree H≤x)(hlo:2≤x)(hhi:x≤224)
  (hm:2*degreeOf 2 H<p)(he:seedDegree H≤E)
  (hH:Counts g Γ H)(hJ:Counts g Γ (pderiv i H)):
  10000*Γ.card≤10000*(2*x-1)+10000*(2*E)+89000*(2*x-2)*(2*E):=by
 rw[show 2*x-2=(2*x-1)-1 by omega]
 refine h.pair hΓ hir hv ((degreeOf_pderiv_le ..).trans hv.le) (pderiv_proper hp hq)
  hx ((jetDegree_pderiv ..).trans hx) (by omega) (by omega) (by omega)
  (by omega) (by omega) ?_ ?_ hH hJ
 · have:=degreeOf_pderiv_le i 2 H
   omega
 · have h':seedDegree (pderiv i H)≤ seedDegree H:=
    Nat.add_le_add (degreeOf_pderiv_le ..) (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))
   omega
theorem Input.critical_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hir:Irreducible H)(hv:degreeOf 1 H=1)
  (hp:0<degreeOf i H)(hq:degreeOf i H<p)
  (hx:jetDegree H≤6)(hm:degreeOf 2 H≤30000)(he:degreeOf 3 H≤30)
  (hH:Counts g Γ H)(hJ:Counts g Γ (pderiv i H)):
  Γ.card≤12*10^12:=by
 have h':=h.critical hΓ hir hv hp hq hx Dp Dp
  (by unfold Soft.Twist.p;omega) (E:=30000+p*30)
  (Nat.add_le_add hm (Nat.mul_le_mul_left _ he)) hH hJ
 unfold Soft.Twist.p at h'
 omega
theorem Input.critical_slope(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hv:degreeOf 1 H=1)(hx:jetDegree H≤x)(hlo:2≤D)
  (hhi:D≤448)(hx':x≤D+1)(hm:degreeOf 2 H<p)(he:seedDegree H≤E)
  (hJ:Counts g Γ (pderiv 1 H)):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.value_small hΓ (pderiv_ne (i:=1) (by omega) (by rw[hv];decide))
  ((slope_degree H).trans (by omega)) (slope_omit hv.le)
  ((degreeOf_pderiv_le ..).trans_lt hm) ?_ hlo hhi hJ
 exact(Nat.add_le_add (degreeOf_pderiv_le ..)
  (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))).trans he
end
/- QuartzProjectShort -/
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable{H:Law}{f:Decoders}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
theorem short_price(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hh:Irreducible H)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(hu:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:seedDegree H≤E)
  (he:2130706434≤E)(hc:Counts g Γ H)
  (hn:P≠0)(hv':degreeOf 1 P≤1)
  (hj:jdeg P≤4)(hm:degreeOf 3 P<1000000000)
  (hf:Solves (raw f) Γ P):Γ.card≤110*E:=by
 have ht:=bank_transfer h ho
 have hb:=ht.toBase
 have hl:=hb.base_linear
 let J:=(bank B V F w).map2.lift (jdeg P+degreeOf 1 P) P
 have hd:degreeOf 3 J≤1000000004:=
  (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (by omega)
 have hvJ:=(place_deg₁ J).trans ((hl.slope _ P).trans hv')
 have huJ:=(place_jdeg J).trans ((hl.jet _ P).trans hj)
 have hsJ:=(place_seed J).trans hd
 have hnd:¬ H∣place J:=by
  intro hd
  obtain⟨Q,hQ⟩:=hd
  have hn':place J≠0:=place_ne (hb.lift_ne hn le_rfl)
  have hs':degreeOf 3 H≤degreeOf 3 (place J):=by
   rw[hQ] at hn' ⊢
   rw[degreeOf_mul_eq hh.ne_zero (right_ne_zero_of_mul hn')]
   exact Nat.le_add_right ..
  rw[place_deg₃] at hs'
  omega
 have hd':degreeOf 2 H+degreeOf 2 (place J)<p:=by
  unfold seedDegree at hsJ
  unfold Soft.Twist.p
  omega
 have hc':=h.pair hΓ hh hv hvJ hnd hu huJ (D:=7) (E:=2*E)
  Dp Dp Dp Dp Dp hd'
  (by omega) hc (place_count (ht.back hΓ hf))
 clear * - he hc'; omega
def Tall(h:Input r g t B V F a w)(E:ℕ):Prop:=
 ∀C:Fixed h E,1000000000≤degreeOf 3 C.P→False
theorem Fixed.long{h:Input r g t B V F a w}(C:Fixed h E)
  (hs:1000000000≤degreeOf 3 C.P):Nonempty (Projection.Companion C.P):=by
 refine Projection.companion C.irr.ne_zero C.jet.le C.slope_deg.le ?_ (by omega)
 have ht:=C.ordered
 have ht₁:=cnt_le C.q 3
 have ht₂:=cnt_le C.q 4
 have ht₃:=cnt_le C.q 5
 unfold sites d₀ at *
 omega
end Shared
end Axis
end Pressure
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzProjectLoan -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
section
namespace Projection
open Module Miss
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
variable{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
def Allowed(A:I→Frame)(P:Panel)(u:Polynomial L)(z:L)(m:I→ℕ):Prop:=
 ∀i, ∃D:Frame,D.α=(A i).α∧D.hit u z∧xVar^(m i)∣D.shift P
def Loan(A:I→Frame)(P:Panel)(u:Polynomial L)(z:L):Prop:=
 ∀(m:I→ℕ),Allowed A P u z m→ ∑i,m i≤ht P
theorem Companion.loan(J:Companion P)(hg:GridData A f Γ){z:K}(hz:z∈Γ)
  (hn:sample (f z) (label z) J.Q≠0):Loan A P (f z) (label z):=by
 intro m hm
 refine(degree_floor hg.injective (hg.degree z hz) hn m ?_).trans J.height
 intro i
 obtain⟨D,hd,hu,hh⟩:=hm i
 rw[←hd]
 exact D.contact_at hu (J.contact D _ hh)
theorem Companion.charge(J:Companion P)(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hp:Solves f Γ P)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+109*E∧ ∀z∈Δ,Loan A P (f z) (label z):=by
 let Ω:=Γ.filter fun z=>sample (f z) (label z) J.Q=0
 let Δ:=Γ.filter fun z=> ¬sample (f z) (label z) J.Q=0
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hs:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 refine⟨Δ,hΔ,?_,fun z hz=>J.loan hg (hΔ hz) (mem_filter.mp hz).2⟩
 have hd:=(cancel_seed P J.slope).trans
  (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
 have hc:=hg.values hΩ (cancel_ne hi hv J.slope J.independent)
  (cancel_low hv.le _ _) (cancel_degree₄ hu.le J.jet J.slope) hd
  (by decide) (by decide) (fun z hz=>
    cancel_zero J.slope (hp z (hΩ hz)) (mem_filter.mp hz).2)
 clear * - hE hs hc; omega
theorem Allowed.zero(A:Frame)(P:Panel)(u:Polynomial L)(z:L):
  ∃D:Frame,D.α=A.α∧D.hit u z∧xVar^0∣D.shift P:=by
 exact⟨⟨A.α,u.eval A.α,0⟩,rfl,by simp[Frame.hit,Frame.c],by rw[pow_zero];exact one_dvd _⟩
end Projection
end
namespace Alternate
open Axis Axis.Flank Germ
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
/- QuartzAlternateOrder -/
section
structure Branch(P:Panel) (A D:Frame):Prop where
 ready:Ready (A.move P)
 same:D.α=A.α
 root:∀z:L,(top (A.move P)).eval z*(D.c z-A.c z)=(line (A.move P)).eval z
 active:line (A.move P)≠0
theorem Branch.hit(b:Branch P A D){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬ A.hit u z)(hn:(line (A.move P)).eval z≠0):
  D.hit u z:=by
 have ht:=residual_root b.ready hs hm
 have he:=left_ne_zero_of_mul (ht.trans_ne hn)
 rw[Frame.hit,b.same]
 exact sub_left_inj.mp (mul_left_cancel₀ he (ht.trans (b.root z).symm))
theorem Branch.pulse(b:Branch P A D)(h:xVar^(n+1+1)∣D.shift P)
  (hn:(line (A.move P)).eval z≠0):
  (line (A.move P)).eval z +
   ((line (A.move P)).eval z+(turn (A.move P)).eval z*(D.c z-A.c z))*
    ((n:L)+1)=0:=by
 let v:=Polynomial.C (D.c z)
 let u:=v+(Polynomial.X-Polynomial.C D.α)^(n+1)
 have hu:D.hit u z:=by simp[Frame.hit,u,v]
 have hv:D.hit v z:=Polynomial.eval_C
 have hs:=Root.translate (D.contact_at hu h)
 have ht:=Root.translate (D.contact_at hv h)
 rw[b.same,←moved A] at hs ht
 have hd:delta A u z-delta A v z=Polynomial.X^(n+1)*1:=by
  rw[delta,delta,sub_sub_sub_cancel_right,←map_sub,show u-v=_ from add_sub_cancel_left ..,
   Polynomial.taylor_pow,b.same,Polynomial.taylor_X_sub_C,mul_one]
 have h₀:(delta A u z).eval 0=D.c z-A.c z:=by
  rw[delta_zero,←b.same,show u.eval D.α=D.c z from hu]
 have hl:=b.root z
 rw[←h₀] at hl
 have hx:=obstruction b.ready hd hs ht (right_ne_zero_of_mul (hl.trans_ne hn))
  (by simp) hl
 rw[mul_comm,hl,h₀] at hx
 exact hx
theorem Branch.upper(b:Branch P A D):¬ xVar^3∣D.shift P:=by
 intro h
 obtain⟨z,hz⟩:∃z:L,(line (A.move P)).eval z≠0:=by
  by_contra! h
  exact b.active (Polynomial.funext fun z=>by rw[h,Polynomial.eval_zero])
 have h₀:=b.pulse (n:=0) ((pow_dvd_pow _ (by decide:2≤3)).trans h) hz
 have h₁:=b.pulse (n:=1) h hz
 push_cast at h₀ h₁
 apply hz
 linear_combination 2*h₀-h₁
end
/- QuartzAlternate -/
section
def zeroX:Panel →ₐ[L] Panel:=bind₁ ![uVar,vVar,0,zVar]
theorem remainder(P:Panel):xVar∣P-zeroX P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[zeroX]
 | add P Q hp hq=>
  rw[map_add,add_sub_add_comm]
  exact dvd_add hp hq
 | mul_X P i hp=>
  rw[map_mul]
  have ht:xVar∣MvPolynomial.X i-zeroX (MvPolynomial.X i):=by
   fin_cases i<;>simp[zeroX,uVar,vVar,xVar,zVar]
  rw[show P*MvPolynomial.X i-zeroX P*zeroX (MvPolynomial.X i) =
   (P-zeroX P)*MvPolynomial.X i+zeroX P*(MvPolynomial.X i-zeroX (MvPolynomial.X i)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ht _)
theorem Branch.translate(b:Branch P A D)(u:Fin 4→ L):
  eval u (zeroX (D.shift P)) =
   (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0))
    (u 3) (A.move P)).eval 0:=by
 let l:=((eval u).comp zeroX.toRingHom).comp D.shift.toRingHom
 let r:=((Polynomial.evalRingHom 0).comp
  (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0)) (u 3))).comp A.move.toRingHom
 have he:l=r:=by
  apply ringHom_ext
  · intro a
    simp[l,r,zeroX,insert_C]
  · intro i
    fin_cases i
    · change eval u (zeroX (D.shift uVar)) =
       (insert _ _ _ (A.move uVar)).eval 0
      rw[Frame.move_u,map_add,insert_U,Frame.insert_center,Frame.shift_u,
       Frame.center,Frame.c,Frame.c]
      simp[zeroX,uVar,vVar,xVar,zVar]
    · change eval u (zeroX (D.shift vVar)) =
       (insert _ _ _ (A.move vVar)).eval 0
      rw[Frame.move_v,insert_V,Frame.shift_v]
      simp[zeroX,uVar,vVar,xVar,zVar]
    · change eval u (zeroX (D.shift xVar)) =
       (insert _ _ _ (A.move xVar)).eval 0
      rw[Frame.move_x,map_add,insert_X,insert_C,Frame.shift_x,b.same]
      simp[zeroX,uVar,vVar,xVar,zVar]
    · change eval u (zeroX (D.shift zVar)) =
       (insert _ _ _ (A.move zVar)).eval 0
      rw[Frame.move_z,insert_Z,Frame.shift_z]
      simp[zeroX,uVar,vVar,xVar,zVar]
 exact DFunLike.congr_fun he P
theorem Branch.lower(b:Branch P A D):xVar^1∣D.shift P:=by
 have hh:zeroX (D.shift P)=0:=by
  apply MvPolynomial.funext
  intro u
  rw[b.translate,b.ready.value,Polynomial.eval_C,b.root,sub_self,mul_zero,map_zero]
 have hr:=remainder (D.shift P)
 rwa[pow_one,←sub_zero (D.shift P),←hh]
theorem Branch.exact(b:Branch P A D):
  ∃n,1≤n∧n≤2∧xVar^n∣D.shift P∧ ¬ xVar^(n+1)∣D.shift P:=by
 by_cases h:xVar^2∣D.shift P
 · exact⟨2,by decide,by decide,h,b.upper⟩
 · exact⟨1,by decide,by decide,b.lower,h⟩
end
/- QuartzAlternateLine -/
section
theorem leading(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P)):
  W.R.derivative.eval A.α*W.Q.eval A.α=6*(turn (A.move P)).eval z ∧
  W.R.derivative.eval A.α*W.N.eval A.α =
    2*(line (A.move P)).eval z-6*(turn (A.move P)).eval z*A.c z:=by
 have hr:W.R.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
 have he (u:Polynomial L):=tip_derivative W hu hv h u
 simp only[W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
  hr,zero_mul,add_zero,Root.adjust] at he
 have h₀:=he 0
 have h₁:=he 1
 rw[Polynomial.eval_zero] at h₀
 rw[Polynomial.eval_one] at h₁
 constructor
 · linear_combination h₁-h₀
 · linear_combination h₀
theorem fits(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P)):
  W.Q.eval A.α*(line (A.move P)).eval z =
   3*(turn (A.move P)).eval z*(W.N.eval A.α+W.Q.eval A.α*A.c z):=by
 obtain⟨h₁,h₂⟩:=leading W hu hv ht h
 apply mul_left_cancel₀ Rigid.double_nz
 linear_combination W.N.eval A.α*h₁-W.Q.eval A.α*h₂
theorem many_zero{Δ:Finset K}{s:Polynomial L}
  (hh:s.natDegree<Δ.card)(hs:∀y∈Δ,s.eval (label y)=0):s=0:=by
 by_contra hn
 have hd:Δ.image label⊆s.roots.toFinset:=by
  intro y hy
  obtain⟨x,hx,rfl⟩:=mem_image.mp hy
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hs _ hx))
 have hc:=(card_le_card hd).trans ((Multiset.toFinset_card_le _).trans
  (Polynomial.card_roots' s))
 rw[card_image_of_injective _ label.injective] at hc
 exact hh.not_ge hc
end
/- QuartzAlternateFixed -/
section
open Axis.Shared (Fixed)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}{E:ℕ}(C₀:Fixed h E)
theorem derived(hs:turn (A.move C₀.P)≠0)
  (ht:xVar^4∣A.shift C₀.P):
  C₀.D.Q.eval A.α≠0:=by
 intro hz
 apply hs
 apply many_zero (Δ:=C₀.Δ)
 · have hr:=C₀.reduction
   have hd:=C₀.size
   have he:=C₀.lower
   exact(Apex.face_degree ..).trans_lt ((A.move_seed _).trans_lt
    ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
 · intro y hy
   obtain⟨_,_,T,_,hs,_,_⟩:=C₀.pairs y hy
   have ht':=(leading T C₀.jet.le C₀.slope_deg.le ht
    (ready C₀.irr C₀.jet.le C₀.slope_deg ht)).1
   rw[hs,C₀.sameQ,hz,mul_zero,eq_comm] at ht'
   exact(mul_eq_zero.mp ht').resolve_left Rigid.six_nz
def other(A:Frame)(c:L):Frame:=
 ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α+A.c₀),
  A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α+A.c₁)⟩
theorem other_at(z c:L)(hs:C₀.D.Q.eval A.α≠0):
  C₀.D.Q.eval A.α*((other C₀ A c).c z-A.c z) =
   3*c*((C₀.D.N z).eval A.α+C₀.D.Q.eval A.α*A.c z):=by
 rw[C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C]
 simp only[other,Frame.c]
 field_simp
 ring
theorem branch(ht:xVar^4∣A.shift C₀.P)
  (hk:line (A.move C₀.P)≠0)(hv:top (A.move C₀.P)≠0)
  {c:L}(hn:c≠0)
  (hc:turn (A.move C₀.P)=Polynomial.C c*top (A.move C₀.P)):
  Branch C₀.P A (other C₀ A c):=by
 have hh:=ready C₀.irr C₀.jet.le C₀.slope_deg ht
 have hs:=derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
 let D:=other C₀ A c
 let R:=Polynomial.C (D.c₀-A.c₀)+Polynomial.C (D.c₁-A.c₁)*Polynomial.X
 have hd:R.natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  (by simp) (Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_C,Polynomial.natDegree_X]))
 have he (z:L):R.eval z=D.c z-A.c z:=by
  simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
   Frame.c]
  ring
 refine⟨hh,rfl,?_,hk⟩
 have hzero:top (A.move C₀.P)*R-line (A.move C₀.P)=0:=by
  apply many_zero (Δ:=C₀.Δ)
  · have hr:=C₀.reduction
    have hl:=C₀.size
    have hE:=C₀.lower
    have hm:=(A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    have hv':=(Apex.face_degree (A.move C₀.P) 4 0 0).trans hm
    have hk':=(Apex.face_degree (A.move C₀.P) 2 1 1).trans hm
    unfold top line
    exact(Polynomial.natDegree_sub_le ..).trans_lt
     (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
  · intro y hy
    obtain⟨_,_,T,hT,hQ,_,_⟩:=C₀.pairs y hy
    have hp:=fits T C₀.jet.le C₀.slope_deg.le ht hh
    rw[hT,hQ,C₀.sameQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
    rw[Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
    apply mul_left_cancel₀ hs
    change _*(_*((other C₀ A c).c _-_))=_
    linear_combination (top (A.move C₀.P)).eval (label y)*other_at C₀ (label y) c hs-hp
 intro z
 have hp:=congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
 rw[Polynomial.eval_mul,he] at hp
 exact hp
end
end Alternate
namespace Pulse
open Axis Axis.Flank Germ
section
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
variable{u v d:Polynomial L}{g:ℕ}
/- QuartzPulseDifference -/
section
def mode(P:Panel)(i:ℕ):=
 Polynomial.C ((i:L)+1)*top P+Polynomial.C (i:L)*turn P
theorem mode_at(P:Panel)(i:ℕ)(z:L):
  (mode P i).eval z=((i:L)+1)*(top P).eval z+(i:L)*(turn P).eval z:=by
 rw[mode,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C]
theorem principal(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hl:(top P).eval z*u.eval 0=(line P).eval z):
  (sample u z P).coeff (n+1)-(sample v z P).coeff (n+1) =
   d.eval 0*(u.eval 0)^3*(mode P (n+1)).eval z:=by
 obtain⟨Q,hQ⟩:=h.form
 have hd:Polynomial.X^(n+1)∣u-v:=⟨d,hu⟩
 have hh:=derivative_diff hu
 have hd':Polynomial.X^n∣u.derivative-v.derivative:=⟨_,hh⟩
 have hh':=sample_congr ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
 have h₁:Polynomial.X^(n+1+1)∣Polynomial.X *
   ((small P z u-small P z v)+(ramp P z u-ramp P z v)*v.derivative):=by
  rw[pow_succ']
  exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
   (dvd_mul_of_dvd_left (ramp_congr hd ..) _))
 have h₂:Polynomial.X^(n+1+1)∣Polynomial.X^2*(sample u z Q-sample v z Q):=by
  rw[show n+1+1=2+n by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hh'
 have he:(sample u z P-sample v z P -
   Polynomial.X*((small P z u-small P z v)+(ramp P z u-ramp P z v)*v.derivative)) -
   Polynomial.X^2*(sample u z Q-sample v z Q) =
   Polynomial.X^(n+1)*(d*difference P z u v+ramp P z u*leading n d):=by
  simp only[sample]
  rw[hQ u u.derivative,hQ v v.derivative]
  rw[pow_succ]
  linear_combination lower_diff P z u v+difference P z u v*hu +
   Polynomial.X*ramp P z u*hh
 have hc (p:Polynomial L) (hp:Polynomial.X^(n+1+1)∣p):
   p.coeff (n+1)=0:=Polynomial.X_pow_dvd_iff.mp hp _ (by omega)
 have he':=congrArg (fun p:Polynomial L=>p.coeff (n+1)) he
 simp only[Polynomial.coeff_sub,hc _ h₁,hc _ h₂,sub_zero,Polynomial.coeff_X_pow_mul',
  le_refl,ite_true,tsub_self,Polynomial.coeff_zero_eq_eval_zero] at he'
 have h₀:u.eval 0=v.eval 0:=by
  have hh:=congrArg (Polynomial.eval 0) hu
  apply sub_eq_zero.mp
  simpa using hh
 rw[he',mode_at]
 simp only[difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,←h₀,
  ←hl,Nat.cast_add,Nat.cast_one]
 ring
end
/- QuartzPulseMode -/
section
variable{E i:ℕ}
def den(P:Panel)(g:ℕ):Polynomial L:=
 line P^3 * ∏j∈Icc 1 g,mode P j
def quotient(P:Panel)(g i:ℕ):Polynomial L:=
 ∏j∈(Icc 1 g).erase i,mode P j
theorem den_eq(hi:i∈Icc 1 g):
  den P g=line P^3*mode P i*quotient P g i:=by
 rw[den,quotient,mul_assoc,mul_prod_erase _ _ hi]
theorem mode_degree(he:degreeOf 3 P≤E)(i:ℕ):(mode P i).natDegree≤E:=by
 refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
 · exact(Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
 · exact(Polynomial.natDegree_C_mul_le ..).trans ((Apex.face_degree ..).trans he)
theorem den_degree(he:degreeOf 3 P≤E)(g:ℕ):
  (den P g).natDegree≤(g+3)*E:=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[add_comm g,add_mul,Polynomial.natDegree_pow]
 refine Nat.add_le_add (Nat.mul_le_mul_left _ ((Apex.face_degree ..).trans he))
  ((Polynomial.natDegree_prod_le ..).trans ?_)
 simpa only[sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  using sum_le_sum (s:=Icc 1 g) (fun i _=>mode_degree he i)
theorem quotient_degree(he:degreeOf 3 P≤E)(hi:i∈Icc 1 g):
  (quotient P g i).natDegree≤(g-1)*E:=by
 refine(Polynomial.natDegree_prod_le ..).trans ?_
 simpa only[sum_const,smul_eq_mul,card_erase_of_mem hi,Nat.card_Icc,Nat.add_sub_cancel]
  using sum_le_sum (s:=(Icc 1 g).erase i) (fun j _=>mode_degree he j)
theorem solved(h:Ready P)(hl:(top P).eval z*u.eval 0=(line P).eval z)
  (hs:sample u z P=0)(hi:i∈Icc 1 g):
  (top P).eval z*(den P g).eval z*u.coeff i =
   - (quotient P g i).eval z*((top P).eval z)^4 *
    (sample (u.erase i) z P).coeff i:=by
 obtain _|n:=i
 · simp at hi
 have he:u-u.erase (n+1)=Polynomial.X^(n+1)*Polynomial.C (u.coeff (n+1)):=by
  rw[sub_eq_iff_eq_add,mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.monomial_add_erase]
 have hh:=principal h he hl
 rw[hs,Polynomial.coeff_zero,zero_sub,Polynomial.eval_C] at hh
 rw[den_eq hi,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,←hl]
 linear_combination -(quotient P g (n+1)).eval z*((top P).eval z)^4*hh
end
end
section
variable{ι:Type}{u v:ι→ L}{a b m n j k:ℕ}
/- QuartzPulseBand -/
section
structure Scale(ι:Type) where
 z:ι→ L
 D:Polynomial L
 R:ℕ
 bound:D.natDegree≤R
namespace Scale
variable{s:Scale ι}
def Cover(s:Scale ι)(n b:ℕ)(u:ι→ L):Prop:=
 ∃p:Polynomial L,p.natDegree≤n*s.R+b ∧
  ∀i,p.eval (s.z i)=(s.D.eval (s.z i))^n*u i
theorem base(s:Scale ι){p:Polynomial L}(hb:p.natDegree≤b):
  s.Cover 0 b (fun i=>p.eval (s.z i)):=by
 exact⟨p,by simpa using hb,by simp⟩
theorem scalar(s:Scale ι)(x:L):s.Cover 0 0 (fun _=>x):=by
 exact⟨Polynomial.C x,by simp,by simp⟩
theorem Cover.enlarge(hu:s.Cover n b u)(hn:n≤ m)(hb:b≤a):s.Cover m a u:=by
 obtain⟨p,hp,he⟩:=hu
 refine⟨s.D^(m-n)*p,Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[Polynomial.natDegree_pow]
   have hd:=Nat.mul_le_mul_left (m-n) s.bound
   rw[Nat.sub_mul _ _ s.R] at hd
   have hm:=Nat.mul_le_mul_right s.R hn
   omega
 · rw[Polynomial.eval_mul,Polynomial.eval_pow,he,←mul_assoc,←pow_add,Nat.sub_add_cancel hn]
theorem Cover.mono(hu:s.Cover n b u)(he:∀i,u i=v i):s.Cover n b v:=
 funext he ▸ hu
theorem zero(s:Scale ι)(n b:ℕ):s.Cover n b (fun _=>0):=
 (s.scalar 0).enlarge (Nat.zero_le _) (Nat.zero_le _)
theorem Cover.add(hu:s.Cover n b u)(hv:s.Cover n b v):
  s.Cover n b (fun i=>u i+v i):=by
 obtain⟨p,hp,he⟩:=hu
 obtain⟨q,hq,hf⟩:=hv
 refine⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,fun i=> ?_⟩
 rw[Polynomial.eval_add,he,hf,mul_add]
theorem Cover.mul(hu:s.Cover n b u)(hv:s.Cover m a v):
  s.Cover (n+m) (b+a) (fun i=>u i*v i):=by
 obtain⟨p,hp,he⟩:=hu
 obtain⟨q,hq,hf⟩:=hv
 refine⟨p*q,Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[add_mul]
   omega
 · rw[Polynomial.eval_mul,he,hf,pow_add]
   ring
theorem Cover.neg(hu:s.Cover n b u):s.Cover n b (fun i=> -u i):=by
 simpa using ((s.scalar (-1)).mul hu)
theorem Cover.pow(hu:s.Cover n b u)(j:ℕ):s.Cover (j*n) (j*b) (fun i=>u i^j):=by
 induction j with
 | zero=>simpa using s.scalar 1
 | succ j ih=>simpa only[Nat.succ_mul,pow_succ] using ih.mul hu
theorem sum{α:Type}(T:Finset α)(F:α→ι→ L)
  (hu:∀j∈T,s.Cover n b (F j)):s.Cover n b (fun i=> ∑j∈T,F j i):=by
 induction T using Finset.induction_on with
 | empty=>simpa only[sum_empty] using s.zero n b
 | @insert a T ha ih=>
  simp only[sum_insert ha]
  exact(hu a (mem_insert_self ..)).add (ih fun j hj=>hu j (mem_insert_of_mem hj))
end Scale
end
/- QuartzPulseSeries -/
section
structure Growth where
 J:ℕ
 cost:ℕ→ℕ
 super:∀i j,i+j≤J→cost i+cost j≤cost (i+j)
namespace Scale
variable{s:Scale ι}{c:Growth}{F G:ι→ Polynomial L}
def Series(s:Scale ι)(c:Growth)(n b:ℕ)(F:ι→ Polynomial L):Prop:=
 ∀j,j≤c.J→s.Cover (c.cost j+n) b (fun i=>(F i).coeff j)
theorem Series.enlarge(hF:s.Series c n b F)(hn:n≤ m)(hb:b≤a):
  s.Series c m a F:=fun j hj=>(hF j hj).enlarge (Nat.add_le_add_left hn _) hb
theorem Series.mono(hF:s.Series c n b F)(he:∀i,F i=G i):s.Series c n b G:=
 funext he ▸ hF
theorem const(hu:s.Cover n b u):s.Series c n b (fun i=>Polynomial.C (u i)):=by
 intro j _
 by_cases hj:j=0
 · subst j
   simpa only[Polynomial.coeff_C_zero] using hu.enlarge (Nat.le_add_left n (c.cost 0)) le_rfl
 · simpa only[Polynomial.coeff_C,if_neg (Ne.symm hj),if_neg hj] using s.zero (c.cost j+n) b
theorem fixed(s:Scale ι)(p:Polynomial L):s.Series c 0 0 (fun _=>p):=
 fun j _=>(s.scalar (p.coeff j)).enlarge (Nat.zero_le _) le_rfl
theorem Series.mul(hF:s.Series c n b F)(hG:s.Series c m a G):
  s.Series c (n+m) (b+a) (fun i=>F i*G i):=by
 intro j hj
 simp only[Polynomial.coeff_mul]
 refine Scale.sum (Finset.antidiagonal j)
  (fun d i=>(F i).coeff d.1*(G i).coeff d.2) ?_
 intro d hd
 have h:=Finset.mem_antidiagonal.mp hd
 have hc:=c.super d.1 d.2 (h.le.trans hj)
 rw[h] at hc
 exact((hF d.1 (by omega)).mul (hG d.2 (by omega))).enlarge (by omega) le_rfl
theorem Series.pow(hF:s.Series c n b F)(j:ℕ):
  s.Series c (j*n) (j*b) (fun i=>F i^j):=by
 induction j with
 | zero=>simpa using s.fixed (c:=c) 1
 | succ j ih=>simpa only[Nat.succ_mul,pow_succ] using ih.mul hF
theorem series_sum{α:Type}(T:Finset α)(G:α→ι→ Polynomial L)
  (hu:∀j∈T,s.Series c n b (G j)):
  s.Series c n b (fun i=> ∑j∈T,G j i):=by
 intro j hj
 simp only[Polynomial.finsetSum_coeff]
 exact Scale.sum T (fun d i=>(G d i).coeff j) fun d hd=>hu d hd j hj
end Scale
end
namespace Scale
variable{s:Scale ι}{c:Growth}{F G:ι→ Polynomial L}
variable{P:Panel}{t q E B w e:ℕ}{a:ι→ L}
/- QuartzPulseRead -/
section
theorem read(hU:s.Series c 0 E (fun i=>Polynomial.C (a i)*F i))
  (hV:s.Series c q E (fun i=>Polynomial.C (a i)*(Polynomial.X^t*G i)))
  (ha:s.Cover 0 E a)
  (hu:jdeg P≤B)(hv:degreeOf 1 P*q≤w)(he:degreeOf 3 P≤e)
  (hx:∀d∈P.support,t*d 1≤d 2):
  s.Series c w (e+B*E)
   (fun i=>Polynomial.C (a i)^B*insert (F i) (G i) (s.z i) P):=by
 have hz:=const (c:=c) (s.base (p:=Polynomial.X) (by simp:(Polynomial.X:Polynomial L).natDegree≤1))
 rw[P.as_sum]
 simp only[map_sum,Finset.mul_sum,insert_monomial]
 refine series_sum P.support (fun d i=>Polynomial.C (a i)^B*(Polynomial.C (P.coeff d) *
  (F i^(d 0)*G i^(d 1)*Polynomial.X^(d 2)*Polynomial.C (s.z i)^(d 3)))) ?_
 intro d hd
 have hd₀:=jdeg_le.mp hu d hd
 have hd₁:=(Nat.mul_le_mul_right q (le_degreeOf_of_mem_support 1 hd)).trans hv
 have hd₃:=(le_degreeOf_of_mem_support 3 hd).trans he
 have hc:=(const (c:=c) (s.scalar (P.coeff d))).mul
  (((((hU.pow (d 0)).mul (hV.pow (d 1))).mul
   ((const ha).pow (B-(d 0+d 1)))).mul (s.fixed (Polynomial.X^(d 2-t*d 1)))).mul
   (hz.pow (d 3)))
 refine(hc.enlarge ?_ ?_).mono ?_
 · simpa using hd₁
 · have h₀:=Nat.mul_le_mul_right E hd₀
   simp only[Nat.add_mul,Nat.sub_mul,zero_add,add_zero,mul_one] at h₀ ⊢
   omega
 · intro i
   rw[Polynomial.eval_X,mul_pow,mul_pow,mul_pow,←pow_mul]
   conv_rhs=>
    rw[←Nat.sub_add_cancel hd₀,pow_add,pow_add,
     ←Nat.sub_add_cancel (hx d hd),pow_add]
   ring
theorem derivative_bound(hh:Ready P):
  ∀d∈P.support,1*d 1≤d 2:=by
 intro d hd
 by_contra! he
 have hu:=jdeg_le.mp hh.jet d hd
 have hv:=degreeOf_le_iff.mp hh.slope d hd
 have hz:=Apex.face_ne hd
 rw[show d 1=1 by omega,show d 2=0 by omega] at hz
 exact hz (Apex.lead_face hh.slope ((pow_dvd_pow _ (show d 0+1≤4 by omega)).trans hh.order))
end
/- QuartzPulseStep -/
section
def prior(j:ℕ):Growth where
 J:=j
 cost i:=if i=j then 2*i-2 else 2*i-1
 super:=by intro i k h;split_ifs<;>omega
def twice(j:ℕ):Growth where
 J:=j
 cost i:=2*i
 super:=by intro i k h;omega
theorem earlier(hh:∀k<j,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Series (prior j) 0 E (fun i=>Polynomial.C (a i)*(F i).erase j):=by
 intro k hk
 change k≤j at hk
 rcases lt_or_eq_of_le hk with h|rfl
 · simpa only[Polynomial.coeff_C_mul,Polynomial.coeff_erase,prior,ite_eq_right h.ne,add_zero]
    using hh k h
 · simp only[Polynomial.coeff_C_mul,Polynomial.coeff_erase,ite_true,mul_zero]
   exact s.zero _ _
theorem Series.euler(hh:s.Series c 0 E (fun i=>Polynomial.C (a i)*F i)):
  s.Series c 0 E (fun i=>Polynomial.C (a i)*(Polynomial.X*(F i).derivative)):=by
 intro j hj
 obtain _|k:=j
 · simp only[Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero]
   exact s.zero _ _
 · have he:=(hh _ hj).mul (s.scalar ((k:L)+1))
   simpa only[Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
    mul_assoc,add_zero] using he
theorem later(hh:∀k≤j+1,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Series (twice j) 0 E (fun i=>Polynomial.C (a i)*F i) ∧
  s.Series (twice j) 1 E (fun i=>Polynomial.C (a i)*(Polynomial.X^0*(F i).derivative)):=by
 constructor
 · intro k hk
   change k≤j at hk
   simp only[Polynomial.coeff_C_mul]
   exact(hh k (by omega)).enlarge (by simp only[twice];omega) le_rfl
 · intro k hk
   change k≤j at hk
   have he:=(hh (k+1) (by omega)).mul (s.scalar ((k:L)+1))
   simpa only[Polynomial.coeff_C_mul,pow_zero,one_mul,Polynomial.coeff_derivative,
    mul_assoc,add_zero,twice,show 2*(k+1)-1=2*k+1 by omega] using he
end
/- QuartzPulseRule -/
section
theorem earlier_read(h:Ready P)(he:degreeOf 3 P≤E)
  (ha:s.Cover 0 E a)
  (hh:∀k<j,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Cover (2*j-2) (E+4*E)
   (fun i=>(a i)^4*(sample ((F i).erase j) (s.z i) P).coeff j):=by
 have hu:=earlier hh
 have hv:=hu.euler
 have hm:=read (t:=1) (G:=fun i=>Polynomial.derivative ((F i).erase j)) (q:=0)
  hu (by simpa only[pow_one] using hv) ha h.jet
  (w:=0) (by simp) he (derivative_bound h)
 have hr:=hm j le_rfl
 simp only[prior,ite_true,add_zero] at hr
 refine hr.mono fun i=> ?_
 rw[←map_pow,Polynomial.coeff_C_mul]
 rfl
theorem Cover.successor{a:ℕ}(hv:s.Cover n b v)
  (hb:b≤ s.R+a)(hu:∀i,v i=s.D.eval (s.z i)*u i):
  s.Cover (n+1) a u:=by
 obtain⟨p,hp,he⟩:=hv
 refine⟨p,by rw[Nat.succ_mul];omega,fun i=> ?_⟩
 rw[he,hu,pow_succ,mul_assoc]
end
/- QuartzPulseCurve -/
section
variable{g:ℕ}
theorem recurrence(h:Ready P)(he:degreeOf 3 P≤E)
  (hD:s.D=den P g)(hR:s.R=(g+3)*E)
  (hl:∀i,(top P).eval (s.z i)*(F i).eval 0=(line P).eval (s.z i))
  (hs:∀i,sample (F i) (s.z i) P=0)(hj:j≤g):
  s.Cover (2*j-1) E (fun i=>(top P).eval (s.z i)*(F i).coeff j):=by
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  by_cases hzero:j=0
  · subst j
    refine(s.base ((Apex.face_degree P 2 1 1).trans he)).mono fun i=> ?_
    rw[Polynomial.coeff_zero_eq_eval_zero]
    exact(hl _).symm
  have hm:j∈Icc 1 g:=mem_Icc.mpr ⟨by omega,hj⟩
  have ha:s.Cover 0 E (fun i=>(top P).eval (s.z i)):=
   s.base ((Apex.face_degree ..).trans he)
  have hx:=earlier_read h he ha (F:=F) (j:=j) (fun k hk=>ih k hk (by omega))
  have hr:=(s.base (quotient_degree he hm)).neg.mul hx
  rw[zero_add] at hr
  rw[show 2*j-1=2*j-2+1 by omega]
  refine hr.successor ?_ (fun i=> ?_)
  · have hh:=Nat.mul_le_mul_right E (show 1≤g by omega)
    rw[hR,Nat.add_mul,Nat.sub_mul]
    omega
  · rw[hD]
    linear_combination -(solved h (hl i) (hs i) hm)
theorem test{Q:Panel}(h:Ready P)(he:degreeOf 3 P≤E)
  (hD:s.D=den P g)(hR:s.R=(g+3)*E)
  (hl:∀i,(top P).eval (s.z i)*(F i).eval 0=(line P).eval (s.z i))
  (hs:∀i,sample (F i) (s.z i) P=0)(hj:j<g)
  (hu:jdeg Q≤B)(hv:degreeOf 1 Q≤w)(hq:degreeOf 3 Q≤e):
  s.Cover (2*j+w) (e+B*E) (fun i=>
   (top P).eval (s.z i)^B*(sample (F i) (s.z i) Q).coeff j):=by
 have ha:s.Cover 0 E (fun i=>(top P).eval (s.z i)):=
  s.base ((Apex.face_degree ..).trans he)
 obtain⟨hU,hV⟩:=later (F:=F) (a:=fun i=>(top P).eval (s.z i)) (j:=j)
  (fun k hk=>recurrence h he hD hR hl hs (hk.trans hj))
 have hr:=read hU hV ha hu (by simpa only[mul_one] using hv) hq (by simp)
 refine(hr j le_rfl).mono fun i=> ?_
 dsimp only
 rw[←map_pow,Polynomial.coeff_C_mul]
 rfl
end
/- QuartzPulseCode -/
section
open Module
def evaluate(s:Scale ι)(d:ℕ):Polynomial.degreeLT L (d+1) →ₗ[L] (ι→ L) where
 toFun p i:=p.val.eval (s.z i)
 map_add' p q:=by
  funext i
  simp[Polynomial.eval_add]
 map_smul' c p:=by
  funext i
  simp[Polynomial.eval_smul]
def code(s:Scale ι)(d:ℕ):=LinearMap.range (s.evaluate d)
instance finite (s:Scale ι) (d:ℕ):Module.Finite L (s.code d):=by
 unfold code
 infer_instance
theorem rank(s:Scale ι)(d:ℕ):finrank L (s.code d)≤d+1:=by
 refine(LinearMap.finrank_range_le _).trans ?_
 rw[(Polynomial.degreeLTEquiv L (d+1)).finrank_eq,finrank_pi,Fintype.card_fin]
theorem Cover.member(hu:s.Cover n b u):
  (fun i=>(s.D.eval (s.z i))^n*u i)∈s.code (n*s.R+b):=by
 obtain⟨p,hp,he⟩:=hu
 refine⟨⟨p,Polynomial.mem_degreeLT.mpr ?_⟩,funext he⟩
 by_cases hn:p=0
 · rw[hn,Polynomial.degree_zero]
   exact WithBot.bot_lt_coe _
 · exact(Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hp)
def scaleAt(s:Scale ι)(F:ι→ Polynomial L)(a:ι→ L)(j w B:ℕ):
  Panel →ₗ[L] (ι→ L) where
 toFun Q i:=(s.D.eval (s.z i))^(2*j+w)*(a i^B*(sample (F i) (s.z i) Q).coeff j)
 map_add' Q R:=by
  funext i
  simp only[map_add,Polynomial.coeff_add,mul_add,Pi.add_apply]
 map_smul' c Q:=by
  funext i
  simp only[Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
  rw[←C_mul',map_mul,sample,insert_C,Polynomial.coeff_C_mul]
  ring
end
end Scale
end
section
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
open Module
variable{f:K→ Polynomial L}{Γ:Finset K}{g E B w S h j:ℕ}
/- QuartzPulseSite -/
section
structure Site(P:Panel) (A:Frame) (f:K→ Polynomial L) (Γ:Finset K) (E g:ℕ):Prop where
 ready:0<g→Ready (A.move P)
 degree:degreeOf 3 (A.move P)≤E
 solves:Solves f Γ P
namespace Site
def misses(A:Frame)(f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun y=> ¬A.hit (f y) (label y)
def trajectory(A:Frame)(f:K→ Polynomial L)(Γ:Finset K)(y:misses A f Γ):=
 delta A (f y) (label y)
variable(H:Site P A f Γ E g)
def scale:Scale (misses A f Γ) where
 z y:=label y
 D:=den (A.move P) g
 R:=(g+3)*E
 bound:=den_degree H.degree _
def symbol(P:Panel)(A:Frame)(f:K→ Polynomial L)(Γ:Finset K)
  (y:misses A f Γ):=(top (A.move P)).eval (label y)
theorem read{Q:Panel}(hQ:Q∈box B w S h)(hj:j<g):
  H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j w B (A.move Q) ∈
   H.scale.code ((2*j+w)*((g+3)*E)+(S+B+B*E)):=by
 have hu:jdeg Q≤B:=jdeg_le.mpr fun d hd=>(mem_box.mp hQ d hd).1
 have hv:degreeOf 1 Q≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp hQ d hd).2.1
 have he:degreeOf 3 Q≤S:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp hQ d hd).2.2.1.le
 have hr:=H.ready (Nat.zero_le j |>.trans_lt hj)
 refine Scale.Cover.member (Scale.test (s:=H.scale) (F:=trajectory A f Γ)
  hr H.degree rfl rfl ?_ ?_ hj ((A.move_jdeg Q).trans hu) ((A.move_slope Q).trans hv)
  ((A.move_seed Q).trans (Nat.add_le_add he hu)))
 · intro i
   rw[trajectory,delta_zero]
   obtain⟨hi,hmiss⟩:=mem_filter.mp i.property
   exact residual_root hr (H.solves _ hi) hmiss
 · intro i
   rw[trajectory,show H.scale.z i=label i from rfl,moved,H.solves _ (mem_filter.mp i.property).1,map_zero]
end Site
end
/- QuartzPulseReport -/
section
namespace Site
variable(H:Site P A f Γ E g)
def cost(B w S E g:ℕ):ℕ:=
 g*(S+B+B*E+1)+(g*(g-1)+g*w)*((g+3)*E)
abbrev Report(B w S:ℕ) (H:Site P A f Γ E g):=
 (j:Fin g)→H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))
instance finite (B w S:ℕ):Module.Finite L (Report B w S H):=by
 unfold Report
 infer_instance
theorem twice_index(g:ℕ):2*(∑j:Fin g,j.val)=g*(g-1):=by
 rw[Fin.sum_univ_eq_sum_range (fun j=>j) g]
 induction g with
 | zero=>simp
 | succ g ih=>
  rw[sum_range_succ,mul_add,ih,Nat.add_sub_cancel]
  cases g with
  | zero=>simp
  | succ g=>rw[Nat.add_sub_cancel];ring
theorem rank(B w S:ℕ):finrank L (Report B w S H)≤cost B w S E g:=by
 let _:∀j:Fin g,Module.Free L (H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))):=
  fun _=>inferInstance
 rw[finrank_pi_fintype]
 refine(sum_le_sum (s:=univ) fun (j:Fin g) _=>
  H.scale.rank ((2*j.val+w)*((g+3)*E)+(S+B+B*E))).trans ?_
 have he:=twice_index g
 rw[sum_add_distrib,sum_add_distrib,←sum_mul,sum_add_distrib,←mul_sum,he]
 simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cost]
 exact le_of_eq (by ring)
def report(B w S h:ℕ):box B w S h →ₗ[L] Report B w S H:=
 LinearMap.pi fun j=>
  ((H.scale.scaleAt (trajectory A f Γ) (symbol P A f Γ) j.val w B).comp
   (A.move.toLinearMap.comp (box B w S h).subtype)).codRestrict _
   fun Q=>H.read Q.property j.isLt
def mark(P:Panel)(g:ℕ):Polynomial L:=top P*den P g
theorem contact{Q:box B w S h}(hq:H.report B w S h Q=0){y:K}(hy:y∈Γ)
  (hm:¬A.hit (f y) (label y))(hn:(mark (A.move P) g).eval (label y)≠0):
  (Polynomial.X-Polynomial.C A.α)^g∣sample (f y) (label y) Q.val:=by
 let i:misses A f Γ:=⟨y,mem_filter.mpr ⟨hy,hm⟩⟩
 apply Sheet.remove_taylor
 rw[←moved,Polynomial.X_pow_dvd_iff]
 intro j hj
 have hh:=congrFun (congrArg Subtype.val (congrFun hq ⟨j,hj⟩)) i
 change (den (A.move P) g).eval (label y)^(2*j+w) *
  ((top (A.move P)).eval (label y)^B *
   (sample (delta A (f y) (label y)) (label y) (A.move Q.val)).coeff j)=0 at hh
 rw[mark,Polynomial.eval_mul] at hn
 exact(mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
  (pow_ne_zero _ (right_ne_zero_of_mul hn)))).resolve_left
  (pow_ne_zero _ (left_ne_zero_of_mul hn))
end Site
end
end
end Pulse
section
open Module
namespace Discount
variable{M N D:Type} [AddCommGroup M][Module L M][AddCommGroup N][Module L N]
 [AddCommGroup D][Module L D]
/- QuartzDiscount -/
section
def inner(f:(M×N) →ₗ[L] D):=f.comp (LinearMap.inr L M N)
abbrev Space(f:(M×N) →ₗ[L] D):=D ⧸ LinearMap.range (inner f)
def outer(f:(M×N) →ₗ[L] D):M →ₗ[L] Space f:=
 (LinearMap.range (inner f)).mkQ.comp (f.comp (LinearMap.inl L M N))
theorem lift{f:(M×N) →ₗ[L] D}{x:M}(hz:outer f x=0):
  ∃y:N,f (x,y)=0:=by
 change (LinearMap.range (inner f)).mkQ (f (x,0))=0 at hz
 rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
 obtain⟨y,hy⟩:=hz
 change f (0,y)=f (x,0) at hy
 exact⟨-y,by rw[show(x,-y)=(x,0)-(0,y) by simp,map_sub,hy,sub_self]⟩
theorem rank[Module.Finite L D](f:(M×N) →ₗ[L] D)
  (hi:∀y:N,f (0,y)=0→y=0):
  finrank L (Space f)+finrank L N=finrank L D:=by
 have h:Function.Injective (inner f):=by
  intro y z he
  apply sub_eq_zero.mp
  apply hi
  change inner f (y-z)=0
  rw[map_sub,he,sub_self]
 rw[←LinearMap.finrank_range_of_inj h]
 exact Submodule.finrank_quotient_add_finrank (LinearMap.range (inner f))
end
/- QuartzDiscountTrain -/
section
open Congruence
variable{P Q:Panel}{p:Scheme}{A A':I→Frame}{q q':I→ℕ}
 {J:Switch}{a b u w S h l:ℕ}{v:I→ℕ}
def combined(P:Panel)(p:Scheme)(v q q':I→ℕ)(S h a u extra:ℕ):Prop:=
 let r:Scheme:=⟨p.B,p.w,v⟩
 (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
  (S+p.B)*(p.fullFee+r.fullFee)+fee u p.w (S+p.B) a+extra <
 S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*(p.subFee q+r.subFee q') +
  rebate u p.w (S-degreeOf 3 P) a
theorem with_shadow(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)
  (hb:Bounds p P u S h)[Module.Finite L D][Module.Finite L N]
  (chk:box p.B p.w S h →ₗ[L] D)(hd:finrank L D≤l)
  (T:(box p.B p.w S h×M) →ₗ[L] N)(hiT:∀y,T (0,y)=0→y=0)
  (hm:(S-degreeOf 3 P-p.B)*(Scheme.mk p.B p.w v).subFee q'≤finrank L M)
  (hn:finrank L N≤(S+p.B)*(Scheme.mk p.B p.w v).fullFee)
  (hc:combined P p v q q' S h a u l):
  ∃Q:box p.B p.w S h, ∃y:M, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   T (Q,y)=0∧residue J P Q.val p.B u∧chk Q=0:=by
 have hf:fits P p q S h a u (finrank L (Space T×D)):=by
  have hrk:=Discount.rank T hiT
  unfold fits
  rw[finrank_prod]
  unfold combined at hc
  dsimp only at hc
  rw[Nat.mul_add (S+p.B),Nat.mul_add (S-degreeOf 3 P-p.B)] at hc
  clear * - hd hm hn hc hrk; omega
 obtain⟨Q,hQ,ht,hs,hchk⟩:=Congruence.train hJ hi hj hv hh hb
  ((outer T).prod chk) hf
 obtain⟨y,hy⟩:=lift (f:=T) (x:=Q) (congrArg Prod.fst hchk)
 exact⟨Q,y,hQ,ht,hy,hs,congrArg Prod.snd hchk⟩
set_option profiler true in
set_option maxHeartbeats 1250000 in
theorem train(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hh':Exact A' P q')
  (hb:Bounds p P u S h)[Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)(hd:finrank L D≤l)
  (hc:combined P p v q q' S h a u l):
  ∃Q:box p.B p.w S h, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   trained₄ A' q' ⟨p.B,p.w,v⟩ P Q.val∧residue J P Q.val p.B u∧chk Q=0:=by
 let r:Scheme:=⟨p.B,p.w,v⟩
 have hr:r.regular:=hb.regular
 let T:(box p.B p.w S h×r.Extra P q' S) →ₗ[L] r.Report S:=Scheme.gridMap hr hj.le hv.le A' q' S h
 obtain⟨Q,y,hQ,ht,hy,hs,hchk⟩:= @with_shadow (r.Extra P q' S) (r.Report S) D inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance P p A q q' J a u S h l v
  hJ hi hj hv hh hb inferInstance inferInstance chk hd T
  (Scheme.gate_test hh' (hp:=hr) (hu:=hj.le) (hv:=hv.le) (h:=h) (S:=S))
  (r.extra_rank P q' S).ge (r.report_rank S) hc
 refine⟨Q,hQ,ht,?_,hs,hchk⟩
 intro i
 have hz:=Scheme.gate_zero (hp:=hr) (hu:=hj.le) (hv:=hv.le)
  (x:=(Q,y)) (A:=A') (q:=q') hy i
 rw[Scheme.gate_value,trim_zero] at hz
 exact⟨_,hz⟩
end
end Discount
end
/- QuartzPulseGroup -/
section
namespace Pulse
open Axis Axis.Flank Germ
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
open Module
variable{f:K→ Polynomial L}{Γ:Finset K}{E B w S h j:ℕ}
variable{F:I→Frame}{v:I→ℕ}(H:∀i,Site P (F i) f Γ E (v i))
abbrev Reports(B w S:ℕ):=(i:I)→ Site.Report B w S (H i)
instance finite (B w S:ℕ):Module.Finite L (Reports H B w S):=by
 unfold Reports
 infer_instance
def prices(v:I→ℕ)(B w S E:ℕ):ℕ:= ∑i,Site.cost B w S E (v i)
theorem rank(B w S:ℕ):finrank L (Reports H B w S)≤prices v B w S E:=by
 let _:∀i:I,Module.Free L (Site.Report B w S (H i)):=fun _=>inferInstance
 rw[finrank_pi_fintype]
 exact sum_le_sum fun i _=>(H i).rank B w S
def gate(B w S h:ℕ):box B w S h →ₗ[L] Reports H B w S:=
 LinearMap.pi fun i=>(H i).report B w S h
def trained(P Q:Panel)(F:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)
  (v:I→ℕ):= ∀y∈Γ, ∀i, ¬(F i).hit (f y) (label y) →
  (Site.mark ((F i).move P) (v i)).eval (label y)≠0 →
  (Polynomial.X-Polynomial.C (F i).α)^(v i)∣sample (f y) (label y) Q
theorem gate_zero{Q:box B w S h}(hq:gate H B w S h Q=0):
  trained P Q.val F f Γ v:=fun y hy i=>
 (H i).contact (Q:=Q) (congrFun hq i) hy
end Pulse
end
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDeck -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
inductive Tag where
 | n₀ | n₁ | n₂ | n₃ | mobile | once | twice | forced | five
deriving DecidableEq
namespace Tag
def main:Tag→ℕ
 | n₀=>0 | n₁=>1 | n₂=>2 | n₃=>3 | five=>5 | _=>4
def second:Tag→ℕ
 | once=>1 | twice=>2 | c=>c.main
def credit:Tag→ℕ
 | once=>1 | twice=>2 | _=>0
def moving(c:Tag):Prop:=c=mobile
def simple(c:Tag):Prop:=c= once∨c=twice
def high(c:Tag):Prop:=c=forced∨c=five
end Tag
structure Mobile(P:Panel):Prop where
 line_ne:line P≠0
 top_ne:top P≠0
 modes:∀j∈Icc 1 128,mode P j≠0
theorem Mobile.mark_ne(hm:Mobile P)(hg:g≤128):Site.mark P g≠0:=by
 refine mul_ne_zero hm.top_ne (mul_ne_zero (pow_ne_zero 3 hm.line_ne) ?_)
 refine Finset.prod_ne_zero_iff.mpr fun j hj=>hm.modes j ?_
 exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hg⟩
theorem mark_degree(he:degreeOf 3 P≤E)(g:ℕ):
  (Site.mark P g).natDegree≤(g+4)*E:=by
 exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
  ((Apex.face_degree P 4 0 0).trans he) (den_degree he g)).trans (by rw[Nat.add_mul,Nat.add_mul];omega))
structure Entry(P:Panel) (A:Frame) (n:ℕ) where
 tag:Tag
 D:Frame
 same:D.α=A.α
 main:tag.main=n
 action:xVar^tag.second∣D.shift P
 sharp:¬xVar^(tag.second+1)∣D.shift P
 mobile:tag.moving→Mobile (A.move P)
 branch:tag.simple→Branch P A D
 forced:tag.high→line (A.move P)=0∨top (A.move P)=0
theorem mode_scalar{j:ℕ}(hj:j∈Icc 1 128)(hz:mode P j=0):
  ∃c:L,c≠0∧turn P=Polynomial.C c*top P:=by
 have hj₀:=mem_Icc.mp hj
 have h₁:(j:L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j<2130706433;omega)
 have h₂:(j:L)+1≠0:=by
  rw[←Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j+1<2130706433;omega)
 refine⟨-((j:L)+1)/(j:L),div_ne_zero (neg_ne_zero.mpr h₂) h₁,?_⟩
 apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h₁)
 rw[←mul_assoc,←map_mul,mul_div_cancel₀ _ h₁,map_neg,neg_mul]
 exact eq_neg_of_add_eq_zero_right hz
end Deck
end Pressure
end Quartz72
end
/- A quartic contact has two possibilities. If the first two recurrence
coefficients are available, Pulse supplies both coefficients of a missed
solution. In the resonant case its second center is affine in the label,
so the box shifts without clearing a new denominator. -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss.Motion
open Axis Axis.Flank Germ Sheet Alternate
open Axis.Shared (Standard)
variable{P Q:Panel}{A D:Frame}{z:L}{n h E:ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}
structure Supply(P:Panel) (E:ℕ) where
 D:Standard P
 Δ:Finset K
 lots:E+1<Δ.card
 reg:∀y∈Δ,D.regular y
 irr:Irreducible P
 jet:jdeg P=4
 slope_deg:degreeOf 1 P=1
 seed:degreeOf 3 P+4≤E
namespace Supply
variable(C₀:Supply P E)
theorem derived(hs:turn (A.move P)≠0)
  (ht:xVar^4∣A.shift P):
  C₀.D.Q.eval A.α≠0:=by
 intro hz
 apply hs
 apply many_zero (Δ:=C₀.Δ)
 · have he:=C₀.lots
   exact(Apex.face_degree ..).trans_lt ((A.move_seed _).trans_lt
    ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
 · intro y hy
   obtain⟨T,hs,_⟩:=C₀.D.get_root (C₀.reg y hy)
   have ht':=(leading T C₀.jet.le C₀.slope_deg.le ht
    (ready C₀.irr C₀.jet.le C₀.slope_deg ht)).1
   rw[hs,hz,mul_zero,eq_comm] at ht'
   exact(mul_eq_zero.mp ht').resolve_left Rigid.six_nz
def other(A:Frame)(c:L):Frame:=
 ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α+A.c₀),
  A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α+A.c₁)⟩
theorem other_at(z c:L)(hs:C₀.D.Q.eval A.α≠0):
  C₀.D.Q.eval A.α*((other C₀ A c).c z-A.c z) =
   3*c*((C₀.D.N z).eval A.α+C₀.D.Q.eval A.α*A.c z):=by
 rw[C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C]
 simp only[other,Frame.c]
 field_simp
 ring
theorem branch(ht:xVar^4∣A.shift P)
  (hk:line (A.move P)≠0)(hv:top (A.move P)≠0)
  {c:L}(hn:c≠0)
  (hc:turn (A.move P)=Polynomial.C c*top (A.move P)):
  Branch P A (other C₀ A c):=by
 have hh:=ready C₀.irr C₀.jet.le C₀.slope_deg ht
 have hs:=derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
 let D:=other C₀ A c
 let R:=Polynomial.C (D.c₀-A.c₀)+Polynomial.C (D.c₁-A.c₁)*Polynomial.X
 have hd:R.natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  (by simp) (Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_C,Polynomial.natDegree_X]))
 have he (z:L):R.eval z=D.c z-A.c z:=by
  simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
   Frame.c]
  ring
 refine⟨hh,rfl,?_,hk⟩
 have hzero:top (A.move P)*R-line (A.move P)=0:=by
  apply many_zero (Δ:=C₀.Δ)
  · have hl:=C₀.lots
    have hm:=(A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    have hv':=(Apex.face_degree (A.move P) 4 0 0).trans hm
    have hk':=(Apex.face_degree (A.move P) 2 1 1).trans hm
    unfold top line
    exact(Polynomial.natDegree_sub_le ..).trans_lt
     (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
  · intro y hy
    obtain⟨T,hQ,hT⟩:=C₀.D.get_root (C₀.reg y hy)
    have hp:=fits T C₀.jet.le C₀.slope_deg.le ht hh
    rw[hT,hQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
    rw[Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
    apply mul_left_cancel₀ hs
    change _*(_*((other C₀ A c).c _-_))=_
    linear_combination (top (A.move P)).eval (label y)*other_at C₀ (label y) c hs-hp
 intro z
 have hp:=congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
 rw[Polynomial.eval_mul,he] at hp
 exact hp
end Supply
open Pulse
def marker(R:Panel):=
 if Site.mark R 2=0 then if top R=0 then line R else top R else Site.mark R 2
theorem marker_ne{R:Panel}(hr:Ready R):marker R≠0:=by
 unfold marker
 split
 · split
   · rename_i hh
     exact hr.nonempty.resolve_right (not_not.mpr hh)
   · assumption
 · assumption
theorem marker_degree{R:Panel}(he:degreeOf 3 R≤E):
  (marker R).natDegree≤6*E:=by
 unfold marker
 split
 · split
   · exact((Apex.face_degree ..).trans he).trans (by omega)
   · exact((Apex.face_degree ..).trans he).trans (by omega)
 · exact Deck.mark_degree he 2
theorem available(C₀:Supply P E)(ht:xVar^4∣A.shift P)
  (hh:Site.mark (A.move P) 2=0):
  ∃D:Frame,D.α=A.α∧ ∀(u:Polynomial L) (z:L),sample u z P=0 →
   ¬A.hit u z→(marker (A.move P)).eval z≠0→D.hit u z:=by
 have hr:=ready C₀.irr C₀.jet.le C₀.slope_deg ht
 by_cases hv:top (A.move P)=0
 · refine⟨A,rfl,fun u z hs hm hk=> ?_⟩
   rw[marker,if_pos hh,if_pos hv] at hk
   have hu:=residual_root hr hs hm
   rw[hv,Polynomial.eval_zero,zero_mul] at hu
   exact False.elim (hk hu.symm)
 by_cases hk:line (A.move P)=0
 · refine⟨A,rfl,fun u z hs hm hd=> ?_⟩
   rw[marker,if_pos hh,if_neg hv] at hd
   have hu:=residual_root hr hs hm
   rw[hk,Polynomial.eval_zero] at hu
   exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hd)
 have hz:∃j∈Icc 1 2,Pulse.mode (A.move P) j=0:=by
  by_contra! hn
  exact mul_ne_zero hv (mul_ne_zero (pow_ne_zero _ hk) (Finset.prod_ne_zero_iff.mpr hn)) hh
 obtain⟨j,hj,hj'⟩:=hz
 obtain⟨c,hc,hc'⟩:=Deck.mode_scalar (show j∈Icc 1 128 from
  mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans Dp⟩) hj'
 have hb:=C₀.branch ht hk hv hc hc'
 refine⟨_,hb.same,fun u z hs hm hd=> ?_⟩
 rw[marker,if_pos hh,if_neg hv] at hd
 exact hb.hit hs hm ((residual_root hr hs hm).symm.trans_ne
  (mul_ne_zero hd (sub_ne_zero.mpr hm)))
abbrev Width(E:ℕ):=(264*E+84)*49
abbrev Domain(E h:ℕ):=box 84 23 (264*E) h
abbrev Pad(E:ℕ):=Fin (Width E)→ L
theorem site(C₀:Supply P E)(ht:xVar^4∣A.shift P)
  (hz:Solves f Γ P)(hE:2130706434≤E)(h:ℕ):
  ∃chk:Domain E h →ₗ[L] Pad E, ∀Q,chk Q=0→ ∀y∈Γ,
   ¬A.hit (f y) (label y)→(marker (A.move P)).eval (label y)≠0 →
   (Polynomial.X-Polynomial.C A.α)^2∣sample (f y) (label y) Q.val:=by
 have hw:finrank L (Pad E)=Width E:=by rw[finrank_pi L,Fintype.card_fin]
 by_cases hm:Site.mark (A.move P) 2=0
 · obtain⟨D,hd,hr⟩:=available C₀ ht hm
   let J:Domain E h →ₗ[L] hub 84 23 (264*E+84) 2:=
    ((trim 2).comp (D.shift.toLinearMap.comp (Domain E h).subtype)).codRestrict _
     fun Q=>D.shift_room (box_strip Q.property) _
   have ha:area 84 23 2=49:=by decide+kernel
   have hle:finrank L (hub 84 23 (264*E+84) 2)≤finrank L (Pad E):=by
    rw[hw,Width,←ha]
    exact hub_rank ..
   obtain⟨φ,hφ⟩:=finrank_le_iff_exists_linearMap.mp hle
   refine⟨φ.comp J,fun Q hQ y hy hh hk=> ?_⟩
   have he:J Q=0:=hφ (hQ.trans (map_zero φ).symm)
   have he':xVar^2∣D.shift Q.val:=trim_zero.mp (congrArg Subtype.val he)
   rw[←hd]
   exact D.contact_at (hr _ _ (hz y hy) hh hk) he'
 · let H:Site P A f Γ E 2:=
    ⟨fun _=>ready C₀.irr C₀.jet.le C₀.slope_deg ht,
     (A.move_seed _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed),hz⟩
   have hle:finrank L (Site.Report 84 23 (264*E) H)≤finrank L (Pad E):=by
    rw[hw]
    exact(H.rank ..).trans (by unfold Site.cost Width;omega)
   obtain⟨φ,hφ⟩:=finrank_le_iff_exists_linearMap.mp hle
   refine⟨φ.comp (H.report 84 23 (264*E) h),fun Q hQ y hy hh hk=> ?_⟩
   rw[marker,if_neg hm] at hk
   exact H.contact (Q:=Q) (hφ (hQ.trans (map_zero φ).symm)) hy hh hk
abbrev Slots(q:I→ℕ) (E:ℕ):=
 ({i:I // i∈univ.filter (fun i=>q i=4)})→ Pad E
theorem slots_rank(q:I→ℕ)(E:ℕ):
  finrank L (Slots q E)=(264*E+84)*(quartic q*49):=by
 unfold Slots
 rw[finrank_pi_fintype]
 simp only[Pad,finrank_pi,Fintype.card_fin,sum_const,card_univ,Fintype.card_coe,
  smul_eq_mul,Width,quartic]
 ring
theorem collect{A:I→Frame}{q:I→ℕ}(C₀:Supply P E)
  (hp:Exact A P q)(hz:Solves f Γ P)(hE:2130706434≤E)(h:ℕ):
  ∃chk:Domain E h →ₗ[L] Slots q E, ∀Q,chk Q=0→ ∀i,q i=4 →
   ∀y∈Γ, ¬(A i).hit (f y) (label y)→(marker ((A i).move P)).eval (label y)≠0 →
   (Polynomial.X-Polynomial.C (A i).α)^2∣sample (f y) (label y) Q.val:=by
 let S:=univ.filter fun i=>q i=4
 have ht (i:S):xVar^4∣(A i).shift P:=by
  have hi:q i=4:=(mem_filter.mp i.property).2
  exact(pow_dvd_pow _ hi.ge).trans (hp.vanish i)
 choose chk hchk using fun i:S=>site C₀ (ht i) hz hE h
 refine⟨LinearMap.pi chk,fun Q hQ i hi=> ?_⟩
 let j:S:=⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
 exact hchk j Q (congrFun hQ j)
end Miss.Motion
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
section
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
/- QuartzMissFailure -/
section
variable{f:K→ Polynomial L}{Γ:Finset K}
def failure(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L)
  (i:I):=q i=4∧ ¬(A i).hit g z∧(marker ((A i).move P)).eval z=0
def lost(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L):=
 (univ.filter (failure P A q g z)).card
def bad(ν:ℕ)(P:Panel)(A:I→Frame)(q:I→ℕ)
  (f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>ν<lost P A q (f z) (label z)
theorem failure_bound(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(i:I):
  (Γ.filter fun z=>failure P A q (f z) (label z) i).card ≤
   if 5≤Axis.Forced.bump q i then 6*E else 0:=by
 by_cases hq:q i=4
 · rw[ite_eq_left (show 5≤Axis.Forced.bump q i by rw[Axis.Forced.bump,hq])]
   have hm:=ready hi hu hv (A:=A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
   have hd:=((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
   refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (marker_ne hm)
     label.injective.injOn ?_).trans (marker_degree hd)
   exact fun _ hz=>(mem_filter.mp hz).2.2.2
 · simp[failure,hq]
theorem bad_price(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(ν:ℕ):
  (ν+1)*(bad ν P A q f Γ).card≤cnt q 4*(6*E):=by
 rw[←Axis.Forced.bump_eq]
 exact charge_select Γ (Axis.Forced.bump q)
  (fun z=>failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end
/- QuartzMissCredit -/
section
variable{f:Polynomial L}
def weight(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (m u r:ℕ)(i:I):=
 (if (A i).hit f z then (m+if 5≤q i then u else 0) else 0) +
  if failure P A q f z i then 0 else alt (q i) r
theorem balance(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (b w m u r:ℕ):
  (boost q b w m u).credit A f z+r*quartic q =
   (∑i,weight P A q f z m u r i)+r*lost P A q f z:=by
 unfold Scheme.credit quartic lost
 rw[Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases h:failure P A q f z i
 · simp[weight,boost,h,h.1]
 · by_cases he:q i=4<;>simp[weight,boost,h,alt,he]
theorem credit(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ)
  (hr:lost P A q f z≤ν)(m u r:ℕ):
  m*target+u*(cnt q 5-μ)+r*(quartic q-ν) ≤
   ∑i,weight P A q f z m u r i:=by
 rw[Nat.mul_sub r]
 apply gain_arith (balance P A q f z 0 0 m u r) (gain_floor hs hl 0 0 m u)
  (Nat.mul_le_mul_left r hr)
 exact Nat.mul_le_mul_left _ (card_le_card fun i hi=>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(he:sample f z P=0)(hq:jdeg Q≤b)
  (ht:trained₄ A q (plan q b w m u r) P Q)
  (hg:∀i,q i=4→ ¬(A i).hit f z→(marker ((A i).move P)).eval z≠0 →
   (Polynomial.X-Polynomial.C (A i).α)^r∣sample f z Q)(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(weight P A q f z m u r i)∣sample f z Q:=by
 by_cases hm:(A i).hit f z
 · obtain⟨M,hM⟩:=ht i
   have hx:=(A i).contact_at hm hM
   rw[map_sub,map_mul,he,zero_mul,sub_zero] at hx
   rw[weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
    fun h=>h.2.1 hm)]
   exact hx
 · by_cases h₄:q i=4
   · by_cases hd:(marker ((A i).move P)).eval z=0
     · rw[weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
        zero_add,pow_zero]
       exact one_dvd _
     · rw[weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
        fun h=>hd h.2.2),zero_add]
       simpa only[alt,h₄,ite_true] using hg i h₄ hm hd
   · simp[weight,hm,alt,h₄]
end
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
/- QuartzMissTrain -/
section
theorem fixed(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hi:Irreducible P)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (hex:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:jdeg Q≤b)
  (ht:trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
  (hr:residue (bank B V F w) P Q b k)
  (hg:∀i,q i=4→ ¬(frame r B V F w i).hit (raw f z) (label z) →
   (marker ((frame r B V F w i).move P)).eval (label z)≠0 →
   (Polynomial.X-Polynomial.C (frame r B V F w i).α)^l∣sample (raw f z) (label z) Q)
  (hl:lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:lost P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hx:Pressure.ht Q<depth q m u l k a μ ν):sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
  (bank_coprime hh hz _) hj hq he
 rw[bank_value hh] at hd
 have hy:=floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
  _ (order hi hj.le hv hex he hq ht hg)
 rw[lift_degree,hh.height z hz] at hy
 exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end
/- QuartzMissReach -/
section
theorem reach(C₀:Supply P E)(hE:2130706434≤E)(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (plan q 84 23 m u 2) P k (264*E) h)
  (hd:h≤depth q m u 2 k a μ ν)
  (hl:∀z∈Γ,lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:∀z∈Γ,lost P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hc:fits P (plan q 84 23 m u 2) q (264*E) h a k ((264*E+84)*(quartic q*49))):
  let n:=84+3*23
  let c:=264*E+23*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨chk,hchk⟩:=collect C₀ hprofile hz hE h
 rw[←slots_rank] at hc
 obtain⟨V₀,hnd,hq,hr,ht⟩:= @Congruence.train P a k (264*E) _ h
  (plan q 84 23 m u 2) q (frame r B V F w) (layout hh ho) hi hu hv hprofile hb
  (Slots q E) inferInstance inferInstance inferInstance chk hc
 let Q:=V₀.val
 have hQ:Q∈box 84 23 (264*E) h:=V₀.property
 have hne:Q≠0:=by
  intro hzQ
  apply hnd
  change P∣Q
  rw[hzQ]
  exact dvd_zero _
 obtain⟨h₀,h₁,hz',hx⟩:=box_caps hQ hne
 have he':=(cancel_seed P h₁).trans
  (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hn:2≤84+3*23:=by decide
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
 intro z hz₀
 exact cancel_zero h₁ (hz z hz₀)
  (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr
   (fun i hi=>hchk V₀ ht i hi z hz₀) (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end
end
end Miss.Motion
/- QuartzMissPrice -/
section
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable(d:Stage)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
def BudgetShift(r a m b j n x h:ℕ):Prop:=
 d.s*(d.allFees j n+d₀*d.H+a*d.upper)+(d.s+d.B)*(n*d.miss) +
  r*(d.c*h+d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀))+m*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.subFees j n+d₀*d.t+d.c*(4*d₀+x)+a*d.lower)+n*(d.B*d.miss)
def AccountsShift(a m b j n x h:ℕ):Prop:=
 d₀*d.B+x≤h+d₀+d₀∧d.BudgetShift d.s a m b j n x h∧d.BudgetShift (d.s-1) a m b j n x h
def ValidShift:Prop:=
 ∀(a m n j t x h:ℕ),
  d.lo≤j→j≤d.hi→a≤21100→Motion a m n j x→t+j=n →
  d.m*target+d.u*j+d.l*t+d.k*a≤h+d.u*d.μ+d.l*d.ν →
  d.AccountsShift a m n j t x h
theorem interiorShift(hs:d.Safe)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.BudgetShift r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).fullFee+a*d.upper)+(d.s+d.B)*(quartic q*d.miss) +
   r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*((d.scheme q).subFee q+a*d.lower)+quartic q*(d.B*d.miss):=by
 have hc:=layers_cut hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=layer_floor d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.small hm hq
 rw[d.full hm]
 unfold BudgetShift at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
theorem budgetShift(hs:d.Safe)(hm:d.Match){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.AccountsShift a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (((d.s*E+d.B)*(quartic q*d.miss))):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).fullFee+Congruence.fee d.k d.w (d.s*E+d.B) a +
  ((d.s*E+d.B)*(quartic q*d.miss)) <
  d.s*E*layers d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
  Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.fee_eq hm,d.rebate_eq hm]
 have hc':quartic q*(d.B*d.miss)≤d.B*(quartic q*d.miss):=by
  rw[mul_left_comm]
 have heq:(d.s*E+d.B+d.B*E)*(quartic q*d.miss)-E*(quartic q*(d.B*d.miss)) =
   (d.s*E+d.B)*(quartic q*d.miss):=by
  rw[add_mul (d.s*E+d.B)]
  have ht:d.B*E*(quartic q*d.miss)=E*(quartic q*(d.B*d.miss)):=by ring
  rw[ht,Nat.add_sub_cancel]
 rw[←heq]
 exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE) hc'
  (d.interiorShift hs hm hq hc.1 hh hc.2.1) (d.interiorShift hs hm hq hc.1 hh hc.2.2)
def motionOne:Stage:=⟨⟨84,23,61,164,264,0,0,175,1764,83656,1610,72749,32872,280372,29578,1104,1081,254058⟩,2,26,311,2447,2185,49,8424,5819,576⟩
theorem motionOne_safe:motionOne.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionOne_match:motionOne.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionOne_valid:motionOne.ValidShift:=by
 simp only[ValidShift,Motion,AccountsShift,BudgetShift,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionOne]
 intro a m n j t x h hlo hhi ha hv ht hh
 clear * - hlo hhi ha hv ht hh; omega
end Stage
end Miss
end
namespace Miss.Motion
open Congruence Axis.Flank Germ Sheet
open Axis
open Stage
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
/- QuartzMissPrice -/
section
theorem retain{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:Solves g Γ P)(hk:cnt q 5≤ motionOne.hi)(hn:cnt q 4≤ motionOne.fourthCap):
  ∃Δ⊆Γ,Γ.card-Δ.card≤(motionOne.dropped+2524)*E ∧
   (∀z∈Δ,lost₄ A (g z) (label z) q≤ motionOne.μ) ∧
   (∀z∈Δ,lost P A q (g z) (label z)≤ motionOne.ν):=by
 let Λ:=Γ.filter fun z=> ¬motionOne.μ<lost₄ A (g z) (label z) q
 let Δ:=Λ.filter fun z=> ¬motionOne.ν<lost P A q (g z) (label z)
 have hΛ:Λ⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Λ:=filter_subset ..
 have h₁:(bad₄ motionOne.μ A q g Γ).card+Λ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have h₂:(bad motionOne.ν P A q g Λ).card+Δ.card=Λ.card:=
  card_filter_add_card_filter_not _
 refine⟨Δ,hΔ.trans hΛ,?_,fun _ hz=>le_of_not_gt (mem_filter.mp (hΔ hz)).2,
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2⟩
 have ht:=motionOne.toPlate.discard hh hi hu hv he hf hk
 have hs:=bad_price hi hu hv he hh (Γ:=Λ) (f:=g)
  (fun z hz=>hf z (hΛ hz)) motionOne.ν
 have hb:=Nat.mul_le_mul_right (6*E) hn
 change 312*_≤_ at hs
 change _≤131248*(6*E) at hb
 rw[add_mul]
 clear * - h₁ h₂ ht hs hb; omega
end
/- QuartzMissPrice -/
section
open Axis.Shared
theorem close(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (C:Centered P)
  (hord:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4≤ht P-4*d₀)
  (hr:cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀))
  (hj:cnt q 5≤175)(hl:391972*E<Γ.card):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hc:=Stage.motion (cnt_le q 3) hn hord
  (show B.natDegree≤a+5547 by have:=hh.upper;omega) hr
 have hx:=Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
 have hn':cnt q 4≤ motionOne.fourthCap:=by
  exact le_min (cnt_le q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
 obtain⟨D⟩:=standard C
 obtain⟨Λ,_,hs,hreg⟩:=keep D hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE (hc.2.2.1.trans (by omega))
 let C₀:Supply P E:=⟨D,Λ,by omega,fun y hy=>(hreg y hy).1,hi,hu,hv,he⟩
 obtain⟨Δ,hΔ,hcost,hu',hv'⟩:=retain hprofile hi hu.le hv he hz hj hn'
 have hva:=motionOne_valid _ _ _ _ _ _ _ (Nat.zero_le _) hj ha hc
  (count_four q) (motionOne.lower_bound q a)
 have hd:=motionOne.budgetShift motionOne_safe motionOne_match hq ha hE
  (show degreeOf 3 P≤E by omega) (quartic_ht hu) hva
 have ht:=reach (m:=61) (u:=164) (k:=26) (h:=motionOne.altitude q a)
  C₀ hE hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (motionOne.bounds motionOne_safe ha hE hx q)
  le_rfl hu' hv' hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate (s:=264) (w:=23) hE (show 84+3*23≤448 by decide)
   (show(10000+89000*(84+3*23-1))*(264+23)+10000*(motionOne.dropped+2524)
    ≤ 10000*391970 by decide) hcost ht)
end
end Miss.Motion
end Pressure
end
end Quartz72
end
/- Quartic contacts far from the small-count estimate admit the
two-term interpolation bound already used in the moving case. -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace Pressure
namespace Miss.Stage
open Axis
def dense:Stage:=⟨⟨84,23,61,164,264,3,0,5000,1764,83656,1610,72749,32872,280372,29578,1104,1081,254058⟩,2,26,90,2447,2185,49,8424,5819,576⟩
theorem dense_safe:dense.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem dense_match:dense.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem dense_valid{a m n j t x h:ℕ}(ha:a≤21100)(hm:m≤ sites)
  (hn:100000≤n)(hj:j≤325)(ht:t+j=n)(hx:n≤x)
  (hx':x≤136000)(ho:m+j+n+n≤d₀+3*x)
  (hh:dense.m*target+dense.u*j+dense.l*t+dense.k*a ≤
   h+dense.u*dense.μ+dense.l*dense.ν):
  dense.Accounts a m n j t x h:=by
 simp only[Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,dense] at *
 clear * - ha hm hn hj ht hx hx' ho hh; omega
end Miss.Stage
open Axis Miss.Stage Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P:Panel}{q:I→ℕ}{E:ℕ}
theorem paid_ordered(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:Solves (raw f) Γ P)(hq:∀i,q i≤5)(hh:Exact (frame r B V F w) P q)
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀)):
  Γ.card≤391972*E:=by
 by_cases hc:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀
 · exact hg.ordered_far hi hu hv hb he hE hf hq hh ha hc
 by_cases h0:Γ.card≤391972*E
 · exact h0
 obtain⟨Δ,hΔ,hs,hreg⟩:=Forced.large hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE
 obtain⟨z,hz⟩:=card_pos.mp (show 0<Δ.card by omega)
 have hn:=(hreg z hz).1
 rw[sample_fixed (crown_fixed hu.le) 0 (raw f z)] at hn
 have hx:=crown_cap hh hg.injective (hg.degree z (hΔ hz)) hn hu.le hv.le
 have hsize:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hj:cnt q 5≤325:=by omega
 have hlim:ht P≤900000:=by unfold d₀ at *;omega
 have hcap:cnt q 4≤dense.fourthCap:=by
  change cnt q 4≤136073
  omega
 exact dense.price dense_safe dense_match h ho hΓ hg hi hu hv hh hf he hE hq
  (hj.trans Dp) hlim hcap (dense_valid hsize (cnt_le q 3) (by omega)
   hj (Miss.count_four q) hx (by omega) ha (dense.lower_bound q a))
theorem paid_nonaffine(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:Solves (raw f) Γ P){x y z:L}(hn:triangle P x y z≠0):
  Γ.card≤391972*E:=by
 obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
 exact paid_ordered h ho hΓ hg hi hu hv hb he hE hf hq hh (triangle_bound hh hg.injective hu.le hv.le hn)
namespace Axis
theorem last_of_center(hx:Input r g t B V F a w)(hE:2130706434≤E)
  (h:CenterCase r g t B V F w E):Last r g t B V F w E 3 391972:=by
 intro f Γ P ho hΓ hg hp hi hu hv hb he _
 by_cases ht:∀a b c,triangle P a b c=0
 · rcases center_or_small hg hu.le hb he hE ht with hc|hc
   · omega
   obtain⟨C⟩:=hc
   obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
   rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
     (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hl|hl
   · exact h ho hΓ hg hp hi hu hv hb he hq hh C hl
   · exact paid_ordered hx ho hΓ hg hi hu hv hb he hE hp hq hh hl
 · push Not at ht
   obtain⟨a,b,c,ht⟩:=ht
   exact paid_nonaffine hx ho hΓ hg hi hu hv hb he hE hp ht
end Axis
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable{H:Law}{f:Decoders}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzProjectTall -/
section
theorem center_tall(h:Input r g t B V F a w)(hE:2130706434≤E)
  (hc:Tall h E)(ho:Output B V F g f w t)(hΓ:Γ⊆t)
  (hg:GridData (frame r B V F w) (raw f) Γ)(hp:Solves (raw f) Γ P)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P+4≤E)
  (htall:1000000000≤degreeOf 3 P)
  (hq:∀i,q i≤5)(hh:Exact (frame r B V F w) P q)(C:Centered P)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4):
  Γ.card≤391972*E:=by
 rcases index_or_price hg hi hu hv hb he hE hp hq hh ht with hcost|⟨hn,hx,_,hz⟩
 · exact hcost.trans (Nat.mul_le_mul_right _ Dp)
 by_cases hl:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204896*1476+2052*min (Pressure.ht P-4*d₀) 268700
 · exact(hg.wide_sharp hi hu hv hh hp hE (by omega) hq hl).trans
    (Nat.mul_le_mul_right _ Dp)
 by_cases hbad:Γ.card≤391972*E
 · exact hbad
 have hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0:=by
  by_contra! hneg
  obtain⟨z,hz',y,hy',hw⟩:=hneg
  have hm:=wedge_cap h hh hu.le hv.le hz' hy' hw
  apply hbad
  by_cases hj0:cnt q 5≤175
  · exact Miss.Motion.close h ho hΓ hg hi hu hv hb hh hp he hE hq C ht hx hm hj0
     (lt_of_not_ge hbad)
  · exact Miss.Stage.moving hj0 h ho hΓ hg hi hu hv hh hp he hE hq ht hx hm
 rcases fixed_cap h hΓ hg hh (show degreeOf 3 P≤E by omega) hE hu.le hv.le hb hw
  with hsmall|hnx
 · omega
 by_cases hrow:2*cnt q 3+cnt q 4+2*cnt q 5 ≤
   3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree
 · exact price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hrow
 have hc':EqualMoments h P:=fun h₁ h₂ hw U T hs=>
  compatible h hh hg hu hv.le hrow hw h₁ h₂ U T hs
 rcases Forced.pressure hg hh hi hu hv hb he hE hp hq ht (lt_of_not_ge hl) hn.le hx hz
  with hs|⟨h₁,h₂,h₃,hf⟩
 · exact hs
 obtain⟨D⟩:=standard C
 obtain⟨z,hz,U,hU,hN,hI,hf',htip⟩:=chosen D hg hh hi hu hv hb he hE hp ht
  (lt_of_not_ge hl) hx hf
 by_cases hjoint:2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree
 · exact joint_price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hjoint
 have hlim:Pressure.ht P-4*d₀≤305835:=by
  have ht₁:=cnt_le q 3
  have ht₂:=cnt_le q 4
  have ht₃:=cnt_le q 5
  unfold sites d₀ at *
  omega
 obtain⟨hd,Δ,hΔ,hs,hy⟩:=many h hΓ hg hu hv hb he hE hh hlim hjoint hw hc' D hz U hU hN hf'
  (lt_of_not_ge hbad)
 exact False.elim <| hc ⟨f,Γ,P,q,ho,hΓ,hg,hp,hi,hu,hv,hb,he,hq,hh,ht,hn,hnx,lt_of_not_ge hl,h₁,h₂,h₃,
  lt_of_not_ge hrow,lt_of_not_ge hjoint,hw,hc',hf,D,z,hz,U,hU,hN,hI,hf',htip,hd,Δ,hΔ,hs,hy,hE,
  lt_of_not_ge hbad⟩ htall
end
/- QuartzProjectReduction -/
section
theorem piece_tall(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hp:Solves (raw f) Γ P)(hi:Irreducible P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Irreducible H)(hvH:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(huH:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:seedDegree H≤E)
  (hc:Counts g Γ H)(hl:Tall h E):
  Γ.card≤391972*E:=by
 by_cases hb:degreeOf 0 (slope P)≤2
 · refine quartic_piece ho h hΓ hg hp hi hu hv hb he hE Dp ?_
   intro _ _ _ _ _ _ _ _ _ _ _ _ hn
   omega
 have hud:=slope_deg P
 have hu':jdeg P=4:=by omega
 have hb':degreeOf 0 (slope P)=3:=by omega
 by_cases htall:degreeOf 3 P<1000000000
 · exact(short_price h ho hΓ hh hvH hw huH ha hs hE hc hi.ne_zero hv.le hu htall hp).trans
    (Nat.mul_le_mul_right E Dp)
 by_cases ht:∀a b c,Pressure.triangle P a b c=0
 · rcases center_or_small hg hu hb' he hE ht with hsmall|hcenter
   · omega
   obtain⟨C⟩:=hcenter
   obtain⟨q,hq,hq'⟩:=exists_profile₄ (frame r B V F w) hi hu hv
   rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
     (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hlim|hlim
   · exact center_tall h hE hl ho hΓ hg hp hi hu' hv hb' he (le_of_not_gt htall) hq hq' C hlim
   · exact paid_ordered h ho hΓ hg hi hu' hv hb' he hE hp hq hq' hlim
 · push Not at ht
   obtain⟨a,b,c,ht⟩:=ht
   exact paid_nonaffine h ho hΓ hg hi hu' hv hb' he hE hp ht
theorem grid_tall(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hf:Solves (raw f) Γ P)(hn:P≠0)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Irreducible H)(hvH:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(huH:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:seedDegree H≤E)
  (hc:Counts g Γ H)(hl:Tall h E):
  Γ.card≤(391972+28)*E:=by
 rw[Nat.add_mul]
 by_cases hz:degreeOf 1 P=0
 · have hm:degreeOf 3 P≤E:=by omega
   have hc:=hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
    Dp Dp hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=find_slope (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:jdeg Q+jdeg R≤4:=by
  rw[←show jdeg (Q*R)=jdeg Q+jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hzR:degreeOf 1 R=0:=by omega
 let Δ:=Γ.filter fun z=>sample (raw f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (raw f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':Solves (raw f) Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':Solves (raw f) Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R≤4 by omega))
  (show degreeOf 3 R≤E by omega) Dp Dp hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 have hprice:=piece_tall ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
  (by omega) hE hh hvH hw huH ha hs (fun z hz=>hc z (hΔ hz)) hl
 clear * - hE hr hsize hprice; omega
end
end Shared
end Axis
end Pressure
/- QuartzProjectDirect -/
section
namespace Pressure
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{E:ℕ}
theorem tall_bound(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hE:2130706434≤E)(hn:Irreducible H)
  (hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(ha:degreeOf 2 H≤450000)
  (he:seedDegree H+9≤E)(hc:Counts g Γ H)(hl:Axis.Shared.Tall h E):
  Γ.card≤392000*E:=by
 obtain⟨f,hf⟩:=output_exists h
 have ht:=bank_transfer h hf
 have hs:degreeOf 0 (pderiv 1 H)≤3:=by
  have:=slope_degree H
  omega
 obtain⟨P,hp,hu,hv',hb,hz,hP⟩:=raw_quartic hn.ne_zero
  (ha.trans_lt Dp) hx hv.le hs le_rfl hc
 obtain⟨Q,hq,hj,hl',_,hd,hQ⟩:=
  ht.shift₄ hΓ hp hv' hu hb (show degreeOf 3 P+9≤E by omega) hP
 have hg:GridData (frame r B V F w) (raw f) t:=
  ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz=>hf.degree h hz,
   fun _ hz=>hf.hits h hz,ht.valuePrices h⟩
 exact Axis.Shared.grid_tall hf h hΓ (hg.mono hΓ) hQ hq hj hl' hd hE hn hv hw hx ha
  (by omega) hc hl
end Pressure
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.quartic_of_tall(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(ha:degreeOf 2 H≤450000)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H)
  (hl:Pressure.Axis.Shared.Tall h (p*b+(degreeOf 2 H+100))):
  Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=by
 exact Pressure.tall_bound h hΓ (by unfold Soft.Twist.p;omega) hn hx hv hw ha
  (by unfold seedDegree Soft.Twist.p;omega) hc hl
end
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
section
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
/- QuartzDeckType -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}(C₀:Axis.Shared.Fixed h E)
theorem simple_entry(hb:Branch P A D):Nonempty (Entry P A 4):=by
 obtain⟨n,hlo,hhi,h₀,h₁⟩:=hb.exact
 rcases (show n=1∨n=2 by omega) with rfl|rfl
 · exact⟨⟨.once,D,hb.same,rfl,h₀,h₁,by simp[Tag.moving],fun _=>hb,by simp[Tag.high]⟩⟩
 · exact⟨⟨.twice,D,hb.same,rfl,h₀,h₁,by simp[Tag.moving],fun _=>hb,by simp[Tag.high]⟩⟩
theorem classify(hn:n≤5)
  (h₀:xVar^n∣A.shift C₀.P)(h₁:¬xVar^(n+1)∣A.shift C₀.P):
  Nonempty (Entry C₀.P A n):=by
 interval_cases n
 · exact⟨⟨.n₀,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₁,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₂,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₃,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · by_cases hf:line (A.move C₀.P)=0∨top (A.move C₀.P)=0
   · exact⟨⟨.forced,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],fun _=>hf⟩⟩
   by_cases hd:∃D,Branch C₀.P A D
   · obtain⟨D,hD⟩:=hd
     exact simple_entry hD
   have hm:Mobile (A.move C₀.P):=by
    obtain⟨hk,hl⟩:=not_or.mp hf
    refine⟨hk,hl,fun j hj hz=> ?_⟩
    obtain⟨c,hc,ht⟩:=mode_scalar hj hz
    exact hd ⟨_,branch C₀ h₀ hk hl hc ht⟩
   exact⟨⟨.mobile,A,rfl,rfl,h₀,h₁,fun _=>hm,by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · refine⟨⟨.five,A,rfl,rfl,h₀,h₁,by simp[Tag.moving],by simp[Tag.simple],fun _=>Or.inl ?_⟩⟩
   rw[A.shift_scale] at h₀
   exact Apex.vanish_high (r:=4) ((A.move_slope _).trans C₀.slope_deg.le) h₀ Dp
theorem classify_all:Nonempty (∀i,Entry C₀.P (frame r B V F w i) (C₀.q i)):=by
 exact⟨fun i=>Classical.choice
  (classify C₀ (C₀.max i) (C₀.exact_order.vanish i) (C₀.exact_order.exactOrder i))⟩
end
/- QuartzDeckMiss -/
section
namespace Entry
variable(e:Entry P A n){u:Polynomial L}
def fixedMark(P:Panel)(A:Frame):Polynomial L:=
 if line (A.move P)=0 then top (A.move P) else line (A.move P)
theorem fixedMark_ne(hh:Ready (A.move P)):fixedMark P A≠0:=by
 rw[fixedMark]
 split
 · exact hh.nonempty.resolve_left (not_not.mpr ‹_›)
 · assumption
theorem fixedMark_bound(he:degreeOf 3 (A.move P)≤E):
  (fixedMark P A).natDegree≤E:=by
 rw[fixedMark]
 split<;>exact(Apex.face_degree ..).trans he
theorem forced_miss(hs:sample u z P=0)(hf:e.tag.high)(hh:Ready (A.move P))
  (hm:¬A.hit u z):(fixedMark P A).eval z=0:=by
 have he:=residual_root hh hs hm
 rcases e.forced hf with hk|hl
 · rw[fixedMark,ite_eq_left hk]
   rw[hk,Polynomial.eval_zero] at he
   exact(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hm)
 · rw[hl,Polynomial.eval_zero,zero_mul] at he
   rw[fixedMark]
   split
   · rw[hl,Polynomial.eval_zero]
   · exact he.symm
def stationary(e:Entry P A n)(u:Polynomial L)(z:L):Prop:=
 ¬A.hit u z∧(e.tag.simple∨e.tag.high)∧(fixedMark P A).eval z=0
def variableMiss(g:ℕ)(u:Polynomial L)(z:L):Prop:=
 ¬A.hit u z∧e.tag.moving∧(Site.mark (A.move P) g).eval z=0
theorem at_branch(hs:sample u z P=0)(hf:e.tag.simple)(hm:¬A.hit u z)
  (hx:¬e.stationary u z):e.D.hit u z:=by
 refine(e.branch hf).hit hs hm ?_
 intro hz
 apply hx
 exact⟨hm,Or.inl hf,by rw[fixedMark,ite_eq_right (e.branch hf).active,hz]⟩
theorem order_ge(hf:e.tag.simple∨e.tag.high∨e.tag.moving):4≤n:=by
 rw[←e.main]
 unfold Tag.simple Tag.high Tag.moving at hf
 rcases hf with (h|h)|(h|h)|h<;>rw[h]<;>decide
theorem ready_here(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:xVar^n∣A.shift P)(hf:e.tag.simple∨e.tag.high∨e.tag.moving):
  Ready (A.move P):=
 ready hi hu hv ((pow_dvd_pow _ (e.order_ge hf)).trans hh)
theorem alt_credit(hs:sample u z P=0)(hm:¬A.hit u z)(hx:¬e.stationary u z):
  ∃D:Frame,D.α=A.α∧D.hit u z∧xVar^e.tag.credit∣D.shift P:=by
 by_cases hf:e.tag.simple
 · have ht:e.tag.credit=e.tag.second:=by
    rcases hf with h|h<;>rw[h]<;>rfl
   exact⟨_,e.same,e.at_branch hs hf hm hx,ht ▸ e.action⟩
 · have ht:e.tag.credit=0:=by
    cases h:e.tag<;>simp[h,Tag.simple,Tag.credit] at hf ⊢
   rw[ht]
   exact Projection.Allowed.zero A P u z
end Entry
end
/- QuartzDeckPlan -/
section
structure Plan where
 B:ℕ
 w:ℕ
 m:ℕ
 k:ℕ
 bM:ℕ
 b₁:ℕ
 b₂:ℕ
 b₄:ℕ
 b₅:ℕ
namespace Plan
variable(d:Plan)(c:Tag)
def bonus:Tag→ℕ
 | .mobile=>d.bM
 | .once=>d.b₁
 | .twice=>d.b₂
 | .forced=>d.b₄
 | .five=>d.b₅
 | _=>0
def gain:=d.bonus c+d.k*c.credit
def pay:=d.m+d.gain c-d.k*c.main
def pulse:=if c.moving then d.bM else 0
def backup:=if c.simple then d.bonus c else 0
def penalty:=max (max (d.gain .once) (d.gain .twice)) (max d.b₄ d.b₅)
theorem ordinary(h:¬ c.simple)(h':¬ c.moving)(h'':¬ c.high):
  d.bonus c=0:=by
 cases c<;>simp[Tag.simple,Tag.moving,Tag.high,bonus] at *
theorem stationary(h:c.simple∨c.high):d.gain c≤d.penalty:=by
 rcases h with (rfl|rfl)|(rfl|rfl)
 · exact le_trans (le_max_left _ _) (le_max_left _ _)
 · exact le_trans (le_max_right _ _) (le_max_left _ _)
 · simp only[gain,bonus,Tag.credit,mul_zero,add_zero]
   exact le_trans (le_max_left _ _) (le_max_right _ _)
 · simp only[gain,bonus,Tag.credit,mul_zero,add_zero]
   exact le_trans (le_max_right _ _) (le_max_right _ _)
def primary(t:I→Tag):Scheme:=⟨d.B,d.w,fun i=>d.pay (t i)⟩
def alternate(t:I→Tag):Scheme:=⟨d.B,d.w,fun i=>d.backup (t i)⟩
variable(e:Entry P A n)(u:Polynomial L)(z:L)
def borrow:=if A.hit u z then n else if e.stationary u z then 0 else e.tag.credit
def earn:=if A.hit u z then d.pay e.tag else
 if e.stationary u z∨e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem point:
  (if A.hit u z then d.m else 0)+d.gain e.tag ≤
  d.earn e u z+d.k*borrow e u z +
   (if e.stationary u z then d.penalty else 0) +
   (if e.variableMiss d.bM u z then d.bM else 0):=by
 by_cases hh:A.hit u z
 · rw[ite_eq_left hh,earn,ite_eq_left hh,borrow,ite_eq_left hh,pay,e.main]
   omega
 rw[ite_eq_right hh,earn,ite_eq_right hh,borrow,ite_eq_right hh,zero_add]
 by_cases hx:e.stationary u z
 · simp only[ite_eq_left hx]
   have hp:=d.stationary _ hx.2.1
   omega
 simp only[ite_eq_right hx,add_zero]
 by_cases hy:e.variableMiss d.bM u z
 · rw[ite_eq_left hy]
   have hb:e.tag= .mobile:=hy.2.1
   rw[gain,hb,bonus]
   omega
 · rw[ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
   omega
end Plan
end
end
section
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{n g l E:ℕ}{z:L}
variable{u:Polynomial L}{f:K→ Polynomial L}{Γ:Finset K}{d:Plan}
/- QuartzDeckCards -/
section
def Cards(P:Panel)(A:I→Frame)(q:I→ℕ):= ∀i,Entry P (A i) (q i)
namespace Cards
variable(R:Cards P A q)
def tags(i:I):=(R i).tag
def alt(i:I):=(R i).D
def second(i:I):=(R.tags i).second
def mobile(d:Plan)(i:I):=d.pulse (R.tags i)
theorem exact:Exact R.alt P R.second:=
 ⟨fun i=>(R i).action,fun i=>(R i).sharp⟩
def stationary(u:Polynomial L)(z:L)(i:I):=(R i).stationary u z
def drift(d:Plan)(u:Polynomial L)(z:L)(i:I):=(R i).variableMiss d.bM u z
def fixedLoss(u:Polynomial L)(z:L):=(univ.filter (R.stationary u z)).card
def movingLoss(d:Plan)(u:Polynomial L)(z:L):=(univ.filter (R.drift d u z)).card
theorem sites(d:Plan)(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hp:Solves f Γ P)
  (i:I):Pulse.Site P (A i) f Γ E (R.mobile d i):=by
 refine⟨?_,((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he),hp⟩
 intro hn
 have hm:(R i).tag.moving:=by
  by_contra h
  simp[mobile,tags,Plan.pulse,h] at hn
 exact(R i).ready_here hi hu hv (hh.vanish i) (Or.inr (Or.inr hm))
theorem allowed(hh:Exact A P q)(hp:sample u z P=0):
  Projection.Allowed A P u z (fun i=>Plan.borrow (R i) u z):=by
 intro i
 dsimp only[Plan.borrow]
 split
 · exact⟨A i,rfl,by assumption,hh.vanish i⟩
 · split
   · exact Projection.Allowed.zero _ _ _ _
   · exact(R i).alt_credit hp (by assumption) (by assumption)
def pay(d:Plan)(u:Polynomial L)(z:L)(i:I):=d.earn (R i) u z
def gain(d:Plan):= ∑i,d.gain (R.tags i)
theorem sum_condition(d:Plan)(u:Polynomial L)(z:L):
  d.m*score A u z+R.gain d ≤
   (∑i,R.pay d u z i)+d.k*(∑i,Plan.borrow (R i) u z) +
    d.penalty*R.fixedLoss u z+d.bM*R.movingLoss d u z:=by
 have ht:=Finset.sum_le_sum (s:=univ) (fun i _=>d.point (R i) u z)
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at ht
 unfold score gain pay movingLoss fixedLoss stationary drift tags
 rw[Nat.mul_comm d.m,Nat.mul_comm d.penalty,Nat.mul_comm d.bM]
 exact ht
end Cards
end
namespace Cards
variable(R:Cards P A q)
/- QuartzDeckContact -/
section
theorem trained_at{p:Scheme}(ht:trained₄ A q p P Q)(hp:sample u z P=0)
  (i:I)(hh:(A i).hit u z):
  (Polynomial.X-Polynomial.C (A i).α)^p.need i∣sample u z Q:=by
 obtain⟨M,hM⟩:=ht i
 have he:=(A i).contact_at hh hM
 rwa[map_sub,map_mul,hp,zero_mul,sub_zero] at he
theorem contact(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q){y:K}(hy:y∈Γ)(hp:sample (f y) (label y) P=0)
  (ht:trained₄ A q (d.primary R.tags) P Q)
  (ht':trained₄ R.alt R.second (d.alternate R.tags) P Q)
  (hm:Pulse.trained P Q A f Γ (R.mobile d))(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(R.pay d (f y) (label y) i)∣sample (f y) (label y) Q:=by
 let e:=R i
 rw[pay,Plan.earn]
 split
 · exact trained_at ht hp i (by assumption)
 · rename_i hmiss
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hn
     obtain⟨hx,hy'⟩:=not_or.mp hn
     by_cases hs:e.tag.simple
     · have hd:=trained_at ht' hp i (e.at_branch hp hs hmiss hx)
       have ha:(R.alt i).α=(A i).α:=e.same
       have hb:(d.alternate R.tags).need i=d.bonus (R i).tag:=
        ite_eq_left hs
       rwa[ha,hb] at hd
     by_cases hm':e.tag.moving
     · have hz:(Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y)≠0:=by
        have hd:R.mobile d i=d.bM:=ite_eq_left hm'
        rw[hd]
        exact fun hh=>hy' ⟨hmiss,hm',hh⟩
       have hh:=hm y hy i hmiss hz
       have hb:R.mobile d i=d.bonus (R i).tag:=by
        unfold mobile tags Plan.pulse
        change (if e.tag.moving then d.bM else 0)=d.bonus e.tag
        rw[ite_eq_left hm',show e.tag= .mobile from hm']
        rfl
       rwa[hb] at hh
     have hf:¬ e.tag.high:=by
      intro he
      have hr:=e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
      exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
     rw[d.ordinary _ hs hm' hf,pow_zero]
     exact one_dvd _
theorem credit{μ ν:ℕ}(hh:Exact A P q)(hp:sample u z P=0)
  (ha:target≤ score A u z)(hl:Projection.Loan A P u z)
  (hs:R.fixedLoss u z≤μ)(hm:R.movingLoss d u z≤ν):
  d.m*target+R.gain d≤(∑i,R.pay d u z i)+d.k*ht P+d.penalty*μ+d.bM*ν:=by
 exact(Nat.add_le_add_right (Nat.mul_le_mul_left d.m ha) _).trans
  ((R.sum_condition d u z).trans
   (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left d.k (hl _ (R.allowed hh hp))) _) (Nat.mul_le_mul_left _ hs))
    (Nat.mul_le_mul_left _ hm)))
end
/- QuartzDeckLoss -/
section
def count(t:I→Tag)(s:Tag→ Prop):=(univ.filter fun i=>s (t i)).card
def still(c:Tag):Prop:=c.simple∨c.high
theorem debit{s:Tag→ Prop}(U:K→I→ Prop)
  {m:ℕ}(hh:∀i,(Γ.filter fun y=>U y i).card≤ if s (R.tags i) then E else 0):
  (m+1)*(Γ.filter fun y=>m<(univ.filter (U y)).card).card≤count R.tags s*E:=by
 let j (i:I):=if s (R.tags i) then 5 else 0
 have he (i:I):5≤j i↔s (R.tags i):=by by_cases h:s (R.tags i)<;>simp[j,h]
 unfold count
 simpa only[he] using charge_select Γ j U (m:=m) (E:=E)
  (fun i=>by simpa only[he] using hh i)
theorem fixed_debit(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(f:K→ Polynomial L)
  (Γ:Finset K)(μ:ℕ):
  (μ+1)*(Γ.filter fun y=>μ<R.fixedLoss (f y) (label y)).card ≤
   count R.tags still*E:=by
 refine R.debit (fun y=>R.stationary (f y) (label y)) ?_
 intro i
 split
 · rename_i hf
   have hp:(R i).tag.simple∨(R i).tag.high∨(R i).tag.moving:=
    Or.imp_right Or.inl hf
   have hr:=(R i).ready_here hi hu hv (hh.vanish i) hp
   have hd:=((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (Entry.fixedMark_ne hr) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (Entry.fixedMark_bound hd)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.stationary (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
theorem mobile_debit(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K)(ν:ℕ):
  (ν+1)*(Γ.filter fun y=>ν<R.movingLoss d (f y) (label y)).card ≤
   count R.tags Tag.moving*((d.bM+4)*E):=by
 refine R.debit (fun y=>R.drift d (f y) (label y)) ?_
 intro i
 split
 · rename_i hf
   have hn:=(R i).mobile hf
   have he':=((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (hn.mark_ne hd) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (mark_degree he' _)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.drift d (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
end
end Cards
end
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzDeckReach -/
section
variable{f:Decoders}
def usage(n c:ℕ):=10000*n+10000*c+89000*(n-1)*c
theorem debit_price{j n μ E:ℕ}(hh:(μ+1)*j≤n*E):
  j≤((n+μ)/(μ+1))*E:=by
 have hle:n≤(μ+1)*((n+μ)/(μ+1)):=by
  have hm:=Nat.mod_lt (n+μ) (show 0<μ+1 by omega)
  have he:=Nat.mod_add_div (n+μ) (μ+1)
  omega
 apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ μ)
 exact hh.trans ((Nat.mul_le_mul_right E hle).trans (by rw[mul_assoc]))
end
/- QuartzDeckPrice -/
section
variable{f:Decoders}{s n o:ℕ}
def lost(d:Plan)(t:I→Tag)(μ ν:ℕ):=
 (Cards.count t Cards.still+μ)/(μ+1) +
  (Cards.count t Tag.moving*(d.bM+4)+ν)/(ν+1)
theorem price{e:ℕ}(hmin:1000000000≤e)(hE:e≤E)(hn:n≤448)
  (hprice:(10000+89000*(n-1))*s+10000*(o+1)≤10000*391863):
  usage n (s*e+n)+10000*(o*E)≤10000*(391863*E):=by
 have hsmall:10000*n+10000*n+89000*(n-1)*n≤10000*E:=by
  have hc:=Nat.mul_le_mul (show n-1≤448 by omega) hn
  rw[mul_assoc]
  omega
 have hs:=Nat.mul_le_mul_right E hprice
 rw[add_mul,mul_assoc _ (o+1),add_mul o 1,one_mul] at hs
 have h₁:=Nat.mul_le_mul_left ((10000+89000*(n-1))*s) hE
 unfold usage
 calc
  _=10000*n+10000*n+89000*(n-1)*n+(10000+89000*(n-1))*s*e+10000*(o*E):=by ring
  _≤_:=by
   rw[mul_assoc 10000 391863] at hs
   rw[Nat.mul_add 10000 (o*E) E] at hs
   omega
end
end
end Deck
namespace Projection
open Module Miss
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
open Axis.Shared
/- QuartzProjectSeparate -/
section
abbrev Band:=Polynomial Poly
def Split(P Q:Panel):Prop:= ∃b R,
 zp b*P=R+zVar^(40000000+4)*Q∧degreeOf 3 R<40000000
theorem split_companion(hn:P≠0)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hh:ht P<900001)(he:40000004≤degreeOf 3 P):
  ∃J:Companion P,Split P J.Q:=by
 obtain⟨b,hb,hl,hg⟩:=gap P (l:=900001) (r:=4) (k:=40000000) Dp
 have h₀:zp b*P≠0:=mul_ne_zero (zp_ne hb) hn
 have hd:∀d∈(zp b*P).support,d 3<40000000∨40000000+4≤d 3:=fun _=>blank hu hv hh hg
 obtain⟨R,Q,hq,hR,h₁,h₂⟩:=cut (by decide:0<40000000) hd
 obtain⟨hr,hr',hrv,hrs⟩:=sub_caps h₁
 obtain⟨htt,hj,hv',hs⟩:=sub_caps h₂
 obtain⟨h₃,h₄,h₅⟩:=zp_caps b
 have hj':jdeg (zp b*P)=jdeg P:=by
  rw[jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b)=0 from h₃,zero_add]
  rfl
 have ht':ht (zp b*P)=ht P:=by
  rw[ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b)=0 from h₅,zero_add]
  rfl
 have hQ:Q≠0:=by
  intro hz
  rw[hz,mul_zero,add_zero] at hq
  rw[←hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
  omega
 have hd':degreeOf 3 Q<degreeOf 3 P:=by
  rw[degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
   degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
  have hs':=zp_degree b
  omega
 have hpn:zVar^(40000000+4)*Q≠0:=mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
 refine⟨⟨Q,fun hd=>hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩,b,R,hq,hR⟩
 · have hs:jdeg Q≤jdeg (zVar^(40000000+4)*Q):=by
    rw[jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (hj.trans (hj'.le.trans hu))
 · exact(deg_dvd 1 (dvd_mul_left ..) hpn).trans
    (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
 · have hs:ht Q≤ht (zVar^(40000000+4)*Q):=by
    rw[ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (htt.trans ht'.le)
 · exact fun A _=>inherits hq hR (hr'.trans (hj'.le.trans hu)) A
def expand(u:Poly):Panel →+* Band:=
 eval₂Hom (Polynomial.C.comp Polynomial.C)
  ![Polynomial.C u,Polynomial.C u.derivative,Polynomial.C Polynomial.X,Polynomial.X]
theorem expand_eval(u:Poly)(P:Panel)(z:L):
  (expand u P).eval (Polynomial.C z)=sample u z P:=by
 have h:((Polynomial.evalRingHom (Polynomial.C z)).comp (expand u))=sample u z:=by
  ext i<;>simp only[RingHom.comp_apply,Polynomial.coe_evalRingHom,expand,sample,insert,
   eval₂Hom_C,eval₂Hom_X',Polynomial.eval_C]
  fin_cases i<;>simp
 exact DFunLike.congr_fun h P
theorem expand_degree(u:Poly)(P:Panel):
  (expand u P).natDegree≤degreeOf 3 P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 rw[expand,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
 change (Polynomial.C (Polynomial.C (P.coeff d)) *
  ((Polynomial.C u:Band)^d 0*Polynomial.C u.derivative^d 1 *
    Polynomial.C Polynomial.X^d 2*Polynomial.X^d 3)).natDegree≤_
 rw[←map_pow Polynomial.C,←map_pow Polynomial.C,←map_pow Polynomial.C,
  ←map_mul Polynomial.C,←map_mul Polynomial.C]
 refine(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
 rw[Polynomial.natDegree_X_pow]
 exact le_degreeOf_of_mem_support _ hd
end
/- QuartzProjectGate -/
section
structure Gate(D:Panel→ Panel):Prop where
 simple:∀P Q,D (P+Q)=D P+D Q
 pure:∀(b:Poly) Q,D (zp b*Q)=zp b*D Q
 degree:∀P,degreeOf 3 (D P)≤degreeOf 3 P
theorem Gate.iter{D:Panel→ Panel}(g:Gate D)(i:Fin 4)(hi:i=0∨i=1):
  Gate (fun P=>pderiv i (D P)):=by
 refine⟨fun P Q=>by rw[g.simple,map_add],fun b Q=> ?_,
  fun P=>(degreeOf_pderiv_le ..).trans (g.degree P)⟩
 have h:degreeOf i (zp b)=0:=by
  rcases hi with rfl|rfl
  · exact Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg b).le)
  · exact Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg b).le)
 rw[g.pure,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h,zero_mul,zero_add]
theorem gate_slope:Gate slope:=
 (show Gate id from ⟨fun _ _=>rfl,fun _ _=>rfl,fun _=>le_rfl⟩).iter 1 (Or.inr rfl)
theorem gate_tip:Gate tip:=
 (gate_slope.iter 0 (Or.inl rfl)).iter 0 (Or.inl rfl)
theorem gate_crown:Gate crown:=gate_tip.iter 0 (Or.inl rfl)
variable{D:Panel→ Panel}{H J:Band}
def equation(u:Poly)(D:Panel→ Panel)(H J:Band)(P:Panel):=
 H*expand u (D P)-J*expand u (crown P)
theorem equation_bound(u:Poly)(g:Gate D)(hh:H.natDegree≤3)
  (hj:J.natDegree≤3)(P:Panel):
  (equation u D H J P).natDegree≤degreeOf 3 P+3:=by
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · rw[Nat.add_comm]
   exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hh ((expand_degree ..).trans (g.degree _)))
 · rw[Nat.add_comm]
   exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hj ((expand_degree ..).trans (gate_crown.degree _)))
theorem seed_eq(u:Poly)(g:Gate D)(hh:H.natDegree≤3)
  (hj:J.natDegree≤3){Δ:Finset K}(hc:degreeOf 3 P+3<Δ.card)
  (he:∀y∈Δ,H.eval (Polynomial.C (label y))*sample u (label y) (D P) =
   J.eval (Polynomial.C (label y))*sample u (label y) (crown P)):
  equation u D H J P=0:=by
 by_contra hn
 have hi:Function.Injective (fun y=>Polynomial.C (label y)):=
  Polynomial.C_injective.comp label.injective
 refine hc.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
  hi.injOn ?_).trans (equation_bound u g hh hj _))
 intro y hy
 rw[equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
  expand_eval,expand_eval,he y hy,sub_self]
theorem split_eq(u:Poly)(g:Gate D)(hh:H.natDegree≤3)(hj:J.natDegree≤3)
  (hs:Split P Q)(he:equation u D H J P=0):equation u D H J Q=0:=by
 obtain⟨b,R,hr,hk⟩:=hs
 have hp:equation u D H J (zp b*P)=0:=by
  unfold equation at *
  rw[g.pure,gate_crown.pure,map_mul,map_mul]
  linear_combination expand u (zp b)*he
 rw[hr] at hp
 have hc:equation u D H J R+Polynomial.X^(40000000+4)*equation u D H J Q=0:=by
  unfold equation at *
  rw[g.simple,gate_crown.simple,←zp_X,←map_pow,g.pure,gate_crown.pure,map_add,map_add,
   map_mul,map_mul,map_pow,zp_X,map_pow,show expand u zVar=Polynomial.X from eval₂Hom_X' ..] at hp
  linear_combination hp
 by_contra hn
 have ht:=equation_bound u g hh hj R
 rw[eq_neg_of_add_eq_zero_left hc,Polynomial.natDegree_neg,
  Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,Polynomial.natDegree_X_pow] at ht
 omega
end
end Projection
namespace Axis
section
open Sheet
namespace Shared
/- QuartzProjectPhase -/
section
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
theorem moment_form(W:Root P (label z))(hu:jdeg P≤4)
  (hv:degreeOf 1 P≤1)(u:Poly):
  6*W.Q^2*sample u (label z) (slope P) =
   W.I₀+3*W.adjust u*central W+W.R*W.adjust u^3:=by
 rw[W.identity hu hv u,central_eq W hu hv u]
 ring
def side{S:Type} [CommRing S](I H G R f N:S):=
 I*f^3+H*f^2*N+G^3*R*N^3
theorem side_identity(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hf:J.form 0 0=0)(ht:J.tangent 0 0=0)(u:Poly):
  (6*J.W.Q^3*J.g^3*J.W.R)*sample u (label y) (slope P) =
   side J.W.I₀ (3*J.g*central J.W) J.g J.W.R J.f (J.Y₀.adjust u) *
   sample u (label y) (crown P):=by
 have h₀:=J.phase_of_form hu hv hf
 have h₁:J.f^2*J.Y₀.R*central J.W=J.g^2*J.W.R*central J.Y₀:=by
  apply sub_eq_zero.mp
  apply(mul_eq_zero.mp (show J.other=0 by rw[←J.other_eq hu hv 0 0,ht,mul_zero])).resolve_left J.bn
 have h₂:=moment_form J.Y₀ hu hv u
 rw[J.same] at h₂
 rw[sample_fixed (crown_fixed hu) u 0,←J.Y₀.lead,J.same,side]
 linear_combination J.W.Q*J.g^3*J.W.R*h₂-J.W.Q*h₀ -
  3*J.W.Q*J.g*J.Y₀.adjust u*h₁
open Projection
def affineBand(a b:Poly):Band:=Polynomial.C a+Polynomial.X*Polynomial.C (b-a)
theorem affine_deg(a b:Poly):(affineBand a b).natDegree≤1:=by
 apply(Polynomial.natDegree_add_le ..).trans
 exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
theorem affine_eval(a b:Poly)(z:L):(affineBand a b).eval (Polynomial.C z) =
  a+Polynomial.C z*(b-a):=by simp[affineBand]
theorem side_degree(I H G R:Poly){f N:Band}(hf:f.natDegree≤1)(hN:N.natDegree≤1):
  (side (Polynomial.C I) (Polynomial.C H) (Polynomial.C G) (Polynomial.C R) f N).natDegree≤3:=by
 unfold side
 refine(Polynomial.natDegree_add_le ..).trans (max_le
  ((Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
 · refine(Polynomial.natDegree_C_mul_le ..).trans ?_
   rw[Polynomial.natDegree_pow]
   omega
 · rw[mul_assoc]
   refine(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
   rw[Polynomial.natDegree_pow]
   omega
 · rw[←map_pow Polynomial.C,←map_mul Polynomial.C]
   refine(Polynomial.natDegree_C_mul_le ..).trans ?_
   rw[Polynomial.natDegree_pow]
   omega
end Link
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzProjectAligned -/
section
open Projection Link
variable{G:Panel}
theorem ample:degreeOf 3 C₀.P+3<C₀.Δ.card:=by
 have:=C₀.seed
 have:=C₀.size
 have:=C₀.reduction
 have:=C₀.lower
 omega
theorem tip_relation(hs:Split C₀.P G)(z:L):
  C₀.D.Q*sample 0 z (tip G)=C₀.D.N z*sample 0 z (crown G):=by
 let H:=Polynomial.C C₀.D.Q
 let J:=affineBand (C₀.D.N 0) (C₀.D.N 1)
 have hh:H.natDegree≤3:=by simp[H]
 have hj:J.natDegree≤3:=(affine_deg ..).trans Dp
 have hp:Projection.equation 0 tip H J C₀.P=0:=by
  refine seed_eq _ gate_tip hh hj C₀.ample fun y _=> ?_
  dsimp only[H,J]
  rw[Polynomial.eval_C,affine_eval,←C₀.D.affine]
  exact C₀.D.identity _
 have hq:=congrArg (Polynomial.eval (Polynomial.C z)) (split_eq _ gate_tip hh hj hs hp)
 dsimp only[Projection.equation,H,J] at hq
 rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,expand_eval,
  Polynomial.eval_zero,Polynomial.eval_C,affine_eval,←C₀.D.affine] at hq
 exact sub_eq_zero.mp hq
theorem slope_relation(hs:Split C₀.P G)(z:L)(u:Poly):
  sample u z (slope G)*sample u z (crown C₀.P) =
  sample u z (slope C₀.P)*sample u z (crown G):=by
 let Z₀:=Sheet.lift (F C₀.z)
 let H:=6*C₀.U.Q^3*Z₀^3*C₀.U.R
 let L₀:=affineBand (Sheet.lift (F 0)) (Sheet.lift (F 1))
 let N:=affineBand (C₀.D.N 0+C₀.D.Q*u) (C₀.D.N 1+C₀.D.Q*u)
 let J:=side (Polynomial.C C₀.U.I₀) (Polynomial.C (3*Z₀*central C₀.U))
  (Polynomial.C Z₀) (Polynomial.C C₀.U.R) L₀ N
 have hj:J.natDegree≤3:=side_degree _ _ _ _ (affine_deg ..) (affine_deg ..)
 have hh:(Polynomial.C H:Band).natDegree≤3:=by simp
 have hp:Projection.equation u slope (Polynomial.C H) J C₀.P=0:=by
  refine seed_eq _ gate_slope hh hj C₀.ample fun y hy=> ?_
  obtain⟨_,_,T,hT,hq,hw,hf,ht⟩:=C₀.pairs y hy
  have hl:L₀.eval (Polynomial.C (label y))=Sheet.lift (F y):=by
   rw[affine_eval,h.affine y,map_add,map_mul,lift_C,map_sub]
  have hn:N.eval (Polynomial.C (label y))=T.adjust u:=by
   rw[affine_eval,Root.adjust,hq,C₀.sameQ,hT,C₀.D.affine (label y)]
   ring
  simp only[J,side,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,
   Polynomial.eval_pow,hl,hn]
  exact(Link.join h hq hw).side_identity C₀.jet.le C₀.slope_deg.le hf ht u
 have he (D:Panel) (hd:Projection.equation u slope (Polynomial.C H) J D=0):
   H*sample u z (slope D)=J.eval (Polynomial.C z)*sample u z (crown D):=by
  have he:=congrArg (Polynomial.eval (Polynomial.C z)) hd
  rw[Projection.equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,
   expand_eval,Polynomial.eval_zero,Polynomial.eval_C] at he
  exact sub_eq_zero.mp he
 have hZ:Z₀≠0:=by
  intro he
  have hc:=lift_clean (h.safe C₀.z (C₀.sub C₀.chosen)) 0
  rw[show Sheet.lift (F C₀.z)=0 from he,Polynomial.eval_zero] at hc
  exact hc rfl
 have hn:H≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero Root.six_ne
  (pow_ne_zero _ C₀.U.q_ne)) (pow_ne_zero _ hZ)) C₀.U.r_ne
 apply mul_left_cancel₀ hn
 rw[←mul_assoc,←mul_assoc,he G (split_eq _ gate_slope hh hj hs hp),he C₀.P hp]
 ring
end
/- QuartzProjectWitness -/
section
open Projection
def Reject(i:I):=C₀.Γ.filter fun y=>
 Flank.line ((frame r B V F w i).move C₀.P)≠0 ∧
 (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y)=0
theorem reject_le(i:I):(C₀.Reject i).card≤E:=by
 by_cases hn:Flank.line ((frame r B V F w i).move C₀.P)≠0
 · have hd:=((frame r B V F w i).move_seed _).trans
    ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2)).trans ((Apex.face_degree ..).trans hd)
 · simp[Reject,hn]
theorem reject_budget:(univ.biUnion C₀.Reject).card≤262144*E:=by
 apply card_biUnion_le.trans
 refine(sum_le_sum fun i _=>C₀.reject_le i).trans ?_
 rw[sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
def Exc(J:Companion C₀.P):=
 C₀.Γ.filter fun y=>sample (raw C₀.f y) (label y) J.Q=0
theorem exc_budget(J:Companion C₀.P):(C₀.Exc J).card≤109*E:=by
 have he:degreeOf 3 C₀.P≤E:=(Nat.le_add_right ..).trans C₀.seed
 have hd:=(cancel_seed C₀.P J.slope).trans
  (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
 have hΩ:C₀.Exc J⊆C₀.Γ:=filter_subset ..
 have hc:=C₀.grid.values hΩ (cancel_ne C₀.irr C₀.slope_deg J.slope J.independent)
  (cancel_low C₀.slope_deg.le _ _) (cancel_degree₄ C₀.jet.le J.jet J.slope) hd
  Dp Dp (fun z hz=>
   cancel_zero J.slope (C₀.solves z (hΩ hz)) (mem_filter.mp hz).2)
 have:=C₀.lower
 omega
structure Witness where
 J:Companion C₀.P
 split:Split C₀.P J.Q
 y:K
 hy:y∈C₀.Δ
 active:sample (raw C₀.f y) (label y) J.Q≠0
 T:Root C₀.P (label y)
 same:T.Q=C₀.U.Q
 center:T.N=C₀.D.N (label y)
 square:Sheet.lift B^2∣T.R
 phase:Sheet.lift B^2∣T.I₀
 inert:T.I₀≠0
 regular:∀i,Flank.line ((frame r B V F w i).move C₀.P)≠0 →
  (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y)≠0
private theorem covered{ι:Type} [Fintype ι](D:ι→Finset K)(j:ι){y:K}
  (hy:y∈D j)(S:Finset K)(hd:y∉S ∪ univ.biUnion D):False:=
 hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem witness(hs:1000000000≤degreeOf 3 C₀.P):Nonempty (Witness C₀):=by
 have ht:ht C₀.P<900001:=by
  have:=C₀.ordered
  have:=cnt_le C₀.q 3
  have:=cnt_le C₀.q 4
  have:=cnt_le C₀.q 5
  unfold sites d₀ at *
  omega
 obtain⟨J,hJ⟩:=split_companion C₀.irr.ne_zero C₀.jet.le C₀.slope_deg.le ht (by omega)
 have hi:(C₀.Exc J ∪ univ.biUnion C₀.Reject).card<(C₀.Ω ∩ C₀.Φ).card:=by
  have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
  have:=card_le_card hu
  have:=card_union_add_card_inter C₀.Ω C₀.Φ
  have:=C₀.many_squares
  have:=C₀.many_phases
  have:=C₀.reduction
  have:=C₀.lower
  have:=C₀.size
  have:=h.cap
  have:=(card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
  omega
 obtain⟨y,hy,hr⟩:=exists_mem_notMem_of_card_lt_card hi
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.paid hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.phase_ne hy
 rw[C₀.phase_eq T hT hN] at hp hn
 refine⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩⟩
 · exact fun hf=>hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
 · intro i hi h₀
   have hh:y∈C₀.Reject i:=mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
   exact covered C₀.Reject i hh (C₀.Exc J) hr
end
end Fixed
end
end Shared
end
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
/- QuartzProjectMate -/
section
structure Mate(W:Root P (label y)) where
 G:Panel
 R:Poly
 jet:jdeg P≤4
 slope_cap:degreeOf 1 P≤1
 width:jdeg G≤4
 bound:degreeOf 1 G≤1
 height:ht G≤ht P
 lead:R*W.Q=sample 0 (label y) (crown G)
 low:R*W.N=sample 0 (label y) (tip G)
 contact:∀(A:Frame) (n:ℕ),xVar^n∣A.shift P→xVar^n∣A.shift G
 align:∀u,W.R*sample u (label y) (slope G)=R*sample u (label y) (slope P)
 active:∃u,sample u (label y) P=0∧sample u (label y) G≠0
namespace Shared.Fixed
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}{C₀:Fixed h E}(U:Witness C₀)
theorem Witness.mate:Nonempty (Mate U.T):=by
 have he:=C₀.tip_relation U.split (label U.y)
 rw[←U.center,←C₀.sameQ,←U.same] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩⟩
 · apply mul_left_cancel₀ U.T.q_ne
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.slope_relation U.split (label U.y) u
   rw[sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
    ←U.T.lead,←ht] at hh
   apply mul_left_cancel₀ U.T.q_ne
   linear_combination hh
end Shared.Fixed
namespace Mate
variable(D:Mate W)
theorem asRoot(hR:D.R≠0):∃V:Root D.G (label y),
  V.Q=W.Q∧V.N=W.N∧V.R=D.R:=by
 have hd:D.R.natDegree+W.Q.natDegree≤ht D.G-4*d₀:=by
  rw[←Polynomial.natDegree_mul hR W.q_ne,D.lead]
  exact(sample_degree (f:=0) (by simp) _ _).trans (crown_ht D.G)
 refine⟨⟨W.Q,W.N,D.R,W.q_ne,hR,W.primitive,D.lead,D.low,hd,?_⟩,rfl,rfl,rfl⟩
 by_cases he:W.N=0
 · rw[he,Polynomial.natDegree_zero]
   omega
 rw[←Polynomial.natDegree_mul hR he,D.low]
 exact(sample_degree (f:=0) (by simp) _ _).trans ((tip_ht D.G).trans
  (by unfold d₀;omega))
theorem radius:D.R.natDegree+Link.radius W≤ht P-4*d₀:=by
 by_cases hR:D.R=0
 · rw[hR,Polynomial.natDegree_zero,zero_add]
   exact(Nat.le_add_left ..).trans (Link.radius_le W)
 obtain⟨V,hQ,hN,hR⟩:=D.asRoot hR
 have hh:=Link.radius_le V
 rw[Link.radius,hQ,hN,hR] at hh
 exact hh.trans (Nat.sub_le_sub_right D.height _)
end Mate
end
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
/- QuartzBiformSize -/
section
def Low(u:Poly)(j n:ℕ):Prop:=u≠0→u.natDegree+j≤n
theorem Low.sub(hu:Low u j n)(hv:Low v j n):Low (u-v) j n:=by
 by_cases h:v=0
 · rwa[h,sub_zero]
 by_cases h':u=0
 · rw[h',zero_sub]
   intro _
   rw[Polynomial.natDegree_neg]
   exact hv h
 intro _
 apply(Nat.add_le_add_right (Polynomial.natDegree_sub_le ..) _).trans
 rw[←max_add_add_right]
 exact max_le (hu h') (hv h)
theorem Low.mul(hu:Low u j n)(hv:v.natDegree≤k):Low (v*u) j (n+k):=by
 intro hn
 have:=hu (right_ne_zero_of_mul hn)
 exact(Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.pure(hu:Low u j n)(hk:k≤j):Low u k n:=fun he=>
 (Nat.add_le_add_left hk _).trans (hu he)
def Small(M:Band)(n:ℕ):Prop:= ∀i,Low (M.coeff i) (i*d₀) n
theorem Small.extend(hM:Small M n)(hn:n≤ m):Small M m:=
 fun i hi=>(hM i hi).trans hn
theorem Small.sub(hM:Small M n)(hN:Small N n):Small (M-N) n:=by
 intro i
 rw[Polynomial.coeff_sub]
 exact(hM i).sub (hN i)
theorem Small.mul(hM:Small M n)(hu:u.natDegree≤k):
  Small (Polynomial.C u*M) (n+k):=by
 intro i
 rw[Polynomial.coeff_C_mul]
 exact(hM i).mul hu
theorem Small.term(u:Poly)(h:u.natDegree+j*d₀≤n):
  Small (Polynomial.C u*Polynomial.X^j) n:=by
 intro i
 rw[Polynomial.coeff_C_mul_X_pow]
 split
 · subst i
   exact fun _=>h
 · exact fun hn=>(hn rfl).elim
theorem Small.sum{ι:Type}(s:Finset ι)(f:ι→Band)
  (hf:∀i∈s,Small (f i) n):Small (∑i∈s,f i) n:=by
 intro k
 rw[Polynomial.finsetSum_coeff]
 intro hn
 obtain⟨i,hi,he⟩:=exists_ne_zero_of_sum_ne_zero hn
 have h₀:=hf i hi k he
 have hd:(∑i∈s,(f i).coeff k).natDegree≤n-k*d₀:=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=>by
   by_cases hc:(f i).coeff k=0
   · rw[hc,Polynomial.natDegree_zero]
     exact Nat.zero_le _
   · exact Nat.le_sub_of_add_le (hf i hi k hc)
 omega
end
/- QuartzBiformPanel -/
section
def base(a z:L)(d:Exp):Poly:=
 Polynomial.C (a*0^d 1*z^d 3)*Polynomial.X^d 2
def value(z:L)(P:Panel):Band:=
 ∑d∈P.support,Polynomial.C (base (P.coeff d) z d)*Polynomial.X^d 0
theorem value_bound(P:Panel)(z:L):(value z P).natDegree≤jdeg P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 exact(Nat.le_add_right ..).trans (jdeg_index hd)
theorem value_small(P:Panel)(z:L):Small (value z P) (ht P):=by
 refine Small.sum _ _ fun d hd=>Small.term _ ?_
 have h:(base (P.coeff d) z d).natDegree≤d 2:=by
  refine(Polynomial.natDegree_C_mul_le ..).trans ?_
  rw[Polynomial.natDegree_X_pow]
 have:=height_index hd
 rw[grade] at this
 unfold d₀ at *
 omega
theorem value_eval(P:Panel)(z:L)(f:Poly):
  (value z P).eval f=insert f 0 z P:=by
 conv_rhs=>rw[P.as_sum,map_sum]
 rw[value,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun d _=> ?_
 simp only[base,insert_monomial,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,map_zero,Polynomial.eval_zero]
 ring
theorem decompose(hv:degreeOf 1 P≤1)(z:L)(f:Poly):
  sample f z P=(value z P).eval f+f.derivative*sample f z (slope P):=by
 rw[Flank.slope_as_sub hv,value_eval,sample]
 rw[P.as_sum,map_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have hh:=degreeOf_le_iff.mp hv d hd
 rw[insert_monomial,insert_monomial,insert_monomial]
 rcases show d 1=0∨d 1=1 by omega with he|he<;>rw[he]<;>ring
end
end Biform
/- QuartzBiformMate -/
section
namespace Mate
variable(D:Mate W)
open Biform
def form:=Polynomial.C W.R*value (label y) D.G-Polynomial.C D.R*value (label y) P
theorem form_eval(f:Poly):D.form.eval f =
  W.R*sample f (label y) D.G-D.R*sample f (label y) P:=by
 rw[form,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C,decompose D.slope_cap,decompose D.bound]
 linear_combination -f.derivative*D.align f
theorem form_ne:D.form≠0:=by
 obtain⟨u,h₁,h₂⟩:=D.active
 intro he
 have hm:=D.form_eval u
 rw[he,Polynomial.eval_zero,h₁,mul_zero,sub_zero] at hm
 exact mul_ne_zero W.r_ne h₂ hm.symm
theorem degree:D.form.natDegree≤4:=
 (Polynomial.natDegree_sub_le ..).trans (max_le
  ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.width))
  ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.jet)))
theorem small:Small D.form (4*d₀+2*(ht P-4*d₀)-Link.radius W):=by
 have:=Link.radius_le W
 have:=D.radius
 have:=D.height
 exact(((value_small D.G (label y)).mul (le_refl W.R.natDegree)).extend (by omega)).sub
  (((value_small P (label y)).mul (le_refl D.R.natDegree)).extend (by omega))
open Link (knot)
variable{A:Frame}{q n:ℕ}
def Shares(A:Frame)(n:ℕ):=knot A^n∣W.R∧knot A^n∣D.R
theorem shares₀(A:Frame):D.Shares A 0:=by simp[Shares]
theorem shares₄(ht:xVar^4∣A.shift P):D.Shares A 1:=by
 unfold Shares
 rw[pow_one]
 refine⟨W.trace₄ A D.jet D.slope_cap ht,?_⟩
 by_cases hr:D.R=0
 · rw[hr];exact dvd_zero _
 obtain⟨V,hQ,hN,hR⟩:=D.asRoot hr
 rw[←hR]
 exact V.trace₄ A D.width D.bound (D.contact A _ ht)
theorem shares_bad(hg:¬ W.Good A)
  (h:∀G,degreeOf 1 G≤1→xVar^q∣A.shift G→xVar^n∣A.shift (tip G))
  (ht:xVar^q∣A.shift P):D.Shares A n:=by
 refine⟨W.irregular A D.jet D.slope_cap (h P D.slope_cap ht) hg,?_⟩
 by_cases hr:D.R=0
 · rw[hr];exact dvd_zero _
 obtain⟨V,hQ,hN,hR⟩:=D.asRoot hr
 rw[←hR]
 refine V.irregular A D.width D.bound (h _ D.bound (D.contact A _ ht)) ?_
 simpa only[Root.Good,Root.adjust,hQ,hN] using hg
theorem shares₃(hg:¬ W.Good A)(ht:xVar^3∣A.shift P):D.Shares A 1:=
 D.shares_bad hg (fun _=>A.tip_dvd₃) ht
theorem shares₅(hg:¬ W.Good A)(ht:xVar^5∣A.shift P):D.Shares A 2:=
 D.shares_bad hg (fun _=>A.tip_dvd₅) ht
theorem hit_order(hs:D.Shares A n)(ht:xVar^q∣A.shift P){f:Poly}(hf:A.hit f (label y)):
  knot A^(q+n)∣D.form.eval f:=by
 rw[D.form_eval,pow_add,mul_comm (knot A^q)]
 exact dvd_sub (mul_dvd_mul hs.1 (A.contact_at hf (D.contact A _ ht)))
  (mul_dvd_mul hs.2 (A.contact_at hf ht))
end Mate
end
end
end Axis
end Pressure
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformCenter -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
section
open Link (radius knot)
variable(W:Root P (label y))
section
def axis:Band:=Polynomial.C W.N+Polynomial.C W.Q*Polynomial.X
theorem axis_eval(u:Poly):(axis W).eval u=W.adjust u:=by
 simp[axis,Root.adjust]
def project(n:ℕ)(M:Band):Poly:=
 ∑i∈M.support,M.coeff i*(-W.N)^i*W.Q^(n-i)
theorem project_bound(hM:M.natDegree≤n)(h:Small M m):
  (project W n M).natDegree≤ m+n*radius W:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=> ?_
 have hx:=h i (Polynomial.mem_support_iff.mp hi)
 have hi':=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
 obtain⟨h₁,h₂⟩:=Link.radius_eq W
 refine Polynomial.natDegree_mul_le.trans
  ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_neg]
 have hu:=Nat.mul_le_mul_left i h₁
 have hv:=Nat.mul_le_mul_left (n-i) h₂
 rw[Nat.mul_add] at hu
 have he:i*radius W+(n-i)*radius W=n*radius W:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hi']
 omega
theorem axis_term(u:Poly)(hi:j≤n):
  axis W∣Polynomial.C W.Q^n*(Polynomial.C u*Polynomial.X^j) -
   Polynomial.C (u*(-W.N)^j*W.Q^(n-j)):=by
 have hh:axis W∣(Polynomial.C W.Q*Polynomial.X)^j -
   (Polynomial.C (-W.N):Band)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[map_neg,sub_neg_eq_add,add_comm]
  exact dvd_refl _
 have hm:(Polynomial.C W.Q:Band)^n=Polynomial.C W.Q^j*Polynomial.C W.Q^(n-j):=by
  rw[←pow_add,Nat.add_sub_of_le hi]
 rw[hm,map_mul,map_mul,map_pow,map_pow]
 convert dvd_mul_of_dvd_right hh (Polynomial.C u*Polynomial.C W.Q^(n-j)) using 1
 rw[mul_pow]
 ring
theorem axis_remainder(hM:M.natDegree≤n):
  axis W∣Polynomial.C W.Q^n*M-Polynomial.C (project W n M):=by
 unfold project
 conv_rhs=>lhs;rhs;rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum,mul_sum,←sum_sub_distrib]
 refine Finset.dvd_sum fun i hi=>axis_term W _ ?_
 exact(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
end
/- QuartzBiformDivide -/
section
theorem coprime_axis:IsRelPrime (axis W) (Polynomial.C W.Q):=by
 intro D ha hd
 have hs:=Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr W.q_ne)
 rw[Polynomial.natDegree_C] at hs
 have he:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
 rw[he] at ha hd ⊢
 apply IsUnit.map
 refine W.primitive ?_ ?_
 · simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
 · simpa[axis] using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha 0
theorem axis_degree:(axis W).natDegree=1:=by
 rw[axis,Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul_X _ W.q_ne]
 rw[Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ W.q_ne]
 decide
theorem axis_nonzero:axis W≠0:=by
 intro h
 have he:=axis_degree W
 rw[h,Polynomial.natDegree_zero] at he
 contradiction
theorem axis_dvd(hM:M.natDegree≤n)(h:project W n M=0):axis W∣M:=by
 have he:=axis_remainder W hM
 rw[h,map_zero,sub_zero] at he
 exact(coprime_axis W).pow_right.dvd_of_dvd_mul_left he
theorem project_mod(hM:M.natDegree≤n)(u:Poly):
  W.adjust u∣W.Q^n*M.eval u-project W n M:=by
 have he:=map_dvd (Polynomial.evalRingHom u) (axis_remainder W hM)
 simpa only[Polynomial.coe_evalRingHom,axis_eval,Polynomial.eval_sub,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_C] using he
theorem project_good{A:Frame}(hM:M.natDegree≤n)(hg:W.Good A)
  (hk:1≤k)(h:∀f,A.hit f (label y)→knot A^k∣M.eval f):
  knot A^k∣project W n M:=by
 obtain⟨f,hf,hh⟩:=W.right_lift A hg hk
 apply(dvd_sub_right (dvd_mul_of_dvd_right (h f hf) (W.Q^n))).mp
 exact hh.trans (project_mod W hM f)
theorem project_vertical{t:Poly}(hd:Polynomial.C t∣M):
  t∣project W n M:=by
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
 exact(Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd i
end
/- QuartzBiformQuotient -/
section
theorem Low.useFactor(h:Low u (j+k) n)(hv:v.natDegree≤k):Low (v*u) j n:=by
 intro he
 have:=h (right_ne_zero_of_mul he)
 exact(Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.dropFactor(h:Low (v*u) j n)(hv:v≠0):Low u (j+v.natDegree) n:=by
 intro he
 have hh:=h (mul_ne_zero hv he)
 rw[Polynomial.natDegree_mul hv he] at hh
 omega
theorem axis_coeff(M:Band)(i:ℕ):
  (axis W*M).coeff (i+1)=W.N*M.coeff (i+1)+W.Q*M.coeff i:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
theorem axis_const(M:Band):
  (axis W*M).coeff 0=W.N*M.coeff 0:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
theorem divide_small(h:Small (axis W*M) n)(i:ℕ):
  Low (M.coeff i) (i*d₀+(d₀+radius W)) n:=by
 let Ok (j:ℕ):=Low (M.coeff j) (j*d₀+(d₀+radius W)) n
 let S:=M.support.filter fun j=> ¬Ok j
 have hh (j:ℕ) (hj:¬Ok j):j∈S:=mem_filter.mpr
  ⟨Polynomial.mem_support_iff.mpr (fun he=>hj (fun hn=>(hn he).elim)),hj⟩
 by_contra hi
 have hs:S.Nonempty:=⟨i,hh i hi⟩
 obtain⟨hN,hQ⟩:=Link.radius_eq W
 by_cases he:W.Q.natDegree=radius W
 · let j:=S.max' hs
   have hj':Ok (j+1):=by
    by_contra hn
    exact Nat.not_succ_le_self j (le_max' S _ (hh _ hn))
   have h₁:=h (j+1)
   rw[axis_coeff] at h₁
   have h₂:=h₁.sub (Low.useFactor hj' hN)
   rw[add_sub_cancel_left] at h₂
   have h₃:=h₂.dropFactor W.q_ne
   rw[Nat.add_mul,one_mul,he,Nat.add_assoc] at h₃
   exact(mem_filter.mp (S.max'_mem hs)).2 h₃
 · have hv:W.N.natDegree=d₀+radius W:=by
    unfold Link.radius at *
    omega
   have hn:W.N≠0:=by
    intro hn
    rw[hn,Polynomial.natDegree_zero] at hv
    unfold d₀ at hv
    omega
   obtain⟨j,hj,hj'⟩:=S.exists_min_image id hs
   have h₁:=h j
   have h₂:Low (W.N*M.coeff j) (j*d₀) n:=by
    cases j with
    | zero=>rw[axis_const] at h₁;exact h₁
    | succ j=>
     have hj₀:Ok j:=by
      by_contra hne
      exact Nat.not_succ_le_self j (hj' j (hh j hne))
     have hj₁:Low (M.coeff j) ((j+1)*d₀+radius W) n:=by
      rw[Nat.add_mul,one_mul,Nat.add_assoc]
      exact hj₀
     rw[axis_coeff] at h₁
     have h₃:=h₁.sub (hj₁.useFactor hQ)
     rw[add_sub_cancel_right] at h₃
     exact h₃
   have h₃:=h₂.dropFactor hn
   rw[hv] at h₃
   exact(mem_filter.mp hj).2 h₃
theorem quotient(hM:M.natDegree≤j+1)(hn:M≠0)(hs:Small M n)
  (h:project W (j+1) M=0):∃J,M=axis W*J∧J≠0 ∧
   J.natDegree≤j∧Small J (n-(d₀+radius W))∧d₀+radius W≤n:=by
 obtain⟨J,hJ⟩:=axis_dvd W hM h
 have hne:=right_ne_zero_of_mul (hJ.symm.trans_ne hn)
 rw[hJ,Polynomial.natDegree_mul (axis_nonzero W) hne,axis_degree] at hM
 rw[hJ] at hs
 refine⟨J,hJ,hne,by omega,fun i hi=> ?_,?_⟩
 · exact Nat.le_sub_of_add_le (by rw[Nat.add_assoc];exact divide_small W hs i hi)
 · have:=divide_small W hs _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
   omega
end
end
section
open Link (knot)
variable{A D:Frame}{z:L}
/- QuartzBiformVertical -/
section
def Vertical(A:Frame)(n:ℕ)(M:Band):=Polynomial.C (knot A^n)∣M
theorem vertical_iff:Vertical A n M↔ ∀i,knot A^n∣M.coeff i:=
 Polynomial.C_dvd_iff_dvd_coeff ..
theorem Vertical.eval(h:Vertical A n M)(f:Poly):knot A^n∣M.eval f:=by
 simpa only[Polynomial.coe_evalRingHom,Polynomial.eval_C] using
  (map_dvd (Polynomial.evalRingHom f) (show Polynomial.C _∣M from h))
theorem Vertical.projected(h:Vertical A n M)(W:Root P (label y))(j:ℕ):
  knot A^n∣project W j M:=project_vertical W h
theorem Vertical.weak(h:Vertical A n M)(hj:j≤n):Vertical A j M:=
 (map_dvd Polynomial.C (pow_dvd_pow (knot A) hj)).trans h
theorem vertical_base(h:∀x:L,knot A∣M.eval (Polynomial.C x)):
  Polynomial.C (knot A)∣M:=by
 have hm:M.map (Polynomial.evalRingHom A.α)=0:=by
  apply Polynomial.funext
  intro x
  have he:=Polynomial.eval_map_apply (p:=M) (Polynomial.evalRingHom A.α) (Polynomial.C x)
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_C] at he
  rw[he,Polynomial.eval_zero]
  exact Polynomial.dvd_iff_isRoot.mp (h x)
 refine(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i=>Polynomial.dvd_iff_isRoot.mpr ?_
 have hh:=congrArg (fun p:Poly=>p.coeff i) hm
 simpa only[Polynomial.IsRoot.def,Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] using hh
theorem vertical_of_eval(h:∀x:L,knot A^n∣M.eval (Polynomial.C x)):Vertical A n M:=by
 induction n generalizing M with
 | zero=>simp[Vertical]
 | succ n ih=>
  have hh:=vertical_base (A:=A) (M:=M) (fun x=>
   (dvd_pow_self (knot A) (Nat.succ_ne_zero n)).trans (h x))
  obtain⟨N,hn⟩:=hh
  rw[hn,Vertical,pow_succ',map_mul]
  refine mul_dvd_mul (dvd_refl _) (ih ?_)
  intro x
  have he:=h x
  rw[hn,pow_succ',Polynomial.eval_mul,Polynomial.eval_C] at he
  exact(mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero A.α)).mp he
def localize(A:Frame)(z:L)(M:Band):=
 (Polynomial.taylor (Polynomial.C (A.c z)) M).comp (Polynomial.C (knot A)*Polynomial.X)
def Thick(A:Frame)(z:L)(n:ℕ)(M:Band):=Vertical A n (localize A z M)
theorem thick(h:∀f,A.hit f z→knot A^n∣M.eval f):Thick A z n M:=by
 apply vertical_of_eval
 intro x
 rw[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval]
 apply h
 simp[Frame.hit,knot]
theorem Thick.hit(h:Thick A z n M)(hf:A.hit u z):knot A^n∣M.eval u:=by
 have hs:knot A∣u-Polynomial.C (A.c z):=by
  rw[knot,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,
   Polynomial.eval_C,show u.eval A.α=A.c z from hf,sub_self]
 obtain⟨v,hv⟩:=hs
 have he:=Vertical.eval h v
 rwa[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval,←hv,sub_add_cancel] at he
end
/- QuartzBiformThick -/
section
theorem strip{S:Type} [CommRing S][IsDomain S]{a b t:S}(ht:Prime t)
  (ha:¬t^(n+1)∣a)(h:t^(m+n)∣a*b):t^m∣b:=by
 induction n generalizing a with
 | zero=>
  rw[pow_one] at ha
  exact ht.pow_dvd_of_dvd_mul_left _ ha h
 | succ n ih=>
  by_cases he:t∣a
  · obtain⟨c,rfl⟩:=he
    apply ih (a:=c) (fun hd=>ha (by rw[pow_succ'];exact mul_dvd_mul_left _ hd))
    rw[←Nat.add_assoc,pow_succ',mul_assoc] at h
    exact(mul_dvd_mul_iff_left ht.ne_zero).mp h
  · exact ht.pow_dvd_of_dvd_mul_left _ he ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)
theorem vertical_strip(ha:¬Vertical A (n+1) M)(h:Vertical A (m+n) (M*N)):
  Vertical A m N:=by
 unfold Vertical at *
 rw[map_pow] at ha h ⊢
 exact strip (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C _)) ha h
theorem axis_local(A:Frame)(z:L)(W:Root P (label y)):
  localize A z (axis W) =
   Polynomial.C (W.adjust (Polynomial.C (A.c z))) +
   Polynomial.C (W.Q*knot A)*Polynomial.X:=by
 rw[localize,axis,Root.adjust,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_C,Polynomial.taylor_X,Polynomial.add_comp,Polynomial.C_comp,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,
  map_add,map_mul,map_mul]
 ring
theorem Thick.drop{W:Root P (label y)}(h:Thick A (label y) (m+n) (axis W*N))
  (hn:(W.Good A∧n=1)∨(¬W.Good A∧n=0)):Thick A (label y) m N:=by
 have he:¬Vertical A (n+1) (localize A (label y) (axis W)):=by
  rw[axis_local,vertical_iff]
  rintro hh
  rcases hn with ⟨hg,rfl⟩|⟨hg,rfl⟩
  · have h₁:=hh 1
    simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,ite_false,
     Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,zero_add] at h₁
    rw[pow_succ] at h₁
    have h₂:=(mul_dvd_mul_iff_right (Polynomial.X_sub_C_ne_zero A.α)).mp h₁
    rw[pow_one] at h₂
    exact W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp h₂)
  · apply hg
    apply Polynomial.dvd_iff_isRoot.mp
    simpa[knot] using hh 0
 apply vertical_strip he
 unfold Thick localize at h
 rw[Polynomial.taylor_mul,Polynomial.mul_comp] at h
 exact h
theorem Thick.weak(h:Thick A z n M)(hj:j≤n):Thick A z j M:=
 Vertical.weak h hj
theorem Thick.terms(h:Thick A z n M)(i:ℕ)(hk:k+i≤n):
  knot A^k∣(Polynomial.taylor (Polynomial.C (A.c z)) M).coeff i:=by
 have hh:=vertical_iff.mp h i
 rw[localize,Polynomial.comp_C_mul_X_coeff] at hh
 have he:=(pow_dvd_pow _ hk).trans hh
 rw[pow_add] at he
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero A.α))).mp he
theorem vertical_translate(u:Poly)(h:Vertical A n (Polynomial.taylor u M)):
  Vertical A n M:=by
 apply vertical_of_eval
 intro x
 have hd:=h.eval (Polynomial.C x-u)
 rwa[Polynomial.taylor_eval,sub_add_cancel] at hd
theorem Thick.vertical(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  Vertical A k M:=by
 apply vertical_translate (Polynomial.C (A.c z))
 rw[vertical_iff]
 intro i
 by_cases hi:i≤j
 · exact h.terms i (by omega)
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
 exact dvd_zero _
end
/- QuartzBiformLeading -/
section
theorem top_taylor(hM:M.natDegree≤j)(u:Poly):
  (Polynomial.taylor u M).coeff j=M.coeff j:=by
 rcases hM.eq_or_lt with rfl|h
 · exact Polynomial.coeff_taylor_natDegree ..
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt h,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];exact h)]
def highest(u:Poly)(j:ℕ)(M:Band):=
 Polynomial.C (M.coeff j)*(Polynomial.X-Polynomial.C u)^j
theorem Thick.highest_term(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  Vertical A (k+1) (M-highest (Polynomial.C (A.c z)) j M):=by
 apply vertical_translate (Polynomial.C (A.c z))
 rw[vertical_iff,highest,map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_pow,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
 intro i
 rw[Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
 split
 · subst i
   rw[top_taylor hM,sub_self]
   exact dvd_zero _
 · rename_i hi
   rw[sub_zero]
   by_cases hl:i<j
   · exact h.terms i (by omega)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
   exact dvd_zero _
theorem Thick.boost(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n)
  (u:Poly)(hd:u.eval A.α≠A.c z)(he:knot A^(k+1)∣M.eval u):
  Vertical A (k+1) M:=by
 let t:=Polynomial.C (A.c z)
 have hh:=h.highest_term hM hk
 have hv:=hh.eval u
 rw[highest,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
  Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hv
 have hu:=(dvd_sub_right he).mp hv
 have hc:IsCoprime (knot A) (u-t):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>hd (by
   have he:=Polynomial.dvd_iff_isRoot.mp hh
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,show t.eval A.α=A.c z from Polynomial.eval_C,
    sub_eq_zero] at he
   exact he)
 have hm:=hc.pow.dvd_of_dvd_mul_right hu
 unfold Vertical at *
 exact(dvd_sub_left (dvd_mul_of_dvd_left (map_dvd Polynomial.C hm)
  ((Polynomial.X-Polynomial.C t)^j))).mp hh
theorem Vertical.sub{J:Band}(h:Vertical A k (M-J))(hj:Vertical A k J):
  Vertical A k M:=(dvd_sub_left hj).mp h
theorem Vertical.divide{W:Root P (label y)}(h:Vertical A k (axis W*M)):
  Vertical A k M:=by
 have h₀:¬Vertical A (0+1) (axis W):=by
  rw[vertical_iff]
  intro hh
  apply Polynomial.not_isUnit_X_sub_C A.α
  apply W.primitive
  · simpa[axis,knot] using hh 1
  · simpa[axis,knot] using hh 0
 exact vertical_strip h₀ h
end
end
end Biform
section
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
/- QuartzBiformStation -/
section
structure Station(D:Mate W) (R:Entry P A q):Prop where
 main:xVar^q∣A.shift P
 line:Flank.line (A.move P)≠0→(Flank.line (A.move P)).eval (label y)≠0
namespace Station
variable(S:Station D R)
include S
theorem action:xVar^R.tag.main∣A.shift P:=by rw[R.main];exact S.main
theorem secondary(hs:R.tag.simple):
  R.D.c (label y)≠A.c (label y) ∧
   knot A^(R.tag.second+1)∣D.form.eval (Polynomial.C (R.D.c (label y))):=by
 have b:=R.branch hs
 have h₄:xVar^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 have hd:=D.shares₄ h₄
 have hk:knot R.D=knot A:=by rw[knot,knot,R.same]
 have hh:D.Shares R.D 1:=by rwa[Mate.Shares,hk]
 refine⟨?_,?_⟩
 · exact sub_ne_zero.mp (right_ne_zero_of_mul ((b.root (label y)).trans_ne (S.line b.active)))
 · rw[←hk]
   exact D.hit_order hh R.action Polynomial.eval_C
omit S in
theorem fourth(ht:xVar^4∣A.shift P):
  Thick A (label y) 5 D.form∧Vertical A 1 D.form:=by
 have hh:Thick A (label y) 5 D.form:=
  thick (fun _=>D.hit_order (D.shares₄ ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
theorem twin(hs:R.tag.simple):Vertical A 2 D.form:=by
 have h₄:xVar^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 obtain⟨hd,hm⟩:=S.secondary hs
 refine(fourth (D:=D) h₄).1.boost D.degree Dp _
  (by rwa[Polynomial.eval_C]) ?_
 refine(pow_dvd_pow _ ?_).trans hm
 rcases hs with h|h<;>rw[h]<;>decide
omit S in
theorem third(ht:xVar^3∣A.shift P)(hg:¬ W.Good A):
  Thick A (label y) 4 D.form∧Vertical A 1 D.form:=by
 have hs:=D.shares₃ hg ht
 refine⟨thick (fun _=>D.hit_order hs ht),?_⟩
 exact dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.1) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.2) _)
omit S in
theorem fifth(ht:xVar^5∣A.shift P)(hg:¬ W.Good A):
  Thick A (label y) 7 D.form∧Vertical A 3 D.form:=by
 have hh:Thick A (label y) 7 D.form:=
  thick (fun _=>D.hit_order (D.shares₅ hg ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
end Station
end
/- QuartzBiformOrdinary -/
section
def pTest(D:Mate W):=W.R^3*Biform.project W 4 D.form
def pWeight:Tag→ℕ
 | .n₃=>3 | .mobile=>4 | .forced=>4 | .once=>5 | .twice=>5 | .five=>9 | _=>0
theorem pTest_bound(D:Mate W):(pTest D).natDegree≤4*d₀+5*(ht P-4*d₀):=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 have h₀:=Biform.project_bound W D.degree D.small
 have h₁:=Link.radius_le W
 omega
namespace Station
variable(S:Station D R)
include S
theorem p_four(hh:R.tag.main=4):
  knot A^(if R.tag.simple then 5 else 4)∣pTest D:=by
 have ht:=S.action
 rw[hh] at ht
 have h₀:knot A^(1*3)∣W.R^3:=by
  rw[pow_mul]
  exact pow_dvd_pow_of_dvd (D.shares₄ ht).1 _
 split
 · rename_i hs
   rw[show 5=1*3+2 by decide,pow_add]
   exact mul_dvd_mul h₀ ((S.twin hs).projected W 4)
 · have hm:=mul_dvd_mul h₀ ((fourth (D:=D) ht).2.projected W 4)
   rw[←pow_add] at hm
   exact hm
theorem p_local:knot A^(pWeight R.tag)∣pTest D:=by
 have ht:=S.action
 by_cases hs:R.tag.main=4
 · have hw:pWeight R.tag=if R.tag.simple then 5 else 4:=by
    revert hs
    generalize R.tag=v
    cases v<;>simp[Tag.simple,Tag.main,pWeight]
   rw[hw]
   exact S.p_four hs
 by_cases hs':R.tag.main=5
 · have hw:pWeight R.tag=9:=by
    revert hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[hs'] at ht
   by_cases hg:W.Good A
   · have hd:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
     rw[show 9=1*3+6 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd hd.1 _) (project_good W D.degree hg Dp
      (fun _=>D.hit_order hd ht))
   · rw[show 9=2*3+3 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd (D.shares₅ hg ht).1 _)
      ((fifth (D:=D) ht hg).2.projected W 4)
 by_cases h₃:R.tag.main=3
 · have hw:pWeight R.tag=3:=by
    revert h₃ hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[h₃] at ht
   by_cases hg:W.Good A
   · exact dvd_mul_of_dvd_right (project_good W D.degree hg Dp
      (fun _=>D.hit_order (D.shares₀ A) ht)) _
   · have h:=(D.shares₃ hg ht).1
     rw[pow_one] at h
     exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 3) _
 have hw:pWeight R.tag=0:=by
  revert h₃ hs' hs
  generalize R.tag=v
  cases v<;>decide
 rw[hw,pow_zero]
 exact one_dvd _
end Station
end
end
end
/- QuartzBiformPrice -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
def Ordinary:Prop:=
 (∑i,pWeight (R.tags i))+6*B.natDegree≤4*d₀+5*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀)(D:Mate U.T)(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem station(i:I):Station D (R i):=⟨C₀.exact_order.vanish i,U.regular i⟩
theorem ordinary(hn:Biform.project U.T 4 D.form≠0):Ordinary C₀ R:=by
 have hp:pTest D≠0:=mul_ne_zero (pow_ne_zero _ U.T.r_ne) hn
 have hh:Sheet.lift B^6∣pTest D:=by
  rw[show 6=2*3 by decide,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd U.square _) _
 exact(debit hp hh (fun i=>pWeight (R.tags i)) (fun i=>(U.station D R i).p_local)
  C₀.grid.injective (lift_clean h.sites)).trans (pTest_bound D)
end Witness
theorem first_extension(hs:1000000000≤degreeOf 3 C₀.P):
  Ordinary C₀ R∨ ∃(U:Witness C₀) (D:Mate U.T) (M:Band),
   D.form=Biform.axis U.T*M∧M≠0∧M.natDegree≤3 ∧
   Biform.Small M (3*d₀+2*(ht C₀.P-4*d₀)-2*Link.radius U.T):=by
 obtain⟨U⟩:=C₀.witness hs
 obtain⟨D⟩:=U.mate
 by_cases he:Biform.project U.T 4 D.form=0
 · obtain⟨M,hm,hn,ha,hb,hc⟩:=Biform.quotient (j:=3) U.T D.degree D.form_ne D.small he
   exact Or.inr ⟨U,D,M,hm,hn,ha,hb.extend (by clear * - h; omega)⟩
 exact Or.inl (U.ordinary D R he)
end Fixed
end Shared
end
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
/- QuartzBiformResidue -/
section
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
open Link (radius knot)
variable(W:Root P (label y))
theorem highest_degree(u:Poly)(M:Band)(j:ℕ):(highest u j M).natDegree≤j:=by
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
theorem project_sub(W:Root P (label y))(M N:Band)(n:ℕ):
  project W n (M-N)=project W n M-project W n N:=by
 have h (J:Band) (hJ:J.support⊆M.support ∪ N.support):
   project W n J =
    ∑i∈M.support ∪ N.support,J.coeff i*(-W.N)^i*W.Q^(n-i):=by
  refine Finset.sum_subset hJ fun i _ hi=> ?_
  rw[Polynomial.notMem_support_iff.mp hi,zero_mul,zero_mul]
 have hr:(M-N).support⊆M.support ∪ N.support:=by
  intro i hi
  rw[Finset.mem_union]
  by_contra! hn
  exact(Polynomial.mem_support_iff.mp hi) (by rw[Polynomial.coeff_sub,
   Polynomial.notMem_support_iff.mp hn.1,Polynomial.notMem_support_iff.mp hn.2,sub_zero])
 rw[h _ hr,h M subset_union_left,h N subset_union_right,←sum_sub_distrib]
 exact sum_congr rfl fun i _=>by rw[Polynomial.coeff_sub,sub_mul,sub_mul]
theorem project_highest(u:Poly)(M:Band)(j:ℕ):
  project W j (highest u j M)=M.coeff j*(-W.adjust u)^j:=by
 have he:axis W∣(Polynomial.C W.Q*(Polynomial.X-Polynomial.C u))^j -
   (Polynomial.C (-W.adjust u):Band)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[Root.adjust,map_neg,map_add,map_mul]
  convert dvd_refl (axis W) using 1
  unfold axis
  ring
 have h:=dvd_mul_of_dvd_left he (Polynomial.C (M.coeff j))
 have hh:=dvd_sub h (axis_remainder W (highest_degree u M j))
 have hc:axis W∣Polynomial.C (project W j (highest u j M) -
   M.coeff j*(-W.adjust u)^j):=by
  convert hh using 1
  rw[highest,map_sub,map_mul,map_pow,mul_pow]
  ring
 by_contra hn
 have:=Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
 rw[axis_degree,Polynomial.natDegree_C] at this
 omega
variable{A:Frame}
theorem top_residue(h:Thick A (label y) n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  knot A^(k+1)∣project W j M-M.coeff j*(-W.adjust (Link.near A y))^j:=by
 have hh:=(h.highest_term hM hk).projected W j
 rw[project_sub,project_highest] at hh
 exact hh
theorem initial_residue(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^(k+1+1)∣A.shift P):
  knot A^k∣W.I₀-W.R*(2*W.adjust (Link.near A y)^3):=by
 have hh:A.hit (Link.near A y) (label y):=Polynomial.eval_C
 have hs:knot A^k∣sample (Link.near A y) (label y) (slope P):=
  A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ k)).trans (Root.slope_contact A ht))
 have hm:=A.contact_at hh (Root.mixed_contact A hv ht)
 rw[W.identity hu hv (Link.near A y),add_sub_cancel_right]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)
end Biform
end
section
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
/- QuartzBiformCubic -/
section
structure Cubic(D:Mate W) where
 M:Band
 eqn:D.form=Biform.axis W*M
 nz:M≠0
 degree:M.natDegree≤3
 small:Small M (3*d₀+2*(ht P-4*d₀)-2*Link.radius W)
theorem initial_bound(W:Root P (label y))(hu:jdeg P=4):
  W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*Link.radius W:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hN:=(Link.radius_eq W).1
 have hQ:=(radius_eq W).2
 have hR:=radius_le W
 have hh:=quartic_ht hu
 have hI:W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*Link.radius W:=by
  unfold Root.I₀
  apply deg_more
  · exact deg_both
     ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label y))).trans (by omega))
     ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label y))).trans (by omega))
  · exact(deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
 exact hI
namespace Cubic
variable(J:Cubic D)
def p:=J.M.coeff 3
def middle:=Biform.project W 3 J.M
def test:=2*W.R*J.middle+J.p*W.I₀
theorem top_degree:J.p.natDegree≤2*(ht P-4*d₀)-2*Link.radius W:=by
 by_cases hh:J.p=0
 · rw[hh,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 unfold p at *
 have h:=J.small 3 hh
 unfold d₀ at *
 omega
theorem mid_degree:J.middle.natDegree≤3*d₀+2*(ht P-4*d₀)+Link.radius W:=by
 have:=Link.radius_le W
 exact(Biform.project_bound W J.degree J.small).trans (by omega)
theorem test_degree(hu:jdeg P=4):
  J.test.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hR:=Link.radius_le W
 exact Link.deg_more ((Link.deg_mul (Link.deg_mul h₂ (le_refl _)) J.mid_degree).trans (by omega))
  ((Link.deg_mul J.top_degree (initial_bound W hu)).trans (by omega))
theorem thick_of_good(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hl:j+1≤n+k):Thick A (label y) j J.M:=by
 have hh:=thick (M:=D.form) (A:=A) (z:=label y) (fun _=>D.hit_order hs ht)
 rw[J.eqn] at hh
 exact(hh.weak hl).drop (Or.inl ⟨hg,rfl⟩)
theorem thick_of_bad(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A):Thick A (label y) (n+k) J.M:=by
 have hh:=thick (M:=D.form) (A:=A) (z:=label y) (fun _=>D.hit_order hs ht)
 rw[J.eqn] at hh
 exact Thick.drop (n:=0) hh (Or.inr ⟨hg,rfl⟩)
end Cubic
end
/- QuartzBiformCancellation -/
section
namespace Cubic
variable(J:Cubic D)
theorem top_div(h:Vertical A k J.M):knot A^k∣J.p:=vertical_iff.mp h 3
theorem middle_good(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hl:j+1≤n+k)(hj:1≤j):knot A^j∣J.middle:=
 Biform.project_good W J.degree hg hj (fun _=>(J.thick_of_good ht hs hg hl).hit)
theorem test_good(ht:xVar^(n+1)∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hn:1≤n)(hj:j=0∨j+3≤n+k)
  (hm:m≤k+(n+k))(hm':m≤j+n):knot A^m∣J.test:=by
 have hx:knot A^(k+(n+k))∣2*W.R*J.middle:=by
  rw[pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) (J.middle_good ht hs hg (by omega) (by omega))
 have hp:knot A^j∣J.p:=by
  rcases hj with rfl|h
  · rw[pow_zero];exact one_dvd _
  exact J.top_div ((J.thick_of_good (j:=n+k) ht hs hg (by omega)).vertical J.degree h)
 refine dvd_add ((pow_dvd_pow _ hm).trans hx) ((pow_dvd_pow _ hm').trans ?_)
 rw[pow_add]
 exact mul_dvd_mul hp (W.contact A hg hn D.jet D.slope_cap ht)
theorem test_bad(ht:xVar^(n+1+1)∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A)(hj:j+3≤n+1+1+k)
  (hm:m≤k+(j+1))(hm':m≤j+n):knot A^m∣J.test:=by
 have hh:=J.thick_of_bad ht hs hg
 have hp:=J.top_div (hh.vertical J.degree hj)
 have h₁:=Biform.top_residue W hh J.degree hj
 have h₂:=Biform.initial_residue W D.jet D.slope_cap ht
 let a:=W.adjust (Link.near A y)
 have hx:J.test =
   2*W.R*(J.middle-J.p*(-a)^3)+J.p*(W.I₀-W.R*(2*a^3)):=by
  unfold test
  ring
 rw[hx]
 refine dvd_add ((pow_dvd_pow _ hm).trans ?_) ((pow_dvd_pow _ hm').trans ?_)
 · rw[pow_add]
   exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) h₁
 · rw[pow_add]
   exact mul_dvd_mul hp h₂
theorem test_three(ht:xVar^3∣A.shift P):knot A^2∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=2) (j:=0) ht (D.shares₀ A) hg Dp
    (Or.inl rfl) Dp Dp
 · exact J.test_bad (n:=1) (j:=1) ht (D.shares₃ hg ht) hg Dp
    Dp Dp
theorem test_four(ht:xVar^4∣A.shift P):knot A^4∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=3) (j:=1) ht (D.shares₄ ht) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.test_bad (n:=2) (j:=2) ht (D.shares₄ ht) hg Dp
    Dp Dp
theorem test_five(ht:xVar^5∣A.shift P):knot A^6∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=4) (j:=2) ht
    (D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.test_bad (n:=3) (j:=4) ht (D.shares₅ hg ht) hg Dp
    Dp Dp
end Cubic
end
/- QuartzBiformPressure -/
section
namespace Cubic
variable(J:Cubic D)
def charge(q:ℕ):=
 (if 3≤q then 2 else 0)+(if 4≤q then 2 else 0)+(if 5≤q then 2 else 0)
theorem charge_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,charge (q i)=2*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 2]
theorem test_order(ht:xVar^n∣A.shift P):knot A^(charge n)∣J.test:=by
 by_cases h₅:5≤n
 · have hs:charge n=6:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_five ((pow_dvd_pow _ h₅).trans ht)
 by_cases h₄:4≤n
 · have hs:charge n=4:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_four ((pow_dvd_pow _ h₄).trans ht)
 by_cases h₃:3≤n
 · have hs:charge n=2:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_three ((pow_dvd_pow _ h₃).trans ht)
 have hs:charge n=0:=by unfold charge;split_ifs<;>omega
 rw[hs,pow_zero]
 exact one_dvd _
end Cubic
namespace Shared.Fixed
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
def Balanced:Prop:=
 2*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
theorem balanced(hn:J.test≠0):Balanced C₀:=by
 have hh:Sheet.lift B^2∣J.test:=dvd_add
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right U.square _) _) (dvd_mul_of_dvd_right U.phase _)
 unfold Balanced cnt
 rw[←Cubic.charge_sum]
 exact(debit hn hh _ (fun i=>J.test_order (C₀.exact_order.vanish i))
  C₀.grid.injective (lift_clean h.sites)).trans (J.test_degree C₀.jet)
end Witness
theorem second_extension(hs:1000000000≤degreeOf 3 C₀.P)
  (R:Cards C₀.P (frame r B V F w) C₀.q):
  Ordinary C₀ R∨Balanced C₀ ∨
   ∃(U:Witness C₀) (D:Mate U.T) (J:Cubic D),J.test=0:=by
 rcases C₀.first_extension R hs with h₀|⟨U,D,M,hm,hn,ha,hb⟩
 · exact Or.inl h₀
 let J:Cubic D:=⟨M,hm,hn,ha,hb⟩
 by_cases he:J.test=0
 · exact Or.inr (Or.inr ⟨U,D,J,he⟩)
 exact Or.inr (Or.inl (U.balanced J he))
end Shared.Fixed
end
/- QuartzBiformAlternate -/
section
namespace Cubic
variable(J:Cubic D)
theorem primary(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A)(hj:j+3≤n+k):Vertical A j J.M:=
 (J.thick_of_bad ht hs hg).vertical J.degree hj
theorem alternate(S:Station D R)(ht:R.tag= .twice):
  ¬ W.Good R.D:=by
 have hs:R.tag.simple:=Or.inr ht
 have b:=R.branch hs
 have hn:=S.line b.active
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 have h₂:=R.action
 rw[ht,Tag.second] at h₂
 have he:=b.pulse (n:=0) h₂ hn
 push_cast at he
 intro hg
 unfold Root.Good at hg
 rw[b.same] at hg
 have ho:=Flank.overlap W D.jet D.slope_cap h₄ b.ready hg
 rw[Polynomial.eval_C] at ho
 have h₅:(5:L)≠0:=by
  change ((5:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 apply hn
 apply(mul_eq_zero.mp (show 5*(Flank.line (A.move P)).eval (label y)=0 from ?_)).resolve_left h₅
 linear_combination 3*he-ho
theorem twice(S:Station D R)(ht:R.tag= .twice)(hg:¬ W.Good A):
  Vertical A 3 J.M:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 obtain⟨hd,hm⟩:=S.secondary (Or.inr ht)
 rw[ht,Tag.second,J.eqn,Polynomial.eval_mul,axis_eval] at hm
 have hc:IsCoprime (knot A) (W.adjust (Polynomial.C (R.D.c (label y)))):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>
   alternate S ht (by rw[Root.Good,R.same];exact Polynomial.dvd_iff_isRoot.mp hh)
 exact(J.thick_of_bad h₄ (D.shares₄ h₄) hg).boost J.degree Dp _
  (by rwa[Polynomial.eval_C]) (hc.pow_left.dvd_of_dvd_mul_left hm)
def row:Tag→ℕ
 | .n₃=>2 | .mobile=>3 | .forced=>3 | .once=>3 | .twice=>4 | .five=>6 | _=>0
def probe:=W.R*J.middle
theorem probe_degree:J.probe.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have:=Link.radius_le W
 exact(Link.deg_mul (le_refl _) J.mid_degree).trans (by omega)
theorem probe_three(ht:xVar^3∣A.shift P):knot A^2∣J.probe:=by
 by_cases hg:W.Good A
 · exact dvd_mul_of_dvd_right (J.middle_good ht (D.shares₀ A) hg Dp Dp) _
 · have hs:=D.shares₃ hg ht
   have he:=mul_dvd_mul hs.1 ((J.primary (j:=1) ht hs hg Dp).projected W 3)
   rw[←pow_add] at he
   exact he
theorem probe_four(ht:xVar^4∣A.shift P):knot A^3∣J.probe:=by
 have hs:=D.shares₄ ht
 rw[show 3=1+2 by decide,pow_add]
 apply mul_dvd_mul hs.1
 by_cases hg:W.Good A
 · exact J.middle_good ht hs hg Dp Dp
 · exact(J.primary ht hs hg Dp).projected W 3
theorem probe_five(ht:xVar^5∣A.shift P):knot A^6∣J.probe:=by
 by_cases hg:W.Good A
 · have hs:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
   rw[show 6=1+5 by decide,pow_add]
   exact mul_dvd_mul hs.1 (J.middle_good ht hs hg Dp Dp)
 · have hs:=D.shares₅ hg ht
   rw[show 6=2+4 by decide,pow_add]
   exact mul_dvd_mul hs.1 ((J.primary (j:=4) ht hs hg Dp).projected W 3)
end Cubic
end
end
/- QuartzBiformDivisor -/
section
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
open Link (knot)
variable{A D:Frame}{z:L}
theorem spread_dvd(Δ:Finset K)(hl:M.natDegree<Δ.card)
  (h:∀y∈Δ,u∣M.eval (Polynomial.C (label y))):
  Polynomial.C u∣M:=by
 induction Δ using Finset.induction_on generalizing M with
 | empty=>simp at hl
 | @insert y Δ hy ih=>
  let c:=Polynomial.C (label y)
  have hd:u∣M.eval c:=h y (mem_insert_self ..)
  have hv:=map_dvd (Polynomial.C:Poly →+* Band) hd
  by_cases hc:M=Polynomial.C (M.eval c)
  · exact hc.symm ▸ hv
  have hh:M-Polynomial.C (M.eval c)≠0:=sub_ne_zero.mpr hc
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.mpr
   (show(M-Polynomial.C (M.eval c)).IsRoot c by
    rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_self])
  have hn:=right_ne_zero_of_mul (hQ.symm.trans_ne hh)
  have hdeg:=(Polynomial.natDegree_sub_le M (Polynomial.C (M.eval c)))
  rw[hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hn,
   Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C] at hdeg
  rw[card_insert_of_notMem hy] at hl
  apply(dvd_sub_left hv).mp
  rw[hQ]
  apply dvd_mul_of_dvd_right
  apply ih (by omega)
  intro z hz
  have hu:IsUnit (Polynomial.C (label z)-c):=by
   rw[show c=Polynomial.C (label y) from rfl,←map_sub]
   exact(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne
    (show z≠y by rintro rfl;contradiction)))).map Polynomial.C
  have he:=congrArg (Polynomial.eval (Polynomial.C (label z))) hQ
  rw[Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,
   Polynomial.eval_X,Polynomial.eval_C] at he
  apply hu.dvd_mul_left.mp
  rw[←he]
  exact dvd_sub (h _ (mem_insert_of_mem hz)) hd
theorem high_dvd(hv:Polynomial.C u∣M+Polynomial.X^n*N)(hm:M.natDegree<n):
  Polynomial.C u∣N:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff] at hv ⊢
 intro i
 have hh:=hv (i+n)
 rw[Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
  (show M.natDegree< i+n by omega),zero_add] at hh
 exact hh
theorem split_inherits{Q:Panel}(hs:Split P Q)
  (hd:Polynomial.C u∣Projection.expand 0 (crown P)):Polynomial.C u∣Projection.expand 0 (crown Q):=by
 obtain⟨b,R,hr,hk⟩:=hs
 have hv:=dvd_mul_of_dvd_right hd (Projection.expand 0 (Miss.zp b))
 rw[←map_mul,←gate_crown.pure,hr,gate_crown.simple,←Miss.zp_X,←map_pow,
  gate_crown.pure,map_add,map_mul,map_pow,Miss.zp_X,map_pow,
  show Projection.expand 0 zVar=Polynomial.X from eval₂Hom_X' ..] at hv
 exact high_dvd hv ((expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega)))
end Biform
end
end
/- QuartzBiformSquare -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem Witness.splitMate:∃D:Mate U.T,Split C₀.P D.G:=by
 have he:=C₀.tip_relation U.split (label U.y)
 rw[←U.center,←C₀.sameQ,←U.same] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,U.split⟩
 · apply mul_left_cancel₀ U.T.q_ne
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.slope_relation U.split (label U.y) u
   rw[sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
    ←U.T.lead,←ht] at hh
   apply mul_left_cancel₀ U.T.q_ne
   linear_combination hh
theorem Witness.den:Sheet.lift B∣U.T.Q:=by
 rw[U.same,C₀.sameQ]
 exact C₀.denominator
theorem Witness.scaled(hs:Split C₀.P D.G):Sheet.lift B^2∣D.R:=by
 have hh:Polynomial.C (Sheet.lift B^2*U.T.Q)∣Projection.expand 0 (crown C₀.P):=by
  apply Biform.spread_dvd C₀.Ω
  · have h₁:=C₀.square_cost
    have h₂:=C₀.seed
    have h₃:=C₀.size
    have h₄:=C₀.lower
    exact(expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega))
  intro y hy
  obtain⟨T,hT,_,hd⟩:=C₀.paid hy
  rw[expand_eval,←T.lead,hT,U.same]
  exact mul_dvd_mul hd (dvd_refl _)
 have ht:=map_dvd (Polynomial.evalRingHom (Polynomial.C (label U.y))) (Biform.split_inherits hs hh)
 rw[Polynomial.coe_evalRingHom,Polynomial.eval_C,expand_eval,←D.lead] at ht
 exact(mul_dvd_mul_iff_right U.T.q_ne).mp ht
theorem Witness.form_scaled(hs:Split C₀.P D.G):Polynomial.C (Sheet.lift B^2)∣D.form:=
 dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C U.square) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C (U.scaled hs)) _)
theorem Witness.divide{M:Band}
  (hd:Polynomial.C (Sheet.lift B^2)∣Biform.axis U.T*M):
  Polynomial.C (Sheet.lift B^2)∣M:=by
 have hh:IsRelPrime (Polynomial.C (Sheet.lift B):Band) (Biform.axis U.T):=
  (Biform.coprime_axis U.T).symm.of_dvd_left (map_dvd Polynomial.C U.den)
 rw[map_pow] at hd ⊢
 exact hh.pow_left.dvd_of_dvd_mul_left hd
theorem Witness.cubic_scaled(hs:Split C₀.P D.G)(J:Cubic D):
  Polynomial.C (Sheet.lift B^2)∣J.M:=U.divide (J.eqn ▸ U.form_scaled hs)
end Fixed
end Shared
end
/- QuartzBiformFirst -/
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
namespace Cubic
variable(J:Cubic D)
theorem probe_twice(S:Station D R)(ht:R.tag= .twice):knot A^4∣J.probe:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 by_cases hg:W.Good A
 · exact dvd_mul_of_dvd_right (J.middle_good h₄ (D.shares₄ h₄) hg Dp Dp) _
 have he:=mul_dvd_mul (D.shares₄ h₄).1 ((J.twice S ht hg).projected W 3)
 rw[←pow_add] at he
 exact he
theorem probe_local(S:Station D R):knot A^(row R.tag)∣J.probe:=by
 have h:=S.action
 cases he:R.tag<;>rw[he] at h
 · simp[row]
 · simp[row]
 · simp[row]
 · exact J.probe_three h
 · exact J.probe_four h
 · exact J.probe_four h
 · exact J.probe_twice S he
 · exact J.probe_four h
 · exact J.probe_five h
theorem thin(hi:W.I₀≠0)(ht:J.test=0)(hm:J.middle=0):
  J.M.natDegree≤2:=by
 rw[test,hm,mul_zero,zero_add] at ht
 have hp:=(mul_eq_zero.mp ht).resolve_right hi
 have:=J.degree
 by_contra hn
 unfold p at hp
 rw[←show J.M.natDegree=3 by omega] at hp
 exact(Polynomial.leadingCoeff_ne_zero.mpr J.nz) hp
theorem lift_middle(h:J.M.natDegree≤2):
  J.middle=Biform.project W 2 J.M*W.Q:=by
 rw[middle,Biform.project,Biform.project,sum_mul]
 refine sum_congr rfl fun i hi=> ?_
 have hs:=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h
 rw[mul_assoc (_*_),←pow_succ,show 2-i+1=3-i by omega]
end Cubic
structure LinearPart(D:Mate W) where
 J:Cubic D
 N:Band
 eqn:J.M=Biform.axis W*N
 nz:N≠0
 degree:N.natDegree≤1
 small:Small N (2*d₀+2*(ht P-4*d₀)-3*Link.radius W)
 room:3*Link.radius W≤2*d₀+2*(ht P-4*d₀)
theorem Cubic.linear(J:Cubic D)(hi:W.I₀≠0)(ht:J.test=0)
  (hm:J.middle=0):Nonempty (LinearPart D):=by
 have h:=J.thin hi ht hm
 rw[J.lift_middle h] at hm
 obtain⟨N,hn,h₀,h₁,h₂,h₃⟩:=Biform.quotient (j:=1) W h J.nz J.small
  ((mul_eq_zero.mp hm).resolve_right W.q_ne)
 exact⟨⟨J,N,hn,h₀,h₁,h₂.extend (by clear * -; omega),by unfold d₀ at *;omega⟩⟩
end
end Axis
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformPhase -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
section
open Sheet
namespace Shared
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
variable{J}
theorem radius_change(h:J.Size a b)(hf:J.f≠0)(he:J.f.natDegree=a):
  radius J.W≤radius J.Y₀:=by
 have hQ:=(radius_eq J.Y₀).2
 have hN:=(radius_eq J.Y₀).1
 rw[J.same] at hQ
 have hs:J.W.N.natDegree≤d₀+radius J.Y₀:=by
  by_cases hn:J.W.N=0
  · rw[hn,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hx:=J.gluing
  rw[mul_sub,sub_eq_iff_eq_add] at hx
  have hh:=deg_more ((deg_mul hQ h.bias).trans
   (show _≤b+(a+(d₀+radius J.Y₀)) by omega)) (deg_mul h.base.le (deg_mul h.down hN))
  rw[←hx,Polynomial.natDegree_mul J.bn (mul_ne_zero hf hn),Polynomial.natDegree_mul hf hn,
   h.base,he] at hh
  omega
 exact max_le hQ (Nat.sub_le_iff_le_add.mpr (by omega))
end Link
namespace Fixed
open Projection Deck
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
def CubicBound:Prop:=
 (∑i,Cubic.row (R.tags i))+4*B.natDegree≤3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem row(hs:Split C₀.P D.G)(hn:J.middle≠0):CubicBound C₀ R:=by
 have hp:J.probe≠0:=mul_ne_zero U.T.r_ne hn
 have hh:Sheet.lift B^4∣J.probe:=by
  rw[show Sheet.lift B^4=Sheet.lift B^2*Sheet.lift B^2 from pow_add _ 2 2]
  exact mul_dvd_mul U.square (Biform.project_vertical U.T (U.cubic_scaled hs J))
 exact(debit hp hh (fun i=>Cubic.row (R.tags i)) (fun i=>J.probe_local (U.station D R i))
  C₀.grid.injective (lift_clean h.sites)).trans J.probe_degree
theorem radius:Link.radius C₀.U≤Link.radius U.T:=by
 have hz:=C₀.sub C₀.chosen
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.match_all C₀.z hz U.y hy
 have hf:Sheet.lift (F U.y)≠0:=by
  intro he
  have hh:=lift_clean (h.safe U.y hy) 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(Sheet.lift (F U.y)).natDegree=a:=by rw[lift_degree,h.height _ hy]
 exact Link.radius_change (Link.join_size h U.same hw hz hy) hf he
theorem good(i:I)(hg:U.T.Good (frame r B V F w i)):C₀.U.Good (frame r B V F w i):=by
 have hz:=C₀.sub C₀.chosen
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.match_all C₀.z hz U.y hy
 have hl:IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F U.y)):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>lift_clean (h.safe U.y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
 exact of_not_not (fun hu=>Link.back (Link.at_join h U.same hw i)
  (Link.base_at h U.same hw i) hl hu hg)
end Witness
theorem force_ne:Link.force C₀.U≠0:=by
 have hq:=C₀.force
 rw[Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
 exact right_ne_zero_of_mul hq
end Fixed
end Shared
end
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
/- QuartzBiformSecond -/
section
namespace LinearPart
variable(L₀:LinearPart D)
def probe:=Biform.project W 1 L₀.N
theorem probe_degree:L₀.probe.natDegree≤2*d₀+2*(ht P-4*d₀)-2*Link.radius W:=by
 have:=L₀.room
 exact(Biform.project_bound W L₀.degree L₀.small).trans (by omega)
theorem good_part(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hj:j+2≤n+k):Thick A (label y) j L₀.N:=by
 have he:=L₀.J.thick_of_good (j:=j+1) ht hs hg hj
 rw[L₀.eqn] at he
 exact he.drop (Or.inl ⟨hg,rfl⟩)
theorem bad_part(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k):
  Thick A (label y) (n+k) L₀.N:=by
 have he:=L₀.J.thick_of_bad ht hs hg
 rw[L₀.eqn] at he
 exact Thick.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
variable{f:Poly}
theorem paid_good(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hf:knot A^n∣f)(hj:j+2≤n+k)(hj':1≤j)(hm:m≤j*2+n):
  knot A^m∣L₀.probe^2*f:=by
 have hd:knot A^j∣L₀.probe:=Biform.project_good W L₀.degree hg hj'
  (fun _=>(L₀.good_part ht hg hs hj).hit)
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add,pow_mul]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hf
theorem paid_bad(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k)
  (hj:j+1≤n+k)(hm:m≤j*2)(f:Poly):
  knot A^m∣L₀.probe^2*f:=by
 have hd:knot A^j∣L₀.probe:=((L₀.bad_part ht hg hs).vertical L₀.degree hj).projected W 1
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_mul]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
def cost(n:ℕ):=
 (if 3≤n then 5 else 0)+(if 4≤n then 3 else 0)+(if 5≤n then 4 else 0)
theorem cost_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=5*(univ.filter fun i=>3≤q i).card +
   3*(univ.filter fun i=>4≤q i).card+4*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 5,mul_comm 3,mul_comm 4]
theorem local_pay(ht:xVar^n∣A.shift P)(hf:W.Good A→knot A^n∣f):
  knot A^(cost n)∣L₀.probe^2*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.Good A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=12 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=4) Dp Dp Dp
   · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (j:=6)
      Dp Dp _
 by_cases h₄:4≤n
 · rw[show cost n=8 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=3) Dp Dp Dp
   · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (j:=4)
      Dp Dp _
 by_cases h₃:3≤n
 · rw[show cost n=5 by unfold cost;split_ifs;omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=1) Dp Dp Dp
   · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (j:=3)
      Dp Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end LinearPart
end
/- QuartzBiformThird -/
section
structure ScalarPart(D:Mate W) where
 H:LinearPart D
 p:Poly
 eqn:H.N=Biform.axis W*Polynomial.C p
 nz:p≠0
 degree:p.natDegree+4*Link.radius W≤d₀+2*(ht P-4*d₀)
theorem LinearPart.scalar(L₀:LinearPart D)(h:L₀.probe=0):Nonempty (ScalarPart D):=by
 obtain⟨M,he,hn,hd,hs,hk⟩:=Biform.quotient (j:=0) W L₀.degree L₀.nz L₀.small h
 have hc:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
 rw[hc] at he hn
 refine⟨⟨L₀,_,he,Polynomial.C_ne_zero.mp hn,?_⟩⟩
 have hh:=hs 0 (Polynomial.C_ne_zero.mp hn)
 rw[zero_mul,add_zero] at hh
 exact(show ∀d x u p:ℕ,3*u≤2*d+2*x→d+u≤2*d+2*x-3*u →
  p≤2*d+2*x-3*u-(d+u)→p+4*u≤d+2*x by intros;omega) d₀ _ _ _ L₀.room hk hh
namespace ScalarPart
variable(L₀:ScalarPart D)
variable{f:Poly}
theorem paid_good(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hf:knot A^n∣f)(hj:j+3≤n+k)(hm:m≤j+n):
  knot A^m∣L₀.p*f:=by
 have he:=L₀.H.good_part (j:=j+1) ht hg hs hj
 rw[L₀.eqn] at he
 have hx:=he.drop (Or.inl ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=Link.near A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add]
 exact mul_dvd_mul hd hf
theorem paid_bad(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k)
  (hm:m≤n+k)(f:Poly):knot A^m∣L₀.p*f:=by
 have he:=L₀.H.bad_part ht hg hs
 rw[L₀.eqn] at he
 have hx:=Thick.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=Link.near A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hm).trans hd) _
def cost(n:ℕ):=
 (if 3≤n then 3 else 0)+(if 4≤n then 2 else 0)+(if 5≤n then 2 else 0)
theorem cost_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=3*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 3,mul_comm 2]
theorem local_pay(ht:xVar^n∣A.shift P)(hf:W.Good A→knot A^n∣f):
  knot A^(cost n)∣L₀.p*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.Good A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=7 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=3) Dp Dp
   · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) Dp _
 by_cases h₄:4≤n
 · rw[show cost n=5 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=2) Dp Dp
   · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) Dp _
 by_cases h₃:3≤n
 · rw[show cost n=3 by unfold cost;split_ifs;omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=0) Dp Dp
   · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end ScalarPart
end
end
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
/- QuartzBiformLimits -/
section
def SecondBound:Prop:=
 5*cnt C₀.q 3+3*cnt C₀.q 4+4*cnt C₀.q 5+4*B.natDegree ≤
  8*d₀+5*(ht C₀.P-4*d₀)
def ThirdBound:Prop:=
 3*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  5*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem scaled_linear(L₀:LinearPart D)(hs:Split C₀.P D.G):
  Polynomial.C (Sheet.lift B^2)∣L₀.N:=U.divide (L₀.eqn ▸ U.cubic_scaled hs L₀.J)
theorem scaled_scalar(L₀:ScalarPart D)(hs:Split C₀.P D.G):
  Sheet.lift B^2∣L₀.p:=by
 have hx:=U.divide (L₀.eqn ▸ U.scaled_linear L₀.H hs)
 simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hx 0
theorem second(L₀:LinearPart D)(hs:Split C₀.P D.G)(hp:L₀.probe≠0):
  SecondBound C₀:=by
 have hf:=C₀.force_ne
 have hn:=mul_ne_zero (pow_ne_zero 2 hp) hf
 have hd:Sheet.lift B^2∣L₀.probe:=Biform.project_vertical U.T (U.scaled_linear L₀ hs)
 have hh:Sheet.lift B^4∣L₀.probe^2*Link.force C₀.U:=by
  rw[show Sheet.lift B^4=(Sheet.lift B^2)^2 from pow_mul _ 2 2]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
 unfold SecondBound cnt
 rw[←LinearPart.cost_sum]
 refine(debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
 · exact fun i=>L₀.local_pay (C₀.exact_order.vanish i) fun hg=>
    Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
 · have:=L₀.room
   have:=U.radius
   exact(Link.deg_mul (Link.deg_pow L₀.probe_degree 2)
    (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
theorem third(L₀:ScalarPart D)(hs:Split C₀.P D.G):ThirdBound C₀:=by
 have hn:=mul_ne_zero L₀.nz C₀.force_ne
 have hh:=dvd_mul_of_dvd_left (U.scaled_scalar L₀ hs) (Link.force C₀.U)
 unfold ThirdBound cnt
 rw[←ScalarPart.cost_sum]
 refine(debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
 · exact fun i=>L₀.local_pay (C₀.exact_order.vanish i) fun hg=>
    Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
 · have:=L₀.degree
   have:=U.radius
   exact(Link.deg_mul (le_refl _)
    (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Witness
theorem limits(hs:1000000000≤degreeOf 3 C₀.P):
  Ordinary C₀ R∨Balanced C₀∨CubicBound C₀ R∨SecondBound C₀∨ThirdBound C₀:=by
 obtain⟨U⟩:=C₀.witness hs
 obtain⟨D,hd⟩:=U.splitMate
 by_cases h₀:Biform.project U.T 4 D.form=0
 · obtain⟨M,hm,hn,ha,hb,hc⟩:=Biform.quotient (j:=3) U.T D.degree D.form_ne D.small h₀
   let J:Cubic D:=⟨M,hm,hn,ha,hb.extend (by omega)⟩
   right
   by_cases ht:J.test=0
   · right
     by_cases hh:J.middle=0
     · right
       obtain⟨L₀⟩:=J.linear U.inert ht hh
       by_cases he:L₀.probe=0
       · obtain⟨L₁⟩:=L₀.scalar he
         exact Or.inr (U.third L₁ hd)
       exact Or.inl (U.second L₀ hd he)
     exact Or.inl (U.row J R hd hh)
   exact Or.inl (U.balanced J ht)
 exact Or.inl (U.ordinary D R h₀)
end
/- QuartzScalarDense -/
section
def richSet(J:Companion C₀.P):=
 (C₀.Ω ∩ C₀.Φ) \ (C₀.Exc J ∪ univ.biUnion C₀.Reject)
private theorem blocks{ι:Type} [Fintype ι](D:ι→Finset K)(j:ι){y:K}
  (hy:y∈D j)(S:Finset K)(hd:y∉S ∪ univ.biUnion D):False:=
 hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem rich(J:Companion C₀.P):2*E<(C₀.richSet J).card:=by
 have hi:(C₀.Exc J ∪ univ.biUnion C₀.Reject).card+2*E<(C₀.Ω ∩ C₀.Φ).card:=by
  have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
  have:=card_le_card hu
  have:=card_union_add_card_inter C₀.Ω C₀.Φ
  have:=C₀.many_squares
  have:=C₀.many_phases
  have:=C₀.reduction
  have:=C₀.lower
  have:=C₀.size
  have:=h.cap
  have:=(card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
  omega
 unfold richSet
 have hr:=Finset.le_card_sdiff (C₀.Exc J ∪ univ.biUnion C₀.Reject) (C₀.Ω ∩ C₀.Φ)
 omega
theorem realize{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(hv:y∈C₀.richSet J):
  ∃U:Witness C₀,U.y=y∧U.J=J:=by
 obtain⟨hy,hr⟩:=mem_sdiff.mp hv
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.paid hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.phase_ne hy
 rw[C₀.phase_eq T hT hN] at hp hn
 refine⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩,rfl,rfl⟩
 · exact fun hf=>hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
 · intro i hi h₀
   have hh:y∈C₀.Reject i:=mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
   exact blocks C₀.Reject i hh (C₀.Exc J) hr
variable{C₀}(U:Witness C₀)
theorem Witness.exactMate:∃D:Mate U.T,D.G=U.J.Q:=by
 have he:=C₀.tip_relation U.split (label U.y)
 rw[←U.center,←C₀.sameQ,←U.same] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,rfl⟩
 · apply mul_left_cancel₀ U.T.q_ne
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.slope_relation U.split (label U.y) u
   rw[sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
    ←U.T.lead,←ht] at hh
   apply mul_left_cancel₀ U.T.q_ne
   linear_combination hh
theorem Witness.regime(R:Cards C₀.P (frame r B V F w) C₀.q)
  (ho:¬ Ordinary C₀ R)(hb:¬ Balanced C₀)(hc:¬ CubicBound C₀ R)(hk:¬ SecondBound C₀):
  ∃(D:Mate U.T),D.G=U.J.Q∧Nonempty (ScalarPart D):=by
 obtain⟨D,hd⟩:=U.exactMate
 have hs:Split C₀.P D.G:=hd.symm ▸ U.split
 have he:Biform.project U.T 4 D.form=0:=Classical.byContradiction (fun h=>ho (U.ordinary D R h))
 obtain⟨M,hm,hn,ha,hb',hc'⟩:=Biform.quotient (j:=3) U.T D.degree D.form_ne D.small he
 let J:Cubic D:=⟨M,hm,hn,ha,hb'.extend (by omega)⟩
 have ht:J.test=0:=Classical.byContradiction (fun h=>hb (U.balanced J h))
 have hj:J.middle=0:=Classical.byContradiction (fun h=>hc (U.row J R hs h))
 obtain⟨L₀⟩:=J.linear U.inert ht hj
 have hf:L₀.probe=0:=Classical.byContradiction (fun h=>hk (U.second L₀ hs h))
 exact⟨D,hd,L₀.scalar hf⟩
end
end Fixed
end Shared
end
/- QuartzScalarDet -/
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
namespace ScalarPart
variable(L₀:ScalarPart D)
include L₀ in
theorem determinant(ht:xVar^4∣A.shift P)(hh:Flank.Ready (A.move P))
  (hl:(Flank.line (A.move P)).eval (label y)≠0)(u f:Poly):
  knot A^5∣sample u (label y) (tip P)*sample f (label y) D.G -
   sample u (label y) (tip D.G)*sample f (label y) P:=by
 have hg:¬ W.Good A:=by
  intro he
  have ho:=Flank.overlap W D.jet D.slope_cap ht hh (u:=Polynomial.C (A.c (label y))) he
  rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at ho
  exact hl ho
 have h₅:knot A^5∣L₀.p:=by
  simpa only[mul_one] using L₀.paid_bad ht hg (D.shares₄ ht) (by decide:5≤4+1) 1
 have h₆:knot A^5∣D.form.eval f:=by
  rw[L₀.H.J.eqn,L₀.H.eqn,L₀.eqn,Polynomial.eval_mul,Polynomial.eval_mul,
   Polynomial.eval_mul,Polynomial.eval_C]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₅ _) _) _
 rw[D.form_eval] at h₆
 rw[W.line D.jet D.slope_cap,tip_affine D.width D.bound,←D.low,←D.lead]
 convert dvd_mul_of_dvd_left h₆ (W.adjust u) using 1
 unfold Root.adjust
 ring
theorem tip_formula(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (u:Poly)(z:L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 have ht:=Root.cubic ((slope_deg P).trans (by omega)) (slope_low hv)
 apply mul_left_cancel₀ Root.six_ne
 rw[tip_affine hu hv]
 unfold crown tip mixed
 unfold slope at *
 linear_combination -ht (u+1) z-ht (u-1) z+2*(ht u z)
theorem tip_simple(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:Flank.Ready (A.move P))(z:L)(hl:(Flank.line (A.move P)).eval z≠0):
  ¬knot A^2∣sample (Polynomial.C (A.c z)) z (tip P):=by
 have hh:(sample (Polynomial.C (A.c z)) z (tip P)).derivative.eval A.α =
   2*(Flank.line (A.move P)).eval z:=by
  rw[tip_formula hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
   Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
   Flank.slope_derivative h,Flank.slope_derivative h,Flank.slope_derivative h,
   Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
  ring
 rintro ⟨g,hg⟩
 have hx:2*(Flank.line (A.move P)).eval z=0:=by
  rw[←hh,hg,pow_two]
  simp[Polynomial.derivative_mul,knot]
 exact mul_ne_zero Rigid.double_nz hl hx
end ScalarPart
end
/- QuartzScalarSpread -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
open Link (knot)
structure Exceptional:Prop where
 first:¬ Ordinary C₀ R
 second:¬ Balanced C₀
 third:¬ CubicBound C₀ R
 fourth:¬ SecondBound C₀
theorem spread_tip{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (i:I)(ht:xVar^4∣(frame r B V F w i).shift C₀.P)
  (hl:Flank.line ((frame r B V F w i).move C₀.P)≠0)(u f:Poly)(z:L):
  knot (frame r B V F w i)^5∣sample u z (tip C₀.P)*sample f z J.Q -
   sample u z (tip J.Q)*sample f z C₀.P:=by
 let A₀:=frame r B V F w i
 let H:=expand u (tip C₀.P)*expand f J.Q-expand u (tip J.Q)*expand f C₀.P
 have hs:degreeOf 3 C₀.P≤E:=(Nat.le_add_right ..).trans C₀.seed
 have hs':=J.seed.le.trans hs
 have hd:H.natDegree≤2*E:=by
  rw[two_mul]
  exact(Polynomial.natDegree_sub_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((expand_degree ..).trans ((gate_tip.degree _).trans hs)) ((expand_degree ..).trans hs')))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((expand_degree ..).trans ((gate_tip.degree _).trans hs')) ((expand_degree ..).trans hs))))
 have hh:Polynomial.C (knot A₀^5)∣H:=by
  apply Biform.spread_dvd (C₀.richSet J) (hd.trans_lt (C₀.rich J))
  intro y hy
  obtain⟨U,rfl,rfl⟩:=C₀.realize hJ hy
  obtain⟨D,hD,⟨L₀⟩⟩:=U.regime R he.first he.second he.third he.fourth
  have hv:=L₀.determinant ht (Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht) (U.regular i hl) u f
  rw[hD] at hv
  simp only[H,Polynomial.eval_sub,Polynomial.eval_mul,expand_eval]
  exact hv
 have hv:=map_dvd (Polynomial.evalRingHom (Polynomial.C z)) hh
 simp only[H,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
  Polynomial.eval_mul,expand_eval] at hv
 exact hv
theorem sweep{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (i:I)(ht:xVar^4∣(frame r B V F w i).shift C₀.P)
  {z:L}{f:Poly}(hp:sample f z C₀.P=0)
  (hl:(Flank.line ((frame r B V F w i).move C₀.P)).eval z≠0):
  knot (frame r B V F w i)^4∣sample f z J.Q:=by
 have hh:=Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht
 have hs:=ScalarPart.tip_simple C₀.jet.le C₀.slope_deg.le hh z hl
 refine Biform.strip (n:=1) (Polynomial.prime_X_sub_C _) hs ?_
 have hx:=C₀.spread_tip R hJ he i ht (fun h=>hl (by rw[h,Polynomial.eval_zero]))
  (Polynomial.C ((frame r B V F w i).c z)) f z
 rw[hp,mul_zero,sub_zero] at hx
 exact hx
end Fixed
end Shared
end
end Axis
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
/- QuartzSlopeRead -/
section
abbrev Poly:=Polynomial L
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
def tap(P:Panel)(c:L):Poly:=
 ∑d∈P.support,Polynomial.monomial (d 3)
  (if d 2=1 then P.coeff d*(c^d 0*(0:L)^d 1) else 0)
theorem tap_degree(P:Panel)(c:L):(tap P c).natDegree≤degreeOf 3 P:=
 Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hd=>
  (Polynomial.natDegree_monomial_le _).trans (le_degreeOf_of_mem_support _ hd)
theorem tap_value(P:Panel)(c z:L):
  (tap P c).eval z=(insert (Polynomial.C c) 0 z P).coeff 1:=by
 conv_rhs=>rw[P.as_sum,map_sum,Polynomial.finsetSum_coeff]
 rw[tap,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun d hd=> ?_
 rw[insert_monomial,Polynomial.eval_monomial]
 have he (t:L):(Polynomial.C t*(Polynomial.X:Poly)^d 2).coeff 1 =
   if d 2=1 then t else 0:=by
  rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
 rw[show Polynomial.C (P.coeff d)*(Polynomial.C c^d 0*(0:Poly)^d 1 *
   Polynomial.X^d 2*Polynomial.C z^d 3) =
   Polynomial.C (P.coeff d*(c^d 0*0^d 1)*z^d 3)*Polynomial.X^d 2 by
    rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_zero Polynomial.C,map_pow];ring,he]
 split<;>simp
def grad(P:Panel):=tap P 1-tap P 0
def bias(P:Panel):=tap P 0
theorem grad_degree(P:Panel):(grad P).natDegree≤degreeOf 3 P:=
 (Polynomial.natDegree_sub_le ..).trans (max_le (tap_degree ..) (tap_degree ..))
theorem bias_degree(P:Panel):(bias P).natDegree≤degreeOf 3 P:=tap_degree ..
theorem move_to(e:D.α=A.α)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.move P) =
  insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move P):=by
 have h:(insert u v z).comp D.move.toRingHom =
   (insert (u+Polynomial.C (D.c z-A.c z)) v z).comp A.move.toRingHom:=by
  apply ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     Frame.move_C,insert_C]
  · intro i
    fin_cases i
    · change insert u v z (D.move uVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move uVar)
      rw[Frame.move_u,Frame.move_u,map_add,map_add,insert_U,insert_U,
       Frame.insert_center,Frame.insert_center,map_sub]
      ring
    · change insert u v z (D.move vVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move vVar)
      rw[Frame.move_v,Frame.move_v,insert_V,insert_V]
    · change insert u v z (D.move xVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move xVar)
      rw[Frame.move_x,Frame.move_x,map_add,map_add,insert_X,insert_X,insert_C,insert_C,e]
    · change insert u v z (D.move zVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move zVar)
      rw[Frame.move_z,Frame.move_z,insert_Z,insert_Z]
 exact DFunLike.congr_fun h P
theorem shifted(D:Frame)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.shift P) =
   insert (Polynomial.X*u) (u+Polynomial.X*v) z (D.move P):=by
 rw[D.shift_scale]
 have h:(insert u v z).comp scale.toRingHom=insert (Polynomial.X*u) (u+Polynomial.X*v) z:=by
  apply ringHom_ext
  · intro c
    simp[insert_C]
  · intro i
    fin_cases i<;>simp[insert,uVar,xVar,vVar,zVar]
 exact DFunLike.congr_fun h _
end
section
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
/- QuartzSlopeAffine -/
section
theorem lower_at(e:(top P).eval z*c=(line P).eval z)(u:Poly):
  (lower P z (Polynomial.X*u+Polynomial.C c)).coeff 1 =
   c^2*(line P).eval z*u.eval 0:=by
 have h:lower P z (Polynomial.X*u+Polynomial.C c) =
   Polynomial.X*((Polynomial.X*u+Polynomial.C c)^3 *
    Polynomial.C ((top P).eval z)*u):=by
  rw[lower,←e,map_mul]
  ring
 rw[h,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero,←e]
 simp only[Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
  Polynomial.eval_C]
 ring
theorem first(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (D.c z-A.c z)^2*(2*(line (A.move P)).eval z +
    (turn (A.move P)).eval z*(D.c z-A.c z))*u.eval 0 +
   (small (A.move P) z (Polynomial.C (D.c z-A.c z))).eval 0:=by
 rw[shifted,move_to j.same,first_coefficient j.ready,lower_at (j.root z)]
 simp only[small,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
  Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_add,add_zero]
 ring
theorem linear(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (grad (D.shift P)).eval z*u.eval 0+(bias (D.shift P)).eval z:=by
 rw[grad,bias,Polynomial.eval_sub,tap_value,tap_value,first j,first j,first j,
  Polynomial.eval_C,Polynomial.eval_C]
 ring
theorem determine(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z):
  (grad (D.shift P)).eval z*(delta D f z).derivative.eval 0 +
   (bias (D.shift P)).eval z=0:=by
 have hx:Polynomial.X∣delta D f z:=Polynomial.X_dvd_iff.mpr (by
  rw[Polynomial.coeff_zero_eq_eval_zero,delta_zero,sub_eq_zero];exact hd)
 obtain⟨u,hu⟩:=hx
 have ht:=Germ.moved D f z P
 rw[hs,map_zero,sample,hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
  ←shifted] at ht
 have he:=linear j u u.derivative z
 rw[ht,Polynomial.coeff_zero] at he
 rw[hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 exact he.symm
end
/- QuartzSlopePick -/
section
theorem read_zero(P:Panel)(p:Fin 4→ L):
  eval p (zeroX P)=(insert (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3) P).eval 0:=by
 let right:=(Polynomial.evalRingHom 0).comp (insert (Polynomial.C (p 0))
  (Polynomial.C (p 1)) (p 3))
 have he:(eval p).comp zeroX.toRingHom=right:=by
  apply ringHom_ext
  · intro a
    simp[right,insert_C,zeroX]
  · intro i
    fin_cases i<;>simp[right,insert,zeroX,uVar,vVar,xVar,zVar]
 exact DFunLike.congr_fun he P
theorem visible(j:Branch P A D)(hn:¬xVar^2∣D.shift P):
  grad (D.shift P)≠0∨bias (D.shift P)≠0:=by
 by_contra! he
 obtain⟨Q,hQ⟩:=j.lower
 rw[pow_one] at hQ
 have hz:zeroX Q=0:=by
  apply MvPolynomial.funext
  intro p
  rw[read_zero,map_zero]
  have h:=linear j (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3)
  rw[he.1,he.2,Polynomial.eval_zero,zero_mul,add_zero,hQ,map_mul,insert_X,
   Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at h
  exact h
 have hx:=remainder Q
 rw[hz,sub_zero] at hx
 exact hn (by rw[hQ,pow_two];exact mul_dvd_mul_left _ hx)
def key(P:Panel):Poly:=if grad P=0 then bias P else grad P
theorem key_ne(j:Branch P A D)(hn:¬xVar^2∣D.shift P):
  key (D.shift P)≠0:=by
 unfold key
 split
 · exact(visible j hn).resolve_left (not_not.mpr ‹_›)
 · assumption
theorem key_degree(P:Panel):(key P).natDegree≤degreeOf 3 P:=by
 unfold key
 split
 · exact bias_degree _
 · exact grad_degree _
theorem key_live(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0):(grad (D.shift P)).eval z≠0:=by
 intro he
 have h:=determine j hs hd
 rw[he,zero_mul,zero_add] at h
 unfold key at hk
 split at hk<;>contradiction
end
section
variable{s t:Poly}{d:Exp}
/- QuartzSlopeChart -/
section
def ordinate(t:Poly):Panel:= -zp t*xVar+xVar^2*vVar+xVar^3*uVar
def tangent(t:Poly):Panel:= -zp t+MvPolynomial.C 2*xVar*vVar
def term(s t:Poly)(w:ℕ)(d:Exp):=
 zp s^(w-d 1)*ordinate t^d 0*tangent t^d 1*(zp s*xVar)^d 2*zVar^d 3
def chart(s t:Poly)(w:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (term s t w)
theorem mono(s t:Poly)(w:ℕ)(d:Exp)(c:L):
  chart s t w (monomial d c)=MvPolynomial.C c*term s t w d:=by
 have hh:chart s t w (monomial d 1)=term s t w d:=by
  simpa only[chart,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L (term s t w) d
 have he:monomial d c=c•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,hh,smul_eq_C_mul]
def dial(a:L):Poly:=Polynomial.C (a⁻¹)*Polynomial.X
def read(u v:Poly)(z a:L):Panel →+* Poly:=
 eval₂Hom Polynomial.C ![u,v,dial a,Polynomial.C z]
theorem read_C(u v:Poly)(z a c:L):
  read u v z a (MvPolynomial.C c)=Polynomial.C c:=eval₂Hom_C ..
theorem read_X(u v:Poly)(z a:L):read u v z a xVar=dial a:=eval₂Hom_X' ..
theorem read_Z(u v:Poly)(z a:L):read u v z a zVar=Polynomial.C z:=eval₂Hom_X' ..
theorem read_U(u v:Poly)(z a:L):read u v z a uVar=u:=eval₂Hom_X' ..
theorem read_V(u v:Poly)(z a:L):read u v z a vVar=v:=eval₂Hom_X' ..
theorem read_zp(u v:Poly)(z a:L)(p:Poly):
  read u v z a (zp p)=Polynomial.C (p.eval z):=by
 induction p using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
   map_mul,map_pow,read_C,read_Z,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
theorem read_power(h:xVar^n∣P)(u v:Poly)(z a:L):
  Polynomial.X^n∣read u v z a P:=by
 have hh:=map_dvd (read u v z a) h
 rw[map_pow,read_X,dial,mul_pow] at hh
 exact(dvd_mul_left ..).trans hh
end
/- QuartzSlopeWarp -/
section
def liftU(u v:Poly)(a b:L):Poly:=
 -Polynomial.C b*dial a+dial a^2*v+dial a^3*u
def liftV(v:Poly)(a b:L):Poly:= -Polynomial.C b+2*dial a*v
theorem dial_inv(ha:a≠0):
  Polynomial.C a*dial a=Polynomial.X:=by
 rw[dial,←mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem read_chart(hw:degreeOf 1 P≤w)(ha:s.eval z≠0){g:Poly}
  (hv:liftV v (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g)(u:Poly):
  read u v z (s.eval z) (chart s t w P) =
   Polynomial.C (s.eval z)^w*insert (liftU u v (s.eval z) (t.eval z)) g z P:=by
 have hU:read u v z (s.eval z) (ordinate t)=liftU u v (s.eval z) (t.eval z):=by
  simp only[ordinate,liftU,map_add,map_mul,map_pow,map_neg,read_zp,read_X,read_V,read_U]
 have hV:read u v z (s.eval z) (tangent t)=Polynomial.C (s.eval z)*g:=by
  rw[←hv,tangent,liftV,map_add,map_mul,map_mul,map_neg,read_zp,read_C,map_ofNat,
   read_X,read_V]
 rw[P.as_sum,map_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hw d hd
 rw[mono,term,map_mul,read_C,map_mul,map_mul,map_mul,map_mul,map_pow,read_zp,map_pow,hU,
  map_pow,hV,map_pow,map_mul,read_zp,read_X,dial_inv ha,map_pow,read_Z,insert_monomial,mul_pow]
 conv_rhs=>lhs;rw[←Nat.sub_add_cancel h,pow_add]
 ring
theorem split(hf:f.eval 0=0):
  ∃p:Poly,f=Polynomial.X*(Polynomial.C (f.derivative.eval 0)+Polynomial.X*p):=by
 obtain⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr
  (show f.coeff 0=0 by rwa[Polynomial.coeff_zero_eq_eval_zero])
 have h:f.derivative.eval 0=g.eval 0:=by
  rw[hg,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
   Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 obtain⟨p,hp⟩:=Polynomial.X_dvd_iff.mpr
  (show(g-Polynomial.C (f.derivative.eval 0)).coeff 0=0 by
   rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self])
 refine⟨p,?_⟩
 rw[←hp,add_sub_cancel,hg]
end
/- QuartzSlopeTangent -/
section
theorem lift(ha:a≠0)(hf:f.eval 0=0)(he:a*f.derivative.eval 0+b=0):
  ∃u v,liftU u v a b=f∧liftV v a b=Polynomial.C a*f.derivative:=by
 obtain⟨p,hp⟩:=split hf
 obtain⟨q,hq⟩:(2:Poly)∣p.derivative:=by
  refine⟨Polynomial.C (2:L)⁻¹*p.derivative,?_⟩
  rw[←mul_assoc,←show Polynomial.C (2:L)=(2:Poly) from map_ofNat _ _,
   ←map_mul,mul_inv_cancel₀ Rigid.double_nz,map_one,one_mul]
 let s:=Polynomial.C a
 have hx:s*dial a=Polynomial.X:=dial_inv ha
 have hb: -Polynomial.C b=s*Polynomial.C (f.derivative.eval 0):=by
  rw[←map_neg,show -b=_ from (eq_neg_of_add_eq_zero_left he).symm,map_mul]
 refine⟨-s^3*q,s^2*(p+Polynomial.X*q),?_,?_⟩
 · conv_rhs=>rw[hp]
   rw[liftU,hb,←hx]
   ring
 · have hd:f.derivative=Polynomial.C (f.derivative.eval 0) +
     2*Polynomial.X*p+Polynomial.X^2*(2*q):=by
    conv_lhs=>rw[hp]
    rw[Polynomial.derivative_mul,Polynomial.derivative_X,map_add,Polynomial.derivative_C,
     Polynomial.derivative_mul,Polynomial.derivative_X,hq]
    ring
   conv_rhs=>rw[hd]
   rw[liftV,hb,←hx]
   change _=s*_
   ring
theorem transfer(hw:degreeOf 1 Q≤w)
  (ha:s.eval z≠0)(hf:f.eval 0=0)
  (he:s.eval z*f.derivative.eval 0+t.eval z=0)
  (hp:sample f z P=0)(hv:degreeOf 1 P≤1)(R:Panel)
  (ht:xVar^n∣chart s t w Q-chart s t 1 P*R):
  Polynomial.X^n∣sample f z Q:=by
 obtain⟨u,v,hu,hv'⟩:=lift ha hf he
 have hh:=read_power ht u v z (s.eval z)
 unfold sample at hp
 rw[map_sub,map_mul,read_chart hw ha hv',read_chart hv ha hv',hu,
  hp,mul_zero,zero_mul,sub_zero] at hh
 exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow w).dvd_mul_left.mp hh
theorem contact(j:Branch P A D)(hw:degreeOf 1 Q≤w)
  (hv:degreeOf 1 P≤1)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0)
  (R:Panel)(ht:xVar^n ∣
   chart (grad (D.shift P)) (bias (D.shift P)) w (D.move Q) -
   chart (grad (D.shift P)) (bias (D.shift P)) 1 (D.move P)*R):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z Q:=by
 apply Sheet.remove_taylor
 rw[←moved]
 refine transfer ((D.move_slope _).trans hw) (key_live j hs hd hk) ?_
  (determine j hs hd) ?_ ((D.move_slope _).trans hv) R ht
 · rw[delta_zero,sub_eq_zero];exact hd
 · rw[moved,hs,map_zero]
end
/- QuartzSlopeDifference -/
section
theorem insert_congr{d:Poly}(hu:d∣u-v)(f:Poly)
  (Q:Panel)(z:L):
  d∣insert u f z Q-insert v f z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[insert_C,insert_C,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply sub_product hP
  fin_cases i
  · change d∣insert u f z uVar-insert v f z uVar
    rw[insert_U,insert_U]
    exact hu
  · change d∣insert u f z vVar-insert v f z vVar
    rw[insert_V,insert_V,sub_self]
    exact dvd_zero _
  · change d∣insert u f z xVar-insert v f z xVar
    rw[insert_X,insert_X,sub_self]
    exact dvd_zero _
  · change d∣insert u f z zVar-insert v f z zVar
    rw[insert_Z,insert_Z,sub_self]
    exact dvd_zero _
theorem residue(h:Ready P)(hu:Polynomial.X^3∣u-v)
  (hf:Polynomial.X^4∣insert u f z P-insert v f z P):
  Polynomial.X^4∣(u-v)*difference P z u v:=by
 obtain⟨Q,hQ⟩:=h.form
 have hc:Polynomial.X^4∣Polynomial.X^2*(insert u f z Q-insert v f z Q):=by
  rw[show(Polynomial.X:Poly)^4=Polynomial.X^2*Polynomial.X^2 from pow_add _ 2 2]
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by decide:2≤3)).trans (insert_congr hu f Q z))
 have hx:Polynomial.X^4∣Polynomial.X *
   (small P z u+ramp P z u*f-(small P z v+ramp P z v*f)):=by
  rw[pow_succ',add_sub_add_comm,←sub_mul]
  exact mul_dvd_mul_left _ (dvd_add (small_congr hu _ _) (dvd_mul_of_dvd_left (ramp_congr hu _ _) _))
 rw[hQ,hQ,add_sub_add_comm,add_sub_add_comm,←mul_sub,←mul_sub,lower_diff] at hf
 exact(dvd_add_left hx).mp ((dvd_add_left hc).mp hf)
theorem distinguished(h:Ready P)(hl:(line P).eval z≠0)
  (ht:(top P).eval z*c=(line P).eval z)(hu:u.eval 0=c)(hv:v.eval 0=c)
  (hd:u-v=Polynomial.X^3)(f:Poly):
  ¬ Polynomial.X^4∣insert u f z P-insert v f z P:=by
 intro hh
 have hr:=residue h (show Polynomial.X^3∣u-v by rw[hd]) hh
 rw[hd,pow_succ (Polynomial.X:Poly) 3] at hr
 have hg:=(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hg
 simp only[difference,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_pow,Polynomial.eval_C,hu,hv,ht,sub_self,mul_zero,add_zero] at hg
 exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul (ht.trans_ne hl)))
  (left_ne_zero_of_mul (ht.trans_ne hl)) hg
end
/- QuartzSlopeSharp -/
section
theorem test_order(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (ha:s.eval z≠0)(hl:(line (A.move P)).eval z≠0)
  (t:Poly):¬ xVar^4∣chart s t 1 (D.move P):=by
 intro hd
 let a:=s.eval z
 let b:=t.eval z
 let shift:=D.c z-A.c z
 let g:Poly:= -Polynomial.C (b/a)
 let rep (u:Poly):=liftU u 0 a b+Polynomial.C shift
 have he:liftV 0 (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g:=by
  unfold liftV g
  rw[mul_zero,add_zero,mul_neg,←map_mul,mul_div_cancel₀ _ ha]
 have hh (u:Poly):Polynomial.X^4∣insert (rep u) g z (A.move P):=by
  have hx:=read_power hd u 0 z (s.eval z)
  rw[read_chart ((D.move_slope P).trans hv) ha he,move_to j.same] at hx
  exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow 1).dvd_mul_left.mp hx
 have hn (u:Poly):(rep u).eval 0=shift:=by simp[rep,liftU,dial]
 have hm:rep (Polynomial.C a^3)-rep 0=Polynomial.X^3:=by
  rw[←dial_inv (show a≠0 from ha)]
  unfold rep liftU
  ring
 exact distinguished j.ready hl (j.root z) (hn _) (hn _) hm g (dvd_sub (hh _) (hh _))
theorem sharp(j:Branch P A D)(hv:degreeOf 1 P≤1)(hs:s≠0)(t:Poly):
  ¬ xVar^4∣chart s t 1 (D.move P):=by
 obtain⟨z,hz⟩:∃z,(s*line (A.move P)).eval z≠0:=by
  by_contra! hn
  exact mul_ne_zero hs j.active (Polynomial.funext (fun z=>by rw[hn,Polynomial.eval_zero]))
 rw[Polynomial.eval_mul] at hz
 exact test_order j hv (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) t
theorem free(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (hs:s≠0)(t:Poly)(h:xVar^n∣chart s t 1 (D.move P)*Q):
  xVar^(n-3)∣Q:=by
 by_cases hn:n≤3
 · rw[Nat.sub_eq_zero_of_le hn,pow_zero]
   exact one_dvd _
 exact Axis.Biform.strip (n:=3) (prime_X (i:=(2:Fin 4))) (sharp j hv hs t)
  (by rwa[Nat.sub_add_cancel (by omega:3≤n)])
end
section
variable{H J:ℕ}
/- QuartzSlopeShape -/
section
def fits(E H:ℕ)(d:Exp):=
 d 1+3*d 0≤d 2∧d 3+E*(2*d 1+3*d 0)≤H+E*d 2
def Shape(E H:ℕ)(P:Panel):= ∀d∈P.support,fits E H d
namespace Shape
theorem extend(p:Shape E H P)(h:H≤J):Shape E J P:=
 fun d hd=>⟨(p d hd).1,(p d hd).2.trans (Nat.add_le_add_right h _)⟩
theorem add(p:Shape E H P)(q:Shape E H Q):Shape E H (P+Q):=by
 intro d hd
 exact(mem_union.mp (support_add hd)).elim (p d) (q d)
theorem mul(p:Shape E H P)(q:Shape E J Q):Shape E (H+J) (P*Q):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 obtain⟨h₁,h₂⟩:=p a ha
 obtain⟨h₃,h₄⟩:=q b hb
 simp only[fits,Finsupp.add_apply,Nat.mul_add] at *
 clear * - h₁ h₃ h₂ h₄; omega
theorem pow(p:Shape E H P)(n:ℕ):Shape E (n*H) (P^n):=by
 induction n with
 | zero=>
  rw[pow_zero]
  intro d hd
  rw[support_one,mem_singleton] at hd
  simp[fits,hd]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul p
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Panel}
  (h:∀i∈s,Shape E H (f i)):Shape E H (∑i∈s,f i):=by
 intro d hd
 obtain⟨i,hi,hf⟩:=mem_biUnion.mp (support_sum hd)
 exact h i hi _ hf
theorem neg(p:Shape E H P):Shape E H (-P):=by
 intro d hd
 rw[support_neg] at hd
 exact p d hd
theorem constant(c:L):Shape E 0 (MvPolynomial.C c):=by
 intro d hd
 have h:d=0:=by
  rw[MvPolynomial.C_apply,support_monomial] at hd
  split at hd
  · exact(notMem_empty _ hd).elim
  exact mem_singleton.mp hd
 simp[h,fits]
theorem variableZ:Shape E 1 zVar:=by
 intro d hd
 rw[zVar,support_X,mem_singleton] at hd
 simp[hd,fits]
theorem seed(h:s.natDegree≤H):Shape E H (zp s):=by
 intro d hd
 have h₁:=jdeg_le.mp (zp_jdeg s).le d hd
 have h₂:=(le_degreeOf_of_mem_support 3 hd).trans ((zp_degree _).trans h)
 have h₃:d 0=0:=by omega
 have h₄:d 1=0:=by omega
 simp only[fits,h₃,h₄,Nat.mul_zero]
 omega
theorem later(p:Shape E E P):Shape E 0 (P*xVar):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[xVar,support_X,mem_singleton] at hb
 obtain⟨h₁,h₂⟩:=p a ha
 simp[fits,hb,Nat.mul_add]
 rw[Nat.mul_add] at h₂
 omega
theorem atom{i:Fin 4}{k:ℕ}
  (hh:fits E H (Finsupp.single 2 k+Finsupp.single i 1)):
  Shape E H (xVar^k*MvPolynomial.X i):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
 rw[support_X,mem_singleton] at hb
 rwa[ha,hb]
theorem ordinary(h:t.natDegree≤E):Shape E 0 (ordinate t):=by
 refine((seed h).neg.later.add (atom ?_)).add (atom ?_)<;>simp[fits]<;>omega
theorem differential(h:t.natDegree≤E):Shape E E (tangent t):=by
 rw[tangent,mul_assoc]
 apply(seed h).neg.add
 have hc:Shape E E (xVar*vVar):=by
  simpa only[pow_one] using (atom (k:=1) (H:=E) (E:=E) (i:=1)
   (by simp[fits];omega))
 simpa only[zero_add] using (constant 2).mul hc
end Shape
end
/- QuartzSlopeCap -/
section
theorem term_shape(hs:s.natDegree≤E)(ht:t.natDegree≤E)(hv:d 1≤w)
  (hz:d 3≤H):Shape E (H+w*E) (term s t w d):=by
 have h:=(((((Shape.seed (E:=E) hs).pow (w-d 1)).mul ((Shape.ordinary ht).pow (d 0))).mul
  ((Shape.differential ht).pow (d 1))).mul ((Shape.seed (E:=E) hs).later.pow (d 2))).mul
   ((Shape.variableZ (E:=E)).pow (d 3))
 refine h.extend ?_
 rw[Nat.sub_mul,Nat.mul_zero,Nat.mul_zero,Nat.mul_one]
 have:=Nat.mul_le_mul_right E hv
 omega
theorem chart_shape(hs:s.natDegree≤E)(ht:t.natDegree≤E)
  (hv:degreeOf 1 P≤w)(hz:degreeOf 3 P≤H):
  Shape E (H+w*E) (chart s t w P):=by
 rw[P.as_sum,map_sum]
 apply Shape.sum
 intro d hd
 rw[mono]
 simpa only[zero_add] using (Shape.constant (E:=E) (P.coeff d)).mul (term_shape (d:=d) hs ht
  (degreeOf_le_iff.mp hv d hd) ((le_degreeOf_of_mem_support 3 hd).trans hz))
theorem seed_shift(D:Frame)(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E):
  degreeOf 3 (D.shift P)≤E:=by
 rw[D.shift_scale]
 exact(Projection.seed_scale _).trans
  ((D.move_seed _).trans ((Nat.add_le_add_left hu _).trans he))
def project(D:Frame)(P:Panel)(w:ℕ):=
 (chart (grad (D.shift P)) (bias (D.shift P)) w).comp D.move.toLinearMap
theorem law_shape(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(D:Frame):
  Shape E (2*E) (project D P 1 P):=by
 have hs:=seed_shift D hu he
 have hz:=(D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 rw[show 2*E=E+1*E by omega]
 exact chart_shape (s:=grad (D.shift P)) (t:=bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
  ((D.move_slope P).trans hv) hz
theorem report_shape(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E)(D:Frame)
  (hp:Q∈box B w S h):
  Shape E (S+B+w*E) (project D P w Q):=by
 have hs:=seed_shift D hu he
 by_cases hn:Q=0
 · rw[hn,map_zero]
   intro d hd
   rw[support_zero] at hd
   exact(notMem_empty d hd).elim
 obtain⟨hu',hv',hz,_⟩:=box_caps hp hn
 exact chart_shape (s:=grad (D.shift P)) (t:=bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
  ((D.move_slope Q).trans hv') ((D.move_seed _).trans (Nat.add_le_add hz.le hu'))
end
end
end
end
end Slope
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSlopeTick -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
variable{s t:Poly}{d:Exp}
variable{H J:ℕ}
section
def width(E H l i:ℕ):=H+1+E*(l-i)-E*i
@[ext] structure Tick (E H n:ℕ) where
 j:ℕ
 l:ℕ
 i:ℕ
 z:ℕ
 hj:j<n
 hl:l<n-3*j
 hi:i≤l
 hz:z<width E H l i
namespace Tick
def bundle(E H n:ℕ):
  Tick E H n ≃ ((j:Fin n)×(l:Fin (n-3*j.val)) ×
   (i:Fin (l.val+1))×Fin (width E H l.val i.val)) where
 toFun t:=⟨⟨t.j,t.hj⟩,⟨t.l,t.hl⟩,⟨t.i,Nat.lt_succ_of_le t.hi⟩,⟨t.z,t.hz⟩⟩
 invFun t:=⟨t.1,t.2.1,t.2.2.1,t.2.2.2,t.1.isLt,t.2.1.isLt,Nat.le_of_lt_succ t.2.2.1.isLt,
  t.2.2.2.isLt⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance finite (E H n:ℕ):Fintype (Tick E H n):=
 Fintype.ofEquiv _ (bundle E H n).symm
def jet(t:Tick E H n):=vector t.j t.i (t.l+3*t.j) t.z
theorem injective:Function.Injective (jet (E:=E) (H:=H) (n:=n)):=by
 intro t s he
 have h₁:t.j=s.j:=DFunLike.congr_fun he 0
 have h₂:t.l+3*t.j=s.l+3*s.j:=DFunLike.congr_fun he 2
 exact Tick.ext h₁ (by omega) (DFunLike.congr_fun he 1) (DFunLike.congr_fun he 3)
theorem width_iff{j l i z:ℕ}(hi:i≤l):
  z<width E H l i↔z+E*(2*i+3*j)≤H+E*(l+3*j):=by
 unfold width
 rw[Nat.mul_sub,two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
 have:=Nat.mul_le_mul_left E hi
 clear * - this; omega
theorem mem:
  d∈Set.range (jet:Tick E H n→Exp)↔fits E H d∧d 2<n:=by
 constructor
 · rintro ⟨t,rfl⟩
   simp only[jet,fits,vector₀,vector₁,vector₂,vector₃]
   have hh:=t.hl
   exact⟨⟨Nat.add_le_add_right t.hi _,(width_iff t.hi).mp t.hz⟩,by omega⟩
 · rintro ⟨⟨hi,hz⟩,hl⟩
   refine⟨⟨d 0,d 2-3*d 0,d 1,d 3,by omega,by omega,by omega,?_⟩,?_⟩
   · rw[width_iff (j:=d 0) (by omega),Nat.sub_add_cancel (by omega)]
     exact hz
   · ext i
     fin_cases i<;>simp[jet]<;>omega
end Tick
end
/- QuartzSlopeTickCount -/
section
def size(n:ℕ):= ∑j∈range n, ∑l∈range (n-3*j),(l+1)
theorem sum_width{l:ℕ}(h:E*l≤H+1):
  ∑i∈range (l+1),width E H l i=(l+1)*(H+1):=by
 have he (i:ℕ) (hi:i∈range (l+1)):
   width E H l i+E*i=H+1+E*(l-i):=by
  apply Nat.sub_add_cancel
  exact(Nat.mul_le_mul_left E (Nat.le_of_lt_succ (mem_range.mp hi))).trans
   (h.trans (Nat.le_add_right ..))
 have ht:=sum_congr (s₁:=range (l+1)) rfl he
 have hm:=sum_range_reflect (fun i=>E*i) (l+1)
 simp only[Nat.add_sub_cancel] at hm
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,hm] at ht
 exact Nat.add_right_cancel ht
theorem card(h:E*n≤H+1):Fintype.card (Tick E H n)=size n*(H+1):=by
 rw[Fintype.card_congr (Tick.bundle E H n)]
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[size,sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun l _=> ?_
 rw[Fin.sum_univ_eq_sum_range (fun i=>width E H l.val i)]
 exact sum_width ((Nat.mul_le_mul_left E (l.isLt.le.trans (Nat.sub_le ..))).trans h)
open Module
def shade(E H n:ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (Tick.jet:Tick E H n→Exp))
def shadeBasis(E H n:ℕ):Basis (Tick E H n) L (shade E H n):=
 (basisRestrictSupport L (Set.range (Tick.jet:Tick E H n→Exp))).reindex
  (Equiv.ofInjective _ Tick.injective).symm
instance (E H n:ℕ):Module.Finite L (shade E H n):= .of_basis (shadeBasis E H n)
theorem shade_rank(hh:E*n≤H+1):finrank L (shade E H n)=size n*(H+1):=
 (finrank_eq_card_basis (shadeBasis E H n)).trans (card hh)
theorem mem_shade(h:P∈shade E H n)(hd:d∈P.support):fits E H d∧d 2<n:=by
 rw[shade,mem_restrictSupport_iff] at h
 exact Tick.mem.mp (h hd)
theorem shade_shape(Q:shade E H n):Shape E H Q.val:=
 fun _ hd=>(mem_shade Q.property hd).1
theorem shade_zero(Q:shade E H n)(h:xVar^n∣Q.val):Q=0:=by
 apply Subtype.ext
 change Q.val=0
 by_contra hn
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(mem_shade Q.property hd).2.not_ge (divide_iff.mp h d hd)
def test(E H n:ℕ):Panel →ₗ[L] (Tick E H n→ L):=
 LinearMap.pi (fun i=>MvPolynomial.lcoeff L (Tick.jet i))
theorem test_zero(h:Shape E H P)(hz:test E H n P=0):xVar^n∣P:=by
 refine divide_iff.mpr fun d hd=>le_of_not_gt fun h'=> ?_
 obtain⟨i,rfl⟩:=Tick.mem.mpr ⟨h d hd,h'⟩
 exact mem_support_iff.mp hd (congrFun hz i)
end
/- QuartzSlopeReport -/
section
open Module
abbrev reserve(B w S E:ℕ):=S+B+w*E
abbrev Pad(B w S E n:ℕ):=shade E (reserve B w S E-2*E) (n-3)
def board(P:Panel)(D:Frame)(B w S h E n:ℕ):
  (box B w S h×Pad B w S E n) →ₗ[L] (Tick E (reserve B w S E) n→ L):=
 (test E (reserve B w S E) n).comp (LinearMap.coprod
  ((project D P w).comp (box B w S h).subtype)
  ((LinearMap.mulLeft L (project D P 1 P)).comp
   (shade E (reserve B w S E-2*E) (n-3)).subtype))
def Active(P:Panel)(A D:Frame)(n:ℕ):=
 n≠0→Branch P A D∧grad (D.shift P)≠0
theorem board_zero(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  {R:Pad B w S E n}{U:box B w S h}
  (hz:board P D B w S h E n (U,R)=0):
  xVar^n∣project D P w U.val+project D P 1 P*R.val:=by
 have hm:2*E+(reserve B w S E-2*E)=reserve B w S E:=by
  unfold reserve
  rw[add_mul] at hs
  omega
 have ht:=(law_shape hu hv he D).mul (shade_shape R)
 rw[hm] at ht
 exact test_zero ((report_shape hu he D U.property).add ht) hz
theorem inject(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)
  (R:Pad B w S E n)(hz:board P D B w S h E n (0,R)=0):R=0:=by
 have hd:=board_zero hu hv he hs hz
 rw[Submodule.coe_zero,map_zero,zero_add] at hd
 apply shade_zero
 by_cases hn:n=0
 · subst n;change xVar^0∣R.val;rw[pow_zero];exact one_dvd _
 obtain⟨j,hj⟩:=ha hn
 exact free j hv hj (bias (D.shift P)) hd
abbrev Report(P:Panel) (D:Frame) (B w S h E n:ℕ):=
 Discount.Space (board P D B w S h E n)
def cost(B w S E n:ℕ):=
 size n*(reserve B w S E+1)-size (n-3)*(reserve B w S E-2*E+1)
theorem rank(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)(B w h:ℕ):
  finrank L (Report P D B w S h E n)=cost B w S E n:=by
 have hh:=Discount.rank _ (inject (h:=h) (B:=B) (w:=w) hu hv he hs ha)
 have h₀:E*n≤reserve B w S E+1:=by
  unfold reserve
  rw[add_mul,mul_comm n E] at hs
  omega
 have h₁:E*(n-3)≤reserve B w S E-2*E+1:=by
  unfold reserve
  rw[add_mul,mul_comm n E] at hs
  rw[Nat.mul_sub]
  clear * - he hs; omega
 rw[finrank_pi L,card h₀,shade_rank h₁] at hh
 exact Nat.eq_sub_of_add_eq hh
theorem report_contact(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n){U:box B w S h}
  (hz:Discount.outer (board P D B w S h E n) U=0)
  (hp:sample f z P=0)(hd:D.hit f z)(hk:(key (D.shift P)).eval z≠0):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z U.val:=by
 by_cases hn:n=0
 · rw[hn,pow_zero];exact one_dvd _
 obtain⟨R,hR⟩:=Discount.lift hz
 have ht:=board_zero hu hv he hs hR
 have hw:degreeOf 1 U.val≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp U.property d hd).2.1
 apply contact (ha hn).1 hw hv hp hd hk (-R.val)
 rw[mul_neg,sub_neg_eq_add]
 exact ht
end
end Slope
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{f:K→ Polynomial L}{Γ:Finset K}
/- QuartzSlopeGroup -/
section
namespace Cards
variable(R:Cards P A q)
def order(d:Plan)(i:I):=
 if R.tags i= .once∧Slope.grad ((R.alt i).shift P)≠0 then d.b₁ else 0
def slopeFee(d:Plan)(S E:ℕ)(t:Tag):=
 if t= .once then Slope.cost d.B d.w S E d.b₁ else 0
abbrev Slopes(d:Plan) (S h E:ℕ):=
 (i:I)→ Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)
instance (d:Plan) (S h E:ℕ):Module.Finite L (R.Slopes d S h E):=by
 unfold Slopes
 infer_instance
def slopeGate(d:Plan)(S h E:ℕ):
  box d.B d.w S h →ₗ[L] R.Slopes d S h E:=
 LinearMap.pi fun i=>Discount.outer (Slope.board P (R.alt i) d.B d.w S h E (R.order d i))
theorem live(d:Plan)(i:I):Slope.Active P (A i) (R.alt i) (R.order d i):=by
 intro hn
 rw[order] at hn
 split at hn
 · rename_i h
   exact⟨(R i).branch (Or.inl h.1),h.2⟩
 · contradiction
theorem room(hs:(d.b₁+2)*E≤S)(i:I):(R.order d i+2)*E≤S:=by
 refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) hs
 unfold order
 split<;>omega
theorem rank(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)(h:ℕ):
  finrank L (R.Slopes d S h E)≤ ∑i,slopeFee d S E (R.tags i):=by
 let _:∀i:I,Module.Free L (Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)):=
  fun _=>inferInstance
 unfold Slopes
 rw[finrank_pi_fintype]
 refine sum_le_sum fun i _=> ?_
 rw[Slope.rank hu hv he (R.room hs i) (R.live d i)]
 unfold order slopeFee
 split
 · rename_i h
   rw[ite_eq_left h.1]
 · simp only[Slope.cost,Slope.size,range_zero,sum_empty,zero_mul,zero_tsub,zero_le]
def inclined(d:Plan)(P':Panel)(f:K→ Polynomial L)(Γ:Finset K):=
 ∀y∈Γ, ∀i,(R i).tag= .once→(R.alt i).hit (f y) (label y) →
  (Slope.key ((R.alt i).shift P)).eval (label y)≠0 →
  (Polynomial.X-Polynomial.C (A i).α)^d.b₁∣sample (f y) (label y) P'
theorem incline(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)
  (hp:Solves f Γ P){U:box d.B d.w S h}
  (hz:R.slopeGate d S h E U=0):R.inclined d U.val f Γ:=by
 intro y hy i ho hh hk
 have hg:=Slope.key_live ((R i).branch (Or.inl ho)) (hp y hy) hh hk
 have hn:Slope.grad ((R.alt i).shift P)≠0:=
  fun e=>hg (by rw[show(R i).D=R.alt i from rfl,e,Polynomial.eval_zero])
 have hx:=Slope.report_contact hu hv he (R.room hs i) (R.live d i) (U:=U)
  (congrFun hz i) (hp y hy) hh hk
 have hi:(R.alt i).α=(A i).α:=(R i).same
 rwa[hi,order,ite_eq_left (And.intro (show R.tags i= .once from ho) hn)] at hx
end Cards
end
section
variable{m:Bool}
namespace Adjust
/- QuartzSlopePlan -/
section
def charge(m:Bool)(t:Tag):=
 if m=true∧(t.simple∨t.moving) then 4 else t.credit
def gain(m:Bool)(d:Plan)(t:Tag):=d.bonus t+d.k*charge m t
def need(m:Bool)(d:Plan)(t:Tag):=d.m+gain m d t-d.k*t.main
def limit(m:Bool)(d:Plan):=
 max (max (gain m d .once) (gain m d .twice))
  (max (gain m d .mobile) (max (gain m d .forced) (gain m d .five)))
def backup(d:Plan)(t:Tag):=if t= .twice then d.b₂ else 0
def primary(m:Bool)(d:Plan)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>need m d (t i)⟩
def secondary(d:Plan)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>backup d (t i)⟩
theorem under(m:Bool)(d:Plan){t:Tag}(h:4≤t.main):
  gain m d t≤limit m d:=by
 unfold limit
 cases t<;>first | contradiction | simp[Tag.main] at h | omega
 all_goals omega
variable{A:Frame}{n:ℕ}(e:Entry P A n)(u:Polynomial L)(z:L)
def mark(e:Entry P A n):=
 Entry.fixedMark P A*if e.tag= .once then Slope.key (e.D.shift P) else 1
def loss:= ¬ A.hit u z∧4≤n∧(mark e).eval z=0
theorem held(hh:¬loss e u z):¬ e.stationary u z:=by
 intro hs
 apply hh
 refine⟨hs.1,e.order_ge (Or.imp_right Or.inl hs.2.1),?_⟩
 rw[mark,Polynomial.eval_mul,hs.2.2,zero_mul]
theorem unmarked(hm:¬ A.hit u z)(hh:¬loss e u z)
  (hs:e.tag.simple∨e.tag.moving):(line (A.move P)).eval z≠0:=by
 have hn:line (A.move P)≠0:=
  hs.elim (fun g=>(e.branch g).active) (fun g=>(e.mobile g).line_ne)
 have hc:=e.order_ge (Or.imp_right Or.inr hs)
 intro he
 apply hh
 refine⟨hm,hc,?_⟩
 rw[mark,Entry.fixedMark,ite_eq_right hn,Polynomial.eval_mul,he,zero_mul]
theorem live(hm:¬ A.hit u z)(hh:¬loss e u z)(hs:e.tag= .once):
  (Slope.key (e.D.shift P)).eval z≠0:=by
 intro he
 apply hh
 refine⟨hm,e.order_ge (Or.inl (Or.inl hs)),?_⟩
 rw[mark,ite_eq_left hs,Polynomial.eval_mul,he,mul_zero]
def loan(m:Bool):=if A.hit u z then n else if loss e u z then 0 else charge m e.tag
def value(m:Bool)(d:Plan):=if A.hit u z then need m d e.tag else
  if loss e u z∨e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem local_credit(m:Bool)(d:Plan):
  (if A.hit u z then d.m else 0)+gain m d e.tag ≤
  value e u z m d+d.k*loan e u z m +
   (if loss e u z then limit m d else 0) +
   (if e.variableMiss d.bM u z then d.bM else 0):=by
 by_cases hh:A.hit u z
 · rw[ite_eq_left hh,value,ite_eq_left hh,loan,ite_eq_left hh,need,e.main]
   omega
 rw[ite_eq_right hh,value,ite_eq_right hh,loan,ite_eq_right hh,zero_add]
 by_cases hx:loss e u z
 · simp only[ite_eq_left hx]
   have hp:=under m d (t:=e.tag) (by rw[e.main];exact hx.2.1)
   omega
 simp only[ite_eq_right hx,add_zero]
 by_cases hy:e.variableMiss d.bM u z
 · rw[ite_eq_left hy]
   have hb:e.tag= .mobile:=hy.2.1
   rw[gain,hb,Plan.bonus]
   omega
 · rw[ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
   omega
end
/- QuartzSlopeDebit -/
section
variable(R:Cards P A q)
theorem marked{D:Frame}{n:ℕ}(e:Entry P D n)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:xVar^n∣D.shift P)(hn:4≤n):
  mark e≠0∧(mark e).natDegree≤2*E:=by
 have hr:=Flank.ready hi hu hv ((pow_dvd_pow _ hn).trans hh)
 have hm:=(D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 have hj:=Entry.fixedMark_ne hr
 have hd:=Entry.fixedMark_bound hm
 rw[mark,two_mul]
 split
 · rename_i ht
   have hs:=e.sharp
   rw[ht,Tag.second] at hs
   exact⟨mul_ne_zero hj (Slope.key_ne (e.branch (Or.inl ht)) hs),
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ((Slope.key_degree _).trans
     (Slope.seed_shift e.D hu he)))⟩
 rw[mul_one]
 exact⟨hj,hd.trans (Nat.le_add_right ..)⟩
def faults(f:Polynomial L)(z:L):=(univ.filter fun i=>loss (R i) f z).card
theorem debit(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(f:K→ Polynomial L)
  (Γ:Finset K)(μ:ℕ):
  (μ+1)*(Γ.filter fun y=>μ<faults R (f y) (label y)).card≤2*cnt q 4*E:=by
 have hc:Cards.count R.tags (fun t=>4≤t.main)=cnt q 4:=by
  simp only[Cards.count,Cards.tags,Entry.main,cnt]
 rw[←hc,mul_comm 2,mul_assoc]
 refine R.debit (fun y i=>loss (R i) (f y) (label y)) ?_
 intro i
 simp only[Cards.tags,Entry.main]
 split
 · rename_i hn
   obtain⟨hm,hd⟩:=marked (R i) hi hu hv he (hh.vanish i) hn
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
 · rename_i hn
   have hz:(Γ.filter fun y=>loss (R i) (f y) (label y))= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
def total(m:Bool)(d:Plan):= ∑i,gain m d (R.tags i)
def Loan(m:Bool)(f:Polynomial L)(z:L):=(∑i,loan (R i) f z m)≤ht P
theorem credit{f:Polynomial L}{z:L}(ha:target≤ score A f z)
  (hl:Loan R m f z)(hs:faults R f z≤μ)(hm:R.movingLoss d f z≤ν):
  d.m*target+total R m d≤(∑i,value (R i) f z m d) +
   d.k*ht P+limit m d*μ+d.bM*ν:=by
 have ht:=sum_le_sum (s:=univ) fun i _=>local_credit (R i) f z m d
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at ht
 have hc:=Nat.mul_le_mul_left d.m ha
 have hd:=Nat.mul_le_mul_left d.k hl
 have hf:=Nat.mul_le_mul_left (limit m d) hs
 have hg:=Nat.mul_le_mul_left d.bM hm
 unfold score at hc
 unfold faults at hf
 unfold Cards.movingLoss Cards.drift at hg
 unfold total Cards.tags
 rw[Nat.mul_comm d.m (Finset.card _)] at hc
 rw[Nat.mul_comm (limit m d) (Finset.card _)] at hf
 rw[Nat.mul_comm d.bM (Finset.card _)] at hg
 exact(Nat.add_le_add_right hc _).trans (ht.trans
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _) hf) hg))
theorem basic{u:Polynomial L}{z:L}(hh:Exact A P q)(hp:sample u z P=0)
  (hl:Projection.Loan A P u z):Loan R false u z:=by
 apply hl
 intro i
 dsimp only[loan]
 split
 · exact⟨A i,rfl,by assumption,hh.vanish i⟩
 split
 · exact Projection.Allowed.zero _ _ _ _
 · have he:charge false (R i).tag=(R i).tag.credit:=by simp[charge]
   rw[he]
   exact(R i).alt_credit hp (by assumption) (held _ _ _ (by assumption))
end
end Adjust
end
end Deck
/- QuartzSlopeAdvance -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
open Deck.Adjust
theorem extra_loan{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (hy:y∈C₀.Γ)(hn:sample (raw C₀.f y) (label y) J.Q≠0):
  Adjust.Loan R true (raw C₀.f y) (label y):=by
 have hp:=C₀.solves _ hy
 refine(degree_floor C₀.grid.injective (C₀.grid.degree y hy) hn _ ?_).trans J.height
 intro i
 dsimp only[loan]
 have hx:=C₀.exact_order.vanish i
 split
 · exact(frame r B V F w i).contact_at (by assumption) (J.contact _ _ hx)
 · rename_i hf
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hh
     by_cases hb:(R i).tag.simple∨(R i).tag.moving
     · rw[charge,ite_eq_left (And.intro rfl hb)]
       have h₄:=(R i).order_ge (Or.imp_right Or.inr hb)
       exact C₀.sweep R hJ he i ((pow_dvd_pow _ h₄).trans hx) hp (unmarked _ _ _ hf hh hb)
     have hc:charge true (R i).tag=0:=by
      rw[charge,ite_eq_right (by simp[hb])]
      cases hi:(R i).tag<;>simp[hi,Tag.simple,Tag.moving,Tag.credit] at hb ⊢
     rw[hc,pow_zero]
     exact one_dvd _
theorem favorable(hs:1000000000≤degreeOf 3 C₀.P)
  {m:Bool}(he:m=true→Exceptional C₀ R):
  ∃Δ⊆C₀.Γ,C₀.Γ.card≤Δ.card+109*E ∧
   ∀z∈Δ,Adjust.Loan R m (raw C₀.f z) (label z):=by
 obtain⟨U⟩:=C₀.witness hs
 let Δ:=C₀.Γ.filter (fun y=> ¬sample (raw C₀.f y) (label y) U.J.Q=0)
 have hΔ:Δ⊆C₀.Γ:=filter_subset ..
 refine⟨Δ,hΔ,?_,?_⟩
 · have hc:(C₀.Exc U.J).card+Δ.card=C₀.Γ.card:=card_filter_add_card_filter_not _
   have:=C₀.exc_budget U.J
   omega
 · intro z hz
   have hn:=(mem_filter.mp hz).2
   cases m
   · exact basic R C₀.exact_order (C₀.solves _ (hΔ hz)) (U.J.loan C₀.grid (hΔ hz) hn)
   · exact C₀.extra_loan R U.split (he rfl) (hΔ hz) hn
end Fixed
end Shared
end Axis
end
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
section
variable{f:K→ Polynomial L}{Γ:Finset K}
variable{m:Bool}
namespace Adjust
/- QuartzSlopeContact -/
section
variable(R:Cards P A q)
theorem contact(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q){y:K}(hy:y∈Γ)(hp:sample (f y) (label y) P=0)
  (ht:trained₄ A q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (secondary d R.tags) P Q)
  (hm:Pulse.trained P Q A f Γ (R.mobile d))(hl:R.inclined d Q f Γ)(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(value (R i) (f y) (label y) m d)∣sample (f y) (label y) Q:=by
 let e:=R i
 rw[value]
 split
 · exact Cards.trained_at ht hp i (by assumption)
 · rename_i hmiss
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hn
     obtain⟨hk,hy'⟩:=not_or.mp hn
     have hx:=held _ _ _ hk
     by_cases hs:e.tag.simple
     · have hh:=e.at_branch hp hs hmiss hx
       rcases hs with h₁|h₂
       · rw[show(R i).tag= .once from h₁,Plan.bonus]
         exact hl y hy i h₁ hh (live _ _ _ hmiss hk h₁)
       · have hd:=Cards.trained_at ht' hp i hh
         have ha:(R.alt i).α=(A i).α:=e.same
         have hb:(secondary d R.tags).need i=d.bonus (R i).tag:=by
          simp only[secondary,backup,Cards.tags,show(R i).tag= .twice from h₂,
           ite_true,Plan.bonus]
         rwa[ha,hb] at hd
     by_cases hm':e.tag.moving
     · have hz:(Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y)≠0:=by
        have hd:R.mobile d i=d.bM:=ite_eq_left hm'
        rw[hd]
        exact fun hh=>hy' ⟨hmiss,hm',hh⟩
       have hh:=hm y hy i hmiss hz
       have hb:R.mobile d i=d.bonus (R i).tag:=by
        unfold Cards.mobile Cards.tags Plan.pulse
        change (if e.tag.moving then d.bM else 0)=d.bonus e.tag
        rw[ite_eq_left hm',show e.tag= .mobile from hm']
        rfl
       rwa[hb] at hh
     have hf:¬ e.tag.high:=by
      intro he
      have hr:=e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
      exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
     rw[d.ordinary _ hs hm' hf,pow_zero]
     exact one_dvd _
end
/- QuartzSlopeTrain -/
section
namespace Ledger
variable{Samples₀ Rows₀ k Space₀:Type*} [Field k][AddCommGroup Space₀][Module k Space₀]
/-- Charge each incidence once, by summing over the supporting indices. -/
theorem tally[Fintype Rows₀](Γ:Finset Samples₀)(U:Samples₀→Rows₀→ Prop)(s:Rows₀→ Prop)
  [∀z,DecidablePred (U z)] [∀j,DecidablePred fun z=>U z j][DecidablePred s]
  {E:ℕ}(hb:∀j,(Γ.filter fun z=>U z j).card≤ if s j then E else 0):
  (∑z∈Γ,(univ.filter (U z)).card)≤(univ.filter s).card*E:=by
 calc
  _= ∑j,(Γ.filter fun z=>U z j).card:=by
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑j,if s j then E else 0:=sum_le_sum fun j _=>hb j
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
/-- The slots at each sample record coefficients in decreasing degree order. -/
abbrev Slots(Γ:Finset Samples₀) (δ:Samples₀→ℕ):=Σ z:Γ,Fin (δ z)
def gate(Γ:Finset Samples₀)(δ:Samples₀→ℕ)(h:ℕ)(F:Samples₀→ Space₀ →ₗ[k] Polynomial k):
  Space₀ →ₗ[k] (Slots Γ δ→k):=
 LinearMap.pi fun t=>(Polynomial.lcoeff k (h-1-t.2.val)).comp (F t.1)
theorem rank(k:Type*)[Field k](Γ:Finset Samples₀)(δ:Samples₀→ℕ):
  finrank k (Slots Γ δ→k)= ∑z∈Γ,δ z:=by
 simp only[Module.finrank_pi,Slots,Fintype.card_sigma,Fintype.card_fin,
  Finset.univ_eq_attach,Finset.sum_attach]
theorem degree{Γ:Finset Samples₀}{δ:Samples₀→ℕ}{h:ℕ}{F:Samples₀→ Space₀ →ₗ[k] Polynomial k}
  {Q:Space₀}{z:Samples₀}(hg:gate Γ δ h F Q=0)(hz:z∈Γ)
  (hn:F z Q≠0)(hh:(F z Q).natDegree<h):
  (F z Q).natDegree+δ z<h:=by
 by_contra! bad
 let n:=(F z Q).natDegree
 have hx:h-1-n<δ z:=by unfold n;omega
 have hc:=congrFun hg (⟨⟨z,hz⟩,⟨h-1-n,hx⟩⟩:Slots Γ δ)
 change (F z Q).coeff (h-1-(h-1-n))=0 at hc
 rw[show h-1-(h-1-n)=(F z Q).natDegree by unfold n;omega,
  Polynomial.coeff_natDegree] at hc
 exact Polynomial.leadingCoeff_ne_zero.mpr hn hc
set_option backward.isDefEq.respectTransparency true in
/-- Count forced zeros before applying the above per-sample saving. -/
theorem floor[Fintype Rows₀]{D F:Polynomial k}{u:ℕ}{α:Rows₀→k}
  (ha:Function.Injective α)(hn:F≠0)(hd:D^u∣F)
  (hs:∀j,D.eval (α j)≠0)(m:Rows₀→ℕ)
  (hm:∀j,(Polynomial.X-Polynomial.C (α j))^(m j)∣F):
  (∑j,m j)+u*D.natDegree≤F.natDegree:=by
 let b (j:Rows₀):=(Polynomial.X-Polynomial.C (α j))^m j
 have hg:(∏j,b j)∣F:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏j,b j) (D^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hh:=Polynomial.natDegree_le_of_dvd (hp.mul_dvd hg hd) hn
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
end Ledger
def excess(R:Cards P A q)(m:Bool)(d:Plan)(f:K→ Polynomial L)(z:K):=
 limit m d*faults R (f z) (label z)+d.bM*R.movingLoss d (f z) (label z)
theorem fault_sum(R:Cards P A q)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,faults R (f z) (label z))≤2*cnt q 4*E:=by
 let U (z:K) (i:I):=loss (R i) (f z) (label z)
 have hbound (i:I):
   (Γ.filter fun z=>U z i).card≤ if 4≤q i then 2*E else 0:=by
  unfold U
  split
  · rename_i hn
    obtain⟨hm,hd⟩:=marked (R i) hi hu hv he (hh.vanish i) hn
    exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
     (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
  · rename_i hn
    have hz:(Γ.filter fun y=>loss (R i) (f y) (label y))= ∅ :=
     eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
    rw[hz,card_empty]
 unfold faults cnt
 rw[mul_comm 2,mul_assoc]
 calc
  _= ∑i,(Γ.filter fun z=>U z i).card:=by
   unfold U
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑i,if 4≤q i then 2*E else 0:=sum_le_sum fun i _=>hbound i
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
theorem moving_sum(R:Cards P A q)(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,R.movingLoss d (f z) (label z)) ≤
   Cards.count R.tags Tag.moving*((d.bM+4)*E):=by
 refine Ledger.tally Γ (fun z=>R.drift d (f z) (label z))
  (fun i=>Tag.moving (R.tags i)) (E:=(d.bM+4)*E) ?_
 intro i
 split
 · rename_i hf
   have hn:=(R i).mobile hf
   have he':=((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (hn.mark_ne hd) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (mark_degree he' _)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.drift d (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
theorem excess_rank(R:Cards P A q)(m:Bool)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  finrank L (Ledger.Slots Γ (excess R m d f)→ L) ≤
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)):=by
 rw[Ledger.rank]
 simp only[excess,sum_add_distrib, ←mul_sum]
 refine(Nat.add_le_add (Nat.mul_le_mul_left _ (fault_sum R hi hu hv he hh f Γ))
  (Nat.mul_le_mul_left _ (moving_sum R hu he hd f Γ))).trans ?_
 exact le_of_eq (by ring)
set_option backward.isDefEq.respectTransparency true in
def sampleMap(U:Submodule L Panel)(f:K→ Polynomial L)(z:K):
  U →ₗ[L] Polynomial L where
 toFun Q:=sample (f z) (label z) Q.val
 map_add' Q T:=by
  change sample (f z) (label z) (Q.val+T.val)=_
  rw[map_add]
 map_smul' c Q:=by
  change sample (f z) (label z) (c•Q.val)=c•sample (f z) (label z) Q.val
  rw[MvPolynomial.smul_eq_C_mul,map_mul,sample,insert_C,Polynomial.smul_eq_C_mul]
def fit(R:Cards P A q)(m:Bool)(d:Plan)(S h a u E:ℕ):=
 Discount.combined P (primary m d R.tags) (fun i=>backup d (R.tags i)) q R.second S h a u
  ((Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)))
theorem train{a:ℕ}{f:K→ Polynomial L}(R:Cards P A q)
  {J:Switch}(hJ:Layout J a)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(hz:Solves f Γ P)(he:degreeOf 3 P+4≤E)
  (hs:(d.b₁+2)*E≤S)(hd:d.bM≤128)
  (hb:Bounds (primary m d R.tags) P u S h)(hc:fit R m d S h a u E):
  ∃Q∈box d.B d.w S h, ¬P∣Q∧trained₄ A q (primary m d R.tags) P Q ∧
   trained₄ R.alt R.second (secondary d R.tags) P Q∧residue J P Q d.B u ∧
   Pulse.trained P Q A f Γ (R.mobile d)∧R.inclined d Q f Γ ∧
   ∀z∈Γ,(f z).natDegree≤d₀→sample (f z) (label z) Q≠0 →
    (sample (f z) (label z) Q).natDegree+excess R m d f z<h:=by
 have H:=R.sites d hi hu.le hv he hh hz
 have hh':finrank L ((Pulse.Reports H d.B d.w S×R.Slopes d S h E) ×
   (Ledger.Slots Γ (excess R m d f)→ L)) ≤
   (Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)):=by
  rw[finrank_prod,finrank_prod]
  exact Nat.add_le_add
   (Nat.add_le_add (Pulse.rank H d.B d.w S) (R.rank hu.le hv.le he hs h))
   (excess_rank R m hi hu.le hv he hh hd f Γ)
 let F:=sampleMap (box d.B d.w S h) f
 obtain⟨Q,hn,ht,ht',hr,hq⟩:= @Discount.train
  ((Pulse.Reports H d.B d.w S×R.Slopes d S h E)×(Ledger.Slots Γ (excess R m d f)→ L))
  inferInstance inferInstance P (primary m d R.tags) A R.alt q R.second J a u S h
  ((Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)))
  (fun i=>backup d (R.tags i)) hJ hi hu hv hh R.exact hb inferInstance
  (((Pulse.gate H d.B d.w S h).prod (R.slopeGate d S h E)).prod
   (Ledger.gate Γ (excess R m d f) h F)) hh' hc
 have hpair:=congrArg Prod.fst hq
 refine⟨Q,Q.property,hn,ht,ht',hr,Pulse.gate_zero H (Q:=Q) (congrArg Prod.fst hpair),
  R.incline hu.le hv.le he hs hz (U:=Q) (congrArg Prod.snd hpair), ?_⟩
 intro z hz' hf hne
 have hn':Q.val≠0:=by
  intro heq
  apply hn
  rw[heq]
  exact dvd_zero _
 have htop:Pressure.ht Q.val<h:=(box_caps Q.property hn').2.2.2
 have hgate:Ledger.gate Γ (excess R m d f) h F Q=0:=congrArg Prod.snd hq
 have hstep:=Ledger.degree hgate hz'
 have heval:F z Q=sample (f z) (label z) Q.val:=rfl
 rw[heval] at hstep
 exact hstep hne ((sample_degree hf (label z) Q.val).trans_lt htop)
end
end Adjust
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
/- QuartzSlopeReach -/
section
theorem zero(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hg:GridData (frame r B V F w) (raw f) Γ)
  (hΓ:Γ⊆t)(hy:z∈Γ)(hi:Irreducible P)(hu:jdeg P=4)
  (hv:degreeOf 1 P=1)(hp:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:jdeg Q≤d.B)
  (ht:trained₄ (frame r B V F w) q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (secondary d R.tags) P Q)
  (hr:residue (bank B V F w) P Q d.B u)
  (hm:Pulse.trained P Q (frame r B V F w) (raw f) Γ (R.mobile d))
  (hi':R.inclined d Q (raw f) Γ)
  (hl:Loan R m (raw f z) (label z))
  (hdeg:sample (raw f z) (label z) Q≠0 →
   (sample (raw f z) (label z) Q).natDegree+excess R m d (raw f) z<h)
  (hx:h+d.k*Pressure.ht P≤d.m*target+total R m d+u*a):
  sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hz:=hΓ hy
 have h₀:=residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
  (bank_coprime hh hz _) hu hq he
 rw[bank_value hh] at h₀
 have h₁:=Ledger.floor hg.injective hn h₀ (lift_clean (hh.safe z hz))
  _ (contact R hi hu.le hv hp hy he ht ht' hm hi')
 rw[lift_degree,hh.height z hz] at h₁
 have h₂:=credit (d:=d) R (hg.hits z hy) hl le_rfl le_rfl
 have h₃:=hdeg hn
 unfold excess at h₃
 omega
theorem reach(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (primary m d R.tags) P u S h)
  (hs':(d.b₁+2)*E≤S)
  (hl:∀z∈Γ,Loan R m (raw f z) (label z))
  (hd:d.bM≤128)
  (hx:h+d.k*ht P≤d.m*target+total R m d+u*a)
  (hc:fit R m d S h a u E):
  let n:=d.B+3*d.w
  let c:=S+d.w*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,ht,ht',hr,hm,hi',hdeg⟩:=train R (layout hh ho) hi hu hv hp hz he hs' hd hb hc
 have hn:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,h₂,h₃⟩:=box_caps hQ hn
 have he':=(cancel_seed P h₁).trans
  (Nat.add_le_add h₂.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hmin:2≤d.B+3*d.w:=by have:4≤d.B:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hmin hb.size ?_
 intro z hy
 exact cancel_zero h₁ (hz z hy)
  (zero R hh ho hg hΓ hy hi hu hv hp (hz z hy) h₀ ht ht' hr hm hi' (hl z hy)
   (hdeg z hy (ho.degree hh (hΓ hy))) hx)
end
/- QuartzSlopePrice -/
section
def outside(d:Plan)(t:I→Tag)(q:I→ℕ)(μ ν:ℕ):ℕ:=0
theorem filter_reach(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hmin:1000000000≤degreeOf 3 P)
  (hb:Bounds (primary m d R.tags) P u (s*(degreeOf 3 P+4)) h)
  (hs':d.b₁+2≤ s)
  (hl:∀z∈Γ,Loan R m (raw f z) (label z))
  (hx:h+d.k*ht P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a)
  (hc:fit R m d (s*(degreeOf 3 P+4)) h a u (degreeOf 3 P+4))
  (hd:d.bM≤128)
  (hp':(10000+89000*(d.B+3*d.w-1))*(s+d.w)+10000*(outside d R.tags q μ ν+1)
   ≤ 10000*391863):Γ.card≤391863*E:=by
 have hx':h+d.k*ht P≤d.m*target+total R m d+u*a:=by omega
 have hc':=reach R hh ho hΓ hg hi hu hv hp hz le_rfl hb (Nat.mul_le_mul_right _ hs')
  hl hd hx' hc
 have hcost:=price (hmin.trans (Nat.le_add_right _ 4)) he
  (show d.B+3*d.w≤448 from hb.size) hp'
 unfold usage at hcost
 rw[add_mul s d.w] at hcost
 dsimp only at hc'
 clear * - hc' hcost; omega
end
end Adjust
end
end Deck
end Pressure
/- QuartzSlopeTall -/
section
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}(C₀:Axis.Shared.Fixed h E)
open Congruence
namespace Adjust
def Valid(R:Cards C₀.P (frame r B V F w) C₀.q)(m:Bool)(d:Plan)(s H u μ ν:ℕ):Prop:=
 let e:=degreeOf 3 C₀.P+4
 (m=true→ C₀.Exceptional R)∧d.b₁+2≤ s ∧
 Bounds (primary m d R.tags) C₀.P u (s*e) H ∧
 H+d.k*ht C₀.P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a ∧
 fit R m d (s*e) H a u e∧d.bM≤128 ∧
 (10000+89000*(d.B+3*d.w-1))*(s+d.w)+10000*(outside d R.tags C₀.q μ ν+1)≤10000*391863
def Approved(h:Input r g t B V F a w)(E:ℕ):Prop:=
 ∀C:Axis.Shared.Fixed h E,1000000000≤degreeOf 3 C.P →
  ∀R:Cards C.P (frame r B V F w) C.q, ∃m d s H u μ ν,Valid C R m d s H u μ ν
theorem tall(hc:Approved h E):Axis.Shared.Tall h E:=by
 intro C hs
 obtain⟨R⟩:=classify_all C
 obtain⟨m,d,s,H,u,μ,ν,hc',hb',hb,hx,hf,hd,hp⟩:=hc C hs R
 obtain⟨Δ,hΔ,hsize,hl⟩:=C.favorable R hs hc'
 have ht:=filter_reach R h C.out (hΔ.trans C.sub) (C.grid.mono hΔ)
  C.irr C.jet C.slope_deg C.exact_order (fun z hz=>C.solves z (hΔ hz))
  C.seed hs hb hb' hl hx hf hd hp
 have hh:=C.size
 omega
end Adjust
end Deck
end Pressure
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.quartic_of_adjusted(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤450000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H)
  (hl:Pressure.Deck.Adjust.Approved h (p*b+(degreeOf 2 H+100))):
  Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=by
 exact h.quartic_of_tall hΓ hn hx hv hw ha hb hc (Pressure.Deck.Adjust.tall hl)
end
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
/- QuartzRound -/
section
structure Bill where
 low:ℕ
 third:ℕ
 mobile:ℕ
 once:ℕ
 twice:ℕ
 fifth:ℕ
def Bill.atTag(v:Bill):Tag→ℕ
 | .n₃=>v.third
 | .five=>v.fifth
 | .mobile | .forced=>v.mobile
 | .once=>v.once
 | .twice=>v.twice
 | _=>v.low
structure Round where
 d:Plan
 boost:Bool
 s:ℕ
 u:ℕ
 μ:ℕ
 ν:ℕ
 drop:ℕ
 full:ℕ
 big:ℕ
 sub:ℕ
 small:ℕ
 primaryRate:ℕ
 bank:ℕ
 bill:Bill
namespace Round
variable(p:Round)
def main(t:Tag):=need p.boost p.d t
def allFee(t:Tag):=area p.d.B p.d.w (p.main t)+area p.d.B p.d.w (backup p.d t)
def shadow(t:Tag):=
 area (p.d.B-4) (p.d.w-1) (p.main t-t.main) +
 area (p.d.B-4) (p.d.w-1) (backup p.d t-t.second)
def mobileFee(t:Tag):=
 let v:=p.d.pulse t
 v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
def plus(t:Tag):=if t= .once then Slope.size p.d.b₁ else 0
def minus(t:Tag):=if t= .once then Slope.size (p.d.b₁-3) else 0
def extra(t:Tag):=p.mobileFee t+p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2)
def Good(t:Tag):=
 p.s*p.allFee t+p.extra t≤p.bill.atTag t+(p.s-1)*p.shadow t ∧
 p.allFee t+p.shadow t+p.d.pulse t+p.plus t≤10000000 ∧
 p.minus t*(p.s+p.d.w-2)≤p.plus t*(p.s+p.d.w)
def Safe:=
 4≤p.d.B∧p.d.B≤170∧1≤p.d.w∧p.d.w≤45∧p.d.B+3*p.d.w≤448 ∧
 4≤p.u∧p.u≤250∧p.d.bM≤128∧p.d.b₁+2≤p.s ∧
 p.d.b₄=gain p.boost p.d .mobile ∧
 (10000+89000*(p.d.B+3*p.d.w-1))*(p.s+p.d.w)+10000*(p.drop+1)≤10000*391863
def Match:=
 cols p.d.B p.d.w=p.full∧weights p.d.B p.d.w=p.big ∧
 cols (p.d.B-4) (p.d.w-1)=p.sub∧weights (p.d.B-4) (p.d.w-1)=p.small ∧
 p.s*p.full=p.primaryRate+(p.s-1)*p.sub ∧
 p.s*(p.d.w+1)*tri p.u=p.bank+(p.s-1)*p.d.w*tri (p.u-4) ∧
 tri p.u≤32000∧p.sub≤10000
def Checked:=
 p.Good .n₀∧p.Good .n₁∧p.Good .n₂∧p.Good .n₃∧p.Good .mobile ∧
 p.Good .once∧p.Good .twice∧p.Good .forced∧p.Good .five
structure Sound:Prop where
 safe:p.Safe
 match_eq:p.Match
 checked:p.Checked
theorem good(h:p.Checked)(t:Tag):p.Good t:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 cases t<;>assumption
end Round
end
/- QuartzRoundEval -/
section
namespace Round
variable(p:Round)
def pulse(d:Plan):Tag→ℕ
 | .mobile=>d.bM
 | _=>0
theorem pulse_eq(d:Plan)(t:Tag):d.pulse t=pulse d t:=by
 cases t<;>simp[pulse,Plan.pulse,Tag.moving]
def contact(m:Bool):Tag→ℕ
 | .mobile=>if m then 4 else 0
 | .once=>if m then 4 else 1
 | .twice=>if m then 4 else 2
 | _=>0
theorem charge_eq(m:Bool)(t:Tag):charge m t=contact m t:=by
 cases m<;>cases t<;>simp[contact,charge,Tag.simple,Tag.moving,Tag.credit]
end Round
end
/- QuartzRoundProfile -/
section
structure Profile where
 a:ℕ
 b:ℕ
 m:ℕ
 n:ℕ
 j:ℕ
 x:ℕ
 M:ℕ
 R:ℕ
 low:ℕ
 third:ℕ
 once:ℕ
namespace Profile
variable(v:Profile)
def Condition:=(v.a+953≤v.b∧1075≤v.b+v.a)∧v.b≤v.a+5547∧v.b≤21100 ∧
 v.m+v.low=sites∧v.n+v.third=v.m∧v.j+v.M+v.R+v.once=v.n ∧
 d₀+3*v.x≤v.m+2*v.n+v.j∧v.n+3*v.b≤v.x ∧
 2*v.m+v.n+3*v.j+6*v.b≤3*d₀+3*v.x∧3*v.m+v.n+4*v.j+8*v.b≤4*d₀+5*v.x ∧
 3*d₀+2*v.x+3*v.a+v.b≤2*v.m+v.n+2*v.j ∧
 8*d₀+5*v.x+6*v.a+2*v.b≤2*sites+3*v.m+3*v.n+4*v.j ∧
 204896*1476+2052*v.x≤1476*v.m+1452*v.n+1428*v.j ∧
 5903≤v.n∧32000≤v.x
def ordinary:=3*v.m+2*v.n+4*v.j+6*v.b≤4*d₀+5*v.x+v.M
def balanced:=2*v.m+2*v.n+2*v.j+2*v.b≤3*d₀+3*v.x
def cubic:=2*v.m+v.n+3*v.j+v.R+4*v.b≤3*d₀+3*v.x
def second:=5*v.m+3*v.n+4*v.j+4*v.b≤8*d₀+5*v.x
def thirdBound:=3*v.m+2*v.n+2*v.j+2*v.b≤5*d₀+3*v.x
def charge(p:Round):=v.low*p.bill.low+v.third*p.bill.third+v.M*p.bill.mobile +
  v.once*p.bill.once+v.R*p.bill.twice+v.j*p.bill.fifth
def penalty(p:Round):=
 2*v.n*limit p.boost p.d+v.M*p.d.bM*(p.d.bM+4)
def credit(p:Round):=
  v.M*gain p.boost p.d .mobile+v.once*gain p.boost p.d .once +
  v.R*gain p.boost p.d .twice+v.j*p.d.b₅
end Profile
namespace Round
variable(p:Round)(v:Profile)
def income:=p.d.m*target+v.credit p+p.u*v.a
def debt:=p.d.k*(4*d₀+v.x)+limit p.boost p.d*p.μ+p.d.bM*p.ν
def balance:=
  (v.charge p+v.penalty p)+p.bank*v.a+1000000+p.s*d₀*p.big+p.primaryRate*p.debt v ≤
  p.primaryRate*p.income v+(p.s-1)*(d₀*p.small+p.sub*(4*d₀+v.x))
def floor:=d₀*p.d.B+v.x+p.debt v≤p.income v
def ceiling:=p.income v≤80000000+p.debt v
def Ready:=p.balance v∧p.floor v∧p.ceiling v
def Failure:= ¬p.balance v∨ ¬p.floor v∨ ¬p.ceiling v
theorem failure(h:¬p.Ready v):p.Failure v:=by
 unfold Failure
 unfold Ready at h
 tauto
end Round
end
section
variable(R:Cards P A q)
/- QuartzRoundTally -/
section
def mobile(t:Tag):=t=Tag.mobile∨t= .forced
def profile(R:Cards P A q)(a b:ℕ):Profile:=
 ⟨a,b,cnt q 3,cnt q 4,cnt q 5,ht P-4*d₀,
  Cards.count R.tags mobile,Cards.count R.tags (· = .twice),
  Cards.count R.tags (fun t=>t.main≤2),Cards.count R.tags (· = .n₃),
  Cards.count R.tags (· = .once)⟩
def Profile.weight(v:Profile)(b:Bill):=
 v.low*b.low+v.third*b.third+v.M*b.mobile+v.once*b.once+v.R*b.twice+v.j*b.fifth
theorem tag_eq(t:Tag)(b:Bill):b.atTag t =
  (if t.main≤2 then b.low else 0) +
  (if t= .n₃ then b.third else 0) +
  (if mobile t then b.mobile else 0) +
  (if t= .once then b.once else 0) +
  (if t= .twice then b.twice else 0) +
  (if 5≤t.main then b.fifth else 0):=by
 cases t<;>simp[Tag.main,Bill.atTag,mobile]
theorem weight(R:Cards P A q)(a b:ℕ)(B:Bill):
  ∑i,B.atTag (R.tags i)=(profile R a b).weight B:=by
 simp only[tag_eq,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,Profile.weight,profile,
  Cards.count,Cards.tags,Entry.main,cnt]
theorem sum_tag(R:Cards P A q)(a b:ℕ)(B:Bill)(c:Tag→ℕ)
  (h:∀t,c t=B.atTag t):
  ∑i,c (R.tags i)=(profile R a b).weight B:=by
 rw[←weight]
 exact sum_congr rfl fun i _=>h _
theorem sum_at(R:Cards P A q)(a b k:ℕ)(B:Bill)
  (h:∀t,(if k≤t.main then 1 else 0)=B.atTag t):
  cnt q k=(profile R a b).weight B:=by
 have hh:=sum_tag R a b B _ h
 simp only[Cards.tags,Entry.main,←sum_filter,sum_const,smul_eq_mul,mul_one] at hh
 exact hh
theorem generic_all{ι:Type} [Fintype ι]{v:ℕ}(hc:Fintype.card ι=sites)
  (hs:(∑_:ι,1)=v):sites=v:=by
 rwa[sum_const,smul_eq_mul,mul_one,card_univ,hc] at hs
theorem sum_all(R:Cards P A q)(a b:ℕ):
  sites=(profile R a b).weight ⟨1,1,1,1,1,1⟩:=by
 have hh:=sum_tag R a b ⟨1,1,1,1,1,1⟩ (fun _=>1) (fun t=>by cases t<;>rfl)
 exact generic_all (ι:=I) (by rw[IRSProfile.card_index]) hh
end
/- QuartzRoundFacts -/
section
variable(b:ℕ)
theorem tally₃:(profile R a b).m=(profile R a b).weight ⟨0,1,1,1,1,1⟩:=by
 dsimp only[profile]
 exact sum_at R a b 3 ⟨0,1,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem tally₄:(profile R a b).n=(profile R a b).weight ⟨0,0,1,1,1,1⟩:=by
 simp only[profile]
 exact sum_at R a b 4 ⟨0,0,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem totals:
  (profile R a b).m+(profile R a b).low=sites ∧
  (profile R a b).n+(profile R a b).third=(profile R a b).m ∧
  (profile R a b).j+(profile R a b).M+(profile R a b).R+(profile R a b).once =
   (profile R a b).n:=by
 have ht:=sum_all R a b
 have h₁:=tally₃ (a:=a) R b
 have h₂:=tally₄ (a:=a) R b
 simp only[Profile.weight,mul_one,mul_zero] at ht h₁ h₂
 omega
theorem mobile_le:Cards.count R.tags Tag.moving≤(profile R a b).M:=by
 simp only[profile,Cards.count]
 apply card_le_card
 intro i hi
 exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hi).2⟩
theorem sum_charge(p:Round):
  (∑i,p.bill.atTag (R.tags i))=(profile R a b).charge p:=
 weight R a b p.bill
theorem sum_credit{p:Round}(hs:p.Safe):
  total R p.boost p.d=(profile R a b).credit p:=by
 have he:=hs.2.2.2.2.2.2.2.2.2.1
 let B₀:Bill:=⟨0,0,gain p.boost p.d .mobile,gain p.boost p.d .once,
  gain p.boost p.d .twice,p.d.b₅⟩
 have equal (t:Tag):gain p.boost p.d t=B₀.atTag t:=by
  cases t<;>simp[B₀,gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving,Bill.atTag]
  simpa[gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving] using he
 have ht:=sum_tag R a b B₀ _ equal
 unfold total Profile.credit
 simpa only[B₀,Profile.weight,mul_zero,zero_add] using ht
end
end
end Adjust
end Deck
/- QuartzRoundInputs -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
abbrev facts:=profile R a B.natDegree
theorem ceiling:ht C₀.P-4*d₀≤243346:=by
 have:=C₀.ordered
 have:=C₀.triple_height
 have:=C₀.moment_paid
 have:=cnt_le C₀.q 3
 have:=h.lower
 unfold d₀ sites at *
 omega
theorem condition:(C₀.facts R).Condition:=by
 obtain⟨h₁,h₂,h₃⟩:=totals (a:=a) R B.natDegree
 simp only[Profile.Condition,facts,profile] at h₁ h₂ h₃ ⊢
 refine⟨by have:=h.lower;omega,by have:=h.upper;omega,h.cap,h₁,h₂,h₃,?_,C₀.triple_height,C₀.moment_paid,C₀.flow_paid,
  C₀.cost.le,?_,?_,C₀.high.le,C₀.height.le⟩
 · have:=C₀.ordered
   clear * - h h₁ h₂ h₃ this; omega
 · have:=C₀.joint
   have:=cnt_le C₀.q 2
   omega
 · have hh:=C₀.range
   rw[min_eq_left (C₀.ceiling.trans (by decide))] at hh
   clear * - h h₁ h₂ h₃ hh; omega
theorem ordinary_profile(hc:Ordinary C₀ R):(C₀.facts R).ordinary:=by
 have ht:=sum_tag R a B.natDegree ⟨0,3,4,5,5,9⟩ pWeight (by intro t;cases t<;>rfl)
 unfold Ordinary at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+6*(C₀.facts R).b≤4*d₀+5*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.ordinary
 clear * - h hh hc; omega
theorem cubic_profile(hc:CubicBound C₀ R):(C₀.facts R).cubic:=by
 have ht:=sum_tag R a B.natDegree ⟨0,2,3,3,4,6⟩ Cubic.row (by intro t;cases t<;>rfl)
 unfold CubicBound at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+4*(C₀.facts R).b≤3*d₀+3*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.cubic
 clear * - h hh hc; omega
end Fixed
end Shared
end Axis
end
/- QuartzRoundFee -/
section
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
variable{e:ℕ}(t:Tag)
theorem width(hs:p.Safe):2≤p.s:=by
 have h:=hs.2.2.2.2.2.2.2.2.1
 omega
theorem delta(hs:p.Safe):
  (p.s-1)*E+E=p.s*E:=by
 rw[←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ((by decide:1≤2).trans (p.width hs))]
theorem slope(hs:p.Safe):
  Cards.slopeFee p.d (p.s*E) E t =
  p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
  p.minus t*((p.s+p.d.w-2)*E+p.d.B+1):=by
 have hh:Slope.reserve p.d.B p.d.w (p.s*E) E=(p.s+p.d.w)*E+p.d.B:=by
  unfold Slope.reserve
  ring
 have h₂:(p.s+p.d.w)*E+p.d.B-2*E=(p.s+p.d.w-2)*E+p.d.B:=by
  have h:=Nat.mul_le_mul_right E (show 2≤p.s+p.d.w from
   (p.width hs).trans (Nat.le_add_right _ _))
  rw[Nat.sub_mul]
  omega
 by_cases ht:t= .once
 · simp only[Cards.slopeFee,ht,ite_true,Slope.cost,plus,minus,hh,h₂]
 · simp[Cards.slopeFee,ht,plus,minus]
theorem extra_le(hs:p.Sound):
  Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
   Cards.slopeFee p.d (p.s*E) E t ≤
  E*p.extra t+(p.d.B+1)*(p.d.pulse t+p.plus t):=by
 have he:=(p.good hs.checked t).2.2
 have hl:=Nat.sub_add_cancel (he.trans (Nat.le_add_left _ (p.mobileFee t)))
 have hm:Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) =
   E*p.mobileFee t+(p.d.B+1)*p.d.pulse t:=by
  unfold Pulse.Site.cost mobileFee
  ring
 rw[hm,p.slope t hs.safe]
 have hd:p.mobileFee t+p.plus t*(p.s+p.d.w)=p.extra t+p.minus t*(p.s+p.d.w-2):=hl.symm
 have hz:p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
   p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) ≤
   E*(p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2))+(p.d.B+1)*p.plus t:=by
  rw[Nat.sub_le_iff_le_add]
  have hx:=Nat.sub_add_cancel he
  linarith only[congrArg (E*·) hx,Nat.zero_le ((p.d.B+1)*p.minus t)]
 linarith only[hz,congrArg (E*·) hd,congrArg (E*·) (Nat.sub_add_cancel he)]
theorem per_site(hs:p.Sound)(he:e≤E):
  (p.s*E+p.d.B)*p.allFee t +
    (Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
     Cards.slopeFee p.d (p.s*E) E t) ≤
   E*p.bill.atTag t+(p.s*E-e-p.d.B)*p.shadow t+(p.d.B+1)*10000000:=by
 obtain⟨h₁,h₂,_⟩:=p.good hs.checked t
 have hh:(p.s-1)*E≤p.s*E-e-p.d.B+p.d.B:=by
  have:=p.delta (E:=E) hs.safe
  omega
 linarith only[p.extra_le (E:=E) t hs,Nat.mul_le_mul_left E h₁,
  Nat.mul_le_mul_left (p.d.B+1) h₂,Nat.mul_le_mul_right (p.shadow t) hh,
  Nat.zero_le (p.allFee t),Nat.zero_le (p.shadow t)]
end Round
end Adjust
end Deck
end
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundBundle -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
section
variable{b e:ℕ}(R:Cards P A q)
theorem const_all{ι:Type} [Fintype ι](hc:Fintype.card ι=sites)(k:ℕ):
  (∑_:ι,k)=sites*k:=by
 rw[sum_const,smul_eq_mul,card_univ,hc]
theorem bundle(hs:p.Sound)(he:e≤E):
  (p.s*E+p.d.B)*
   ((primary p.boost p.d R.tags).fullFee+(secondary p.d R.tags).fullFee) +
   (Pulse.prices (R.mobile p.d) p.d.B p.d.w (p.s*E) E +
    ∑i,Cards.slopeFee p.d (p.s*E) E (R.tags i)) ≤
  E*(profile R a b).charge p+(p.s*E-e-p.d.B)*
   ((primary p.boost p.d R.tags).subFee q+(secondary p.d R.tags).subFee R.second) +
    sites*((p.d.B+1)*10000000):=by
 have h:=sum_le_sum (s:=(univ:Finset I)) fun i _=>p.per_site (R.tags i) hs he
 simp only[sum_add_distrib,←mul_sum] at h
 rw[const_all (ι:=I) (by rw[IRSProfile.card_index]),sum_charge (a:=a) R b p] at h
 simp only[primary,secondary,Scheme.fullFee,Scheme.subFee,Pulse.prices,Cards.mobile,
  Cards.second,Cards.tags,allFee,main,shadow,Entry.main,sum_add_distrib] at h ⊢
 rw[Nat.mul_left_comm sites (p.d.B+1) 10000000]
 exact h
theorem bank_fee(hs:p.Sound)(he:e≤E):
  Congruence.fee p.u p.d.w (p.s*E+p.d.B) a≤E*(p.bank*a) +
   Congruence.rebate p.u p.d.w (p.s*E-e) a +
   p.d.B*(p.d.w+1)*a*tri p.u+(p.d.w+1)*p.u*(p.u*100000000):=by
 have h₁:=hs.match_eq.2.2.2.2.2.1
 have h₂:(p.s-1)*E≤p.s*E-e:=by
  have:=p.delta (E:=E) hs.safe
  omega
 unfold Congruence.fee Congruence.rebate
 linarith only[congrArg ((E*a)*·) h₁,Nat.mul_le_mul_right (p.d.w*a*tri (p.u-4)) h₂]
theorem slack{M:ℕ}(hs:p.Sound)(ha:a≤21100)
  (he:1000000000≤E)(hM:M≤10000*80000000):
  4*M+sites*((p.d.B+1)*10000000)+p.d.B*(p.d.w+1)*a*tri p.u +
   (p.d.w+1)*p.u*(p.u*100000000)<1000000*E:=by
 obtain⟨_,hB,_,hw,_,_,hu,_⟩:=hs.safe
 have ht:=hs.match_eq.2.2.2.2.2.2.1
 have hw':p.d.w+1≤46:=by omega
 have h₁:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hw') ha) ht
 have h₂:=Nat.mul_le_mul (Nat.mul_le_mul hw' hu) (Nat.mul_le_mul_right 100000000 hu)
 unfold sites
 omega
end
/- QuartzRoundYield -/
section
variable(v:Profile)
def height:=p.income v-p.debt v
theorem room(hr:p.Ready v):
  d₀*p.d.B+v.x≤p.height v∧p.height v≤80000000 ∧
  p.height v+p.debt v=p.income v:=by
 obtain⟨_,hf,hc⟩:=hr
 unfold floor at hf
 unfold ceiling at hc
 unfold height
 omega
theorem produce(hs:p.Sound)(hr:p.Ready v):
  let H:=p.height v
  let M:=layers (p.d.B-4) (p.d.w-1) (H-(4*d₀+v.x))
  M≤10000*80000000 ∧
  (p.s-1)*M+(v.charge p+v.penalty p)+p.bank*v.a+1000000 ≤
   p.s*layers p.d.B p.d.w H:=by
 dsimp only
 obtain⟨h₁,h₂,h₃⟩:=p.room v hr
 obtain⟨hB,_,hw,_⟩:=hs.safe
 obtain⟨hF,hG,hS,hT,hP,_,_,hZ⟩:=hs.match_eq
 have hl:=Axis.linear (w:=p.d.w) ((Nat.le_add_right _ v.x).trans h₁)
 have hm:=Axis.cut hB hw h₁ (Nat.zero_le _) (H:=4*d₀+v.x) (by omega)
 rw[hF,hG] at hl
 rw[hS,hT,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at hm
 constructor
 · exact le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm))
    (Nat.mul_le_mul hZ h₂)
 · have h₀:=hr.1
   unfold balance at h₀
   linarith only[h₀,congrArg (p.s*·) hl,Nat.mul_le_mul_left (p.s-1) hm,
    congrArg (· * p.height v) hP,congrArg (p.primaryRate*·) h₃]
end
/- QuartzRoundStack -/
section
variable(v:Profile){b e:ℕ}
theorem stack{f x g:ℕ}(hs:p.Sound)(hr:p.Ready v)
  (ha:v.a≤21100)(he:1000000000≤e)(he':E=e+4)
  (hb:(p.s*E+p.d.B)*f+x≤E*(v.charge p+v.penalty p)+(p.s*E-e-p.d.B)*g +
   sites*((p.d.B+1)*10000000)):
  (p.s*E-e)*layers (p.d.B-4) (p.d.w-1) (p.height v-(4*d₀+v.x)) +
   (p.s*E+p.d.B)*f+Congruence.fee p.u p.d.w (p.s*E+p.d.B) v.a+x <
  p.s*E*layers p.d.B p.d.w (p.height v)+(p.s*E-e-p.d.B)*g +
   Congruence.rebate p.u p.d.w (p.s*E-e) v.a:=by
 obtain⟨ht,hm⟩:=p.produce v hs hr
 have hx:=p.slack (E:=E) hs ha (by omega) ht
 have hp:=p.bank_fee (E:=E) (a:=v.a) (e:=e) hs (by omega)
 have hw:p.s*E-e=(p.s-1)*E+4:=by
  have:=p.delta (E:=E) hs.safe
  clear * - he' this; omega
 rw[hw] at hp ⊢
 rw[hw] at hb
 linarith only[hp,hx,hb,Nat.mul_le_mul_left E hm]
private theorem add_penalty{l x c r w E a b:ℕ}
  (h:l+x≤E*c+r+w)(hk:a≤b):
  l+(x+E*a)≤E*(c+b)+r+w:=by
 rw[Nat.mul_add]
 have:=Nat.mul_le_mul_left E hk
 omega
theorem fit_actual(R:Cards P A q)(hs:p.Sound)(hr:p.Ready (profile R a b))
  (ha:a≤21100)(he:1000000000≤degreeOf 3 P)(hP:4*d₀≤ht P):
  let E:=degreeOf 3 P+4
  fit R p.boost p.d (p.s*E) (p.height (profile R a b)) a p.u E:=by
 have hy:2*cnt q 4*limit p.boost p.d +
   Cards.count R.tags Tag.moving*p.d.bM*(p.d.bM+4)≤(profile R a b).penalty p:=by
  have hx:=mobile_le (a:=a) R b
  simp only[Profile.penalty,profile] at hx ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (p.d.bM+4)
   (Nat.mul_le_mul_right p.d.bM hx)) (2*cnt q 4*limit p.boost p.d)
 have h:=p.stack (profile R a b) hs hr ha he rfl
  (add_penalty (p.bundle (a:=a) (b:=b) R hs (Nat.le_add_right _ _)) hy)
 have hh:4*d₀+(profile R a b).x=ht P:=Nat.add_sub_of_le hP
 rw[hh] at h
 simp only[fit,Discount.combined,primary,secondary,profile] at h ⊢
 exact h
end
end Round
end Adjust
end Deck
/- QuartzRoundUse -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem valid{p:Round}(hs:1000000000≤degreeOf 3 C₀.P)
  (he:p.boost=true→ C₀.Exceptional R)(h₁:p.Sound)(h₂:p.Ready (C₀.facts R)):
  Valid C₀ R p.boost p.d p.s (p.height (C₀.facts R)) p.u p.μ p.ν:=by
 obtain⟨hB,_,hw,_,hsize,hmin,hmax,hM,hb,_,hpaid⟩:=h₁.safe
 obtain⟨_,hgt,hi⟩:=p.room (C₀.facts R) h₂
 have hP:4*d₀≤ht C₀.P:=by
  have hh:=C₀.height
  clear * - hh
  omega
 have hx:ht C₀.P≤900000:=by
  have:=C₀.ceiling
  clear * - this
  unfold d₀ at *
  omega
 have ha:a≤21100:=by
  have h₃:=h.cap
  have h₄:=h.lower
  clear * - h₃ h₄
  omega
 refine⟨he,hb,⟨⟨hB,hw⟩,hsize,hmin,hmax.trans (by decide),?_,hx,hgt⟩,?_,
  p.fit_actual R h₁ h₂ ha hs hP,hM,?_⟩
 · have hm:=Nat.le_mul_of_pos_left (degreeOf 3 C₀.P+4) (show 0<p.s from lt_of_lt_of_le (by decide) (p.width h₁.safe))
   clear * - hs hm hmax
   simp only[primary]
   omega
 · have hc:=sum_credit (a:=a) R B.natDegree h₁.safe
   have hh:4*d₀+(C₀.facts R).x=ht C₀.P:=Nat.add_sub_of_le hP
   rw[Round.income,Round.debt,hh] at hi
   rw[hc]
   clear * - hi
   simp only[facts,profile] at hi ⊢
   omega
 · have hd:outside p.d R.tags C₀.q p.μ p.ν≤p.drop:=Nat.zero_le _
   exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right hd 1)) _) hpaid
end Fixed
end Shared
end Axis
end
end Pressure
end Quartz72
end
/- QuartzRoundRow -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
structure Row where
 a:ℤ
 b:ℤ
 m:ℤ
 n:ℤ
 j:ℤ
 x:ℤ
 M:ℤ
 R:ℤ
 c:ℤ
 deriving DecidableEq
namespace Row
variable(r s:Row)(v:Profile)
def dot:=
 r.a*v.a+r.b*v.b+r.m*v.m+r.n*v.n+r.j*v.j+r.x*v.x+r.M*v.M+r.R*v.R+r.c
def Holds:=r.dot v≤0
def add:=
 mk (r.a+s.a) (r.b+s.b) (r.m+s.m) (r.n+s.n) (r.j+s.j) (r.x+s.x)
  (r.M+s.M) (r.R+s.R) (r.c+s.c)
def times(k:ℕ):=
 mk (k*r.a) (k*r.b) (k*r.m) (k*r.n) (k*r.j) (k*r.x) (k*r.M) (k*r.R) (k*r.c)
def check:=decide (262144*((-r.a).toNat+(-r.b).toNat+(-r.m).toNat +
 (-r.n).toNat+(-r.j).toNat+(-r.x).toNat+(-r.M).toNat+(-r.R).toNat)<r.c)
variable{r s v}
theorem sum(h₁:r.Holds v)(h₂:s.Holds v):(r.add s).Holds v:=by
 unfold Holds dot at *
 simp only[add]
 linarith only[h₁,h₂]
theorem mul(h₁:r.Holds v)(k:ℕ):(r.times k).Holds v:=by
 unfold Holds dot at *
 simp only[times]
 linarith only[mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg k)]
theorem term(a:ℤ){n:ℕ}(hn:n≤262144):
  0≤a*(n:ℤ)+262144*((-a).toNat:ℤ):=by
 by_cases ha:0≤a
 · positivity
 · have hp:((-a).toNat:ℤ)= -a:=by omega
   rw[hp]
   have h:(n:ℤ)≤262144:=by omega
   linarith only[mul_le_mul_of_nonneg_left h (show 0≤ -a by omega)]
def Bounded(v:Profile):=v.a≤262144∧v.b≤262144∧v.m≤262144 ∧
  v.n≤262144∧v.j≤262144∧v.x≤262144∧v.M≤262144∧v.R≤262144
theorem bounded(h:v.Condition):Bounded v:=by
 unfold Profile.Condition sites d₀ at h
 unfold Bounded
 omega
theorem reject(hc:Bounded v)(h:r.Holds v)(ht:r.check=true):False:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hc
 unfold Holds dot at h
 unfold check at ht
 have hm:=of_decide_eq_true ht
 push_cast at hm
 linarith only[hm,h,term r.a h₀,term r.b h₁,term r.m h₂,term r.n h₃,
  term r.j h₄,term r.x h₅,term r.M h₆,term r.R h₇]
end Row
end Round
end Adjust
end Deck
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
variable(v:Profile)
/- QuartzRoundLine -/
section
def yieldRow:Row:=
 let c:ℤ:=gain p.boost p.d .once
 ⟨p.u,0,0,c,(p.d.b₅:ℤ)-c,-(p.d.k:ℤ),
  (gain p.boost p.d .mobile:ℤ)-c,(gain p.boost p.d .twice:ℤ)-c,
  (p.d.m:ℤ)*target-p.d.k*(4*(d₀:ℤ))-limit p.boost p.d*p.μ-p.d.bM*p.ν⟩
def invoice:Row:=
 let b:=p.bill
 ⟨0,0,(b.third:ℤ)-b.low,(b.once:ℤ)-b.third+2*limit p.boost p.d,(b.fifth:ℤ)-b.once,0,
  (b.mobile:ℤ)-b.once+(p.d.bM:ℤ)*(p.d.bM+4),(b.twice:ℤ)-b.once,b.low*sites⟩
theorem yield_dot(h:v.Condition):
  p.yieldRow.dot v=(p.income v:ℤ)-p.debt v:=by
 obtain⟨_,_,_,_,_,ht,_⟩:=h
 unfold yieldRow Row.dot income debt Profile.credit
 simp only
 zify at ht
 push_cast
 rw[←ht]
 ring
theorem invoice_dot(h:v.Condition):p.invoice.dot v=(v.charge p:ℤ)+v.penalty p:=by
 obtain⟨_,_,_,h₁,h₂,h₃,_⟩:=h
 unfold Row.dot invoice Profile.charge Profile.penalty
 simp only
 zify at h₁ h₂ h₃
 push_cast
 rw[←h₁,←h₂,←h₃]
 ring
def margin:Row:=
 let c:ℤ:=(p.s-1:ℕ)
 ((p.yieldRow.times p.primaryRate).add (Row.mk (-(p.bank:ℤ)) 0 0 0 0
  (c*p.sub) 0 0
  (c*(d₀*p.small+p.sub*(4*(d₀:ℤ)))-p.s*(d₀:ℤ)*p.big-1000000))).add
  ⟨-p.invoice.a,-p.invoice.b,-p.invoice.m,-p.invoice.n,-p.invoice.j,-p.invoice.x,
   -p.invoice.M,-p.invoice.R,-p.invoice.c⟩
def floorRow:Row:=p.yieldRow.add ⟨0,0,0,0,0,-1,0,0,-((d₀:ℤ)*p.d.B)⟩
def ceilingRow:Row:=
 let y:=p.yieldRow
 ⟨-y.a,-y.b,-y.m,-y.n,-y.j,-y.x,-y.M,-y.R,80000000-y.c⟩
theorem margin_dot:
  p.margin.dot v=p.primaryRate*p.yieldRow.dot v-p.invoice.dot v -
   p.bank*(v.a:ℤ)+(p.s-1:ℕ)*((d₀:ℤ)*p.small+p.sub*(4*(d₀:ℤ)+v.x)) -
   p.s*(d₀:ℤ)*p.big-1000000:=by
 simp only[Row.dot,margin,Row.add,Row.times]
 push_cast
 ring
theorem floor_dot:
  p.floorRow.dot v=p.yieldRow.dot v-(d₀:ℤ)*p.d.B-v.x:=by
 simp only[Row.dot,floorRow,Row.add]
 ring
theorem ceiling_dot:
  p.ceilingRow.dot v=80000000-p.yieldRow.dot v:=by
 simp only[Row.dot,ceilingRow]
 ring
end
/- QuartzRoundConflict -/
section
def Conflict:=p.margin.Holds v∨p.floorRow.Holds v∨p.ceilingRow.Holds v
theorem conflict(hc:v.Condition)(h:¬p.Ready v):p.Conflict v:=by
 rcases p.failure v h with h₀ | h₁ | h₃
 · left
   rw[Row.Holds,p.margin_dot,p.yield_dot v hc,p.invoice_dot v hc]
   unfold balance at h₀
   zify at h₀
   push_cast
   linarith only[h₀]
 · right;left
   rw[Row.Holds,p.floor_dot,p.yield_dot v hc]
   unfold floor at h₁
   zify at h₁
   push_cast
   linarith only[h₁]
 · right;right
   rw[Row.Holds,p.ceiling_dot,p.yield_dot v hc]
   unfold ceiling at h₃
   zify at h₃
   linarith only[h₃]
def Covered(v:Profile)(b:Bool):=
 ∃p:Round,p.Sound∧p.boost=b∧p.Ready v
theorem omitted{b:Bool}(hc:v.Condition)(h:¬Covered v b)
  (hs:p.Sound)(hb:p.boost=b):p.Conflict v:=
 p.conflict v hc (fun ht=>h ⟨p,hs,hb,ht⟩)
end
end Round
end Adjust
end Deck
end Pressure
end
end Quartz72
end
/- QuartzRoundBase -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(v:Profile)
structure Base:Prop where
 h0:Row.Holds ⟨1,-1,0,0,0,0,0,0,953⟩ v
 h1:Row.Holds ⟨-1,1,0,0,0,0,0,0,-5547⟩ v
 h2:Row.Holds ⟨0,1,0,0,0,0,0,0,-21100⟩ v
 h3:Row.Holds ⟨0,0,1,0,0,0,0,0,-262144⟩ v
 h4:Row.Holds ⟨0,0,-1,1,0,0,0,0,0⟩ v
 h5:Row.Holds ⟨0,0,0,-1,1,0,1,1,0⟩ v
 h6:Row.Holds ⟨0,0,-1,-2,-1,3,0,0,131071⟩ v
 h7:Row.Holds ⟨0,3,0,1,0,-1,0,0,0⟩ v
 h8:Row.Holds ⟨0,6,2,1,3,-3,0,0,-393213⟩ v
 h9:Row.Holds ⟨0,8,3,1,4,-5,0,0,-524284⟩ v
 h10:Row.Holds ⟨3,1,-2,-1,-2,2,0,0,393213⟩ v
 h11:Row.Holds ⟨6,2,-3,-3,-4,5,0,0,524280⟩ v
 h12:Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302426496⟩ v
 h13:Row.Holds ⟨0,0,0,-1,0,0,0,0,5400⟩ v
 h14:Row.Holds ⟨0,0,0,0,0,-1,0,0,31000⟩ v
 h15:Row.Holds ⟨0,0,0,0,0,0,1,0,-262144⟩ v
 h16:Row.Holds ⟨0,0,0,0,0,0,-1,0,0⟩ v
 h17:Row.Holds ⟨-1,-1,0,0,0,0,0,0,1075⟩ v
theorem base(h:v.Condition):Base v:=by
 unfold Profile.Condition sites d₀ at h
 constructor<;>simp only[Row.Holds,Row.dot]<;>omega
theorem ordinary_row(h:v.ordinary):Row.Holds ⟨0,6,3,2,4,-5,-1,0,-524284⟩ v:=by
 unfold Profile.ordinary d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem balanced_row(h:v.balanced):Row.Holds ⟨0,2,2,2,2,-3,0,0,-393213⟩ v:=by
 unfold Profile.balanced d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem cubic_row(h:v.cubic):Row.Holds ⟨0,4,2,1,3,-3,0,1,-393213⟩ v:=by
 unfold Profile.cubic d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem second_row(h:v.second):Row.Holds ⟨0,4,5,3,4,-5,0,0,-1048568⟩ v:=by
 unfold Profile.second d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem thirdBound_row(h:v.thirdBound):Row.Holds ⟨0,2,3,2,2,-3,0,0,-655355⟩ v:=by
 unfold Profile.thirdBound d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
end Round
end Adjust
end Deck
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
/- QuartzRoundFast -/
section
theorem stairs(m z:ℕ):
  ∑i∈range z,(m-2*i) =
   min z ((m+1)/2)*(m+1)-min z ((m+1)/2)*min z ((m+1)/2):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  rw[sum_range_succ,ih]
  by_cases h:z<(m+1)/2
  · rw[min_eq_left h.le,min_eq_left h]
    have hx:=Nat.mul_le_mul_left z (show z≤ m+1 by omega)
    have ht:(z+1)*(m+1)+z*z+2*z=z*(m+1)+m+(z+1)*(z+1):=by ring
    omega
  · have hx:(m+1)/2≤z:=by omega
    rw[min_eq_right hx,min_eq_right (Nat.le_succ_of_le hx)]
    rw[Nat.sub_eq_zero_of_le (by omega:m≤2*z),add_zero]
def row(w m l:ℕ):=
 let v:=m+min l w-l+1
 let k:=min (min l w+1) (v/2)
 k*v-k*k
def rows(w m:ℕ):ℕ→ℕ
 | 0=>0
 | l+1=>rows w m l+row w m l
theorem rows_sum(w m l:ℕ):
  ∑k∈range l,(∑j∈range (min k w+1),(m+min k w-k-2*j)) =
   rows w m l:=by
 induction l with
 | zero=>simp[rows]
 | succ l ih=>
  rw[sum_range_succ,ih,stairs,rows,row]
theorem quick(B w m:ℕ):area B w m=rows w m (B+1):=rows_sum w m (B+1)
end
/- QuartzRoundChecker -/
section
def due(t:Tag):=p.d.m+(p.d.bonus t+p.d.k*contact p.boost t)-p.d.k*t.main
def goodTest(t:Tag):Bool:=
 let a:=rows p.d.w (p.due t) (p.d.B+1)+rows p.d.w (backup p.d t) (p.d.B+1)
 let b:=rows (p.d.w-1) (p.due t-t.main) (p.d.B-4+1) +
  rows (p.d.w-1) (backup p.d t-t.second) (p.d.B-4+1)
 let v:=pulse p.d t
 let e:=v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
 let l:=p.plus t*(p.s+p.d.w)
 let r:=p.minus t*(p.s+p.d.w-2)
 decide (p.s*a+(e+l-r)≤p.bill.atTag t+(p.s-1)*b ∧
  a+b+v+p.plus t≤10000000∧r≤l)
theorem by_test{t:Tag}(h:p.goodTest t):p.Good t:=by
 rw[goodTest] at h
 simpa only[Good,allFee,shadow,main,need,gain,charge_eq,extra,mobileFee,
  pulse_eq,quick,due] using of_decide_eq_true h
def tests:=
 p.goodTest .n₀ && p.goodTest .n₁ && p.goodTest .n₂ && p.goodTest .n₃ &&
 p.goodTest .mobile && p.goodTest .once && p.goodTest .twice && p.goodTest .forced && p.goodTest .five
theorem by_tests(h:p.tests):p.Checked:=by
 simp only[tests,Bool.and_eq_true] at h
 obtain⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩:=h
 exact⟨p.by_test a,p.by_test b,p.by_test c,p.by_test d,p.by_test e,p.by_test f,
  p.by_test g,p.by_test i,p.by_test j⟩
end
end Round
end Adjust
end Deck
end Pressure
end
end Quartz72
end
end
section
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm{p:Round}
  (safe:p.Safe:=by simp only[Safe,gain,charge_eq];decide+kernel)
  (eq:p.Match:=by unfold Match;decide+kernel)
  (ht:p.tests:=by decide+kernel):p.Sound:=
 ⟨safe,eq,p.by_tests ht⟩
private theorem splitRows{p:Round}{v:Profile}{a b c:Row}
  (h:p.margin.Holds v∨p.floorRow.Holds v∨p.ceilingRow.Holds v)
  (ha:p.margin=a:=by simp only[margin,invoice,yieldRow,limit,gain,charge_eq];decide+kernel)
  (hb:p.floorRow=b:=by simp only[floorRow,yieldRow,limit,gain,charge_eq];decide+kernel)
  (hc:p.ceilingRow=c:=by simp only[ceilingRow,yieldRow,limit,gain,charge_eq];decide+kernel):
  a.Holds v∨b.Holds v∨c.Holds v:=by
 rwa[ha,hb,hc] at h
def r0:Round:=⟨⟨118,29,80,0,32,25,14,32,22⟩,false,186,83,0,0,4,3135,206570,2929,186441,41245,2498480,⟨1099555,1442915,2997380,2731476,2358757,2994252⟩⟩
theorem sound0:r0.Sound:=confirm (p:=r0)
theorem miss0{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨924855,0,-343360,-257500,-386511,541865,21659,-80976,68984539855⟩ v ∨
  Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1202778⟩ v ∨
  Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65736400⟩ v:=
 splitRows (p:=r0) (v:=v) (r0.omitted v hc h sound0 rfl)
def r1:Round:=⟨⟨126,33,87,0,26,26,15,26,25⟩,false,163,127,0,0,4,3757,266050,3531,242143,40369,4276780,⟨1179112,1547986,2860395,2879673,2521633,3251954⟩⟩
theorem sound1:r1.Sound:=confirm (p:=r1)
theorem miss1{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨850083,0,-368874,-282145,-412650,572022,18498,-86019,74493478641⟩ v ∨
  Row.Holds ⟨127,0,0,26,-1,-1,0,-11,-1003281⟩ v ∨
  Row.Holds ⟨-127,0,0,-26,1,0,0,11,64488335⟩ v:=
 splitRows (p:=r1) (v:=v) (r1.omitted v hc h sound1 rfl)
def r2:Round:=⟨⟨143,35,97,0,27,31,15,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3194851,2640311,3348499⟩⟩
theorem sound2:r2.Sound:=confirm (p:=r2)
theorem miss2{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1147020,0,-387660,-288057,-433032,611310,15394,-84052,77805483326⟩ v ∨
  Row.Holds ⟨112,0,0,31,-7,-1,-4,-16,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-31,7,0,4,16,62705385⟩ v:=
 splitRows (p:=r2) (v:=v) (r2.omitted v hc h sound2 rfl)
def r3:Round:=⟨⟨126,32,89,0,26,26,11,26,25⟩,false,167,75,0,0,4,3663,258577,3440,235136,40681,2128878,⟨1234211,1614019,2950969,2971950,2435088,3350894⟩⟩
theorem sound3:r3.Sound:=confirm (p:=r3)
theorem miss3{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨922197,0,-379808,-300277,-419625,571040,20201,-73353,77465401038⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-15,-646691⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,15,64131745⟩ v:=
 splitRows (p:=r3) (v:=v) (r3.omitted v hc h sound3 rfl)
def r4:Round:=⟨⟨126,31,89,0,26,22,14,26,24⟩,false,170,75,0,0,4,3568,251072,3348,228098,40748,2113116,⟨1237548,1614756,2950441,2806685,2561639,3307749⟩⟩
theorem sound4:r4.Sound:=confirm (p:=r4)
theorem miss4{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨942984,0,-377208,-295525,-419568,565812,18456,-80938,77023741298⟩ v ∨
  Row.Holds ⟨75,0,0,22,2,-1,4,-8,-646691⟩ v ∨
  Row.Holds ⟨-75,0,0,-22,-2,0,-4,8,64131745⟩ v:=
 splitRows (p:=r4) (v:=v) (r4.omitted v hc h sound4 rfl)
def r5:Round:=⟨⟨119,29,80,0,31,27,13,31,24⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2941839,2804414,2303473,3062399⟩⟩
theorem sound5:r5.Sound:=confirm (p:=r5)
theorem miss5{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨948159,0,-341504,-255146,-381744,544272,26502,-76601,68321015532⟩ v ∨
  Row.Holds ⟨93,0,0,27,-3,-1,4,-14,-1333849⟩ v ∨
  Row.Holds ⟨-93,0,0,-27,3,0,-4,14,65736400⟩ v:=
 splitRows (p:=r5) (v:=v) (r5.omitted v hc h sound5 rfl)
def r6:Round:=⟨⟨127,32,90,0,26,31,12,26,24⟩,false,166,75,0,0,4,3696,262768,3472,239072,40656,2116620,⟨1249930,1632730,2972801,3207316,2498971,3334948⟩⟩
theorem sound6:r6.Sound:=confirm (p:=r6)
theorem miss6{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932580,0,-382800,-314312,-412224,572880,30455,-64119,78169801632⟩ v ∨
  Row.Holds ⟨75,0,0,31,-7,-1,-5,-19,-599467⟩ v ∨
  Row.Holds ⟨-75,0,0,-31,7,0,5,19,63953450⟩ v:=
 splitRows (p:=r6) (v:=v) (r6.omitted v hc h sound6 rfl)
def r7:Round:=⟨⟨125,31,91,0,20,20,9,20,7⟩,true,171,74,0,0,4,3536,247040,3317,224316,40766,2088850,⟨1290422,1680402,2797688,2811944,2431834,2721943⟩⟩
theorem sound7:r7.Sound:=confirm (p:=r7)
theorem miss7{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨927834,0,-389980,-316262,-439957,563890,13776,-68316,80065612742⟩ v ∨
  Row.Holds ⟨74,0,0,20,-13,-1,0,-11,-159030⟩ v ∨
  Row.Holds ⟨-74,0,0,-20,13,0,0,11,63775155⟩ v:=
 splitRows (p:=r7) (v:=v) (r7.omitted v hc h sound7 rfl)
def r8:Round:=⟨⟨119,29,80,0,32,27,13,32,32⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2984553,2804414,2303473,3388969⟩⟩
theorem sound8:r8.Sound:=confirm (p:=r8)
theorem miss8{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨948159,0,-341504,-255148,-378290,544272,24974,-76601,68321015532⟩ v ∨
  Row.Holds ⟨93,0,0,27,5,-1,5,-14,-1333849⟩ v ∨
  Row.Holds ⟨-93,0,0,-27,-5,0,-5,14,65736400⟩ v:=
 splitRows (p:=r8) (v:=v) (r8.omitted v hc h sound8 rfl)
def r9:Round:=⟨⟨131,32,136,16,35,30,9,35,46⟩,false,162,103,0,0,4,3828,279862,3600,255136,40536,3130776,⟨1553012,1541272,2639605,3027351,2808723,2792260⟩⟩
theorem sound9:r9.Sound:=confirm (p:=r9)
theorem miss9{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1044432,0,11740,378485,235091,-68976,-59515,15948,-18815499700⟩ v ∨
  Row.Holds ⟨103,0,0,46,0,-17,-11,-5,-1310725⟩ v ∨
  Row.Holds ⟨-103,0,0,-46,0,16,11,5,64140424⟩ v:=
 splitRows (p:=r9) (v:=v) (r9.omitted v hc h sound9 rfl)
def r10:Round:=⟨⟨117,29,80,0,25,25,11,25,23⟩,false,187,76,0,0,4,3105,203030,2900,183135,41235,2239428,⟨1105115,1450331,2716892,2743920,2240091,3048042⟩⟩
theorem nB13:r10.Sound:=confirm (p:=r10)
theorem miss10{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨894432,0,-345216,-262764,-386592,539400,26303,-73461,69622420540⟩ v ∨
  Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1071707⟩ v ∨
  Row.Holds ⟨-76,0,0,-25,2,0,0,14,65736400⟩ v:=
 splitRows (p:=r10) (v:=v) (r10.omitted v hc h nB13 rfl)
def r11:Round:=⟨⟨122,30,97,3,14,14,3,26,14⟩,true,178,74,0,0,4,3348,228098,3135,206570,41049,2117100,⟨1321038,1630008,2836347,2843993,2440051,2692459⟩⟩
theorem nB14:r11.Sound:=confirm (p:=r11)
theorem miss11{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨920526,0,-308970,-146763,-341054,431748,7394,-47597,60644722761⟩ v ∨
  Row.Holds ⟨74,0,0,26,-12,-4,0,-11,-268899⟩ v ∨
  Row.Holds ⟨-74,0,0,-26,12,3,0,11,64278237⟩ v:=
 splitRows (p:=r11) (v:=v) (r11.omitted v hc h nB14 rfl)
def r12:Round:=⟨⟨102,25,94,8,28,19,9,28,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2394306,2350567,2288925,2328850⟩⟩
theorem nB15:r12.Sound:=confirm (p:=r12)
theorem miss12{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨580800,0,-122176,99077,-20508,149400,-2410,-22808,16676728044⟩ v ∨
  Row.Holds ⟨36,0,0,27,-1,-9,1,-2,-803784⟩ v ∨
  Row.Holds ⟨-36,0,0,-27,1,8,-1,2,67434542⟩ v:=
 splitRows (p:=r12) (v:=v) (r12.omitted v hc h nB15 rfl)
def r13:Round:=⟨⟨122,30,85,1,32,28,13,32,25⟩,false,178,95,0,0,4,3348,228098,3135,206570,41049,2934420,⟨1136678,1462374,2973813,2871669,2368056,3055566⟩⟩
theorem nB16:r13.Sound:=confirm (p:=r13)
theorem miss13{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨965235,0,-325696,-218938,-348093,513846,19851,-71073,64190280973⟩ v ∨
  Row.Holds ⟨95,0,0,29,-4,-2,3,-14,-1359871⟩ v ∨
  Row.Holds ⟨-95,0,0,-29,4,1,-3,14,65369209⟩ v:=
 splitRows (p:=r13) (v:=v) (r13.omitted v hc h nB16 rfl)
def r14:Round:=⟨⟨123,30,102,5,19,16,1,39,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3207520,3097220,2523244,2758829⟩⟩
theorem nB17:r14.Sound:=confirm (p:=r14)
theorem miss14{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨237171,0,-255015,-26754,-277254,351825,12392,-41669,47502185809⟩ v ∨
  Row.Holds ⟨11,0,0,36,-15,-6,3,-15,-557063⟩ v ∨
  Row.Holds ⟨-11,0,0,-36,15,5,-3,15,64435330⟩ v:=
 splitRows (p:=r14) (v:=v) (r14.omitted v hc h nB17 rfl)
def r15:Round:=⟨⟨118,29,80,0,27,27,9,27,25⟩,false,186,65,0,0,4,3135,206570,2929,186441,41245,1823885,⟨1099555,1442915,2786648,2817104,2143725,3116468⟩⟩
theorem nB18:r15.Sound:=confirm (p:=r15)
theorem miss15{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨857040,0,-343360,-260628,-381854,541865,29619,-69031,68984539855⟩ v ∨
  Row.Holds ⟨65,0,0,27,-2,-1,0,-18,-1202778⟩ v ∨
  Row.Holds ⟨-65,0,0,-27,2,0,0,18,65736400⟩ v:=
 splitRows (p:=r15) (v:=v) (r15.omitted v hc h nB18 rfl)
def r16:Round:=⟨⟨125,32,90,0,38,23,8,38,38⟩,false,168,10,0,0,4,3630,254419,3408,231232,40704,192696,⟨1263880,1651320,3518579,2898169,2357087,3931504⟩⟩
theorem nB19:r16.Sound:=confirm (p:=r16)
theorem miss16{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨214344,0,-387440,-310733,-422775,569136,-11446,-69478,79344231096⟩ v ∨
  Row.Holds ⟨10,0,0,23,15,-1,15,-15,-337325⟩ v ∨
  Row.Holds ⟨-10,0,0,-23,-15,0,-15,15,63953450⟩ v:=
 splitRows (p:=r16) (v:=v) (r16.omitted v hc h nB19 rfl)
def r17:Round:=⟨⟨125,30,90,0,39,34,11,39,38⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,3580436,3392187,2491127,3946005⟩⟩
theorem nB2a:r17.Sound:=confirm (p:=r17)
theorem miss17{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨221495,0,-383670,-336865,-389718,561150,15199,-42515,78706265860⟩ v ∨
  Row.Holds ⟨10,0,0,34,4,-1,5,-23,-337325⟩ v ∨
  Row.Holds ⟨-10,0,0,-34,-4,0,-5,23,63953450⟩ v:=
 splitRows (p:=r17) (v:=v) (r17.omitted v hc h nB2a rfl)
def r18:Round:=⟨⟨127,30,92,1,27,22,13,27,25⟩,false,173,75,0,0,4,3503,247473,3285,224720,40999,2095590,⟨1263290,1614425,2953753,2806229,2550621,3264371⟩⟩
theorem nB2b:r18.Sound:=confirm (p:=r18)
theorem miss18{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨979335,0,-351135,-248881,-376144,524021,15635,-72384,70698279845⟩ v ∨
  Row.Holds ⟨75,0,0,23,2,-2,4,-8,-767161⟩ v ∨
  Row.Holds ⟨-75,0,0,-23,-2,1,-4,8,64121144⟩ v:=
 splitRows (p:=r18) (v:=v) (r18.omitted v hc h nB2b rfl)
def r19:Round:=⟨⟨138,33,99,2,32,31,15,32,26⟩,false,153,109,0,0,4,4165,320110,3927,293029,40341,3271950,⟨1283914,1616050,3095429,3145776,2650936,3203147⟩⟩
theorem nB2c:r19.Sound:=confirm (p:=r19)
theorem miss19{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1125219,0,-332136,-198539,-339758,516222,8854,-69934,64656576375⟩ v ∨
  Row.Holds ⟨109,0,0,33,-7,-3,-1,-14,-1485161⟩ v ∨
  Row.Holds ⟨-109,0,0,-33,7,2,1,14,63397363⟩ v:=
 splitRows (p:=r19) (v:=v) (r19.omitted v hc h nB2c rfl)
def r20:Round:=⟨⟨143,34,121,8,30,30,13,30,38⟩,false,146,113,0,0,4,4445,353815,4199,324836,40115,3358160,⟨1470560,1676725,2868070,3166280,2841277,3279735⟩⟩
theorem nB2d:r20.Sound:=confirm (p:=r20)
theorem miss20{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174835,0,-206165,34739,-113455,287935,-23730,-36032,33759678155⟩ v ∨
  Row.Holds ⟨113,0,0,38,0,-9,-8,-9,-1363730⟩ v ∨
  Row.Holds ⟨-113,0,0,-38,0,8,8,9,62620577⟩ v:=
 splitRows (p:=r20) (v:=v) (r20.omitted v hc h nB2d rfl)
def r21:Round:=⟨⟨125,31,86,0,26,26,7,26,25⟩,false,171,75,0,0,4,3536,247040,3317,224316,40766,2125080,⟨1176662,1540292,2855015,2877725,2175292,3242728⟩⟩
theorem nB2e:r21.Sound:=confirm (p:=r21)
theorem miss21{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932370,0,-363630,-277569,-405769,563890,21930,-72121,73545244332⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-19,-1050505⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,19,64666630⟩ v:=
 splitRows (p:=r21) (v:=v) (r21.omitted v hc h nB2e rfl)
def r22:Round:=⟨⟨125,30,90,0,24,21,12,24,17⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,2933249,2829629,2534213,3092655⟩⟩
theorem nB2f:r22.Sound:=confirm (p:=r22)
theorem miss22{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨221495,0,-383670,-307602,-427126,561150,18783,-73809,78706265860⟩ v ∨
  Row.Holds ⟨10,0,0,21,-4,-1,3,-9,-337325⟩ v ∨
  Row.Holds ⟨-10,0,0,-21,4,0,-3,9,63953450⟩ v:=
 splitRows (p:=r22) (v:=v) (r22.omitted v hc h nB2f rfl)
def r23:Round:=⟨⟨136,33,92,0,30,30,14,30,24⟩,false,155,107,0,0,4,4097,310760,3861,284218,40441,3230868,⟨1232725,1608793,3082264,3102274,2536304,3279380⟩⟩
theorem nB2g:r23.Sound:=confirm (p:=r23)
theorem miss23{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1096319,0,-376068,-280311,-419752,594594,18990,-81086,75462900848⟩ v ∨
  Row.Holds ⟨107,0,0,30,-6,-1,0,-16,-1422516⟩ v ∨
  Row.Holds ⟨-107,0,0,-30,6,0,0,16,63596860⟩ v:=
 splitRows (p:=r23) (v:=v) (r23.omitted v hc h nB2g rfl)
def r24:Round:=⟨⟨138,34,126,11,30,31,11,30,42⟩,false,150,108,0,0,4,4270,329140,4029,301546,40179,3241140,⟨1483309,1611169,2689641,3136588,2790097,3119631⟩⟩
theorem nB2h:r24.Sound:=confirm (p:=r24)
theorem miss24{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1098192,0,-127860,162015,16957,158352,-36221,-15120,14768019036⟩ v ∨
  Row.Holds ⟨108,0,0,42,0,-12,-12,-9,-1389752⟩ v ∨
  Row.Holds ⟨-108,0,0,-42,0,11,12,9,63301954⟩ v:=
 splitRows (p:=r24) (v:=v) (r24.omitted v hc h nB2h rfl)
def r25:Round:=⟨⟨125,30,86,0,26,26,8,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2224304,3254498⟩⟩
theorem nB2i:r25.Sound:=confirm (p:=r25)
theorem miss25{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-70988,73457825320⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-18,-1050505⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,18,64666630⟩ v:=
 splitRows (p:=r25) (v:=v) (r25.omitted v hc h nB2i rfl)
def r26:Round:=⟨⟨143,34,97,0,27,32,13,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3249925,2565807,3358254⟩⟩
theorem nB2j:r26.Sound:=confirm (p:=r26)
theorem miss26{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-289584,-429249,608855,19013,-78067,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,32,-8,-1,-5,-19,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-32,8,0,5,19,62705385⟩ v:=
 splitRows (p:=r26) (v:=v) (r26.omitted v hc h nB2j rfl)
def r27:Round:=⟨⟨125,30,86,0,26,26,9,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2265925,3254498⟩⟩
theorem nB2k:r27.Sound:=confirm (p:=r27)
theorem miss27{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-71584,73457825320⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-17,-1050505⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,17,64666630⟩ v:=
 splitRows (p:=r27) (v:=v) (r27.omitted v hc h nB2k rfl)
def r28:Round:=⟨⟨143,34,97,0,27,33,13,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3292230,2565807,3358254⟩⟩
theorem nB2l:r28.Sound:=confirm (p:=r28)
theorem miss28{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-291776,-427059,608855,21203,-75877,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,33,-9,-1,-6,-20,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-33,9,0,6,20,62705385⟩ v:=
 splitRows (p:=r28) (v:=v) (r28.omitted v hc h nB2l rfl)
def r29:Round:=⟨⟨127,30,92,1,38,22,13,38,25⟩,false,173,75,0,0,4,3503,247473,3285,224720,40999,2095590,⟨1263290,1614425,3427639,2806229,2550621,3264371⟩⟩
theorem nB2m:r29.Sound:=confirm (p:=r29)
theorem miss29{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨979335,0,-351135,-248903,-376144,524021,-8021,-72384,70698279845⟩ v ∨
  Row.Holds ⟨75,0,0,23,2,-2,15,-8,-767161⟩ v ∨
  Row.Holds ⟨-75,0,0,-23,-2,1,-15,8,64121144⟩ v:=
 splitRows (p:=r29) (v:=v) (r29.omitted v hc h nB2m rfl)
def r30:Round:=⟨⟨101,24,93,8,27,18,11,27,26⟩,false,231,36,0,0,4,2250,126475,2076,112048,42270,931590,⟨1172605,1287265,2322239,2279400,2349645,2290969⟩⟩
theorem nB2n:r30.Sound:=confirm (p:=r30)
theorem miss30{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨590130,0,-114660,106831,-11569,139320,-1406,-27975,15049831575⟩ v ∨
  Row.Holds ⟨36,0,0,26,0,-9,1,1,-851008⟩ v ∨
  Row.Holds ⟨-36,0,0,-26,0,8,-1,-1,67612837⟩ v:=
 splitRows (p:=r30) (v:=v) (r30.omitted v hc h nB2n rfl)
def r31:Round:=⟨⟨141,34,95,0,33,32,16,33,25⟩,false,147,111,0,0,4,4375,343840,4131,315418,39999,3299328,⟨1254100,1633846,3220432,3195493,2638529,3337080⟩⟩
theorem nB2o:r31.Sound:=confirm (p:=r31)
theorem miss31{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1140561,0,-379746,-281745,-421580,603126,13839,-83020,75996336267⟩ v ∨
  Row.Holds ⟨111,0,0,32,-7,-1,1,-16,-1542986⟩ v ∨
  Row.Holds ⟨-111,0,0,-32,7,0,-1,16,63061975⟩ v:=
 splitRows (p:=r31) (v:=v) (r31.omitted v hc h nB2o rfl)
def r32:Round:=⟨⟨143,34,97,0,27,31,17,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3207990,2732662,3358254⟩⟩
theorem nB2p:r32.Sound:=confirm (p:=r32)
theorem miss32{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-287762,-431069,608855,17193,-86282,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,31,-7,-1,-4,-14,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-31,7,0,4,14,62705385⟩ v:=
 splitRows (p:=r32) (v:=v) (r32.omitted v hc h nB2p rfl)
def r33:Round:=⟨⟨143,34,97,0,27,34,10,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3334761,2443630,3358254⟩⟩
theorem nB2q:r33.Sound:=confirm (p:=r33)
theorem miss33{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-294194,-424643,608855,23619,-71629,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,34,-10,-1,-7,-24,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-34,10,0,7,24,62705385⟩ v:=
 splitRows (p:=r33) (v:=v) (r33.omitted v hc h nB2q rfl)
def r34:Round:=⟨⟨125,30,86,0,26,26,10,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2307930,3254498⟩⟩
theorem nB2r:r34.Sound:=confirm (p:=r34)
theorem miss34{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-72564,73457825320⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-16,-1050505⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,16,64666630⟩ v:=
 splitRows (p:=r34) (v:=v) (r34.omitted v hc h nB2r rfl)
def r35:Round:=⟨⟨139,34,94,0,27,31,14,27,24⟩,false,149,109,0,0,4,4305,334005,4063,306136,40121,3260845,⟨1247858,1627774,2974345,3154462,2553504,3297303⟩⟩
theorem nB2s:r35.Sound:=confirm (p:=r35)
theorem miss35{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1112344,0,-379916,-282999,-423688,601324,18796,-81099,76166802987⟩ v ∨
  Row.Holds ⟨109,0,0,31,-7,-1,-4,-17,-1459139⟩ v ∨
  Row.Holds ⟨-109,0,0,-31,7,0,4,17,63240270⟩ v:=
 splitRows (p:=r35) (v:=v) (r35.omitted v hc h nB2s rfl)
def r36:Round:=⟨⟨126,31,87,0,38,28,12,38,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,3389358,2984305,2405682,3267530⟩⟩
theorem nB2t:r36.Sound:=confirm (p:=r36)
theorem miss36{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨911290,0,-366730,-284222,-405469,565812,831,-73345,74306407050⟩ v ∨
  Row.Holds ⟨127,0,0,28,-3,-1,10,-16,-1003281⟩ v ∨
  Row.Holds ⟨-127,0,0,-28,3,0,-10,16,64488335⟩ v:=
 splitRows (p:=r36) (v:=v) (r36.omitted v hc h nB2t rfl)
def r37:Round:=⟨⟨126,31,87,0,74,29,10,74,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,5304494,3027123,2321371,3267530⟩⟩
theorem nB2u:r37.Sound:=confirm (p:=r37)
theorem miss37{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨911290,0,-366730,-286364,-403399,565812,-449483,-68460,74306407050⟩ v ∨
  Row.Holds ⟨127,0,0,29,-4,-1,45,-19,-1003281⟩ v ∨
  Row.Holds ⟨-127,0,0,-29,4,0,-45,19,64488335⟩ v:=
 splitRows (p:=r37) (v:=v) (r37.omitted v hc h nB2u rfl)
def r38:Round:=⟨⟨123,30,102,5,16,16,5,36,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3087178,3097220,2691557,2758829⟩⟩
theorem nB2v:r38.Sound:=confirm (p:=r38)
theorem miss38{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨237171,0,-255015,-26748,-277254,351825,9722,-45810,47502185809⟩ v ∨
  Row.Holds ⟨11,0,0,36,-15,-6,0,-11,-557063⟩ v ∨
  Row.Holds ⟨-11,0,0,-36,15,5,0,11,64435330⟩ v:=
 splitRows (p:=r38) (v:=v) (r38.omitted v hc h nB2v rfl)
def r39:Round:=⟨⟨143,34,97,0,27,33,14,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3292230,2607069,3358254⟩⟩
theorem nB2w:r39.Sound:=confirm (p:=r39)
theorem miss39{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-291776,-427059,608855,21203,-77024,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,33,-9,-1,-6,-19,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-33,9,0,6,19,62705385⟩ v:=
 splitRows (p:=r39) (v:=v) (r39.omitted v hc h nB2w rfl)
def r40:Round:=⟨⟨125,31,86,0,26,26,11,26,25⟩,false,171,75,0,0,4,3536,247040,3317,224316,40766,2125080,⟨1176662,1540292,2855015,2877725,2341599,3242728⟩⟩
theorem nB2x:r40.Sound:=confirm (p:=r40)
theorem miss40{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932370,0,-363630,-277569,-405769,563890,21930,-75364,73545244332⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-15,-1050505⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,15,64666630⟩ v:=
 splitRows (p:=r40) (v:=v) (r40.omitted v hc h nB2x rfl)
def r41:Round:=⟨⟨143,34,97,0,27,32,16,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3249925,2690497,3358254⟩⟩
theorem nB2y:r41.Sound:=confirm (p:=r41)
theorem miss41{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-289584,-429249,608855,19013,-82412,77763726195⟩ v ∨
  Row.Holds ⟨112,0,0,32,-8,-1,-5,-16,-1448538⟩ v ∨
  Row.Holds ⟨-112,0,0,-32,8,0,5,16,62705385⟩ v:=
 splitRows (p:=r41) (v:=v) (r41.omitted v hc h nB2y rfl)
def r42:Round:=⟨⟨145,35,98,0,28,32,16,28,32⟩,false,141,114,0,0,4,4626,373920,4375,343840,39766,3358680,⟨1287146,1674246,3057298,3233063,2681139,3658335⟩⟩
theorem nB2z:r42.Sound:=confirm (p:=r42)
theorem miss42{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174644,0,-387100,-286369,-425272,612500,15805,-84332,77556824516⟩ v ∨
  Row.Holds ⟨114,0,0,32,0,-1,-4,-16,-1532385⟩ v ∨
  Row.Holds ⟨-114,0,0,-32,0,0,4,16,62527090⟩ v:=
 splitRows (p:=r42) (v:=v) (r42.omitted v hc h nB2z rfl)
def r43:Round:=⟨⟨128,31,86,0,30,30,14,30,24⟩,false,169,99,0,0,4,3632,259232,3410,235755,40928,3021120,⟨1163848,1523200,2992759,3020149,2443081,3173837⟩⟩
theorem nB2A:r43.Sound:=confirm (p:=r43)
theorem miss43{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1030752,0,-359352,-269169,-399256,572880,26370,-77780,71879568040⟩ v ∨
  Row.Holds ⟨99,0,0,30,-6,-1,0,-16,-1443718⟩ v ∨
  Row.Holds ⟨-99,0,0,-30,6,0,0,16,64666630⟩ v:=
 splitRows (p:=r43) (v:=v) (r43.omitted v hc h nB2A rfl)
def r44:Round:=⟨⟨142,34,105,3,30,31,15,30,34⟩,false,147,112,0,0,4,4410,348810,4165,320110,40180,3339456,⟨1342166,1660555,3026446,3190951,2734418,3496513⟩⟩
theorem nB2B:r44.Sound:=confirm (p:=r44)
theorem miss44{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1160704,0,-318389,-164344,-305562,487550,2765,-65807,61049096086⟩ v ∨
  Row.Holds ⟨112,0,0,34,0,-4,-4,-13,-1463959⟩ v ∨
  Row.Holds ⟨-112,0,0,-34,0,3,4,13,62851877⟩ v:=
 splitRows (p:=r44) (v:=v) (r44.omitted v hc h nB2B rfl)
def r45:Round:=⟨⟨123,29,87,0,26,21,7,26,60⟩,false,181,10,0,0,4,3285,224720,3074,203406,41265,189030,⟨1228730,1599350,2941135,2756975,2247175,4771337⟩⟩
theorem nB2C:r45.Sound:=confirm (p:=r45)
theorem miss45{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨223620,0,-370620,-291180,-405027,553320,21385,-67910,75769693945⟩ v ∨
  Row.Holds ⟨10,0,0,21,39,-1,5,-14,-610068⟩ v ∨
  Row.Holds ⟨-10,0,0,-21,-39,0,-5,14,64488335⟩ v:=
 splitRows (p:=r45) (v:=v) (r45.omitted v hc h nB2C rfl)
def r46:Round:=⟨⟨102,25,94,8,37,19,10,37,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2785979,2350567,2334235,2328850⟩⟩
theorem nB2D:r46.Sound:=confirm (p:=r46)
theorem miss46{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨580800,0,-122176,99059,-20508,149400,-14679,-25893,16676728044⟩ v ∨
  Row.Holds ⟨36,0,0,27,-1,-9,10,-1,-803784⟩ v ∨
  Row.Holds ⟨-36,0,0,-27,1,8,-10,1,67434542⟩ v:=
 splitRows (p:=r46) (v:=v) (r46.omitted v hc h nB2D rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
theorem pay1{v:Profile}{r1:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)
  (ok:(r1.times k1).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.mul h1 k1) ok
theorem pay2{v:Profile}{r1 r2:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)
  (ok:(Row.add (r1.times k1) (r2.times k2)).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok
theorem pay3{v:Profile}{r1 r2 r3:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)
  (ok:(Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok
theorem pay4{v:Profile}{r1 r2 r3 r4:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok
theorem pay5{v:Profile}{r1 r2 r3 r4 r5:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok
theorem pay6{v:Profile}{r1 r2 r3 r4 r5 r6:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)(h6:r6.Holds v)(k6:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok
theorem pay7{v:Profile}{r1 r2 r3 r4 r5 r6 r7:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)(h6:r6.Holds v)(k6:ℕ)(h7:r7.Holds v)(k7:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok
theorem pay8{v:Profile}{r1 r2 r3 r4 r5 r6 r7 r8:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)(h6:r6.Holds v)(k6:ℕ)(h7:r7.Holds v)(k7:ℕ)(h8:r8.Holds v)(k8:ℕ)
  (ok:(Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (r8.times k8)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.mul h8 k8)))) ok
end Quartz72.Pressure.Deck.Adjust.Round
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
theorem cover_ordinary{v:Profile}(hc:v.Condition)(hs:v.ordinary):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=ordinary_row v hs
 rcases miss45 hc h with p45 | p45 | p45
 · rcases miss12 hc h with p12 | p12 | p12
   · rcases miss15 hc h with p15 | p15 | p15
     · exact pay6 hc b.h5 2817454 b.h9 584672 t 3660935 b.h17 26642988 p12 30 p15 31
     · rcases miss8 hc h with p8 | p8 | p8
       · exact pay6 hc b.h5 3460582 t 4192334 b.h17 25154004 p12 25 p15 25686 p8 32
       · rcases miss0 hc h with p0 | p0 | p0
         · exact pay6 hc b.h5 345491110 t 418493768 b.h17 2510962610 p12 2609 p8 2228837 p0 3146
         · exact pay6 hc b.h5 360445116 t 465570310 b.h17 2793421858 p45 3429 p12 2918 p0 5546606
         · exact pay1 hc p0 1
       · exact pay2 hc p15 7 p8 9
     · exact pay1 hc p15 1
   · exact pay6 hc b.h0 338456169 b.h5 393157630 t 482177645 b.h17 2554609699 p45 4867 p12 31329387
   · exact pay1 hc p12 1
 · rcases miss16 hc h with p16 | p16 | p16
   · rcases miss12 hc h with p12 | p12 | p12
     · rcases miss3 hc h with p3 | p3 | p3
       · exact pay6 hc b.h5 346789501 t 422211853 b.h17 2533271117 p45 4605107 p12 2917 p3 2942
       · rcases miss29 hc h with p29 | p29 | p29
         · exact pay6 hc b.h5 417902518 t 387842321 b.h17 2327053928 p12 1865 p3 9643593 p29 3187
         · rcases miss4 hc h with p4 | p4 | p4
           · exact pay6 hc b.h5 326427177 t 416878566 b.h17 2501271396 p12 2922 p29 2903807 p4 2922
           · exact pay5 hc b.h5 547389636 t 383625521 b.h17 2301753125 p16 3438 p4 38565480
           · exact pay1 hc p4 1
         · exact pay2 hc p45 2 p29 39
       · exact pay1 hc p3 1
     · rcases miss18 hc h with p18 | p18 | p18
       · exact pay5 hc b.h5 345809353 t 398392455 b.h17 2390354731 p12 21785942 p18 4175
       · rcases miss46 hc h with p46 | p46 | p46
         · rcases miss29 hc h with p29 | p29 | p29
           · exact pay6 hc b.h5 3788906 t 3833788 b.h17 23002727 p18 128973 p46 14 p29 33
           · rcases miss6 hc h with p6 | p6 | p6
             · exact pay6 hc b.h5 297593044 t 416749539 b.h17 2500497234 p46 2784 p29 4723134 p6 2928
             · rcases miss4 hc h with p4 | p4 | p4
               · exact pay6 hc b.h5 421525863 t 403430956 b.h17 2420585733 p46 2687 p6 6311777 p4 2867
               · exact pay5 hc b.h5 547389636 t 383625521 b.h17 2301753125 p16 3438 p4 38565480
               · exact pay1 hc p4 1
             · exact pay1 hc p6 1
           · exact pay2 hc p45 2 p29 39
         · rcases miss4 hc h with p4 | p4 | p4
           · rcases miss30 hc h with p30 | p30 | p30
             · exact pay6 hc b.h5 329168327 t 417200913 b.h17 2503205477 p46 3566655 p4 3051 p30 2810
             · rcases miss6 hc h with p6 | p6 | p6
               · exact pay6 hc b.h5 240923368 t 418994448 b.h17 2513966687 p46 3127504 p30 22948615 p6 4067
               · exact pay5 hc b.h5 916213228 t 309952402 b.h17 1859714411 p4 2803 p6 36280724
               · exact pay1 hc p6 1
             · exact pay1 hc p30 1
           · exact pay5 hc b.h5 547389636 t 383625521 b.h17 2301753125 p16 3438 p4 38565480
           · exact pay1 hc p4 1
         · exact pay1 hc p46 1
       · exact pay1 hc p18 1
     · exact pay1 hc p12 1
   · rcases miss17 hc h with p17 | p17 | p17
     · exact pay6 hc b.h0 417737753 b.h5 1301437843 t 404144243 b.h17 2007127706 p16 76171251 p17 3737
     · exact pay6 hc b.h0 87772 b.h5 133904 b.h12 98 t 38960 b.h17 145991 p17 5822
     · exact pay1 hc p17 1
   · exact pay1 hc p16 1
 · exact pay1 hc p45 1
theorem cover_balanced{v:Profile}(hc:v.Condition)(hs:v.balanced):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=balanced_row v hs
 rcases miss12 hc h with p12 | p12 | p12
 · exact pay7 hc b.h0 9722366 b.h5 182479 b.h6 189781 b.h12 16751 t 12045755 b.h17 14369144 p12 8
 · exact pay7 hc b.h0 10912717 b.h5 132966 b.h6 2022984 b.h12 15038 t 12109412 b.h17 13306107 p12 66483
 · exact pay1 hc p12 1
theorem cover_cubic{v:Profile}(hc:v.Condition)(hs:v.cubic):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=cubic_row v hs
 rcases miss45 hc h with p45 | p45 | p45
 · rcases miss30 hc h with p30 | p30 | p30
   · rcases miss10 hc h with p10 | p10 | p10
     · rcases miss9 hc h with p9 | p9 | p9
       · rcases miss2 hc h with p2 | p2 | p2
         · rcases miss5 hc h with p5 | p5 | p5
           · exact pay5 hc b.h9 216549196 t 251475447 b.h17 2738295361 p9 1136 p5 3519
           · rcases miss13 hc h with p13 | p13 | p13
             · exact pay5 hc b.h9 218548031 t 248422290 b.h17 2742073408 p9 906 p13 3699
             · rcases miss19 hc h with p19 | p19 | p19
               · exact pay6 hc b.h9 206459137 t 252056724 b.h17 2659899994 p9 575 p13 950715 p19 3545
               · rcases miss31 hc h with p31 | p31 | p31
                 · exact pay6 hc b.h9 178048718 t 307842323 b.h17 2655759035 p9 649 p19 4327009 p31 3103
                 · rcases miss44 hc h with p44 | p44 | p44
                   · exact pay6 hc b.h9 193943997 t 271716967 b.h17 2638419844 p9 205 p31 1993545 p44 3694
                   · exact pay5 hc b.h9 130394273 t 397699908 b.h17 2633953811 p2 3088 p44 10628213
                   · exact pay2 hc p13 336 p44 2347
                 · exact pay2 hc p13 3481 p31 4612
               · exact pay2 hc p13 2473 p19 4713
             · exact pay1 hc p13 1
           · exact pay1 hc p5 1
         · rcases miss26 hc h with p26 | p26 | p26
           · exact pay6 hc b.h9 134129572 t 382950183 b.h17 2604837307 p9 181 p2 9358905 p26 3024
           · rcases miss41 hc h with p41 | p41 | p41
             · exact pay6 hc b.h9 128388001 t 397104775 b.h17 2615523113 p9 283 p26 7882619 p41 3056
             · rcases miss24 hc h with p24 | p24 | p24
               · rcases miss28 hc h with p28 | p28 | p28
                 · exact pay6 hc b.h9 134426187 t 383051995 b.h17 2607617477 p41 9737724 p24 203 p28 2954
                 · exact pay6 hc b.h9 115149483 t 454158071 b.h17 2737828145 p10 3531 p24 272 p28 9532199
                 · exact pay2 hc p26 2959 p28 4464
               · rcases miss28 hc h with p28 | p28 | p28
                 · exact pay6 hc b.h9 126349640 t 398281482 b.h17 2603923046 p41 9874487 p24 1088533 p28 3038
                 · exact pay6 hc b.h9 10374063838 t 47692250154 b.h17 273761511319 p10 366457 p24 145544358 p28 973104023
                 · exact pay3 hc p26 2947 p24 991 p28 4464
               · exact pay1 hc p24 1
             · exact pay2 hc p26 1245 p41 1492
           · exact pay1 hc p26 1
         · exact pay1 hc p2 1
       · rcases miss5 hc h with p5 | p5 | p5
         · exact pay6 hc b.h9 176917751 t 331452095 b.h17 2741150390 p30 215 p9 8821243 p5 3673
         · rcases miss31 hc h with p31 | p31 | p31
           · exact pay6 hc b.h9 14990794270 t 36226925953 b.h17 264834057970 p9 577181043 p5 474842672 p31 321528
           · rcases miss2 hc h with p2 | p2 | p2
             · rcases miss42 hc h with p42 | p42 | p42
               · exact pay6 hc b.h9 145586662 t 367252303 b.h17 2633702508 p9 4946037 p31 4896892 p42 3133
               · exact pay7 hc b.h9 123347937 t 413367908 b.h17 2640255124 p9 1244541 p31 616194 p2 3087 p42 8612606
               · exact pay3 hc p9 2062 p5 1048 p42 4713
             · rcases miss26 hc h with p26 | p26 | p26
               · exact pay6 hc b.h9 123072731 t 404074239 b.h17 2600878807 p9 856506 p2 10143265 p26 3042
               · rcases miss41 hc h with p41 | p41 | p41
                 · exact pay7 hc b.h9 110331312 t 431977083 b.h17 2610558824 p9 1373016 p31 250452 p26 8770673 p41 3088
                 · rcases miss28 hc h with p28 | p28 | p28
                   · exact pay6 hc b.h9 126512495 t 398014776 b.h17 2604159067 p9 741962 p41 10238804 p28 3038
                   · exact pay6 hc b.h9 103387913 t 477828305 b.h17 2738416528 p10 3667 p9 1014720 p28 10169584
                   · exact pay3 hc p9 2081 p26 962 p28 4678
                 · exact pay3 hc p9 2341 p5 547 p41 4795
               · exact pay3 hc p9 2341 p5 547 p26 4795
             · exact pay3 hc p9 2079 p5 976 p2 4833
           · exact pay3 hc p9 843 p5 3513 p31 4603
         · exact pay1 hc p5 1
       · exact pay3 hc t 3225 p30 1 p9 4792
     · rcases miss1 hc h with p1 | p1 | p1
       · rcases miss25 hc h with p25 | p25 | p25
         · exact pay5 hc b.h9 108267637 t 466920432 b.h17 2733822826 p10 15661065 p25 3489
         · rcases miss34 hc h with p34 | p34 | p34
           · exact pay6 hc b.h7 4017438 b.h9 83399700 t 518943321 b.h17 2755023196 p25 14516937 p34 3550
           · exact pay6 hc b.h7 12680144 b.h9 81623057 t 550701248 b.h17 2893829878 p1 3650 p34 14797470
           · exact pay1 hc p34 1
         · exact pay1 hc p25 1
       · rcases miss37 hc h with p37 | p37 | p37
         · rcases miss36 hc h with p36 | p36 | p36
           · exact pay5 hc b.h9 120031182 t 402736513 b.h17 2571195510 p1 15123773 p36 3223
           · exact pay6 hc b.h9 98150443 t 514137380 b.h17 2841753064 p45 3176 p37 517 p36 16443338
           · exact pay3 hc p10 878 p1 3273 p36 3937
         · exact pay6 hc b.h0 2950309 b.h9 80679818 t 567147952 b.h17 2911080043 p45 3833 p37 16149190
         · exact pay3 hc b.h5 44339 p10 5955 p37 3762
       · exact pay3 hc b.h5 6240 p10 2998 p1 4233
     · exact pay1 hc p10 1
   · rcases miss15 hc h with p15 | p15 | p15
     · rcases miss9 hc h with p9 | p9 | p9
       · rcases miss35 hc h with p35 | p35 | p35
         · rcases miss5 hc h with p5 | p5 | p5
           · exact pay5 hc b.h9 216549196 t 251475447 b.h17 2738295361 p9 1136 p5 3519
           · exact pay6 hc b.h9 21033402796 t 24895519459 b.h17 267849300202 p9 104647 p35 311257 p5 94415764
           · exact pay2 hc p30 27 p5 26
         · rcases miss2 hc h with p2 | p2 | p2
           · exact pay7 hc b.h9 134584744 t 393344332 b.h17 2650055282 p30 370832 p9 253 p35 8176198 p2 3079
           · rcases miss20 hc h with p20 | p20 | p20
             · rcases miss32 hc h with p32 | p32 | p32
               · exact pay6 hc b.h9 125707391 t 400293160 b.h17 2606831772 p2 8855969 p20 400 p32 2830
               · rcases miss26 hc h with p26 | p26 | p26
                 · exact pay6 hc b.h9 135814392 t 378521221 b.h17 2600600019 p20 194 p32 10335457 p26 2906
                 · exact pay6 hc b.h9 136304313 t 418364264 b.h17 2763891561 p15 3304 p20 539 p26 8992287
                 · exact pay2 hc p30 7458 p26 5323
               · exact pay2 hc p30 7058 p32 5365
             · rcases miss32 hc h with p32 | p32 | p32
               · exact pay6 hc b.h9 115816906 t 418966045 b.h17 2602399429 p2 8384556 p20 2281599 p32 3063
               · rcases miss26 hc h with p26 | p26 | p26
                 · exact pay6 hc b.h9 131158462 t 387249439 b.h17 2598265454 p20 1093827 p32 10128584 p26 3018
                 · exact pay6 hc b.h9 12503477908 t 44344903485 b.h17 277407437203 p15 367545 p20 306003305 p26 853625103
                 · exact pay2 hc p30 7458 p26 5323
               · exact pay2 hc p30 7058 p32 5365
             · exact pay2 hc p30 7219 p20 5409
           · exact pay2 hc p30 7058 p2 5365
         · exact pay2 hc p30 7173 p35 5452
       · rcases miss5 hc h with p5 | p5 | p5
         · exact pay6 hc b.h9 175924610 t 331565309 b.h17 2733658115 p30 1102765 p9 9127936 p5 3747
         · rcases miss43 hc h with p43 | p43 | p43
           · exact pay6 hc b.h9 170490818 t 332148088 b.h17 2692518898 p9 8800324 p5 1189133 p43 3491
           · rcases miss23 hc h with p23 | p23 | p23
             · exact pay6 hc b.h9 148517626 t 370655599 b.h17 2670763400 p9 5678569 p43 4721541 p23 3289
             · rcases miss2 hc h with p2 | p2 | p2
               · exact pay6 hc b.h9 119301627 t 421168043 b.h17 2639085187 p9 1355331 p23 9634782 p2 3096
               · rcases miss32 hc h with p32 | p32 | p32
                 · exact pay6 hc b.h9 114945539 t 421823028 b.h17 2606856423 p9 1185221 p2 9432941 p32 3071
                 · rcases miss26 hc h with p26 | p26 | p26
                   · exact pay6 hc b.h9 131151920 t 387788518 b.h17 2600369432 p9 552719 p32 10657612 p26 3021
                   · exact pay6 hc b.h9 122796509 t 449961699 b.h17 2782218868 p15 3694 p9 1638717 p26 9830497
                   · exact pay3 hc p30 2698 p5 853 p26 2534
                 · exact pay3 hc p30 4011 p5 2545 p32 4981
               · exact pay3 hc p30 4011 p5 2545 p2 4981
             · exact pay2 hc p30 2607 p23 1988
           · exact pay2 hc p30 8213 p43 6263
         · exact pay2 hc p30 27 p5 26
       · exact pay2 hc p30 10614 p9 5999
     · rcases miss21 hc h with p21 | p21 | p21
       · rcases miss20 hc h with p20 | p20 | p20
         · rcases miss41 hc h with p41 | p41 | p41
           · exact pay6 hc b.h9 120316652 t 430225524 b.h17 2683435310 p15 9687284 p20 539 p41 2869
           · rcases miss28 hc h with p28 | p28 | p28
             · exact pay6 hc b.h9 66444859 t 192657560 b.h17 1302189112 p20 129 p41 4912203 p28 1442
             · rcases miss33 hc h with p33 | p33 | p33
               · exact pay6 hc b.h9 127045618 t 397532100 b.h17 2606493348 p20 374 p28 9031425 p33 2840
               · exact pay7 hc b.h9 94530286 t 495687665 b.h17 2738992949 p30 220380 p21 3412 p20 166 p33 10160039
               · exact pay2 hc p15 6495 p33 5063
             · exact pay3 hc p30 905 p15 5668 p28 5144
           · exact pay3 hc p30 2109 p15 4601 p41 5233
         · rcases miss41 hc h with p41 | p41 | p41
           · exact pay6 hc b.h9 107998625 t 452012001 b.h17 2672037009 p15 9091544 p20 2984405 p41 3173
           · rcases miss28 hc h with p28 | p28 | p28
             · exact pay6 hc b.h9 126879620 t 396428294 b.h17 2600750134 p20 1436440 p41 9588899 p28 3032
             · rcases miss24 hc h with p24 | p24 | p24
               · rcases miss33 hc h with p33 | p33 | p33
                 · exact pay6 hc b.h9 129394655 t 393916808 b.h17 2610824476 p28 8937489 p24 292 p33 2942
                 · exact pay7 hc b.h9 95732714 t 494035734 b.h17 2742004647 p30 114985 p21 3457 p24 142 p33 10111418
                 · exact pay2 hc p15 6495 p33 5063
               · rcases miss39 hc h with p39 | p39 | p39
                 · exact pay7 hc b.h9 115359609 t 423721601 b.h17 2617763280 p30 866152 p28 8861543 p24 1090572 p39 3084
                 · exact pay5 hc b.h9 105614929 t 471554163 b.h17 2731136081 p21 3466 p39 11662541
                 · exact pay3 hc p30 1259 p15 5388 p39 5150
               · exact pay3 hc p30 6607 p15 2384 p24 5622
             · exact pay3 hc p30 905 p15 5668 p28 5144
           · exact pay3 hc p30 2109 p15 4601 p41 5233
         · exact pay3 hc p30 4928 p15 3039 p20 5531
       · rcases miss1 hc h with p1 | p1 | p1
         · rcases miss27 hc h with p27 | p27 | p27
           · exact pay6 hc b.h7 6666947 b.h9 78660319 t 527237236 b.h17 2758232336 p21 14347932 p27 3557
           · rcases miss40 hc h with p40 | p40 | p40
             · exact pay6 hc b.h7 7154410 b.h9 88149750 t 516219575 b.h17 2791539536 p27 14554909 p40 3567
             · exact pay6 hc b.h7 8851629 b.h9 88435166 t 538704355 b.h17 2888853637 p1 3640 p40 15039480
             · exact pay1 hc p40 1
           · exact pay1 hc p27 1
         · rcases miss37 hc h with p37 | p37 | p37
           · rcases miss36 hc h with p36 | p36 | p36
             · exact pay5 hc b.h9 120031182 t 402736513 b.h17 2571195510 p1 15123773 p36 3223
             · exact pay6 hc b.h9 98150443 t 514137380 b.h17 2841753064 p45 3176 p37 517 p36 16443338
             · exact pay5 hc b.h0 1736 b.h11 868 p21 1118 p1 3222 p36 3937
           · exact pay6 hc b.h0 2950309 b.h9 80679818 t 567147952 b.h17 2911080043 p45 3833 p37 16149190
           · exact pay4 hc b.h5 49875 b.h11 1247 p21 6234 p37 3741
         · exact pay6 hc b.h0 9147 b.h5 17362 b.h11 4574 p30 2128 p21 3718 p1 4650
       · exact pay1 hc p21 1
     · exact pay1 hc p15 1
   · exact pay1 hc p30 1
 · rcases miss16 hc h with p16 | p16 | p16
   · exact pay6 hc b.h0 104572578694 b.h9 7209181562 t 67296814021 b.h17 222288129885 p45 2708555824 p16 422825
   · rcases miss17 hc h with p17 | p17 | p17
     · exact pay6 hc b.h0 10453553 b.h9 903025 t 6670503 b.h17 23452664 p16 319205 p17 44
     · exact pay6 hc b.h0 150861 b.h9 8412 b.h12 118 t 65754 b.h17 179449 p17 2859
     · exact pay1 hc p17 1
   · exact pay1 hc p16 1
 · exact pay1 hc p45 1
theorem cover_second{v:Profile}(hc:v.Condition)(hs:v.second):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=second_row v hs
 rcases miss46 hc h with p46 | p46 | p46
 · rcases miss16 hc h with p16 | p16 | p16
   · rcases miss45 hc h with p45 | p45 | p45
     · exact pay8 hc b.h0 1204244814 b.h5 287542216 b.h7 589514758 b.h9 85832915 t 261235155 b.h17 2295903402 p46 292 p45 4123
     · exact pay8 hc b.h0 1297358399 b.h5 310637091 b.h7 639256373 b.h9 53684588 t 286948482 b.h17 2197681357 p16 4119 p45 1747830
     · exact pay1 hc p45 1
   · rcases miss17 hc h with p17 | p17 | p17
     · exact pay8 hc b.h0 1276673091 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 b.h17 2243111049 p16 2996197 p17 4228
     · rcases miss22 hc h with p22 | p22 | p22
       · exact pay7 hc b.h0 508407615 b.h5 1594757519 b.h9 241284401 t 89609655 b.h17 1780306215 p17 59535282 p22 3054
       · exact pay7 hc b.h0 105420 b.h5 61861 b.h9 27369 b.h12 107 t 15155 b.h17 174154 p22 6873
       · exact pay1 hc p22 1
     · exact pay1 hc p17 1
   · exact pay1 hc p16 1
 · rcases miss45 hc h with p45 | p45 | p45
   · exact pay8 hc b.h0 11140453 b.h5 2985792 b.h7 5104915 b.h9 1092480 t 2534153 b.h17 23050744 p46 63546 p45 43
   · rcases miss16 hc h with p16 | p16 | p16
     · exact pay8 hc b.h0 1297358399 b.h5 310637091 b.h7 639256373 b.h9 53684588 t 286948482 b.h17 2197681357 p45 1747830 p16 4119
     · rcases miss17 hc h with p17 | p17 | p17
       · exact pay8 hc b.h0 1276673091 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 b.h17 2243111049 p16 2996197 p17 4228
       · rcases miss22 hc h with p22 | p22 | p22
         · exact pay7 hc b.h0 508407615 b.h5 1594757519 b.h9 241284401 t 89609655 b.h17 1780306215 p17 59535282 p22 3054
         · exact pay7 hc b.h0 105420 b.h5 61861 b.h9 27369 b.h12 107 t 15155 b.h17 174154 p22 6873
         · exact pay1 hc p22 1
       · exact pay1 hc p17 1
     · exact pay1 hc p16 1
   · exact pay1 hc p45 1
 · exact pay1 hc p46 1
theorem cover_thirdBound{v:Profile}(hc:v.Condition)(hs:v.thirdBound):
  Covered v true:=by
 by_contra h
 have b:=base v hc
 have t:=thirdBound_row v hs
 rcases miss14 hc h with p14 | p14 | p14
 · exact pay7 hc b.h0 1094651760 b.h5 220326861 b.h9 363068514 b.h12 371961 t 269404292 b.h17 2348704939 p14 5288
 · rcases miss38 hc h with p38 | p38 | p38
   · rcases miss7 hc h with p7 | p7 | p7
     · exact pay7 hc b.h0 483504095 b.h5 314771673 b.h9 350086125 t 237823121 b.h17 2792831150 p38 5106 p7 1184
     · exact pay7 hc b.h5 533073776 b.h9 222156507 b.h12 625435 t 197122043 b.h17 2171496139 p38 1312 p7 42995510
     · exact pay1 hc p7 1
   · rcases miss7 hc h with p7 | p7 | p7
     · rcases miss11 hc h with p11 | p11 | p11
       · exact pay6 hc b.h5 307566803 b.h9 256759207 t 214971639 b.h17 2484016930 p38 8141419 p11 4580
       · exact pay6 hc b.h5 605916493 b.h9 183273564 t 200573992 b.h17 1867336500 p7 2953 p11 36744664
       · exact pay1 hc p11 1
     · exact pay7 hc b.h5 6569224 b.h6 636096 b.h9 1933379 b.h12 5541 t 1004956 b.h17 17476946 p7 597202
     · exact pay1 hc p7 1
   · exact pay1 hc p38 1
 · exact pay1 hc p14 1
end Quartz72.Pressure.Deck.Adjust.Round
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- QuartzQuartic -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem pick(hs:1000000000≤degreeOf 3 C₀.P):
  Round.Covered (C₀.facts R) false ∨
   C₀.Exceptional R∧Round.Covered (C₀.facts R) true:=by
 have hc:=C₀.condition R
 by_cases h₀:Ordinary C₀ R
 · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
 by_cases h₁:Balanced C₀
 · left
   apply Round.cover_balanced hc
   simpa only[facts,profile,Profile.balanced,Balanced] using h₁
 by_cases h₂:CubicBound C₀ R
 · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
 by_cases h₃:SecondBound C₀
 · left
   apply Round.cover_second hc
   simpa only[facts,profile,Profile.second,SecondBound] using h₃
 have ht:=((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
 right
 refine⟨⟨h₀,h₁,h₂,h₃⟩,Round.cover_thirdBound hc ?_⟩
 simpa only[facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved:Adjust.Approved h E:=by
 intro C hs R
 rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
 · exact⟨_,_,_,_,_,_,_,C.valid R hs (by simp[hb]) hp hr⟩
 · exact⟨_,_,_,_,_,_,_,C.valid R hs (fun _=>he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.wide_quartic(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤450000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=
 h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤30000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤392000*(p*b+30100):=
 (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
  (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz72
end
end
