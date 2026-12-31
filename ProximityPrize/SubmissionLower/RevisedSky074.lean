import ProximityPrize.SubmissionLower.RevisedSky070
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisForcedPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
section
def Sparse(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀i,4≤q i→(Γ.filter fun z=> ¬(A i).hit (f z) (label z)).card≤2*E
theorem discard(h:Sparse A f Γ q E):
  (bad₄ rack.μ A (bump q) f Γ).card≤3200*E:=by
 let R (z:K) (i:I):=5≤bump q i∧ ¬(A i).hit (f z) (label z)
 have hb (i:I):(Γ.filter fun z=>R z i).card ≤
   if 5≤bump q i then 2*E else 0:=by
  by_cases hi:5≤bump q i
  · have he:4≤q i:=by unfold bump at hi;omega
    simpa only[R,hi,true_and,ite_true] using h i he
  · simp[R,hi]
 have hc:(rack.μ+1)*(bad₄ rack.μ A (bump q) f Γ).card≤cnt (bump q) 5*(2*E):=
  charge_select Γ (bump q) R hb
 have hd:=hc.trans (Nat.mul_le_mul_right _ (cnt_le ..))
 simp only[rack,sites] at hd ⊢
 omega
theorem result_safe:(10000+89000*(rack.jet-1))*(rack.s+rack.w)+10000*3700 ≤
  10000*391970:=by decide
theorem price(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)
  (hf:Solves f Γ P)(hm:Sparse A f Γ q E)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (ha:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀))
  {D:ℕ}(hd:D≤500*E):
  D+Γ.card≤391972*E:=by
 let Δ:=Γ.filter fun z=> ¬rack.μ<lost₄ A (f z) (label z) (bump q)
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hs:(bad₄ rack.μ A (bump q) f Γ).card+Δ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have hm':=budget rack rack_safe rack_match rack_extra rack_fits hq hl
  (cnt_le ..) hE he (quartic_ht hu) ha hb
 have hδ:D+(bad₄ rack.μ A (bump q) f Γ).card≤3700*E:=
  (Nat.add_le_add hd (discard hm)).trans (by omega)
 rw[←hs,←add_assoc]
 have hr:=rate (R:=Δ.card) hE rack_safe.2.2.2.2.2.1 result_safe hδ
 refine hr ((hg.mono hΔ).reach hi hu hv hh (fun z hz=>hf z (hΔ hz)) he
  (p:=rack.plan (bump q)) ⟨rack_safe.1,rack_safe.2.2.1⟩ rack_safe.2.2.2.2.2.1 ?_ hm')
 intro z hz
 have hl':lost₄ A (f z) (label z) (bump q)≤rack.μ:=le_of_not_gt (mem_filter.mp hz).2
 have hc:=gain_floor (hg.hits z (hΔ hz)) hl' rack.B rack.w rack.m rack.u
 rw[bump_eq] at hc
 exact hc
end

/- QuartzAxisForcedLimit -/
section
def Frequent(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀Δ:Finset K,Δ⊆Γ→Γ.card≤Δ.card+500*E →
  ∃i,4≤q i∧2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card
theorem price_or_frequent(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)(hf:Solves f Γ P)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀)∧Frequent A f Γ q E:=by
 obtain⟨z,W,hz⟩:=hz
 have ha:=W.strong_index hh hg.injective hu hv.le hz
 by_cases hc:Γ.card≤391972*E
 · exact Or.inl hc
 refine Or.inr ⟨ha,?_⟩
 intro Δ hΔ hs
 by_contra! hm
 have hh':=price (hg.mono hΔ) hh hi hu hv he hE hq (fun z hz=>hf z (hΔ hz))
  hm hl hb ha (D:=Γ.card-Δ.card) (by omega)
 omega
theorem flow_limit{a b k x:ℕ}(hk:k≤b)(hb:b≤x)
  (ht:204990*1476+2052*min x 268700<a*1476+b*1452+k*1428)
  (hf:3*a+b+4*k≤4*d₀+5*x):
  32000<x:=by
 unfold d₀ at *
 omega
end
end Forced

/- QuartzAxisDifference -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem difference{u T:Polynomial L}{n:ℕ}
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.adjust u):
  T^n∣W.I₀*W.velocity-6*W.Q^4*sample u z (negBias P) -
   6*W.Q^4*sample u z P:=by
 have hq:T^n∣W.I₀-W.Q^2*(6*sample u z (slope P)):=by
  rw[W.moment_eq hu hv u,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
 have he:sample u z (negBias P)=u.derivative*sample u z (slope P)-sample u z P:=by
  rw[negBias,map_sub,map_mul,show sample u z vVar=_ from insert_V u u.derivative z]
 rw[he]
 have hvel:=dvd_mul_of_dvd_right (W.approximate_velocity hd) W.I₀
 have hm:=dvd_mul_of_dvd_right hq (W.Q^2*u.derivative)
 convert dvd_add hvel hm using 1
 ring
theorem residue{u T:Polynomial L}{n:ℕ}
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.adjust u):
  T^n∣W.flow-6*(W.R*W.Q)^4*sample u z P:=by
 have he:=W.residual hu hv ((bias_degree Dp P).trans
  ((degree0 _).trans hu)) (bias_low hv) u
 have h₁:=dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right
  ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _).trans he) 6
 have h₂:=dvd_mul_of_dvd_right (W.difference hu hv hd) (W.R^4)
 unfold flow
 convert dvd_add h₁ h₂ using 1
 ring
theorem lift_at{α:L}(hq:W.Q.eval α≠0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.adjust u:=by
 let T:=Polynomial.X-Polynomial.C α
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hh:IsCoprime (T^n) W.Q:=hc.pow_left
 obtain⟨a,b,hb⟩:=hh
 refine⟨-b*W.N,a*W.N,?_⟩
 unfold adjust
 linear_combination -W.N*hb
theorem lift_flow{α:L}(hq:W.Q.eval α≠0)(hu:jdeg P≤4)
  (hv:degreeOf 1 P≤1)(hf:W.flow=0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.adjust u ∧
   (Polynomial.X-Polynomial.C α)^n∣sample u z P:=by
 let T:=Polynomial.X-Polynomial.C α
 let D:=6*(W.R*W.Q)^4
 have hd:D≠0:=mul_ne_zero six_ne (pow_ne_zero _ (mul_ne_zero W.r_ne W.q_ne))
 let m:=Polynomial.rootMultiplicity α D
 obtain⟨u,hu'⟩:=W.lift_at hq (m+n+1)
 refine⟨u,(pow_dvd_pow _ (show n≤ m+n+1 by omega)).trans hu',?_⟩
 by_cases hz:sample u z P=0
 · rw[hz]
   exact dvd_zero _
 have hc:=W.residue hu hv hu'
 rw[hf,zero_sub,dvd_neg] at hc
 have h:=(Polynomial.le_rootMultiplicity_iff (mul_ne_zero hd hz)).mpr hc
 rw[Polynomial.rootMultiplicity_mul (mul_ne_zero hd hz)] at h
 exact(Polynomial.le_rootMultiplicity_iff hz).mp (Nat.le_of_add_le_add_left h)
end Root
end

/- QuartzAxisBlend -/
section
section
variable{R:Type} [CommRing R]
def blend(n q x₀ x₁ x₂ x₃ x₄:R):=
 (n-q)*(n-2*q)*(n-3*q)*(n-4*q)*x₀ -
 4*n*(n-2*q)*(n-3*q)*(n-4*q)*x₁ +
 6*n*(n-q)*(n-3*q)*(n-4*q)*x₂ -
 4*n*(n-q)*(n-2*q)*(n-4*q)*x₃ +
 n*(n-q)*(n-2*q)*(n-3*q)*x₄
theorem blend_mono(n q a:R){i:ℕ}(hi:i≤4):
  blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i) =
   24*a*n^i*q^(4-i):=by
 unfold blend
 interval_cases i<;>norm_num<;>ring
theorem blend_line(n q c b k:R):
  let f:=fun t=>(t-c)^3*(k-b*(t-c))
  blend n q (f 0) (f 1) (f 2) (f 3) (f 4) =
   24*(n-c*q)^3*(k*q-b*(n-c*q)):=by
 dsimp[blend]
 ring
theorem blend_map{S:Type} [CommRing S](φ:R →+* S)(n q x₀ x₁ x₂ x₃ x₄:R):
  φ (blend n q x₀ x₁ x₂ x₃ x₄)=blend (φ n) (φ q)
   (φ x₀) (φ x₁) (φ x₂) (φ x₃) (φ x₄):=by simp only[blend,map_sub,map_add,map_mul,map_ofNat]
end
theorem blend_term(n q r a:Polynomial L){i:ℕ}(hi:i≤4):
  24*(a*(r*n)^i*(r*q)^(4-i)) =
   r^4*blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i):=by
 rw[blend_mono n q a hi,mul_pow,mul_pow]
 have h:r^4=r^i*r^(4-i):=by rw[←pow_add,Nat.add_sub_of_le hi]
 rw[h]
 ring
end

/- QuartzAxisBlendErase -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem blend_erase{Q:Panel}(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0):
  24*sample 0 z (erase P Q)=W.R^4 *
   blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
    (insert 3 0 z Q) (insert 4 0 z Q):=by
 conv_rhs=>rw[Q.as_sum]
 unfold erase Map2.lift
 simp only[map_sum,blend,mul_sum,←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp hu _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 have hh:sample 0 z (stem P)=W.R*(-W.N):=by
  rw[stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 have he (u:Polynomial L):
   insert u 0 z (monomial d (Q.coeff d)) =
    (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3))*u^(d 0):=by
  rw[insert_monomial,hz,pow_zero]
  ring
 rw[erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.lead]
 simp only[he]
 have ht:sample 0 z (MvPolynomial.C (Q.coeff d))=_:=insert_C 0 (Polynomial.derivative 0) z (Q.coeff d)
 have hu':sample 0 z xVar=Polynomial.X:=insert_X ..
 have hv':sample 0 z zVar=Polynomial.C z:=insert_Z ..
 rw[ht,hu',hv']
 refine Eq.trans ?_ (blend_term (-W.N) W.Q W.R
  (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3)) hx)
 ring
def read(W:Root P z)(Q:Panel):=
 blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
  (insert 3 0 z Q) (insert 4 0 z Q)
theorem read_flow(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hf:W.flow=0):
  24*(W.I₀*W.velocity)=6*W.read (negBias P):=by
 have he:=W.blend_erase
  ((bias_degree (by decide:(0:Fin 4)≠1) P).trans ((degree0 _).trans hu)) (bias_low hv)
 change _=W.R^4*W.read _ at he
 apply mul_left_cancel₀ (pow_ne_zero 4 W.r_ne)
 unfold flow at hf
 linear_combination 24*hf+6*he
end Root
end
section
open Apex
namespace Flank
variable{P:Panel}{z:L}{A:Frame}

/- QuartzAxisFlank -/
section
structure Ready(P:Panel):Prop where
 jet:jdeg P≤4
 slope:degreeOf 1 P≤1
 visible:∃d∈P.support,d 2=0
 order:xVar^4∣scale P
theorem ready(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (ht:xVar^4∣A.shift P):Ready (A.move P):=by
 rw[A.shift_scale] at ht
 exact⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,A.boundary hi hv,ht⟩
def line(P:Panel):=face P 2 1 1
def top(P:Panel):=face P 4 0 0
def turn(P:Panel):=face P 3 1 1
theorem Ready.nonempty(h:Ready P):line P≠0∨top P≠0:=by
 obtain⟨d,hd,hx⟩:=h.visible
 have h₀:=jdeg_le.mp h.jet _ hd
 have h₁:=degreeOf_le_iff.mp h.slope _ hd
 have ht:=scale_bottom (n:=3) h.slope h.order hd
 have hv:d 1=0:=by
  by_contra! hn
  have he:d 1=1:=by omega
  have hb:d 0=3:=by omega
  exact face_ne hd (by rw[hb,he,hx];exact lead_face (i:=3) h.slope h.order)
 have hne:=face_ne hd
 rw[hv,hx] at hne
 rcases show d 0=3∨d 0=4 by omega with he|he
 · left
   rw[he,border_face (i:=2) (k:=0) h.slope h.order,neg_ne_zero] at hne
   exact hne
 · rw[he] at hne
   exact Or.inr hne
def lower(P:Panel)(z:L)(u:Polynomial L):=
 u^3*(Polynomial.C ((top P).eval z)*u-Polynomial.C ((line P).eval z))
def small(P:Panel)(z:L)(u:Polynomial L):=
 Polynomial.C ((face P 2 0 1).eval z)*u^2 +
 Polynomial.C ((face P 3 0 1).eval z)*u^3 +
 Polynomial.C ((face P 4 0 1).eval z)*u^4
def ramp(P:Panel)(z:L)(u:Polynomial L):=
 u^2*(Polynomial.C ((line P).eval z)+Polynomial.C ((turn P).eval z)*u)
theorem Ready.film_two(h:Ready P)(u v:Polynomial L)(z:L):
  insert u v z (film P 2) =
   lower P z u+Polynomial.X*(small P z u+ramp P z u*v):=by
 have h000:face P 0 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h001:face P 0 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h010:face P 0 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h011:face P 0 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h100:face P 1 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h101:face P 1 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h110:face P 1 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h111:face P 1 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h200:face P 2 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h210:face P 2 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h310:face P 3 1 0=0:=lead_face (i:=3) h.slope h.order
 have h41 (i:ℕ):face P 4 1 i=0:=by
  refine face_zero fun d hd h₀ h₁ _=> ?_
  have ht:=jdeg_le.mp h.jet d hd
  omega
 have h300:=border_face (i:=2) (k:=0) h.slope h.order
 rw[film_insert]
 simp only[sum_range_succ,range_zero,sum_empty,h000,h001,h010,h011,h100,h101,h110,h111,
  h200,h210,h310,h41,h300,Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,
  zero_mul,add_zero,zero_add,Polynomial.eval_neg,map_neg]
 unfold lower top small ramp line turn
 ring
theorem Ready.form(h:Ready P):
  ∃Q:Panel, ∀(u v:Polynomial L) (z:L),insert u v z P =
   lower P z u+Polynomial.X*(small P z u+ramp P z u*v) +
   Polynomial.X^2*insert u v z Q:=by
 obtain⟨Q,hQ⟩:=truncate h.jet h.slope 2
 refine⟨Q,fun u v z=> ?_⟩
 have he:=congrArg (insert u v z) hQ
 rw[map_sub,h.film_two,map_mul,map_pow,insert_X] at he
 rw[sub_eq_iff_eq_add'.mp he]
end

/- QuartzAxisFlankRead -/
section
open Germ Sheet
theorem Ready.value(h:Ready P)(u v:Polynomial L)(z:L):
  (insert u v z P).eval 0 =
   (u.eval 0)^3*((top P).eval z*u.eval 0-(line P).eval z):=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ]
 simp[lower]
theorem delta_zero(A:Frame)(u:Polynomial L)(z:L):
  (delta A u z).eval 0=u.eval A.α-A.c z:=by
 rw[delta,Polynomial.eval_sub,taylor_0,Polynomial.eval_C]
theorem value(h:Ready (A.move P))(u:Polynomial L)(z:L):
  (sample u z P).eval A.α =
   (u.eval A.α-A.c z)^3*((top (A.move P)).eval z*(u.eval A.α-A.c z) -
    (line (A.move P)).eval z):=by
 rw[←taylor_0,←moved,sample,h.value,delta_zero]
theorem neg_value(h:Ready (A.move P))(u z:L):
  (insert (Polynomial.C u) 0 z (negBias P)).eval A.α =
   (u-A.c z)^3*((line (A.move P)).eval z-(top (A.move P)).eval z*(u-A.c z)):=by
 have hv:=value h (Polynomial.C u) z
 rw[sample,Polynomial.derivative_C,Polynomial.eval_C] at hv
 rw[negBias,map_sub,map_mul,insert_V,zero_mul,zero_sub,Polynomial.eval_neg,hv]
 ring
theorem residual_root(h:Ready (A.move P)){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬A.hit u z):
  (top (A.move P)).eval z*(u.eval A.α-A.c z)=(line (A.move P)).eval z:=by
 have hh:=value h u z
 rw[hs,Polynomial.eval_zero,eq_comm] at hh
 exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm)))
theorem first_coefficient(h:Ready P)(u v:Polynomial L)(z:L):
  (insert u v z P).coeff 1 =
   (lower P z u).coeff 1+(small P z u).eval 0 +
    (u.eval 0)^2*((line P).eval z+(turn P).eval z*u.eval 0)*v.eval 0:=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_X_mul,
  Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
 simp[ramp,add_assoc]
end
end Flank
end

/- QuartzAxisFlankBias -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open Flank
theorem read_at{A:Frame}(h:Ready (A.move P)):
  (W.read (negBias P)).eval A.α =
   24*(-W.N.eval A.α-A.c z*W.Q.eval A.α)^3*
    ((Flank.line (A.move P)).eval z*W.Q.eval A.α -
    (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α)):=by
 change Polynomial.evalRingHom A.α _=_
 rw[read,blend_map]
 simp only[Polynomial.coe_evalRingHom,Polynomial.eval_neg]
 have ht (u:L):=neg_value h u z
 have h₀:=ht 0
 have h₁:=ht 1
 have h₂:=ht 2
 have h₃:=ht 3
 have h₄:=ht 4
 rw[map_zero] at h₀
 rw[map_one] at h₁
 rw[map_ofNat] at h₂ h₃ h₄
 rw[h₀,h₁,h₂,h₃,h₄]
 exact blend_line _ _ _ _ _
theorem at_flow{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0):
  W.Good A∨(Flank.line (A.move P)).eval z*W.Q.eval A.α =
   (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α):=by
 have h₀:W.I₀.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.vertical A hu hv ht)
 have he:=congrArg (Polynomial.eval A.α) (W.read_flow hu hv hf)
 have h₆:(6:L)≠0:=by
  change ((6:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have h₂₄:(24:L)≠0:=by
  change ((24:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,h₀,zero_mul,mul_zero,
  ←show Polynomial.C (6:L)=6 from map_ofNat _ _,Polynomial.eval_C,W.read_at h,eq_comm] at he
 by_cases hg:W.Good A
 · exact Or.inl hg
 have hn: -W.N.eval A.α-A.c z*W.Q.eval A.α≠0:=by
  unfold Good adjust at hg
  rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,mul_comm] at hg
  rw[←neg_add']
  exact neg_ne_zero.mpr hg
 exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h₆)).resolve_left
  (mul_ne_zero h₂₄ (pow_ne_zero _ hn))))
end Root
end
section
open Apex
namespace Flank
variable{P:Panel}{z:L}{A:Frame}

/- QuartzAxisFlankSlope -/
section
open Germ Sheet
theorem slope_as_sub(hv:degreeOf 1 P≤1)(u:Polynomial L)(z:L):
  sample u z (slope P)=insert u 1 z P-insert u 0 z P:=by
 rw[P.as_sum,slope,map_sum,map_sum,map_sum,map_sum,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hv d hd
 rw[pderiv_monomial,sample,insert_monomial,insert_monomial,insert_monomial]
 rcases show d 1=0∨d 1=1 by omega with he|he<;>simp[he]
theorem slope_derivative(h:Ready (A.move P))(u:Polynomial L)(z:L):
  (sample u z (slope P)).derivative.eval A.α =
   (u.eval A.α-A.c z)^2*((line (A.move P)).eval z +
    (turn (A.move P)).eval z*(u.eval A.α-A.c z)):=by
 rw[←taylor_0,Polynomial.taylor_derivative,←moved,←slope_move,Rigid.deriv₁,
  slope_as_sub h.slope,Polynomial.coeff_sub,first_coefficient h,first_coefficient h,
  Polynomial.eval_one,Polynomial.eval_zero,delta_zero]
 ring
theorem tip_as_sub(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (u:Polynomial L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 apply mul_left_cancel₀ Root.six_ne
 rw[W.line hu hv]
 unfold Root.adjust
 linear_combination -(W.cubic_eq hu hv (u+1))-(W.cubic_eq hu hv (u-1)) +
  2*(W.cubic_eq hu hv u)
theorem tip_derivative(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:Ready (A.move P))(u:Polynomial L):
  (sample u z (tip P)).derivative.eval A.α =
   2*(line (A.move P)).eval z+6*(turn (A.move P)).eval z*(u.eval A.α-A.c z):=by
 rw[tip_as_sub W hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
  Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
  slope_derivative h,slope_derivative h,slope_derivative h,
  Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one]
 ring
theorem overlap(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))
  {u:Polynomial L}(he:(W.adjust u).eval A.α=0):
  (line (A.move P)).eval z+3*(turn (A.move P)).eval z*(u.eval A.α-A.c z)=0:=by
 have hr:W.R.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
 have hh:=tip_derivative W hu hv h u
 rw[W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_mul,hr,he,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ Rigid.double_nz
 linear_combination -hh
end

/- QuartzAxisFlankMiss -/
section
theorem miss_contact(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hs:sample u z P=0)(hm:¬ A.hit u z)
  (hn:(line (A.move P)).eval z≠0):
  (W.adjust u).eval A.α=0∧W.Q.eval A.α≠0:=by
 have hl:=residual_root h hs hm
 have hne:=left_ne_zero_of_mul (hl.trans_ne hn)
 rcases W.at_flow hu hv ht h hf with he|he
 · have hh:=overlap W hu hv ht h (u:=Polynomial.C (A.c z)) he
   rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at hh
   exact(hn hh).elim
 have ha:(W.adjust u).eval A.α=0:=by
  apply mul_left_cancel₀ hne
  rw[Root.adjust,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination he+W.Q.eval A.α*hl
 refine⟨ha,?_⟩
 intro hz
 rw[Root.adjust,Polynomial.eval_add,Polynomial.eval_mul,hz,zero_mul,add_zero] at ha
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive
  (Polynomial.dvd_iff_isRoot.mpr hz) (Polynomial.dvd_iff_isRoot.mpr ha))
end
section
variable{u v d:Polynomial L}{n:ℕ}

/- QuartzAxisFlankDiff -/
section
theorem sub_product{a b c e:Polynomial L}(h₁:d∣a-b)(h₂:d∣c-e):
  d∣a*c-b*e:=by
 rw[show a*c-b*e=(a-b)*c+b*(c-e) by ring]
 exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem sample_congr(hu:d∣u-v)(hv:d∣u.derivative-v.derivative)
  (Q:Panel)(z:L):
  d∣sample u z Q-sample v z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[sample,sample,insert_C,insert_C,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply sub_product hP
  fin_cases i
  · change d∣sample u z uVar-sample v z uVar
    rw[sample,sample,insert_U,insert_U]
    exact hu
  · change d∣sample u z vVar-sample v z vVar
    rw[sample,sample,insert_V,insert_V]
    exact hv
  · change d∣sample u z xVar-sample v z xVar
    rw[sample,sample,insert_X,insert_X,sub_self]
    exact dvd_zero _
  · change d∣sample u z zVar-sample v z zVar
    rw[sample,sample,insert_Z,insert_Z,sub_self]
    exact dvd_zero _
theorem small_congr(hu:d∣u-v)(P:Panel)(z:L):
  d∣small P z u-small P z v:=by
 unfold small
 rw[add_sub_add_comm,add_sub_add_comm]
 have hp (a:Polynomial L) (i:ℕ):d∣a*u^i-a*v^i:=by
  rw[←mul_sub]
  exact dvd_mul_of_dvd_right (hu.trans (sub_dvd_pow_sub_pow ..)) _
 exact dvd_add (dvd_add (hp ..) (hp ..)) (hp ..)
theorem ramp_congr(hu:d∣u-v)(P:Panel)(z:L):
  d∣ramp P z u-ramp P z v:=by
 unfold ramp
 apply sub_product (hu.trans (sub_dvd_pow_sub_pow ..))
 rw[add_sub_add_left_eq_sub,←mul_sub]
 exact dvd_mul_of_dvd_right hu _
def difference(P:Panel)(z:L)(u v:Polynomial L):=
 u^3*Polynomial.C ((top P).eval z) +
  (u^2+u*v+v^2)*(Polynomial.C ((top P).eval z)*v-Polynomial.C ((line P).eval z))
theorem lower_diff(P:Panel)(z:L)(u v:Polynomial L):
  lower P z u-lower P z v=(u-v)*difference P z u v:=by
 unfold lower difference
 ring
def leading(n:ℕ)(d:Polynomial L):=
 Polynomial.C ((n:L)+1)*d+Polynomial.X*d.derivative
theorem derivative_diff(hu:u-v=Polynomial.X^(n+1)*d):
  u.derivative-v.derivative=Polynomial.X^n*leading n d:=by
 rw[←Polynomial.derivative_sub,hu,Polynomial.derivative_mul,
  Polynomial.derivative_pow_succ,Polynomial.derivative_X,pow_succ]
 unfold leading
 ring
end

/- QuartzAxisFlankOrder -/
section
theorem principal(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P):
  Polynomial.X∣d*difference P z u v+ramp P z u*leading n d:=by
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
 have h₃:=dvd_sub (dvd_sub (dvd_sub hs ht) h₁) h₂
 have he:(sample u z P-sample v z P -
   Polynomial.X*((small P z u-small P z v)+(ramp P z u-ramp P z v)*v.derivative)) -
   Polynomial.X^2*(sample u z Q-sample v z Q) =
   Polynomial.X^(n+1)*(d*difference P z u v+ramp P z u*leading n d):=by
  simp only[sample]
  rw[hQ u u.derivative,hQ v v.derivative]
  rw[pow_succ]
  linear_combination lower_diff P z u v+difference P z u v*hu +
   Polynomial.X*ramp P z u*hh
 rw[he,pow_succ _ (n+1)] at h₃
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h₃
end

/- QuartzAxisFlankSolve -/
section
theorem obstruction(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z):
  u.eval 0*(top P).eval z+((line P).eval z+(turn P).eval z*u.eval 0)*
   ((n:L)+1)=0:=by
 have he:u.eval 0=v.eval 0:=by
  have ht:=congrArg (Polynomial.eval 0) hu
  apply sub_eq_zero.mp
  simpa using ht
 have hh:=Polynomial.X_dvd_iff.mp (principal h hu hs ht)
 rw[Polynomial.coeff_zero_eq_eval_zero] at hh
 simp only[difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,←he,
  hl,sub_self,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hy))
 linear_combination hh
theorem conflict(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z)
  (ha:(line P).eval z+3*(turn P).eval z*u.eval 0=0)
  (hn:(line P).eval z≠0)(hp:2*n+5<K1.p):False:=by
 have he:=obstruction h hu hs ht hy hd hl
 have hc:((2*n+5:ℕ):L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hp
 apply mul_ne_zero hc hn
 push_cast
 linear_combination 3*he-3*hl-((n:L)+1)*ha
end
end
end Flank
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open Flank Germ Sheet

/- QuartzAxisOrderCompare -/
section
theorem strict_degree{u:Polynomial L}(hu:u.natDegree≤d₀)
  (hn:W.adjust u≠0)(α:L):
  Polynomial.rootMultiplicity α (W.adjust u)≤d₀+(ht P-4*d₀):=by
 have hh:=Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ α) hn
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hh
 have hq:=W.degQ
 have hd:=W.degN
 exact hh.trans (Polynomial.natDegree_add_le_of_degree_le (by omega)
  (Polynomial.natDegree_mul_le.trans (by omega)))
theorem translate{u:Polynomial L}{α:L}{n:ℕ}
  (hd:(Polynomial.X-Polynomial.C α)^n∣u):
  Polynomial.X^n∣Polynomial.taylor α u:=by
 obtain⟨v,rfl⟩:=hd
 rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
 exact dvd_mul_right ..
theorem compare{A:Frame}{u v:Polynomial L}{n:ℕ}
  (hq:W.Q.eval A.α≠0)(hn:W.adjust u≠0)
  (hh:Polynomial.rootMultiplicity A.α (W.adjust u)=n)
  (hv:(Polynomial.X-Polynomial.C A.α)^(n+1)∣W.adjust v):
  ∃d:Polynomial L,delta A u z-delta A v z=Polynomial.X^n*d∧d.eval 0≠0:=by
 let T:=Polynomial.X-Polynomial.C A.α
 have hu:T^n∣W.adjust u:=(Polynomial.le_rootMultiplicity_iff hn).mp hh.ge
 have hm:W.adjust u-W.adjust v=W.Q*(u-v):=by
  unfold adjust
  ring
 have he:delta A u z-delta A v z=Polynomial.taylor A.α (u-v):=by
  rw[delta,delta,sub_sub_sub_cancel_right,map_sub]
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hd:=dvd_sub hu ((pow_dvd_pow _ (Nat.le_succ _)).trans hv)
 rw[hm] at hd
 obtain⟨d,hd⟩:=translate (hc.pow_left.dvd_of_dvd_mul_left hd)
 refine⟨d,he.trans hd,?_⟩
 intro hz
 have hj:Polynomial.X∣d:=Polynomial.X_dvd_iff.mpr
  (by rw[Polynomial.coeff_zero_eq_eval_zero];exact hz)
 have h₁:T^(n+1)∣u-v:=by
  apply remove_taylor
  rw[hd,pow_succ]
  exact mul_dvd_mul dvd_rfl hj
 have h₂:T^(n+1)∣W.adjust u:=by
  apply(dvd_sub_left hv).mp
  rw[hm]
  exact dvd_mul_of_dvd_right h₁ _
 have h₃:=(Polynomial.le_rootMultiplicity_iff hn).mpr h₂
 omega
end

/- QuartzAxisUnique -/
section
theorem unique{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(Flank.line (A.move P)).eval z≠0):
  W.adjust u=0:=by
 obtain⟨hc,hq⟩:=miss_contact W hu hv ht h hf hs hm hn
 have ha:=overlap W hu hv ht h hc
 have hl:=residual_root h hs hm
 by_contra he
 have hh:1≤Polynomial.rootMultiplicity A.α (W.adjust u):=by
  rw[Polynomial.le_rootMultiplicity_iff he,pow_one]
  exact Polynomial.dvd_iff_isRoot.mpr hc
 obtain⟨n,hn'⟩:∃n,Polynomial.rootMultiplicity A.α (W.adjust u)=n+1:=
  ⟨Polynomial.rootMultiplicity A.α (W.adjust u)-1,by omega⟩
 obtain⟨v,hv',ht'⟩:=W.lift_flow hq hu hv hf (n+1+1)
 obtain⟨d,hδ,hd'⟩:=W.compare (A:=A) hq he hn' hv'
 refine conflict h hδ ?_ ?_ ?_ hd' ?_ ?_ hn ?_
 · rw[moved,hs,map_zero]
   exact dvd_zero _
 · rw[moved]
   exact translate ht'
 · rw[delta_zero]
   exact sub_ne_zero.mpr hm
 · rw[delta_zero]
   exact hl
 · rw[delta_zero]
   exact ha
 · have hn'':=W.strict_degree hd he A.α
   change _<2130706433
   unfold d₀ at *
   omega
theorem same{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)(ht:xVar^4∣A.shift P)
  (h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(Flank.line (A.move P)).eval z≠0):
  sample u z (tip P)=0:=by
 rw[W.line hu hv,W.unique hu hv hx ht h hf hd hs hm hn,mul_zero]
end
end Root
namespace Forced
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}

/- QuartzAxisFrequent -/
section
theorem large(hg:GridData A f Γ)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+500*E ∧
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
 refine⟨Δ,filter_subset ..,by omega,?_⟩
 intro z hz
 have ha:=(mem_filter.mp hz).2
 change sample (f z) (label z) (crown P*tip P)≠0 at ha
 rw[map_mul,sample_fixed (crown_fixed hu) (f z) 0] at ha
 exact⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
open Flank
theorem line_at{Δ:Finset K}(P:Panel)(hu:jdeg P≤4)
  (he:degreeOf 3 P+4≤E)(hf:Solves f Δ P)
  (i:I)(h:Ready ((A i).move P))
  (hh:2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card):
  ∃z∈Δ, ¬(A i).hit (f z) (label z) ∧
   (Flank.line ((A i).move P)).eval (label z)≠0:=by
 by_contra! hn
 have hd:=((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 have hl (Q:Polynomial L) (hne:Q≠0) (hq:Q.natDegree≤degreeOf 3 ((A i).move P))
   (hz:∀z∈Δ, ¬(A i).hit (f z) (label z)→Q.eval (label z)=0):False:=by
  refine hh.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hne
   label.injective.injOn ?_).trans (hq.trans (hd.trans (by omega))))
  intro z hz'
  obtain⟨h₀,h₁⟩:=mem_filter.mp hz'
  exact hz z h₀ h₁
 rcases h.nonempty with hc|hc
 · exact hl _ hc (Apex.face_degree ..) hn
 refine hl _ hc (Apex.face_degree ..) ?_
 intro z hz hm
 have hh:=residual_root h (hf z hz) hm
 rw[hn z hz hm] at hh
 exact(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hm)
end

/- QuartzAxisActive -/
section
theorem active(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:Solves f Γ P)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204990*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hx:cnt q 4≤Pressure.ht P-4*d₀)(hm:Frequent A f Γ q E):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),
   W.I₀≠0∧W.flow≠0∧sample (f z) (label z) (tip P)≠0:=by
 obtain⟨Δ,hΔ,hsize,hlarge⟩:=large hg hu.le hv.le hb (show degreeOf 3 P≤E by omega) hE
 obtain⟨i,h₄,hm⟩:=hm Δ hΔ hsize
 have hlim:Pressure.ht P-4*d₀≤305835:=by
  have ht₁:=cnt_le q 3
  have ht₂:=cnt_le q 4
  have ht₃:=cnt_le q 5
  unfold sites d₀ at *
  omega
 have hd:=(pow_dvd_pow _ h₄).trans (hh.vanish i)
 have hr:=Flank.ready hi hu.le hv hd
 obtain⟨z,hz,hmiss,hline⟩:=line_at P hu.le he (fun z hz=>hf z (hΔ hz)) i hr hm
 obtain⟨hcrown,htip⟩:=hlarge z hz
 obtain⟨W⟩:=obtain_root hcrown
 have hflow:W.flow≠0:=fun h0=>htip (W.same hu.le hv.le hlim hd hr h0
  (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
 refine⟨z,hΔ hz,W,?_,hflow,htip⟩
 intro h0
 have hn:sample 0 (label z) (erase P (negBias P))≠0:=by
  intro hn
  exact hflow (by rw[Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
theorem pressure(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:Solves f Γ P)
  (hq:∀i,q i≤5)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204990*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hl:5903≤cnt q 4)(hx:cnt q 4≤Pressure.ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(Pressure.ht P-4*d₀) ∧
   3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(Pressure.ht P-4*d₀) ∧
   32000<Pressure.ht P-4*d₀∧Frequent A f Γ q E:=by
 rcases price_or_frequent hg hh hi hu hv (show degreeOf 3 P≤E by omega) hE hq hf hl hx hz
  with hp|⟨ha,hm⟩
 · exact Or.inl hp
 obtain⟨z,hz,W,hW,hf',_⟩:=active hg hh hi hu hv hb he hE hf ht hc hx hm
 have hs:=W.flow_index hh hg.injective hu hv.le hf'
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact Or.inr ⟨ha,hs,flow_limit hk hx hc hs,hm⟩
end
end Forced
end Axis
section
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a:ℕ}

/- QuartzCongruence -/
section
def mask(f:ℕ→ Panel):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (fun d=>f (d 0)*monomial d 1)
theorem mask_one(f:ℕ→ Panel)(d:Exp):
  mask f (monomial d 1)=f (d 0)*monomial d 1:=by
 simpa only[mask,coe_basisMonomials] using
  (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
   (fun d=>f (d 0)*monomial d 1) d
theorem mask_mono(f:ℕ→ Panel)(d:Exp)(a:L):
  mask f (monomial d a)=f (d 0)*monomial d a:=by
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,mask_one,mul_smul_comm]
theorem mask_sum(f:ℕ→ Panel)(P:Panel):
  mask f P= ∑d∈P.support,f (d 0)*monomial d (P.coeff d):=by
 conv_lhs=>rw[P.as_sum,map_sum]
 exact sum_congr rfl fun d _=>mask_mono ..
theorem mask_mul_mono(f:ℕ→ Panel)(hd:d 0=0)(a:L)(P:Panel):
  mask f (monomial d a*P)=monomial d a*mask f P:=by
 rw[P.as_sum,mul_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[monomial_mul_monomial,mask_mono,mask_mono,Finsupp.add_apply,hd,zero_add,mul_left_comm,monomial_mul_monomial]
theorem mask_mul(f:ℕ→ Panel)(h:degreeOf 0 G=0)(P:Panel):
  mask f (G*P)=G*mask f P:=by
 rw[G.as_sum,sum_mul,map_sum,sum_mul]
 exact sum_congr rfl fun d hd=>mask_mul_mono f
  (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)) _ _
def changeU(U:Panel):Panel →ₐ[L] Panel:=bind₁ ![U,vVar,xVar,zVar]
theorem change_mono(U:Panel)(d:Exp)(a:L):
  changeU U (monomial d a)=MvPolynomial.C a *
   (U^(d 0)*vVar^(d 1)*xVar^(d 2)*zVar^(d 3)):=by
 exact subst_monomial ![U,vVar,xVar,zVar] d a
theorem change_fixed(U:Panel)(h:degreeOf 0 P=0):changeU U P=P:=by
 rw[P.as_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)
 rw[change_mono,monomial4,h₀]
 ring
theorem change_back(h:degreeOf 0 R=0)(P:Panel):
  changeU (uVar-R) (changeU (uVar+R) P)=P:=by
 have hu:changeU (uVar-R) uVar=uVar-R:=bind₁_X_right ..
 have hv:changeU (uVar-R) vVar=vVar:=bind₁_X_right ..
 have hx:changeU (uVar-R) xVar=xVar:=bind₁_X_right ..
 have hz:changeU (uVar-R) zVar=zVar:=bind₁_X_right ..
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[change_mono,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  map_add,change_fixed _ h,hu,hv,hx,hz,sub_add_cancel,monomial4]
 have hc:changeU (uVar-R) (MvPolynomial.C (P.coeff d)) =
    MvPolynomial.C (P.coeff d):=bind₁_C_right ..
 rw[hc]
end

/- QuartzCongruencePad -/
section
def pad(F:Panel)(k:ℕ):=mask (fun i=>F^(k-i))
def inflate(F:Panel):=changeU (F*uVar)
theorem inflate_mono(F:Panel)(d:Exp)(a:L):
  inflate F (monomial d a)=F^(d 0)*monomial d a:=by
 rw[inflate,change_mono,monomial4,mul_pow]
 ring
theorem pad_mono(F:Panel)(k:ℕ)(d:Exp)(a:L):
  pad F k (monomial d a)=F^(k-d 0)*monomial d a:=mask_mono ..
theorem degree_free(h:degreeOf 0 F=0)(n:ℕ):degreeOf 0 (F^n)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by rw[h,mul_zero]))
theorem inflate_pad(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  inflate F (pad F k P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[pad_mono,map_mul,inflate_mono,←mul_assoc,inflate,change_fixed _ (degree_free h _),
  ←pow_add,Nat.sub_add_cancel ha]
theorem pad_inflate(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  pad F k (inflate F P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[inflate_mono,pad,mask_mul _ (degree_free h _),mask_mono,
  ←mul_assoc,←pow_add,Nat.add_sub_of_le ha]
theorem inflate_ne(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0):
  inflate F P≠0:=by
 intro he
 have hh:=pad_inflate h (P:=P) le_rfl
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem pad_ne(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0)
  (hk:degreeOf 0 P≤k):pad F k P≠0:=by
 intro he
 have hh:=inflate_pad h hk
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem monomial_degree(i:Fin 4)(d:Exp)(a:L):degreeOf i (monomial d a)≤d i:=by
 refine degreeOf_le_iff.mpr fun e he=> ?_
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton.mp he]
theorem degree_pad(h:degreeOf i F=0)(P:Panel)(k:ℕ):
  degreeOf i (pad F k P)≤degreeOf i P:=by
 rw[pad,mask_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
  (monomial_degree ..) |>.trans ?_)
 rw[h,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support i hd
theorem degree_change(hr:degreeOf i R=0)(P:Panel):
  degreeOf i (changeU (uVar+R) P)≤degreeOf i P:=by
 rw[←weightedTotalDegree_piSingle,←weightedTotalDegree_piSingle]
 apply wt_subst
 intro d hd
 have hu:weightedTotalDegree (Pi.single i 1) (uVar+R) ≤
   (Pi.single i 1:Fin 4→ℕ) 0:=by
  refine(wt_add ..).trans ?_
  rw[weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,hr,max_eq_left (Nat.zero_le _),
   ←weightedTotalDegree_piSingle,wt_var]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
 rw[←exp_weight]
 exact Finset.le_sup hd
end

/- QuartzCongruenceCatch -/
section
def transform(B R:Panel)(k:ℕ):Panel →ₗ[L] Panel:=
 (changeU (uVar+R)).toLinearMap.comp (pad B k)
theorem degree_transform(hb:degreeOf i B=0)(hr:degreeOf i R=0)
  (k:ℕ)(P:Panel):degreeOf i (transform B R k P)≤degreeOf i P:=
 (degree_change hr _).trans (degree_pad hb P k)
theorem catch_common{J:Panel}(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)
  (hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hj:J∣F^n)
  (hd:J∣inflate F (transform B R k P)):
  J∣F^k:=by
 have hj':degreeOf 0 J=0:=Nat.eq_zero_of_le_zero ((deg_dvd 0 hj
  (pow_ne_zero n hf)).trans (degree_free h₀ n).le)
 have hh:J∣F^k*transform B R k P:=by
  rw[←pad_inflate h₀ ((degree_transform hb hr k P).trans hu)]
  obtain⟨Q,hQ⟩:=hd
  rw[hQ,pad,mask_mul _ hj']
  exact dvd_mul_right ..
 have ht:=map_dvd (changeU (uVar-R)) hh
 change changeU (uVar-R) J∣changeU (uVar-R)
  (F^k*changeU (uVar+R) (pad B k P)) at ht
 rw[change_fixed _ hj',map_mul,map_pow,change_fixed _ h₀,change_back hr] at ht
 have ha:=map_dvd (inflate B) ht
 rw[map_mul,map_pow,inflate_pad hb hu] at ha
 unfold inflate at ha
 rw[change_fixed _ hj',change_fixed _ h₀] at ha
 have he:IsRelPrime (F^n) (B^k*P):=(hc.pow_right.mul_right hp).pow_left
 exact(he.of_dvd_left hj).dvd_of_dvd_mul_right ha
theorem catch_product(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)(hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hk:k≤n)
  (hd:F^n∣inflate F (transform B R k P*Q)):
  F^(n-k)∣inflate F Q:=by
 rw[map_mul] at hd
 obtain⟨J,M,hj,hm,he⟩:=exists_dvd_and_dvd_of_dvd_mul hd
 have hh:J∣F^n:=by rw[he];exact dvd_mul_right ..
 have hd':=mul_dvd_mul (catch_common hf h₀ hb hr hu hc hp hh hj) hm
 apply(mul_dvd_mul_iff_left (pow_ne_zero k hf)).mp
 rw[←pow_add,Nat.add_sub_of_le hk,he]
 exact hd'
theorem prime_slope(hi:Irreducible P)(hv:degreeOf 1 P=1)
  (hf:F≠0)(hl:degreeOf 1 F=0):IsRelPrime F P:=by
 apply IsRelPrime.symm
 apply hi.isRelPrime_iff_not_dvd.mpr
 intro hd
 have hdeg:=deg_dvd 1 hd hf
 omega
end
end Congruence
end
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
section
abbrev Index(u w S:ℕ) (f:ℕ→ℕ):=
 (i:Fin u)×Fin w×Fin (f i)×Fin S
def expo(j:Index u w S f):Exp:=vector j.1 j.2.1 j.2.2.1 j.2.2.2
theorem expo_inj:Function.Injective (expo (u:=u) (w:=w) (S:=S) (f:=f)):=by
 rintro ⟨i,j,x,z⟩ ⟨i',j',x',z'⟩ he
 have hi:i=i':=Fin.ext (DFunLike.congr_fun he 0)
 subst i'
 have hj:j=j':=Fin.ext (DFunLike.congr_fun he 1)
 have hx:x=x':=Fin.ext (DFunLike.congr_fun he 2)
 have hz:z=z':=Fin.ext (DFunLike.congr_fun he 3)
 rw[hj,hx,hz]
def shelf(u w S:ℕ)(f:ℕ→ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (expo:Index u w S f→Exp))
def shelfBasis(u w S:ℕ)(f:ℕ→ℕ):Basis (Index u w S f) L (shelf u w S f):=
 (basisRestrictSupport L (Set.range (expo:Index u w S f→Exp))).reindex
  (Equiv.ofInjective _ expo_inj).symm
instance (u w S:ℕ) (f:ℕ→ℕ):Module.Finite L (shelf u w S f):=
 .of_basis (shelfBasis ..)
theorem shelf_rank(u w S:ℕ)(f:ℕ→ℕ):
  finrank L (shelf u w S f)=w*S*∑i∈range u,f i:=by
 rw[finrank_eq_card_basis (shelfBasis u w S f)]
 simp only[Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[←Fin.sum_univ_eq_sum_range,mul_sum]
 exact sum_congr rfl fun _ _=>by ring
theorem shelf_mem:P∈shelf u w S f↔
  ∀d∈P.support,d 0<u∧d 1<w∧d 2<f (d 0)∧d 3<S:=by
 rw[shelf,mem_restrictSupport_iff]
 constructor
 · intro h d hd
   obtain⟨j,rfl⟩:=h hd
   exact⟨j.1.isLt,j.2.1.isLt,j.2.2.1.isLt,j.2.2.2.isLt⟩
 · intro h d hd
   obtain⟨hu,hw,hf,hs⟩:=h d hd
   refine⟨⟨⟨d 0,hu⟩,⟨d 1,hw⟩,⟨d 2,hf⟩,⟨d 3,hs⟩⟩,?_⟩
   exact(vector_repr d).symm
abbrev plane(u w S l:ℕ):=shelf u w S (fun _=>l)
abbrev cone(u w S a:ℕ):=shelf u w S (fun i=>a*(u-i))
abbrev reverse(u w S l a:ℕ):=shelf u w S (fun i=>l-a*(u-i))
def tri(u:ℕ):= ∑i∈range u,(u-i)
theorem plane_rank(u w S l:ℕ):finrank L (plane u w S l)=w*S*(u*l):=by
 rw[plane,shelf_rank,sum_const,smul_eq_mul,card_range]
theorem cone_rank(u w S a:ℕ):finrank L (cone u w S a)=w*S*(a*tri u):=by
 rw[cone,shelf_rank,tri,←mul_sum]
theorem reverse_rank(u w S l a:ℕ)(hl:a*u≤l):
  finrank L (reverse u w S l a)+w*S*(a*tri u)=w*S*(u*l):=by
 rw[reverse,shelf_rank,←Nat.left_distrib,tri,mul_sum,←sum_add_distrib]
 have he:(∑i∈range u,(l-a*(u-i)+a*(u-i)))=u*l:=by
  rw[sum_congr rfl (g:=fun _=>l) (fun i _=>
   Nat.sub_add_cancel ((Nat.mul_le_mul_left a (Nat.sub_le _ i)).trans hl)),
   sum_const,smul_eq_mul,card_range]
 rw[he]
end

/- QuartzCongruenceCone -/
section
theorem degree_lt(hn:P≠0)(h:∀d∈P.support,d i<k):
  degreeOf i P<k:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(degreeOf_lt_iff (Nat.zero_lt_of_lt (h d hd))).mpr h
theorem degree_power(hf:F≠0)(n:ℕ):
  degreeOf i (F^n)=degreeOf i F*n:=by
 induction n with
 | zero=>rw[pow_zero,degreeOf_one,mul_zero]
 | succ n ih=>
  rw[pow_succ,degreeOf_mul_eq (pow_ne_zero _ hf) hf,ih,Nat.mul_succ]
theorem cone_caps(hp:P∈cone u w S a)(hn:P≠0):
  degreeOf 0 P<u∧degreeOf 1 P<w∧degreeOf 2 P<a*u∧degreeOf 3 P<S:=by
 have h:=shelf_mem.mp hp
 refine⟨degree_lt hn (fun d hd=>(h d hd).1),degree_lt hn (fun d hd=>(h d hd).2.1),
  degree_lt hn ?_,degree_lt hn (fun d hd=>(h d hd).2.2.2)⟩
 exact fun d hd=>(h d hd).2.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
theorem mono_cap(d:Exp)(a:L)(F:Panel)(n:ℕ)(i:Fin 4):
  degreeOf i (F^n*monomial d a)≤n*degreeOf i F+d i:=
 (degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (monomial_degree ..))
theorem cone_inflate(hp:P∈cone u w S a)(hn:inflate F P≠0)
  (hf:degreeOf 2 F=a):
  degreeOf 2 (inflate F P)<a*u:=by
 refine degree_lt hn fun d hd=> ?_
 rw[P.as_sum,map_sum] at hd
 obtain⟨e,he,hde⟩:=mem_biUnion.mp (support_sum hd)
 rw[inflate_mono] at hde
 refine(le_degreeOf_of_mem_support _ hde).trans_lt ((mono_cap ..).trans_lt ?_)
 obtain⟨hu,_,hx,_⟩:=shelf_mem.mp hp e he
 rw[hf,Nat.mul_comm (e 0)]
 rw[Nat.mul_sub] at hx
 omega
theorem cone_zero(hp:P∈cone u w S a)(h:F^u∣inflate F P)
  (hf:F≠0)(h₀:degreeOf 0 F=0)(ha:degreeOf 2 F=a):P=0:=by
 by_contra hn
 have hs:=inflate_ne h₀ hf hn
 have hx:=deg_dvd 2 h hs
 rw[degree_power hf,ha] at hx
 exact(cone_inflate hp hs ha).not_ge hx
theorem pad_reverse(hp:P∈reverse u w (S-u) l a)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  pad F u P∈plane u w S l:=by
 rw[pad,mask_sum]
 apply Submodule.sum_mem
 intro d hd
 obtain⟨hu,hw,hx,hs⟩:=shelf_mem.mp hp d hd
 refine shelf_mem.mpr fun e he=> ?_
 have ht (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
  (mono_cap d (P.coeff d) F (u-d 0) i)
 have hi:=ht 0
 have hj:=ht 1
 have hk:=ht 2
 have hr:=(ht 3).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
 rw[h₀,mul_zero] at hi
 rw[h₁,mul_zero] at hj
 rw[ha,Nat.mul_comm] at hk
 rw[mul_one] at hr
 omega
end

/- QuartzCongruenceReport -/
section
def ideal(F:Panel)(u:ℕ):Submodule L Panel:=
 (Ideal.span ({F^u}:Set Panel)).restrictScalars L
def cut(F:Panel)(u:ℕ):Panel →ₗ[L] Panel ⧸ ideal F u:=
 (ideal F u).mkQ.comp (inflate F).toLinearMap
theorem cut_zero:cut F u P=0↔F^u∣inflate F P:=
 (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
def truncate(u:ℕ):Panel →ₗ[L] Panel:=mask (fun i=>if i<u then 1 else 0)
theorem cut_truncate(F:Panel)(u:ℕ)(P:Panel):
  cut F u (truncate u P)=cut F u P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[truncate,mask_mono]
 split
 · rw[one_mul]
 · rename_i h
   rw[zero_mul,map_zero,eq_comm,cut_zero,inflate_mono]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _
theorem truncate_mem(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(u:ℕ):truncate u P∈plane u w S l:=by
 rw[truncate,mask_sum]
 apply Submodule.sum_mem
 intro d hd
 split
 · rename_i hu
   rw[one_mul]
   refine shelf_mem.mpr fun e he=> ?_
   have hh (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
    (monomial_degree i d (P.coeff d))
   have ht (i:Fin 4):=(hh i).trans (le_degreeOf_of_mem_support i hd)
   exact⟨(hh 0).trans_lt hu,(ht 1).trans_lt h₁,(ht 2).trans_lt h₂,(ht 3).trans_lt h₃⟩
 · rw[zero_mul]
   exact Submodule.zero_mem _
def restrictCut(F:Panel)(u w S l:ℕ):=
 (cut F u).comp (plane u w S l).subtype
abbrev report(F:Panel) (u w S l:ℕ):=LinearMap.range (restrictCut F u w S l)
theorem cut_mem(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(F:Panel)(u:ℕ):
  cut F u P∈report F u w S l:=
 ⟨⟨_,truncate_mem h₁ h₂ h₃ u⟩,cut_truncate F u P⟩
theorem reverse_U(hp:P∈reverse u w S l a):degreeOf 0 P≤u:=
 degreeOf_le_iff.mpr fun d hd=>(shelf_mem.mp hp d hd).1.le
theorem reverse_lower(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  finrank L (reverse u w (S-u) l a)≤finrank L (LinearMap.ker (restrictCut F u w S l)):=by
 let j:=((pad F u).comp (reverse u w (S-u) l a).subtype).codRestrict
  (plane u w S l) (fun p=>pad_reverse p.property h₀ h₁ ha hz)
 let g:=j.codRestrict (LinearMap.ker (restrictCut F u w S l)) (fun p=>by
  apply LinearMap.mem_ker.mpr
  change cut F u (pad F u p.val)=0
  rw[cut_zero,inflate_pad h₀ (reverse_U p.property)]
  exact dvd_mul_right ..)
 refine LinearMap.finrank_le_finrank_of_injective (f:=g) ?_
 refine(injective_iff_map_eq_zero g).mpr fun p hp=> ?_
 apply Subtype.ext
 by_contra hn
 exact pad_ne h₀ hf hn (reverse_U p.property) (congrArg
  (fun z:LinearMap.ker (restrictCut F u w S l)=>z.val.val) hp)
theorem report_rank(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1)
  (hu:u≤S)(hl:a*u≤l):
  finrank L (report F u w S l)≤w*S*(a*tri u)+w*u*(u*l):=by
 have hk:=reverse_lower (u:=u) (w:=w) (S:=S) (l:=l) hf h₀ h₁ ha hz
 have hr:=reverse_rank u w (S-u) l a hl
 have ht:=LinearMap.finrank_range_add_finrank_ker (restrictCut F u w S l)
 rw[plane_rank] at ht
 have hq:w*(S-u)*(a*tri u)≤w*S*(a*tri u):=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
 have he:w*(S-u)*(u*l)+w*u*(u*l)=w*S*(u*l):=by
  rw[←add_mul,←mul_add,Nat.sub_add_cancel hu]
 unfold report
 omega
end

/- QuartzCongruenceLayout -/
section
theorem degree_X(P:Panel):degreeOf 2 P≤ht P:=
 degreeOf_le_iff.mpr fun _ hd=>(Nat.le_add_left ..).trans (height_index hd)
theorem change_mono_lift(hi:i=2∨i=3)(hr:degreeOf i R≤n)
  (d:Exp)(a:L):
  degreeOf i (changeU (uVar+R) (monomial d a))≤d 0*n+d i:=by
 have hu:degreeOf i (uVar+R)≤n:=by
  refine(degreeOf_add_le ..).trans (max_le ?_ hr)
  rw[uVar,degreeOf_X_of_ne (by rcases hi with rfl|rfl<;>decide)]
  exact Nat.zero_le _
 rw[change_mono]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
  (Nat.add_le_add ((degreeOf_mul_le ..).trans
   (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hu))
    (degreeOf_pow_le ..))) (degreeOf_pow_le ..))) (degreeOf_pow_le ..)).trans ?_)
 rcases hi with rfl|rfl<;>simp[vVar,xVar,zVar,degreeOf_X]
theorem transform_lift(hi:i=2∨i=3)
  (hb:degreeOf i B≤n)(h₀:degreeOf 0 B=0)(hr:degreeOf i R≤n)
  (hu:degreeOf 0 P≤k):
  degreeOf i (transform B R k P)≤k*n+degreeOf i P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 have h:=degreeOf_le_iff.mp hu d hd
 change degreeOf i (changeU _ (pad B k _))≤_
 rw[pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb))
  (change_mono_lift hi hr d (P.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel h]
 exact Nat.add_le_add_left (le_degreeOf_of_mem_support i hd) _
structure Layout(J:Switch) (a:ℕ):Prop extends J.Base where
 bound:a≤21100
 degree:degreeOf 2 J.F=a
 bX:degreeOf 2 J.B≤21100
 gX:degreeOf 2 J.G≤21100
 bZ:degreeOf 3 J.B=0
 fZ:degreeOf 3 J.F≤1
 gZ:degreeOf 3 J.G≤1
 coprime:IsRelPrime J.F J.B
namespace Layout
variable{J:Switch}(h:Layout J a)
include h
theorem bU:degreeOf 0 J.B=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.b.le)
theorem fU:degreeOf 0 J.F=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.f.le)
theorem gU:degreeOf 0 J.G=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.g.le)
theorem transform_cap(hu:jdeg P≤k):
  degreeOf 1 (transform J.B J.G k P)≤degreeOf 1 P ∧
  degreeOf 2 (transform J.B J.G k P)≤k*21100+ht P ∧
  degreeOf 3 (transform J.B J.G k P)≤k+degreeOf 3 P:=by
 have hh:=(degree0 P).trans hu
 refine⟨degree_transform (Switch.base_slope h.b) (Switch.base_slope h.g) _ _,
  (transform_lift (Or.inl rfl) h.bX h.bU h.gX hh).trans
   (Nat.add_le_add_left (degree_X P) _),?_⟩
 simpa only[mul_one] using transform_lift (Or.inr rfl)
  (show degreeOf 3 J.B≤1 by rw[h.bZ];decide) h.bU h.gZ hh
theorem report_upper(hu:u≤S)(hu':u≤448):
  finrank L (report J.F u w S 100000000)≤w*S*(a*tri u)+w*u*(u*100000000):=
 report_rank h.fn h.fU (Switch.base_slope h.f) h.degree h.fZ hu
  ((Nat.mul_le_mul h.bound hu').trans Dp)
end Layout
end
section
variable{J:Switch}{h:ℕ}{M:Panel}

/- QuartzCongruenceGate -/
section
theorem Layout.cut_box(hJ:Layout J a)(hb:b≤448)(hh:h≤80000000)
  (hq:Q∈box b w S h)(u:ℕ):
  cut J.F u (transform J.B J.G b Q)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:Q=0
 · rw[hn,map_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃,h₂⟩:=box_caps hq hn
 obtain⟨hv,hx,hz⟩:=hJ.transform_cap h₀
 exact cut_mem (by omega) (by omega) (by omega) _ _
theorem Layout.cut_cone(hJ:Layout J a)(hb:4≤b)(hu:u≤448)
  (hj:jdeg P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hm:M∈cone (u-4) w (S-degreeOf 3 P) a):
  cut J.F u (transform J.B J.G 4 P*M)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:M=0
 · rw[hn,mul_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨_,h₁,h₂,h₃⟩:=cone_caps hm hn
 obtain⟨hv',hx',hz⟩:=hJ.transform_cap hj
 have ha:=Nat.mul_le_mul hJ.bound (show u-4≤448 by omega)
 apply cut_mem<;>exact(degreeOf_mul_le ..).trans_lt (by omega)
def adjust(J:Switch)(P:Panel)(a b w u S h:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L] Panel:=
 (transform J.B J.G b).comp ((box b w S h).subtype.comp (LinearMap.fst L _ _)) -
 (LinearMap.mulLeft L (transform J.B J.G 4 P)).comp
  ((cone (u-4) w (S-degreeOf 3 P) a).subtype.comp (LinearMap.snd L _ _))
def gate(hJ:Layout J a)(hb:4≤b)(hb':b≤448)(hu:u≤448)
  (hj:jdeg P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hh:h≤80000000)(w S:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L]
   report J.F u (w+1) (S+b) 100000000:=
 ((cut J.F u).comp (adjust J P a b w u S h)).codRestrict _ fun y=>by
  change cut J.F u (transform J.B J.G b y.1.val-transform J.B J.G 4 P*y.2.val)∈_
  rw[map_sub]
  exact Submodule.sub_mem _ (hJ.cut_box hb' hh y.1.property u)
   (hJ.cut_cone hb hu hj hv hx y.2.property)
variable{hJ:Layout J a}{hb:4≤b}{hb':b≤448}{hu:u≤448}
  {hj:jdeg P≤4}{hv:degreeOf 1 P≤1}{hx:ht P≤900000}
  {hh:h≤80000000}
theorem gate_zero{Q:box b w S h}{M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (Q,M)=0):
  J.F^u∣inflate J.F (transform J.B J.G b Q.val-transform J.B J.G 4 P*M.val):=
 cut_zero.mp (congrArg Subtype.val h₀)
theorem gate_test(hi:Irreducible P)(hd:degreeOf 1 P=1)(hk:4≤u)
  {M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (0,M)=0):M=0:=by
 have he:=gate_zero h₀
 rw[Submodule.coe_zero,map_zero,zero_sub,map_neg,dvd_neg] at he
 have hp:=prime_slope hi hd hJ.fn (Switch.base_slope hJ.f)
 have hh':=catch_product hJ.fn hJ.fU hJ.bU hJ.gU ((degree0 _).trans hj)
  hJ.coprime hp hk he
 exact Subtype.ext (cone_zero M.property hh' hJ.fn hJ.fU hJ.degree)
end

/- QuartzCongruenceFit -/
section
theorem triple_fit{M M' N N' D:Type} [AddCommGroup M][Module L M]
  [Module.Finite L M][AddCommGroup M'][Module L M'][Module.Finite L M']
  [AddCommGroup N][Module L N][Module.Finite L N]
  [AddCommGroup N'][Module L N'][Module.Finite L N']
  [AddCommGroup D][Module L D][Module.Finite L D]
  (T:(box b w S h)×M →ₗ[L] N)(U:(box b w S h)×M' →ₗ[L] N')
  (chk:(box b w S h) →ₗ[L] D)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hu:∀f:M',U (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N+finrank L N'+finrank L D <
   S*layers b w h+finrank L M+finrank L M'):
  ∃Q:box b w S h, ∃f:M, ∃g:M',T (Q,f)=0∧U (Q,g)=0 ∧
   chk Q=0∧ ¬P∣Q.val:=by
 let fst:=LinearMap.fst L (box b w S h) (M×M')
 let snd:=LinearMap.snd L (box b w S h) (M×M')
 let V:=(T.comp (fst.prod ((LinearMap.fst L _ _).comp snd))).prod
  ((U.comp (fst.prod ((LinearMap.snd L _ _).comp snd))).prod (chk.comp fst))
 have he (fg:M×M') (hz:V (0,fg)=0):fg=0:=
  Prod.ext (htest _ (congrArg Prod.fst hz))
   (hu _ (congrArg (fun t=>t.2.1) hz))
 have hk:(S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L (N×N'×D)<S*layers b w h+finrank L (M×M'):=by
  rw[finrank_prod,finrank_prod,finrank_prod]
  omega
 obtain⟨Q,fg,hz,hnd⟩:=escape V hn he hk
 exact⟨Q,fg.1,fg.2,congrArg Prod.fst hz,congrArg (fun t=>t.2.1) hz,
  congrArg (fun t=>t.2.2) hz,hnd⟩
def fee(u w S a:ℕ):=(w+1)*S*(a*tri u)+(w+1)*u*(u*100000000)
def rebate(u w S a:ℕ):=w*S*(a*tri (u-4))
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def fits(P:Panel)(p:Scheme)(q:I→ℕ)(S h a u extra:ℕ):Prop:=
 (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
  (S+p.B)*p.fullFee+fee u p.w (S+p.B) a+extra <
 S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q +
  rebate u p.w (S-degreeOf 3 P) a
theorem rank_fit(hJ:Layout J a)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (hu:u≤448)(hs:u≤S+p.B){extra:ℕ}(hc:fits P p q S h a u extra):
  (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)+finrank L (report J.F u (p.w+1) (S+p.B) 100000000)+extra <
   S*layers p.B p.w h+finrank L (p.Extra P q S) +
    finrank L (cone (u-4) p.w (S-degreeOf 3 P) a):=by
 rw[hj,hv,p.extra_rank,cone_rank]
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
  (Nat.add_le_add_left (p.report_rank S) _) (hJ.report_upper hs hu)) _) hc
end

/- QuartzCongruenceTrain -/
section
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def residue(J:Switch)(P Q:Panel)(b u:ℕ):Prop:=
 ∃M:Panel,J.F^u∣inflate J.F (transform J.B J.G b Q-transform J.B J.G 4 P*M)
structure Bounds(p:Scheme) (P:Panel) (u S h:ℕ):Prop where
 regular:p.regular
 size:p.B+3*p.w≤448
 min:4≤u
 max:u≤448
 room:u≤S+p.B
 top:ht P≤900000
 height:h≤80000000
theorem joint(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S, ∃g:cone (u-4) p.w (S-degreeOf 3 P) a,
   Scheme.gridMap hb.regular hj.le hv.le A q S h (Q,f)=0 ∧
   gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
    hb.top hb.height p.w S (Q,g)=0∧chk Q=0∧ ¬P∣Q.val:=by
 have hb':p.B≤448:=(Nat.le_add_right ..).trans hb.size
 exact triple_fit
  (M:=p.Extra P q S) (M':=cone (u-4) p.w (S-degreeOf 3 P) a)
  (N:=p.Report S) (N':=report J.F u (p.w+1) (S+p.B) 100000000)
  (D:=D) (b:=p.B) (w:=p.w) (S:=S) (h:=h)
  (Scheme.gridMap hb.regular hj.le hv.le A q S h)
  (gate hJ hb.regular.1 hb' hb.max hj.le hv.le hb.top hb.height p.w S)
  chk hi.ne_zero
  (Scheme.gate_test hh (hp:=hb.regular) (hu:=hj.le) (hv:=hv.le))
  (fun _ he=>gate_test hi hv hb.min he)
  (rank_fit hJ hj hv hb.max hb.room hc)
theorem train(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   residue J P Q.val p.B u∧chk Q=0:=by
 obtain⟨Q,f,g,hf,hg,hchk,hnd⟩:=joint hJ hi hj hv hh hb chk hc
 refine⟨Q,hnd,fun i=> ?_,⟨g.val,gate_zero hg⟩,hchk⟩
 have hz:=Scheme.gate_zero hf i
 rw[Scheme.gate_value,trim_zero] at hz
 exact⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
end
end
end Congruence
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceInsert -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
section
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
variable{J:Switch}{h:ℕ}{M:Panel}
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
variable{f g:Polynomial L}{z:L}
section
theorem insert_change(f g:Polynomial L)(z:L)(P U:Panel):
  insert f g z (changeU U P)=insert (insert f g z U) g z P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[change_mono,insert_monomial]
 simp only[map_mul,map_pow,insert_C,insert_X,insert_Z,insert_V]
theorem insert_fixed(hp:jdeg P=0)(f g:Polynomial L)(z:L):
  insert f g z P=sample f z P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(jdeg_index hd).trans hp.le
 rw[sample,insert_monomial,insert_monomial,show d 1=0 by omega]
 simp
theorem insert_pad(hb:jdeg B=0)(hp:degreeOf 0 P≤b)
  (f g:Polynomial L)(z:L):
  insert (sample f z B*f) g z (pad B b P)=sample f z B^b*insert f g z P:=by
 have he:=insert_change f g z (pad B b P) (B*uVar)
 rw[map_mul,insert_fixed hb,insert_U] at he
 rw[←he,←show inflate B (pad B b P)=changeU (B*uVar) (pad B b P) from rfl]
 rw[inflate_pad (Nat.eq_zero_of_le_zero ((degree0 B).trans hb.le)) hp,
  map_mul,map_pow,insert_fixed hb]
theorem insert_transform(hJ:J.Base)(hf:J.Fit g f z)(hp:degreeOf 0 P≤b):
  insert g f.derivative z (inflate J.F (transform J.B J.G b P)) =
   sample g z J.B^b*sample f z P:=by
 change insert g f.derivative z (changeU (J.F*uVar)
  (changeU (uVar+J.G) (pad J.B b P)))=_
 rw[insert_change,insert_change,map_mul,insert_fixed hJ.f,insert_U,
  map_add,insert_U,insert_fixed hJ.g,sample_fixed hJ.g _ g,←hf,
  sample_fixed hJ.b g f,insert_pad hJ.b hp]
 rfl
theorem residue_dvd(hr:residue J P Q b u)(hJ:J.Base)
  (hf:J.Fit g f z)(hc:IsCoprime (sample g z J.F) (sample g z J.B))
  (hp:jdeg P=4)(hq:jdeg Q≤b)(he:sample f z P=0):
  (sample g z J.F)^u∣sample f z Q:=by
 obtain⟨M,hM⟩:=hr
 have hd:=map_dvd (insert g f.derivative z) hM
 rw[map_pow,insert_fixed hJ.f,map_sub,map_mul,map_sub,map_mul,
  insert_transform hJ hf ((degree0 _).trans hq),
  insert_transform hJ hf ((degree0 _).trans hp.le),he,
  mul_zero,zero_mul,sub_zero] at hd
 exact(hc.pow).dvd_of_dvd_mul_left hd
end

/- QuartzCongruenceBase -/
section
theorem xp_bound(b:Polynomial L):degreeOf 2 (xp b)≤b.natDegree:=by
 conv_lhs=>rw[b.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 rw[map_mul,xp_C,map_pow,xp_X]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[xVar,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hd)
theorem base_bound(h:jdeg P=0)(z:L):
  (sample 0 z P).natDegree≤degreeOf 2 P:=by
 refine(sample_degree (by rw[Polynomial.natDegree_zero];exact Nat.zero_le _) _ _).trans ?_
 apply ht_le.mpr
 intro d hd
 have h₀:=Nat.eq_zero_of_le_zero ((jdeg_index hd).trans h.le)
 rw[grade,h₀,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support _ hd
theorem xp_sample(h₀:degreeOf 0 P=0)(h₁:degreeOf 1 P=0)
  (h₃:degreeOf 3 P=0)(z:L):xp (sample 0 z P)=P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hu:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h₀.le)
 have hv:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans h₁.le)
 have hz:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans h₃.le)
 rw[sample,insert_monomial,monomial4,hu,hv,hz]
 simp
theorem base_coprime(hJ:J.Base)(hz:degreeOf 3 J.B=0)
  (hc:IsCoprime (sample 0 z J.F) (sample 0 z J.B)):
  IsRelPrime J.F J.B:=by
 intro D hf hb
 have h₀:=Nat.eq_zero_of_le_zero ((deg_dvd 0 hb hJ.bn).trans ((degree0 _).trans hJ.b.le))
 have h₁:=Nat.eq_zero_of_le_zero ((deg_dvd 1 hb hJ.bn).trans ((degree1 _).trans hJ.b.le))
 have h₃:=Nat.eq_zero_of_le_zero ((deg_dvd 3 hb hJ.bn).trans hz.le)
 have hu:=hc.isRelPrime (map_dvd (sample 0 z) hf) (map_dvd (sample 0 z) hb)
 rw[←xp_sample h₀ h₁ h₃ z]
 exact hu.map xp
end
end
section
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{P Q:Panel}{p:Scheme}{q:I→ℕ}{u S h E:ℕ}

/- QuartzCongruenceBank -/
section
theorem affine_height(hh:Input r g t B V F a w):
  (F 0).natDegree≤a∧(F 1-F 0).natDegree≤a:=by
 obtain⟨z,hz,hne⟩:=exists_mem_ne (lt_of_lt_of_le Dp hh.large) w
 have he:F z-F w=Polynomial.C (z-w)*(F 1-F 0):=by
  rw[hh.affine z,hh.affine w,map_sub]
  ring
 have he':F 1-F 0=Polynomial.C (z-w)⁻¹*(F z-F w):=by
  rw[he,←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),map_one,one_mul]
 have hm:(F 1-F 0).natDegree≤a:=by
  rw[he']
  exact(Polynomial.natDegree_C_mul_le ..).trans
   ((Polynomial.natDegree_sub_le ..).trans
    (max_le (hh.height z hz).le (hh.height w hh.anchor).le))
 refine⟨?_,hm⟩
 have hw:F 0=F w-Polynomial.C w*(F 1-F 0):=
  (eq_sub_iff_add_eq.mpr (hh.affine w).symm)
 conv_lhs=>rw[hw]
 exact(Polynomial.natDegree_sub_le ..).trans
  (max_le (hh.height w hh.anchor).le ((Polynomial.natDegree_C_mul_le ..).trans hm))
theorem bank_degree(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  degreeOf 2 (bank B V F w).F=a:=by
 apply le_antisymm
 · obtain⟨h₀,h₁⟩:=affine_height hh
   dsimp only[bank]
   refine(degreeOf_add_le ..).trans (max_le ((xp_bound _).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
   · rwa[lift_degree]
   · rw[zVar,degreeOf_X_of_ne Dp,zero_add]
     exact(xp_bound _).trans (by rwa[lift_degree])
 · have hl:=base_bound (bank_transfer hh ho).f (label w)
   rw[bank_value hh,lift_degree,hh.height w hh.anchor] at hl
   exact hl
theorem bank_coprime(hh:Input r g t B V F a w)(hz:z∈t)(u:Polynomial L):
  IsCoprime (sample u (label z) (bank B V F w).F) (sample u (label z) (bank B V F w).B):=by
 rw[bank_value hh]
 dsimp only[bank]
 rw[sample_xp]
 exact(hh.clean z hz).symm.map Sheet.lift
theorem layout(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  Layout (bank B V F w) a:=by
 have ht:=bank_transfer hh ho
 have hl:=hh.lower
 have hb:=hh.cap
 refine⟨ht.toBase,by omega,bank_degree hh ho,?_,?_,ht.degreeB,ht.degreeF,ht.degreeG,
  base_coprime ht.toBase ht.degreeB (bank_coprime hh hh.anchor 0)⟩
 · exact(xp_bound _).trans (by rw[lift_degree];exact hb)
 · dsimp only[bank]
   have hz:degreeOf 2 (zVar-MvPolynomial.C (label w))=0:=by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans ?_)
    rw[degreeOf_C,zVar,degreeOf_X_of_ne Dp,max_self]
   refine(degreeOf_mul_le ..).trans ?_
   rw[hz,zero_add]
   have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
   exact(xp_bound _).trans (by rw[lift_degree];omega)
end

/- QuartzCongruenceFloor -/
section
theorem floor_degree{d:Polynomial L}{A:I→Frame}{p₀:Polynomial L}{y:L}
  (ha:Function.Injective fun i=>(A i).α)(hf:p₀.natDegree≤d₀)
  (hn:sample p₀ y Q≠0)(hd:d^u∣sample p₀ y Q)
  (hs:∀i,d.eval (A i).α≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣sample p₀ y Q):
  (∑i,m i)+u*d.natDegree≤ht Q:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hg:(∏i,b i)∣sample p₀ y Q:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏i,b i) (d^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hk:=hp.mul_dvd hg hd
 have hh:=(Polynomial.natDegree_le_of_dvd hk hn).trans (sample_degree hf _ _)
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
end
end
end Congruence
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}

/- QuartzMissPlant -/
section
def zp:Polynomial L →+* Panel:=Polynomial.eval₂RingHom MvPolynomial.C zVar
@[simp] theorem zp_C (a:L):zp (Polynomial.C a)=MvPolynomial.C a:=
 Polynomial.eval₂_C _ _
@[simp] theorem zp_X:zp Polynomial.X=zVar:=Polynomial.eval₂_X ..
theorem zp_wt(v:Fin 4→ℕ)(hv:v 3=0)(d:Polynomial L):
  weightedTotalDegree v (zp d)=0:=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw[hP,hQ,max_self]))
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X]
  exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
    (by rw[weightedTotalDegree_C,wt_var,hv,mul_zero,zero_add])))
theorem zp_jdeg(d:Polynomial L):jdeg (zp d)=0:=zp_wt _ Dp _
theorem zp_degree(d:Polynomial L):degreeOf 3 (zp d)≤d.natDegree:=by
 conv_lhs=>rw[d.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=> ?_)
 rw[map_mul,zp_C,map_pow,zp_X]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[zVar,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem insert_zp(f g:Polynomial L)(z:L)(d:Polynomial L):
  insert f g z (zp d)=Polynomial.C (d.eval z):=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
   map_mul,map_pow,insert_C,insert_Z,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
def liftAt(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (changeU (zp D*uVar+zp J)).toLinearMap.comp (pad (zp D) b)
theorem insert_liftAt(hu:degreeOf 0 Q≤b)(f:Polynomial L)(z:L)
  (d j:Polynomial L):
  sample f z (liftAt d j b Q) =
  Polynomial.C (d.eval z)^b*insert (f+Polynomial.C (j.eval z/d.eval z))
   f.derivative z Q∨d.eval z=0:=by
 by_cases hn:d.eval z=0
 · exact Or.inr hn
 left
 change insert f f.derivative z (changeU _ (pad (zp d) b Q))=_
 rw[insert_change,map_add,map_mul,insert_zp,insert_U,insert_zp]
 have he:Polynomial.C (d.eval z)*f+Polynomial.C (j.eval z) =
   sample (f+Polynomial.C (j.eval z/d.eval z)) z (zp d) *
    (f+Polynomial.C (j.eval z/d.eval z)):=by
  rw[sample,insert_zp,mul_add,←map_mul,mul_div_cancel₀ _ hn]
 rw[he,insert_pad (zp_jdeg _) hu,sample,insert_zp]
end

/- QuartzMissRoom -/
section
theorem mono_change(v:Fin 4→ℕ)(hu:weightedTotalDegree v Q≤n+v 0)
  (d:Exp)(a:L):
  weightedTotalDegree v (changeU Q (monomial d a))≤d 0*n+Finsupp.weight v d:=by
 apply wt_subst
 intro e he
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 rw[mem_singleton.mp he]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
 rw[exp_weight,mul_add]
 omega
theorem lift_wt(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤n)(hu:degreeOf 0 Q≤b):
  weightedTotalDegree v (liftAt D J b Q)≤b*n+weightedTotalDegree v Q:=by
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 have hl:weightedTotalDegree v (zp D*uVar+zp J)≤n+v 0:=by
  refine(wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
   (hj.trans (Nat.le_add_right ..)))
  exact Nat.add_le_add hd (le_of_eq (wt_var _ _))
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply wt_sum
 intro d h
 have hh:=degreeOf_le_iff.mp hu d h
 change weightedTotalDegree v (changeU _ (pad _ b _))≤_
 rw[pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (mono_change v hl d (Q.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel hh]
 exact Nat.add_le_add_left (Finset.le_sup h) _
theorem lift_strip(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S):liftAt D J b Q∈strip b w (S+b*E):=by
 by_cases hn:Q=0
 · rw[hn,map_zero]
   exact Submodule.zero_mem _
 obtain⟨hu,hv,hz⟩:=strip_caps hq hn
 have h₀:=(degree0 Q).trans hu
 refine strip_of ?_ ?_ ?_
 · refine(lift_wt _ (zp_jdeg D).le (zp_jdeg J).le h₀).trans ?_
   rwa[mul_zero,zero_add]
 · rw[←weightedTotalDegree_piSingle]
   refine(lift_wt _ (zp_wt _ (by simp[Pi.single_apply]) D).le
    (zp_wt _ (by simp[Pi.single_apply]) J).le h₀).trans ?_
   rwa[mul_zero,zero_add,weightedTotalDegree_piSingle]
 · rw[←weightedTotalDegree_piSingle]
   refine(lift_wt _ (D:=D) (J:=J) (n:=E) ?_ ?_ h₀).trans_lt ?_
   · rw[weightedTotalDegree_piSingle]
     exact(zp_degree D).trans hd
   · rw[weightedTotalDegree_piSingle]
     exact(zp_degree J).trans hj
   · rw[weightedTotalDegree_piSingle,add_comm]
     exact Nat.add_lt_add_right hz _
end
end Miss
end Pressure
end Quartz72
end
end

/- QuartzMissContact -/
section
set_option profiler true
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}
def origin:Frame:=⟨0,0,0⟩
theorem shift_origin(P:Panel):origin.shift P=scale P:=by
 have he:origin.shift=scale:=by
  ext i:1
  fin_cases i<;>simp[origin,Frame.center,Frame.fromHere,uVar,xVar,vVar,zVar]
 rw[he]
theorem origin_contact(hf:f.eval 0=0)(hp:xVar^m∣scale Q)(z:L):
  Polynomial.X^m∣sample f z Q:=by
 have hh:origin.hit f z:=by simp[origin,Frame.hit,Frame.c,hf]
 simpa[origin] using origin.contact_at hh (show xVar^m∣origin.shift Q by rwa[shift_origin])
theorem lift_contact(hu:degreeOf 0 Q≤b)(hd:D.eval z≠0)
  (hf:D.eval z*f.eval 0=J.eval z)
  (hp:xVar^m∣scale (liftAt D J b Q)):
  Polynomial.X^m∣sample f z Q:=by
 let g:=f-Polynomial.C (f.eval 0)
 have hg:g.eval 0=0:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
 have he:=(insert_liftAt hu g z D J).resolve_right hd
 have hz:J.eval z/D.eval z=f.eval 0:=(div_eq_iff hd).mpr
  (hf.symm.trans (mul_comm ..))
 have hv:g.derivative=f.derivative:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,map_sub,Polynomial.derivative_C,sub_zero]
 rw[hz,show g+Polynomial.C (f.eval 0)=f from sub_add_cancel ..,hv] at he
 have hh:=origin_contact hg hp z
 rw[he] at hh
 have hs:IsUnit (Polynomial.C (D.eval z)^b):=
  ((isUnit_iff_ne_zero.mpr hd).map Polynomial.C).pow _
 exact(hs.dvd_mul_left).mp hh
def targetPoly(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (liftAt (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem miss_contact(hu:jdeg Q≤b)(h:Ready (A.move P))(hs:sample f z P=0)
  (hm:¬A.hit f z)(hd:(top (A.move P)).eval z≠0)
  (hp:xVar^m∣scale (targetPoly A P b Q)):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z Q:=by
 apply remove_taylor
 rw[←moved]
 exact lift_contact (J:=line (A.move P)) (Q:=A.move Q) (f:=delta A f z)
  ((degree0 _).trans ((A.move_jdeg _).trans hu)) hd
  (by rw[delta_zero];exact residual_root h hs hm) hp
theorem target_room(he:degreeOf 3 P+4≤E)(hu:jdeg P≤4)
  (hq:Q∈strip b w S)(A:Frame):
  targetPoly A P b Q∈strip b w (S+b+b*E):=by
 have hz:=(A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 exact lift_strip (D:=top (A.move P)) (J:=line (A.move P))
  ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
  (A.move_strip hq)
end Miss
end Pressure
end Quartz72
end
end

/- QuartzMissGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
def alt(n t:ℕ):=if n=4 then t else 0
def quartic(q:I→ℕ):=(univ.filter fun i=>q i=4).card
theorem count_four(q:I→ℕ):quartic q+cnt q 5=cnt q 4:=by
 unfold quartic cnt
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 split_ifs<;>omega
abbrev Report(q:I→ℕ) (b w S m:ℕ):=(i:I)→hub b w S (alt (q i) m)
instance (q:I→ℕ) (b w S m:ℕ):Module.Finite L (Report q b w S m):=by
 unfold Report
 infer_instance
theorem area_zero(b w:ℕ):area b w 0=0:=
 Nat.eq_zero_of_le_zero ((area_bound ..).trans (by rw[mul_zero,mul_zero]))
def gate(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:jdeg P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Report q b w (S+b+b*E) m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((targetPoly (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>scale_room (target_room he hu (box_strip Q.property) (A i)) _
theorem gate_zero{he:degreeOf 3 P+4≤E}{hu:jdeg P≤4}
  {Q:box b w S h}(hz:gate A q he hu b w S h m Q=0)(i:I):
  xVar^(alt (q i) m)∣scale (targetPoly (A i) P b Q.val):=
 trim_zero.mp (congrArg Subtype.val (congrFun hz i))
end Miss
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissFailure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
section
variable{f:K→ Polynomial L}{Γ:Finset K}
def failure(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L)
  (i:I):=q i=4∧ ¬(A i).hit g z∧(top ((A i).move P)).eval z=0
def lost(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L):=
 (univ.filter (failure P A q g z)).card
def bad(ν:ℕ)(P:Panel)(A:I→Frame)(q:I→ℕ)
  (f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>ν<lost P A q (f z) (label z)
theorem failure_bound(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(i:I):
  (Γ.filter fun z=>failure P A q (f z) (label z) i).card ≤
   if 5≤Axis.Forced.bump q i then E else 0:=by
 by_cases hq:q i=4
 · rw[ite_eq_left (show 5≤Axis.Forced.bump q i by rw[Axis.Forced.bump,hq])]
   have hm:=ready hi hu hv (A:=A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
   have hd:=((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
   rcases hm.nonempty with hn|hn
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
     intro z hz
     obtain⟨hz,_,hmiss,hzero⟩:=mem_filter.mp hz
     rw[←residual_root hm (hf z hz) hmiss,hzero,zero_mul]
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
     exact fun _ hz=>(mem_filter.mp hz).2.2.2
 · simp[failure,hq]
theorem bad_price(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(ν:ℕ):
  (ν+1)*(bad ν P A q f Γ).card≤cnt q 4*E:=by
 rw[←Axis.Forced.bump_eq]
 exact charge_select Γ (Axis.Forced.bump q)
  (fun z=>failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end

/- QuartzMissCredit -/
section
variable{f:Polynomial L}
def need(n m u r:ℕ):=(m+if 5≤n then u else 0)+alt n r
def plan(q:I→ℕ)(b w m u r:ℕ):Scheme:=
 ⟨b,w,fun i=>need (q i) m u r⟩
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
  (hg:∀i,xVar^(alt (q i) r)∣scale (targetPoly (A i) P b Q))(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(weight P A q f z m u r i)∣sample f z Q:=by
 by_cases hm:(A i).hit f z
 · obtain⟨M,hM⟩:=ht i
   have hx:=(A i).contact_at hm hM
   rw[map_sub,map_mul,he,zero_mul,sub_zero] at hx
   rw[weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
    fun h=>h.2.1 hm)]
   exact hx
 · by_cases h₄:q i=4
   · by_cases hd:(top ((A i).move P)).eval z=0
     · rw[weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
        zero_add,pow_zero]
       exact one_dvd _
     · rw[weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
        fun h=>hd h.2.2),zero_add]
       exact miss_contact hq (ready hi hu hv ((pow_dvd_pow _ h₄.ge).trans (hh.vanish i)))
        he hm hd (hg i)
   · simp[weight,hm,alt,h₄]
end
end Miss
end Pressure
end Quartz72
end
end

set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
namespace Fibre
/-- Pad by total degree in the two jet coordinates. -/
def padBoth(F:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L
  (fun d=>F^(b-(d 0+d 1))*monomial d 1)
theorem padBoth_mono(F:Panel)(b:ℕ)(d:Exp)(a:L):
  padBoth F b (monomial d a)=F^(b-(d 0+d 1))*monomial d a:=by
 have ho:padBoth F b (monomial d 1)=F^(b-(d 0+d 1))*monomial d 1:=by
  simpa only[padBoth,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
    (fun d=>F^(b-(d 0+d 1))*monomial d 1) d
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,ho,mul_smul_comm]
def lower(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (changeU (uVar+zp J)).toLinearMap.comp (padBoth (zp D) b)
def stretch(D:Polynomial L):Panel →ₐ[L] Panel:=
 bind₁ ![zp D*uVar,zp D*vVar,xVar,zVar]
@[simp] theorem stretch_C (D:Polynomial L) (a:L):
  stretch D (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem stretch_X (D:Polynomial L) (i:Fin 4):
  stretch D (MvPolynomial.X i)= ![zp D*uVar,zp D*vVar,xVar,zVar] i:=bind₁_X_right ..
@[simp] theorem stretch_u (D:Polynomial L):stretch D uVar=zp D*uVar:=stretch_X ..
@[simp] theorem stretch_v (D:Polynomial L):stretch D vVar=zp D*vVar:=stretch_X ..
@[simp] theorem stretch_x (D:Polynomial L):stretch D xVar=xVar:=stretch_X ..
@[simp] theorem stretch_z (D:Polynomial L):stretch D zVar=zVar:=stretch_X ..
@[simp] theorem stretch_zp (D J:Polynomial L):stretch D (zp J)=zp J:=by
 induction J using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
   map_mul,map_pow,stretch_z,stretch_C]
@[simp] theorem scale_zp (D:Polynomial L):scale (zp D)=zp D:=by
 induction D using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
   map_mul,map_pow,scale_z,scale_C]
theorem commutes(D:Polynomial L)(Q:Panel):
  stretch D (scale Q)=scale (stretch D Q):=by
 suffices (stretch D).comp scale=scale.comp (stretch D) by
  exact DFunLike.congr_fun this Q
 ext i:1
 fin_cases i<;>simp[uVar,vVar,xVar,zVar]<;>ring
theorem restores(hu:jdeg Q≤b):
  stretch D (lower D J b Q)=liftAt D J b Q:=by
 rw[Q.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hm:=jdeg_le.mp hu d hd
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 change stretch D (changeU _ (padBoth _ _ _))=changeU _ (pad _ _ _)
 rw[padBoth_mono,pad_mono,map_mul (changeU _),map_mul (changeU _),
  change_fixed _ (degree_free h₀ _),change_fixed _ (degree_free h₀ _),
  change_mono,change_mono]
 simp only[map_mul,map_pow,map_add,stretch_zp,stretch_u,stretch_v,stretch_x,stretch_z,stretch_C,
  mul_pow]
 have he:b-d 0=b-(d 0+d 1)+d 1:=by omega
 rw[he,pow_add]
 ring

def cost(E:ℕ):Fin 4→ℕ:= ![E,E,0,1]
theorem zp_cost(D:Polynomial L)(E:ℕ):
  weightedTotalDegree (cost E) (zp D)≤D.natDegree:=by
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow,map_sum]
 apply wt_sum
 intro i hi
 rw[map_mul,zp_C,map_pow,zp_X]
 refine(weightedTotalDegree_mul_le ..).trans
  ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans ?_)
 rw[weightedTotalDegree_C,wt_var,show cost E 3=1 by rfl,mul_one,zero_add]
 exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem lower_wt(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤v 0)
  (hw:∀d∈Q.support,(b-(d 0+d 1))*n+Finsupp.weight v d≤ m):
  weightedTotalDegree v (lower D J b Q)≤ m:=by
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 have hl:weightedTotalDegree v (uVar+zp J)≤0+v 0:=by
  rw[zero_add]
  exact(wt_add ..).trans (max_le (wt_var _ _).le hj)
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply wt_sum
 intro d he
 change weightedTotalDegree v (changeU _ (padBoth _ _ _))≤_
 rw[padBoth_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (mono_change v hl d (Q.coeff d))).trans ?_)
 rw[mul_zero,zero_add]
 exact hw d he

theorem lower_caps(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S):
  ∀d∈(lower D J b Q).support,d 0+d 1≤b∧d 1≤w ∧
   d 3<S+(b-(d 0+d 1))*E:=by
 have h₀:jdeg (lower D J b Q)≤b:=by
  refine lower_wt _ (zp_jdeg D).le ((zp_jdeg J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,exp_weight]
  simpa using (mem_strip.mp hq d h).1
 have h₁:degreeOf 1 (lower D J b Q)≤w:=by
  rw[←weightedTotalDegree_piSingle]
  refine lower_wt _ (zp_wt _ (by simp[Pi.single_apply]) D).le
   ((zp_wt _ (by simp[Pi.single_apply]) J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,exp_weight]
  simpa[Pi.single_apply] using (mem_strip.mp hq d h).2.1
 have h₃:weightedTotalDegree (cost E) (lower D J b Q)≤S+b*E-1:=by
  refine lower_wt _ ((zp_cost D E).trans hd) ((zp_cost J E).trans hj) ?_
  intro d h
  obtain⟨hu,_,hz⟩:=mem_strip.mp hq d h
  have ha:=congrArg (· * E) (Nat.sub_add_cancel hu)
  rw[exp_weight]
  simp[cost]
  rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at ha
  omega
 intro d h
 have hl:=jdeg_le.mp h₀ d h
 refine⟨hl,degreeOf_le_iff.mp h₁ d h,?_⟩
 have ht:=(show Finsupp.weight (cost E) d≤_ from Finset.le_sup h).trans h₃
 rw[exp_weight] at ht
 have he:=congrArg (· * E) (Nat.sub_add_cancel hl)
 rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at he
 have hs:0<S:=by
  by_contra! he'
  have hn:Q=0:=by
   by_contra hne
   obtain⟨e,he⟩:=support_nonempty.mpr hne
   exact(mem_strip.mp hq e he).2.2.not_ge (by omega)
  simp[hn] at h
 simp[cost] at ht
 omega

/-- Each total degree uses a different number of coefficient slots. -/
abbrev Slots(b w S E m:ℕ):=
 (l:Fin (b+1))×(j:Fin (min l.val w+1)) ×
  Fin (spanAt w m l j)×Fin (S+(b-l.val)*E)
def space(b w S E m:ℕ):Submodule L (Panel ⧸ curtain m):=
 LinearMap.range (mix fun i:Slots b w S E m=>
  trim m (wave i.1 (min i.1 w) i.2.1 i.2.2.1 i.2.2.2))
instance (b w S E m:ℕ):Module.Finite L (space b w S E m):=by
 unfold space
 infer_instance
def saving(b w m:ℕ):= ∑l∈range (b+1),
 ∑j∈range (min l w+1),l*spanAt w m l j
theorem card(b w S E m:ℕ):
  Fintype.card (Slots b w S E m)+E*saving b w m=(S+b*E)*area b w m:=by
 simp only[Slots,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[saving,area,mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,
  ←sum_add_distrib]
 refine sum_congr rfl fun l _=> ?_
 rw[mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,←sum_add_distrib]
 refine sum_congr rfl fun j _=> ?_
 have h:=Nat.le_of_lt_succ l.isLt
 change spanAt w m l j*(S+(b-l.val)*E)+E*(l.val*spanAt w m l j) =
  (S+b*E)*spanAt w m l j
 rw[show S+b*E=S+(b-l.val)*E+l.val*E by
  rw[add_assoc,←add_mul,Nat.sub_add_cancel h]]
 ring
theorem rank(b w S E m:ℕ):
  finrank L (space b w S E m)+E*saving b w m≤(S+b*E)*area b w m:=by
 rw[←card]
 exact Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans (finrank_pi L).le) _
variable{l j r:ℕ}
theorem wave_mem(hl:l≤b)(hj:j≤ min l w)(hk:k<S+(b-l)*E)(a:ℕ):
  trim m (wave l (min l w) j a k)∈space b w S E m:=by
 by_cases ha:a<spanAt w m l j
 · exact in_mix _ (⟨⟨l,Nat.lt_succ_of_le hl⟩,⟨j,Nat.lt_succ_of_le hj⟩,
    ⟨a,ha⟩,⟨k,hk⟩⟩:Slots b w S E m)
 · have hx:m≤a+(l-min l w)+2*j:=by unfold spanAt at ha;omega
   have he:xVar^m∣wave l (min l w) j a k:=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
   rw[trim_zero.mpr he]
   exact Submodule.zero_mem _
theorem wave_space(hl:l≤b)(hj:j≤r)(hr:r≤ min l w)
  (hk:k<S+(b-l)*E)(a:ℕ):
  trim m (wave l r j a k)∈space b w S E m:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
 clear hr
 induction n generalizing j r a with
 | zero=>
  simp only[add_zero] at hn
  subst r
  exact wave_mem hl hj hk a
 | succ n ih=>
  have hb:r<l:=by omega
  rw[wave_step hj hb,map_sub]
  exact Submodule.sub_mem _ (ih (by omega:j≤r+1) _ (by omega))
   (ih (by omega:j+1≤r+1) _ (by omega))
theorem scaled(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S)(m:ℕ):
  trim m (scale (lower D J b Q))∈space b w S E m:=by
 rw[(lower D J b Q).as_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun d h=> ?_
 obtain⟨hu,hv,hz⟩:=lower_caps hd hj hq d h
 rw[scale_unit,map_smul]
 exact Submodule.smul_mem _ _
  (wave_space hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)

abbrev Data(q:I→ℕ) (b w S E m:ℕ):=
 (i:I)→space b w (S+b) E (alt (q i) m)
instance (q:I→ℕ) (b w S E m:ℕ):Module.Finite L (Data q b w S E m):=by
 unfold Data
 infer_instance
def charge(q:I→ℕ)(b w S E m:ℕ):=
 (S+b+b*E)*(quartic q*area b w m)-E*(quartic q*saving b w m)
theorem total(q:I→ℕ)(b w S E m:ℕ):
  finrank L (Data q b w S E m)≤charge q b w S E m:=by
 let _:∀i:I,Module.Free L (space b w (S+b) E (alt (q i) m)):=fun i=>inferInstance
 have ha (i:I):area b w (alt (q i) m)=if q i=4 then area b w m else 0:=by
  unfold alt
  split
  · rfl
  · exact area_zero ..
 have hs (i:I):saving b w (alt (q i) m)=if q i=4 then saving b w m else 0:=by
  unfold alt
  split
  · rfl
  · have hz (l j:ℕ):spanAt w 0 l j=0:=by unfold spanAt;omega
    simp[saving,hz]
 have hx:=sum_le_sum (s:=univ) (fun (i:I) _=>rank b w (S+b) E (alt (q i) m))
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hx
 simp only[ha,hs,←sum_filter,sum_const,smul_eq_mul,quartic] at hx
 rw[finrank_pi_fintype,charge]
 exact Nat.le_sub_of_add_le hx

def projection(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (lower (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem room(he:degreeOf 3 P+4≤E)(hu:jdeg P≤4)
  (hq:Q∈strip b w S)(A:Frame)(m:ℕ):
  trim m (scale (projection A P b Q))∈space b w (S+b) E m:=by
 have hz:=(A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 exact scaled ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
  (A.move_strip hq) _
def panel(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:jdeg P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Data q b w S E m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((projection (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>room he hu (box_strip Q.property) (A i) _
theorem restore_target(A:Frame)(hb:jdeg Q≤b):
  stretch (top (A.move P)) (scale (projection A P b Q))=scale (targetPoly A P b Q):=by
 rw[commutes]
 exact congrArg (fun R:Panel=>scale R) (restores (Q:=A.move Q) (b:=b)
  (D:=top (A.move P)) (J:=line (A.move P)) ((A.move_jdeg Q).trans hb))
theorem panel_zero{A:I→Frame}{q:I→ℕ}
  {he:degreeOf 3 P+4≤E}{hu:jdeg P≤4}
  {Q:box b w S h}(hz:panel A q he hu b w S h m Q=0)(i:I):
  xVar^(alt (q i) m)∣scale (targetPoly (A i) P b Q.val):=by
 have hg:xVar^(alt (q i) m)∣scale (projection (A i) P b Q.val):=
  trim_zero.mp (congrArg Subtype.val (congrFun hz i))
 have ht:=map_dvd (stretch (top ((A i).move P))) hg
 have hb:jdeg Q.val≤b:=
  jdeg_le.mpr fun d hd=>(mem_box.mp Q.property d hd).1
 rw[map_pow,stretch_x,restore_target (A i) hb] at ht
 exact ht

end Fibre
end Miss
end Pressure
end Quartz72
end

/- QuartzMissTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
def depth(q:I→ℕ)(m u l k a μ ν:ℕ):=
 m*target+u*(cnt q 5-μ)+l*(quartic q-ν)+k*a
def fee(q:I→ℕ)(b v S l E:ℕ):=
 Fibre.charge q b v S E l
theorem train{A:I→Frame}{J:Switch}(hJ:Layout J a)
  (hi:Irreducible P)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hb:Bounds (plan q b v m u l) P k S h)
  (hc:fits P (plan q b v m u l) q S h a k (fee q b v S l E)):
  ∃Q∈box b v S h, ¬P∣Q∧trained₄ A q (plan q b v m u l) P Q ∧
   residue J P Q b k∧ ∀i,xVar^(alt (q i) l)∣scale (targetPoly (A i) P b Q):=by
 have hd:=Fibre.total q b v S E l
 obtain⟨Q,hnd,ht,hr,hg⟩:= @Congruence.train P a k S J h (plan q b v m u l) q A hJ hi hj hv hh hb
  (Fibre.Data q b v S E l) inferInstance inferInstance inferInstance
  (Fibre.panel A q he hj.le b v S h l) (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)
 exact⟨Q,Q.property,hnd,ht,hr,Fibre.panel_zero hg⟩
theorem fixed(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hi:Irreducible P)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (hex:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:jdeg Q≤b)
  (ht:trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
  (hr:residue (bank B V F w) P Q b k)
  (hg:∀i,xVar^(alt (q i) l)∣scale (targetPoly (frame r B V F w i) P b Q))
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
end Miss
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
section
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem reach(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (plan q b v m u l) P k S h)
  (hd:h≤depth q m u l k a μ ν)
  (hl:∀z∈Γ,lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:∀z∈Γ,lost P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hc:fits P (plan q b v m u l) q S h a k (fee q b v S l E)):
  let n:=b+3*v
  let c:=S+v*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,hq,hr,ht⟩:=train (layout hh ho) hi hu hv he hprofile hb hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hx⟩:=box_caps hQ hne
 have he':=(cancel_seed P h₁).trans
  (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hn:2≤b+3*v:=by have:4≤b:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
 intro z hz₀
 exact cancel_zero h₁ (hz z hz₀)
  (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr ht
   (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end
section
open Axis

/- QuartzMissLayer -/
section
theorem layer_floor(b w h:ℕ):
  cols b w*h≤layers b w h+d₀*weights b w:=by
 rw[layers,cols,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib]
 exact Nat.mul_le_mul_left _ (by omega)
theorem column_exact{i h H:ℕ}(w:ℕ)(hh:d₀*i+H≤h):
  (min i w+1)*(h-H-d₀*i)+d₀*(i*(min i w+1))+(min i w+1)*H =
   (min i w+1)*h:=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,←Nat.left_distrib]
 congr 1
 omega
theorem column_top(b w h H:ℕ):
  (min b w+1)*(h-H-d₀*b)+d₀*(b*(min b w+1))+(min b w+1)*H ≤
   (min b w+1)*h+(w+1)*(d₀*b+H-h):=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),←Nat.left_distrib,←Nat.left_distrib]
 have he:h-H-d₀*b+d₀*b+H=h+(d₀*b+H-h):=by omega
 rw[he,mul_add]
 exact Nat.add_le_add_left
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem layer_ceiling_one{b w h H:ℕ}(hh:d₀*b+H≤h+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*(d₀*b+H-h):=by
 rw[layers,cols,weights,mul_sum,sum_mul,sum_mul,
  ←sum_add_distrib,←sum_add_distrib,sum_range_succ,sum_range_succ]
 conv_rhs=>rw[add_assoc]
 refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi=>column_exact w ?_))
  (column_top ..)
 have hi':=Nat.mul_le_mul_left d₀ (mem_range.mp hi)
 rw[Nat.mul_succ] at hi'
 omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem layer_ceiling{b w h H:ℕ}(hh:d₀*b+H≤h+d₀+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)):=by
 cases b with
 | zero=>
  have ht:=column_top 0 w h H
  have ha:=Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
  simp only[layers,cols,weights,sum_range_succ,sum_range_zero,zero_add]
  linarith only[ht,ha]
 | succ b=>
  have hc:d₀*b+H≤h+d₀:=by
   rw[Nat.mul_succ] at hh
   omega
  have hl:=layer_ceiling_one (w:=w) hc
  have ht:=column_top (b+1) w h H
  have hs:d₀*(b+1)+H-h-d₀=d₀*b+H-h:=by
   rw[Nat.mul_succ]
   omega
  rw[hs]
  simp only[layers,cols,weights,sum_range_succ] at hl ⊢
  linarith only[hl,ht]
theorem layers_cut{b w h x H:ℕ}(hb:4≤b)(hw:1≤w)
  (hh:d₀*b+x≤h+d₀+d₀)(hx:4*d₀+x≤H):
  layers (b-4) (w-1) (h-H)+d₀*weights (b-4) (w-1) +
   cols (b-4) (w-1)*(4*d₀+x) ≤
    cols (b-4) (w-1)*h+w*((d₀*b+x-h)+(d₀*b+x-h-d₀)):=by
 have he:d₀*(b-4)+(4*d₀+x)=d₀*b+x:=by
  rw[←add_assoc,Nat.mul_comm 4,←Nat.mul_add,Nat.sub_add_cancel hb]
 have hl:=layer_ceiling (w:=w-1) (show d₀*(b-4)+(4*d₀+x)≤h+d₀+d₀ by rwa[he])
 rw[Nat.sub_add_cancel hw,he] at hl
 exact(Nat.add_le_add_right (Nat.add_le_add_right
  (layers_mono (Nat.sub_le_sub_left hx _)) _) _).trans hl
end

/- QuartzMissStage -/
section
structure Stage extends Plate where
 l:ℕ
 k:ℕ
 ν:ℕ
 f₄:ℕ
 p₄:ℕ
 miss:ℕ
 upper:ℕ
 lower:ℕ
 saved:ℕ
namespace Stage
variable(d:Stage)
def scheme(q:I→ℕ):=Miss.plan q d.B d.w d.m d.u d.l
def altitude(q:I→ℕ)(a:ℕ):=Miss.depth q d.m d.u d.l d.k a d.μ d.ν
/-- The moving case bounds the number of fourth contacts by the
height excess, at most 131073 plus the number of fifth contacts. -/
def fourthCap:=min sites (131073+d.hi)
def omitted:=(d.fourthCap+d.ν)/(d.ν+1)
def allFees(j n:ℕ):=d.total j+n*d.f₄
def subFees(j n:ℕ):=d.small j+n*d.p₄
structure Safe:Prop where
 base:d.toPlate.Safe
 short:d.l≤4
 low:4≤d.k
 high:d.k≤128
 width:d.w≤64
 miss:d.miss≤100000
 upper:d.upper≤1000000
 depth:d.m*target+(d.u+d.l)*sites+d.k*21100≤80000000
 rate:(10000+89000*(d.jet-1))*(d.s+d.w)+10000*(d.dropped+d.omitted)≤10000*391970
structure Match:Prop where
 base:d.toPlate.Match
 full:area d.B d.w (d.m+d.l)=d.f+d.f₄
 small:area (d.B-4) (d.w-1) (d.m+d.l-4)+d.v+d.y=d.F+d.p₄
 rank:area d.B d.w d.l=d.miss
 upper:(d.w+1)*tri d.k=d.upper
 lower:d.w*tri (d.k-4)=d.lower
 saved:Fibre.saving d.B d.w d.l=d.saved
def Budget(r a m b j n x h:ℕ):Prop:=
 d.s*(d.allFees j n+d₀*d.H+a*d.upper)+(d.s+d.B)*(n*d.miss) +
  r*(d.c*h+d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀))+m*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.subFees j n+d₀*d.t+d.c*(4*d₀+x)+a*d.lower)+n*d.saved
def Accounts(a m b j n x h:ℕ):Prop:=
 d₀*d.B+x≤h+d₀+d₀∧d.Budget d.s a m b j n x h∧d.Budget (d.s-1) a m b j n x h
theorem full_at(hm:d.Match)(i:ℕ):
  area d.B d.w (need i d.m d.u d.l) =
   d.f+(if 5≤ i then d.e else 0)+if i=4 then d.f₄ else 0:=by
 by_cases hi:i=4
 · simpa[hi,need,alt] using hm.full
 · simpa[hi,need,alt] using d.toPlate.fee_at hm.base i
theorem sub_at(hm:d.Match){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0)+(if i=4 then d.p₄ else 0) ≤
  area (d.B-4) (d.w-1) (need i d.m d.u d.l-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0):=by
 by_cases he:i=4
 · simpa[he,need,alt] using hm.small.ge
 · simpa[he,need,alt] using d.toPlate.sub_at hm.base hi
theorem max_at(hs:d.Safe)(hm:d.Match){i:ℕ}(hi:i≤5):
  area d.B d.w (need i d.m d.u d.l) +
  area (d.B-4) (d.w-1) (need i d.m d.u d.l-i)≤10000000:=by
 by_cases he:i=4
 · have hu:=hs.base.2.2.2.2.1
   have hl:=hs.short
   have hh:need i d.m d.u d.l=d.m+d.l:=by simp[need,he,alt]
   rw[hh]
   refine(Nat.add_le_add (Plan.area_mono (Nat.add_le_add_left (show d.l≤d.u by omega) d.m))
    (Plan.area_mono (show d.m+d.l-i≤d.m+d.u-5 by omega))).trans ?_
   exact d.toPlate.max_at hs.base hm.base (i:=5) le_rfl
 · simpa[he,need,alt] using d.toPlate.max_at hs.base hm.base hi
end Stage
end
namespace Stage
variable(d:Stage)

/- QuartzMissFee -/
section
theorem full(hm:d.Match)(q:I→ℕ):
  (d.scheme q).fullFee=d.allFees (cnt q 5) (quartic q):=by
 simp only[Scheme.fullFee,scheme,Miss.plan,d.full_at hm,sum_add_distrib,
  ←sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rfl
theorem sum_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)
  (hs:d.Safe)(hm:d.Match){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (need (q i) d.m d.u d.l)) +
  (∑i,area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact Plate.sum_abstract _ _ (fun i=>d.max_at hs hm (hq i))
theorem sum_bound(hs:d.Safe)(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  (d.scheme q).fullFee+(d.scheme q).subFee q≤262144*10000000:=by
 simp only[Scheme.fullFee,Scheme.subFee,scheme,Miss.plan]
 exact d.sum_generic (by rw[IRSProfile.card_index]) hs hm hq
theorem sub_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=sites)(hm:d.Match)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  sites*d.F+(univ.filter fun i=>5≤q i).card*d.p +
   (univ.filter fun i=>q i=4).card*d.p₄ ≤
   (∑i,area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.sub_at hm (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem small(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  d.subFees (cnt q 5) (quartic q)≤(d.scheme q).subFee q+cnt q 3*d.v+cnt q 4*d.y:=by
 simp only[subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
 exact d.sub_generic (by rw[IRSProfile.card_index]) hm hq
theorem interior(hs:d.Safe)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.Budget r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).fullFee+a*d.upper)+(d.s+d.B)*(quartic q*d.miss) +
   r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*((d.scheme q).subFee q+a*d.lower)+quartic q*d.saved:=by
 have hc:=layers_cut hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=layer_floor d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.small hm hq
 rw[d.full hm]
 unfold Budget at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
end

/- QuartzMissCheck -/
section
theorem error_bound{q:I→ℕ}(hs:d.Safe)(hm:d.Match)
  (hq:∀i,q i≤5){a E:ℕ}(ha:a≤21100)(hE:2130706434≤E):
  d.B*((d.scheme q).fullFee+(d.scheme q).subFee q+a*d.upper+quartic q*d.miss)
   + (d.w+1)*d.k*(d.k*100000000)<1000000*E:=by
 have hn:quartic q≤262144:=by
  have hh:=count_four q
  have hl:=cnt_le q 4
  unfold sites at *
  omega
 have hx:=Nat.mul_le_mul hs.base.2.1 (Nat.add_le_add
  (Nat.add_le_add (d.sum_bound hs hm hq) (Nat.mul_le_mul ha hs.upper))
  (Nat.mul_le_mul hn hs.miss))
 have hy:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hs.width 1) hs.high)
  (Nat.mul_le_mul_right 100000000 hs.high)
 exact(Nat.add_le_add hx hy).trans_lt (by omega)
theorem combine{s E e L M F G b α β c τ γ:ℕ}(hs:1≤ s)
  (he:e≤E)(ht:b*(F+G+α+c)+τ<1000000*E)
  (hc:γ≤b*c)
  (h₀:s*(F+α)+(s+b)*c+s*M+1000000≤ s*L+s*(G+β)+γ)
  (h₁:s*(F+α)+(s+b)*c+(s-1)*M+1000000≤ s*L+(s-1)*(G+β)+γ):
  (s*E-e)*M+(s*E+b)*F+((s*E+b)*α+τ)+((s*E+b+b*E)*c-E*γ) <
    s*E*L+(s*E-e-b)*G+(s*E-e)*β:=by
 have h₂:e≤ s*E:=he.trans (Nat.le_mul_of_pos_left E hs)
 have h₃:(s*E-e)*G≤(s*E-e-b)*G+b*G:=by
  rw[Nat.sub_mul (s*E-e) b G]
  omega
 have h₅:=Nat.mul_le_mul_left (E-e) h₀
 have h₆:=Nat.mul_le_mul_left e h₁
 have hγ:E*γ≤(s*E+b+b*E)*c:=by
  refine(Nat.mul_le_mul_left E hc).trans ?_
  rw[←mul_assoc,mul_comm E b]
  exact Nat.mul_le_mul_right c (Nat.le_add_left ..)
 zify [hs,h₂,he,hγ] at h₅ h₆ h₃ ht ⊢
 linarith only[h₃,ht,h₅,h₆]
theorem fee_eq(hm:d.Match)(S a:ℕ):
  Congruence.fee d.k d.w S a=S*(a*d.upper)+(d.w+1)*d.k*(d.k*100000000):=by
 rw[Congruence.fee,←hm.upper]
 ring
theorem rebate_eq(hm:d.Match)(S a:ℕ):
  Congruence.rebate d.k d.w S a=S*(a*d.lower):=by
 rw[Congruence.rebate,←hm.lower]
 ring
theorem budget(hs:d.Safe)(hm:d.Match){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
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
  (d.interior hs hm hq hc.1 hh hc.2.1) (d.interior hs hm hq hc.1 hh hc.2.2)
end

/- QuartzMissPrice -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem gap:d.fourthCap≤(d.ν+1)*d.omitted:=by
 have hh:=Nat.div_add_mod (d.fourthCap+d.ν) (d.ν+1)
 have ht:(d.fourthCap+d.ν)%(d.ν+1)<d.ν+1:=Nat.mod_lt _ (Nat.succ_pos d.ν)
 unfold omitted
 omega
theorem discard{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:Solves g Γ P)(hn:cnt q 4≤d.fourthCap):
  (bad d.ν P A q g Γ).card≤d.omitted*E:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.ν)
 rw[←Nat.mul_assoc]
 exact(bad_price hi hu hv he hh hf d.ν).trans
  (Nat.mul_le_mul_right _ (hn.trans d.gap))
theorem retain{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:Solves g Γ P)(hk:cnt q 5≤d.hi)(hn:cnt q 4≤d.fourthCap):
  ∃Δ⊆Γ,Γ.card-Δ.card≤(d.dropped+d.omitted)*E ∧
   (∀z∈Δ,lost₄ A (g z) (label z) q≤d.μ) ∧
   (∀z∈Δ,lost P A q (g z) (label z)≤d.ν):=by
 let Λ:=Γ.filter fun z=> ¬d.μ<lost₄ A (g z) (label z) q
 let Δ:=Λ.filter fun z=> ¬d.ν<lost P A q (g z) (label z)
 have hΛ:Λ⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Λ:=filter_subset ..
 have h₁:(bad₄ d.μ A q g Γ).card+Λ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have h₂:(bad d.ν P A q g Λ).card+Δ.card=Λ.card:=
  card_filter_add_card_filter_not _
 refine⟨Δ,hΔ.trans hΛ,?_,fun _ hz=>le_of_not_gt (mem_filter.mp (hΔ hz)).2,
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2⟩
 have ht:=d.toPlate.discard hh hi hu hv he hf hk
 have hs:=d.discard hh hi hu hv he (Γ:=Λ) (g:=g) (fun z hz=>hf z (hΛ hz)) hn
 rw[add_mul]
 omega
theorem bounds(hs:d.Safe)(ha:a≤21100)(hE:2130706434≤E)
  (hx:ht P≤900000)(q:I→ℕ):
  Bounds (d.scheme q) P d.k (d.s*E) (d.altitude q a):=by
 have hg:d.k≤d.s*E:=hs.high.trans ((show 128≤E by omega).trans
  (Nat.le_mul_of_pos_left _ hs.base.2.2.2.1))
 refine⟨⟨hs.base.1,hs.base.2.2.1⟩,hs.base.2.2.2.2.2.1,hs.low,hs.high.trans
  Dp,hg.trans (Nat.le_add_right ..),hx,?_⟩
 have hn:quartic q≤ sites:=by have:=count_four q;have:=cnt_le q 4;omega
 have he:=hs.depth
 rw[add_mul,←add_assoc] at he
 exact(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
  (Nat.mul_le_mul_left d.u ((Nat.sub_le ..).trans (cnt_le q 5))) _)
  (Nat.mul_le_mul_left d.l ((Nat.sub_le ..).trans hn))) (Nat.mul_le_mul_left d.k ha)).trans he
theorem price(hs:d.Safe)(hm:d.Match)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hq:∀i,q i≤5)(hk:cnt q 5≤d.hi)(hx:ht P≤900000)
  (hfour:cnt q 4≤d.fourthCap)
  (hc:d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
   (ht P-4*d₀) (d.altitude q a)):Γ.card≤391972*E:=by
 obtain⟨Δ,hΔ,hcost,hl,hr⟩:=d.retain hprofile hi hu.le hv he hz hk hfour
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hd:=d.budget hs hm hq ha hE (show degreeOf 3 P≤E by omega) (quartic_ht hu) hc
 have ht:=reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end

/- QuartzMissMotion -/
section
def Motion(a m n j x:ℕ):Prop:=
 m≤ sites∧n≤x∧x≤131073+j∧x≤n+5526+2*a ∧
  m+j+n≤d₀+5526+2*a+2*x
def Valid:Prop:=
 ∀(a m n j t x h:ℕ),
  d.lo≤j→j≤d.hi→a≤21100→Motion a m n j x→t+j=n →
  d.m*target+d.u*j+d.l*t+d.k*a≤h+d.u*d.μ+d.l*d.ν →
  d.Accounts a m n j t x h
theorem lower_bound(q:I→ℕ)(a:ℕ):
  d.m*target+d.u*cnt q 5+d.l*quartic q+d.k*a≤d.altitude q a+d.u*d.μ+d.l*d.ν:=by
 rw[altitude,Miss.depth,Nat.mul_sub,Nat.mul_sub]
 omega
theorem motion{a m n j x b:ℕ}(hm:m≤ sites)(hn:n≤x)
  (ho:d₀+3*x< m+j+n+n)
  (hb:b≤a+5526)(hr:m+j+n≤d₀+b+a+2*x):
  Motion a m n j x:=by
 unfold Motion
 unfold sites d₀ at *
 omega
theorem cap{m n j H:ℕ}(hm:m≤ sites)(hn:n≤ sites)(hj:j≤ sites)
  (ho:d₀+3*(H-4*d₀)< m+j+n+n):H≤900000:=by
 unfold sites d₀ at *
 omega
end

/- QuartzMissOne -/
section
def motionThreshold:Stage:=⟨⟨91,25,66,210,240,0,95,175,2067,106236,1900,93400,41561,422695,37700,1300,1275,386375⟩,2,26,55,2859,2575,53,9126,6325,676⟩
theorem motionThreshold_safe:motionThreshold.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionThreshold_match:motionThreshold.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionThreshold_valid:motionThreshold.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionThreshold]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end

/- QuartzMissBridge -/
section
def motionBridge:Stage:=⟨⟨83,23,60,210,266,0,175,700,1740,81640,1587,70909,31684,356476,28474,1081,1058,323311⟩,2,26,50,2399,2139,49,8424,5819,576⟩
theorem motionBridge_safe:motionBridge.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionBridge_match:motionBridge.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionBridge_valid:motionBridge.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionBridge]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end

/- QuartzMissTwo -/
section
def motionTwo:Stage:=⟨⟨69,18,49,170,336,0,700,5000,1159,44916,1035,37794,17005,191900,14898,693,675,170166⟩,2,26,60,1577,1368,39,6669,4554,361⟩
theorem motionTwo_safe:motionTwo.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionTwo_match:motionTwo.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionTwo_valid:motionTwo.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionTwo]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end

/- QuartzMissThree -/
section
def motionThree:Stage:=⟨⟨57,17,35,239,389,80,5000,262144,891,28938,782,23647,7770,207426,6545,425,408,180999⟩,2,26,180,1008,833,37,6318,4301,324⟩
theorem motionThree_safe:motionThree.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionThree_match:motionThree.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionThree_valid:motionThree.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionThree]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end

/- QuartzMissMoving -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem schedules(j:ℕ)(hj:j≤ sites)(hs:¬ j≤95):
  ∃d:Stage,d.Safe∧d.Match∧d.Valid∧d.lo≤j∧j≤d.hi:=by
 by_cases h₁:j≤175
 · exact⟨motionThreshold,motionThreshold_safe,motionThreshold_match,motionThreshold_valid,
    (lt_of_not_ge hs).le,h₁⟩
 by_cases h₀:j≤700
 · exact⟨motionBridge,motionBridge_safe,motionBridge_match,motionBridge_valid,
    (lt_of_not_ge h₁).le,h₀⟩
 by_cases h₂:j≤5000
 · exact⟨motionTwo,motionTwo_safe,motionTwo_match,motionTwo_valid,
    (lt_of_not_ge h₀).le,h₂⟩
 exact⟨motionThree,motionThree_safe,motionThree_match,motionThree_valid,
  (lt_of_not_ge h₂).le,hj⟩
theorem moving(hj0:¬ cnt q 5≤95)(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (hord:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4≤ht P-4*d₀)
  (hr:cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀)):
  Γ.card≤391972*E:=by
 obtain⟨e,hs,hm,hv',hl,hj⟩:=schedules (cnt q 5) (cnt_le q 5) hj0
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hc:=motion (cnt_le q 3) hn hord (show B.natDegree≤a+5526 by have:=hh.upper;omega) hr
 have hx:=cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
 have hn':cnt q 4≤e.fourthCap:=by
  exact le_min (cnt_le q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
 exact e.price hs hm hh ho hΓ hg hi hu hv hprofile hz he hE hq hj hx hn'
  (hv' _ _ _ _ _ _ _ hl hj ha hc (count_four q) (e.lower_bound q a))
end
end Stage
end
end Miss
end
namespace Axis
open Sheet
namespace Shared
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}

/- QuartzShared -/
section
abbrev Poly:=Polynomial L
structure Standard(P:Panel) where
 Q:Poly
 N:L→ Poly
 nonzero:Q≠0
 degQ:Q.natDegree≤2*(ht P-4*d₀)
 primitive:∀d:Poly,d∣Q→d∣N 0→d∣N 1→IsUnit d
 affine:∀z,N z=N 0+Polynomial.C z*(N 1-N 0)
 identity:∀z,Q*sample 0 z (tip P)=N z*sample 0 z (crown P)
theorem standard(C:Centered P):Nonempty (Standard P):=by
 let G:=GCDMonoid.gcd C.D (GCDMonoid.gcd (-C.N 0) (-C.N 1))
 have h₀:G∣C.D:=gcd_dvd_left _ _
 have h₁:G∣ -C.N 0:=(gcd_dvd_right ..).trans (gcd_dvd_left ..)
 have h₂:G∣ -C.N 1:=(gcd_dvd_right ..).trans (gcd_dvd_right ..)
 obtain⟨Q,hq⟩:=h₀
 obtain⟨U,hu⟩:=h₁
 obtain⟨V,hv⟩:=h₂
 have hG:=left_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
 have hn:=right_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
 let N:=fun z:L=>U+Polynomial.C z*(V-U)
 have hU:N 0=U:=by simp[N]
 have hV:N 1=V:=by simp[N]
 have he (z:L): -C.N z=G*N z:=by
  rw[C.affine z]
  unfold N
  linear_combination (1-Polynomial.C z)*hu+Polynomial.C z*hv
 refine⟨⟨Q,N,hn,(Polynomial.natDegree_le_of_dvd
  (show Q∣C.D by rw[hq];exact dvd_mul_left ..) C.nonzero).trans C.degD,
  ?_,fun z=>by rw[hU,hV],?_⟩⟩
 · intro d hd h₁ h₂
   rw[hU] at h₁
   rw[hV] at h₂
   have h:G*d∣G:=dvd_gcd (by rw[hq];exact mul_dvd_mul_left _ hd)
    (dvd_gcd (by rw[hu];exact mul_dvd_mul_left _ h₁)
     (by rw[hv];exact mul_dvd_mul_left _ h₂))
   exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hG).mp (by rw[mul_one];exact h))
 · intro z
   apply mul_left_cancel₀ hG
   rw[←mul_assoc,←mul_assoc,←he,←hq,neg_mul]
   exact eq_neg_of_add_eq_zero_left (C.identity z)
namespace Standard
variable(D:Standard P)
theorem pair(hne:z≠y){d:Poly}(hd:d∣D.Q)
  (hz:d∣D.N (label z))(hy:d∣D.N (label y)):IsUnit d:=by
 rw[D.affine] at hz hy
 have hu:IsUnit (Polynomial.C (label z-label y)):=
  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne hne))).map Polynomial.C
 have hl:d∣D.N 1-D.N 0:=by
  apply hu.dvd_mul_left.mp
  rw[map_sub,sub_mul]
  simpa only[add_sub_add_left_eq_sub] using dvd_sub hz hy
 have h₀:=(dvd_add_left (dvd_mul_of_dvd_right hl _)).mp hz
 exact D.primitive _ hd h₀ ((dvd_sub_left h₀).mp hl)
end Standard
end

/- QuartzSharedRegular -/
section
namespace Standard
variable(D:Standard P)
def regular(z:K):=IsRelPrime D.Q (D.N (label z))∧sample 0 (label z) (crown P)≠0
theorem thin(Γ:Finset K):
  (Γ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))).card≤D.Q.natDegree:=by
 let Δ:=Γ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))
 let J:=fun i:Δ=>GCDMonoid.gcd D.Q (D.N (label i.val))
 have hp:Pairwise fun i j:Δ=>IsCoprime (J i) (J j):=by
  intro i j hi
  apply IsRelPrime.isCoprime
  intro d hd he
  exact D.pair (fun h=>hi (Subtype.ext h)) (hd.trans (gcd_dvd_left ..))
   (hd.trans (gcd_dvd_right ..)) (he.trans (gcd_dvd_right ..))
 have hd:(∏i,J i)∣D.Q:=
  Fintype.prod_dvd_of_coprime hp (fun i=>gcd_dvd_left ..)
 have hdeg:=Polynomial.natDegree_le_of_dvd hd D.nonzero
 have hn (i:Δ):J i≠0:=ne_zero_of_dvd_ne_zero D.nonzero (gcd_dvd_left ..)
 rw[Polynomial.natDegree_prod _ _ (fun i _=>hn i)] at hdeg
 have h₁ (i:Δ):1≤(J i).natDegree:=by
  by_contra! hz
  have h:IsUnit (J i):=by
   have he:=Polynomial.eq_C_of_natDegree_eq_zero (show(J i).natDegree=0 by omega)
   have hn':=hn i
   rw[he] at hn' ⊢
   exact(isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
  exact(mem_filter.mp i.property).2 (gcd_isUnit_iff_isRelPrime.mp h)
 have h₂:=(sum_le_sum (s:=univ) (fun i _=>h₁ i)).trans hdeg
 simpa[Δ] using h₂
theorem get_root(h:D.regular z):
  ∃W:Root P (label z),W.Q=D.Q∧W.N=D.N (label z):=by
 have hd:D.Q∣sample 0 (label z) (crown P):=by
  apply h.1.dvd_of_dvd_mul_left
  rw[←D.identity]
  exact dvd_mul_right ..
 obtain⟨R,hR⟩:=hd
 have hr:=right_ne_zero_of_mul (hR.symm.trans_ne h.2)
 have hl:R*D.Q=sample 0 (label z) (crown P):=by rw[hR,mul_comm]
 have hn:R*D.N (label z)=sample 0 (label z) (tip P):=by
  apply mul_left_cancel₀ D.nonzero
  rw[D.identity,hR]
  ring
 have hq:R.natDegree+D.Q.natDegree≤ht P-4*d₀:=by
  rw[←Polynomial.natDegree_mul hr D.nonzero,hl]
  exact(sample_degree (f:=0) (by simp) _ _).trans (crown_ht P)
 have hu:R.natDegree+(D.N (label z)).natDegree≤d₀+(ht P-4*d₀):=by
  by_cases he:D.N (label z)=0
  · rw[he,Polynomial.natDegree_zero]
    omega
  rw[←Polynomial.natDegree_mul hr he,hn]
  exact(sample_degree (f:=0) (by simp) _ _).trans
   ((tip_ht P).trans (by unfold d₀;omega))
 exact⟨⟨D.Q,D.N (label z),R,D.nonzero,hr,h.1,hl,hn,hq,hu⟩,rfl,rfl⟩
end Standard
end

/- QuartzSharedLink -/
section
structure Link(P:Panel) (z y:K) where
 W:Root P (label z)
 Y₀:Root P (label y)
 same:Y₀.Q=W.Q
 b:Poly
 f:Poly
 g:Poly
 d:Poly
 bn:b≠0
 gluing:b*(f*W.N-g*Y₀.N)=W.Q*d
namespace Link
variable{U:Root P (label z)}{T:Root P (label y)}
def join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0):Link P z y where
 W:=U
 Y₀:=T
 same:=hs
 b:=Sheet.lift B
 f:=Sheet.lift (F y)
 g:=Sheet.lift (F z)
 d:=Sheet.lift (F z)*datum B V w y-Sheet.lift (F y)*datum B V w z
 bn:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 gluing:=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero U.r_ne T.r_ne) U.q_ne)
  unfold wedge rawTip rawLead at hw
  rw[←U.low,←T.low,←U.lead,←T.lead,hs] at hw
  linear_combination hw
variable(J:Link P z y)
def drift(u v:Poly):=J.d+J.b*(J.f*u-J.g*v)
def up(u:Poly):=J.f*J.W.adjust u
def down(v:Poly):=J.g*J.Y₀.adjust v
theorem agree(u v:Poly):J.b*(J.up u-J.down v)=J.W.Q*J.drift u v:=by
 unfold drift up down Root.adjust
 rw[J.same]
 linear_combination J.gluing
def near(A:Frame)(z:K):Poly:=Polynomial.C (A.c (label z))
def At(A:Frame):Prop:=
 Polynomial.X-Polynomial.C A.α∣J.drift (near A z) (near A y)
theorem at_join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  (join h hs hw).At (frame r B V F w i):=by
 unfold At drift near
 dsimp only[join]
 have hh:=dvd_sub (dvd_mul_of_dvd_right (touching h y i) (Sheet.lift (F z)))
  (dvd_mul_of_dvd_right (touching h z i) (Sheet.lift (F y)))
 convert hh using 1
 ring
theorem base_at(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  IsCoprime (Polynomial.X-Polynomial.C (frame r B V F w i).α) (join h hs hw).b:=
 (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>lift_clean h.sites i (Polynomial.dvd_iff_isRoot.mp hd)
structure Size(a b:ℕ):Prop where
 base:J.b.natDegree=b
 up:J.f.natDegree≤a
 down:J.g.natDegree≤a
 bias:J.d.natDegree≤b+a
theorem join_size(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t):
  (join h hs hw).Size a B.natDegree:=by
 have hd (z:K):(datum B V w z).natDegree≤B.natDegree:=by
  refine(Polynomial.natDegree_C_mul_le ..).trans ?_
  rw[lift_degree]
  exact(Polynomial.natDegree_mod_lt V (Nat.ne_of_gt h.width)).le
 have hf (z:K) (ht:z∈t):(Sheet.lift (F z)).natDegree≤a:=by
  rw[lift_degree,h.height z ht]
 refine⟨lift_degree _,hf y hy,hf z hz,?_⟩
 rw[add_comm]
 exact(Polynomial.natDegree_sub_le ..).trans (max_le
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf z hz) (hd y)))
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf y hy) (hd z))))
end Link
end
end
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}

/- QuartzSharedForm -/
section
def blend(u v:Poly):=
 (J.W.R*J.up u)*(J.Y₀.R*J.up u)+(J.W.R*J.up u)*(J.Y₀.R*J.down v) +
  (J.W.R*J.down v)*(J.Y₀.R*J.down v)
def form(u v:Poly):=
 6*J.b*(J.f^3*(J.Y₀.R*J.Y₀.Q)*sample u (label z) (slope P) -
  J.g^3*(J.W.R*J.W.Q)*sample v (label y) (slope P)) -
 6*J.b*(J.f^2*(J.Y₀.R*J.up u)*sample u (label z) (mixed P) -
  J.g^2*(J.W.R*J.down v)*sample v (label y) (mixed P)) +
 2*J.drift u v*J.blend u v
def phase:=J.b*(J.f^3*J.Y₀.R*J.W.I₀-J.g^3*J.W.R*J.Y₀.I₀)
theorem compare(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.W.Q*J.form u v=J.phase:=by
 unfold form phase blend
 rw[J.W.identity hu hv u,J.Y₀.identity hu hv v,J.same]
 have he:=J.agree u v
 have h:=congrArg (fun t=>2*J.W.R*J.Y₀.R*(J.up u^2+J.up u*J.down v+J.down v^2)*t) he
 dsimp only[up,down] at h ⊢
 linear_combination -h
theorem offset (hu:jdeg P≤4) (hv:degreeOf 1 P≤1) (u v:Poly) :
  J.form 0 0=J.form u v:=by
 apply mul_left_cancel₀ J.W.q_ne
 rw [J.compare hu hv,J.compare hu hv]
theorem phase_of_form(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:J.form 0 0=0):
  J.f^3*J.Y₀.R*J.W.I₀=J.g^3*J.W.R*J.Y₀.I₀:=by
 apply sub_eq_zero.mp
 apply(mul_eq_zero.mp (show J.phase=0 by rw[←J.compare hu hv 0 0,h,mul_zero])).resolve_left J.bn
end

/- QuartzSharedTerms -/
section
theorem up_zero:J.up 0=J.f*J.W.N:=by rw[up,Root.adjust,mul_zero,add_zero]
theorem down_zero:J.down 0=J.g*J.Y₀.N:=by rw[down,Root.adjust,mul_zero,add_zero]
theorem drift_zero:J.drift 0 0=J.d:=by rw[drift,mul_zero,mul_zero,sub_zero,mul_zero,add_zero]
variable{J}
theorem deg_mul{A B:Poly}{n m:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤ m):(A*B).natDegree≤n+m:=
 Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
theorem deg_both{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A-B).natDegree≤n:=
 (Polynomial.natDegree_sub_le ..).trans (max_le ha hb)
theorem deg_more{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A+B).natDegree≤n:=
 Polynomial.natDegree_add_le_of_degree_le ha hb
theorem deg_pow{A:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (m:ℕ):(A^m).natDegree≤ m*n:=by
 rw[Polynomial.natDegree_pow]
 exact Nat.mul_le_mul_left _ ha
theorem deg_cross{M N R:Poly}(h:J.Size a b)
  (hm:(R*J.W.Q).natDegree≤ht P-4*d₀)
  (hn:(R*N).natDegree≤a+(d₀+(ht P-4*d₀)))
  (he:J.b*(M-N)=J.W.Q*J.d∨J.b*(N-M)=J.W.Q*J.d):
  (R*M).natDegree≤a+(d₀+(ht P-4*d₀)):=by
 by_cases h₀:R*M=0
 · rw[h₀,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 have hh:(J.b*(R*M)).natDegree≤b+(a+(d₀+(ht P-4*d₀))):=by
  have hd:=(deg_mul hm h.bias).trans
   (show ht P-4*d₀+(b+a)≤b+(a+(d₀+(ht P-4*d₀))) by omega)
  have hs:=deg_mul h.base.le hn
  rcases he with he|he
  · rw[show J.b*(R*M)=J.b*(R*N)+(R*J.W.Q)*J.d by linear_combination R*he]
    exact deg_more hs hd
  · rw[show J.b*(R*M)=J.b*(R*N)-(R*J.W.Q)*J.d by linear_combination -R*he]
    exact deg_both hs hd
 rw[Polynomial.natDegree_mul J.bn h₀,h.base] at hh
 omega
theorem terms(h:J.Size a b):
  let n:=a+(d₀+(ht P-4*d₀))
  (J.W.R*J.up 0).natDegree≤n∧(J.Y₀.R*J.down 0).natDegree≤n ∧
   (J.Y₀.R*J.up 0).natDegree≤n∧(J.W.R*J.down 0).natDegree≤n:=by
 have h₁:(J.W.R*J.up 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.up_zero,mul_left_comm]
  exact deg_mul h.up (Polynomial.natDegree_mul_le.trans J.W.degN)
 have h₂:(J.Y₀.R*J.down 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.down_zero,mul_left_comm]
  exact deg_mul h.down (Polynomial.natDegree_mul_le.trans J.Y₀.degN)
 have he:=J.agree 0 0
 rw[J.drift_zero] at he
 have had:(J.Y₀.R*J.W.Q).natDegree≤ht P-4*d₀:=by
  rw[←J.same]
  exact Polynomial.natDegree_mul_le.trans J.Y₀.degQ
 exact⟨h₁,h₂,deg_cross h had h₂ (Or.inl he),
  deg_cross h (Polynomial.natDegree_mul_le.trans J.W.degQ) h₁ (Or.inr he)⟩
end

/- QuartzSharedHeight -/
section
variable{J}
theorem coeff_slope(h:4*d₀≤ht P)(z:L):
  (sample 0 z (slope P)).natDegree≤3*d₀+(ht P-4*d₀):=
 (sample_degree (f:=0) (by simp) _ _).trans
  ((ht_partial 1 (Or.inr rfl) P).trans (by omega))
theorem coeff_mixed(h:4*d₀≤ht P)(z:L):
  (sample 0 z (mixed P)).natDegree≤2*d₀+(ht P-4*d₀):=
 (sample_degree (f:=0) (by simp) _ _).trans ((mixed_ht P).trans (by omega))
theorem form_degree(h:J.Size a b)(hh:4*d₀≤ht P):
  (J.form 0 0).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 have h₆:((6:Poly)*J.b).natDegree≤b:=
  (deg_mul (show(6:Poly).natDegree≤0 by simp) h.base.le).trans (by omega)
 have h₂:((2:Poly)*J.drift 0 0).natDegree≤b+a:=by
  rw[J.drift_zero]
  exact(deg_mul (show(2:Poly).natDegree≤0 by simp) h.bias).trans (by omega)
 obtain⟨h₁,h₃,h₄,h₅⟩:=terms h
 unfold form blend
 apply deg_more
 · apply deg_both
   · exact(deg_mul h₆ (deg_both
      (deg_mul (deg_mul (deg_pow h.up 3) (Polynomial.natDegree_mul_le.trans J.Y₀.degQ))
       (coeff_slope hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 3) (Polynomial.natDegree_mul_le.trans J.W.degQ))
       (coeff_slope hh (label y))))).trans (by omega)
   · exact(deg_mul h₆ (deg_both
      (deg_mul (deg_mul (deg_pow h.up 2) h₄) (coeff_mixed hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 2) h₅) (coeff_mixed hh (label y))))).trans (by omega)
 · exact(deg_mul h₂ (deg_more (deg_more (deg_mul h₁ h₄)
    (deg_mul h₁ h₃)) (deg_mul h₅ h₃))).trans (by omega)
end

/- QuartzSharedLocal -/
section
variable{J}{A:Frame}{n s r m:ℕ}
abbrev knot(A:Frame):=Polynomial.X-Polynomial.C A.α
theorem product{d Q R:Poly}(hq:d^n∣Q)(hr:d^r∣R):d^(n+r)∣Q*R:=by
 rw[pow_add]
 exact mul_dvd_mul hq hr
theorem transferred{d R u v:Poly}(hb:IsCoprime d J.b)
  (hu:d^s∣R*J.up u∨d^s∣R*J.down v)
  (hr:d^r∣R)(hd:d∣J.drift u v)(hs:s≤r+1):
  d^s∣R*J.up u∧d^s∣R*J.down v:=by
 have hh:d^s∣R*J.up u-R*J.down v:=by
  apply hb.pow_left.dvd_of_dvd_mul_left
  rw[←mul_sub,mul_left_comm,J.agree,←mul_assoc]
  exact(pow_dvd_pow _ hs).trans (product (dvd_mul_of_dvd_left hr _)
   (show d^1∣ _ by rwa[pow_one]))
 rcases hu with hu|hu
 · exact⟨hu,(dvd_sub_right hu).mp hh⟩
 · exact⟨(dvd_sub_left hu).mp hh,hu⟩
theorem local_terms(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)(hs:s≤r+1):
  let u:=near A z
  let v:=near A y
  knot A^s∣J.W.R*J.up u∧knot A^s∣J.Y₀.R*J.down v ∧
   knot A^s∣J.Y₀.R*J.up u∧knot A^s∣J.W.R*J.down v:=by
 have h₁:knot A^s∣J.W.R*J.up (near A z):=by
  rw[up,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.W.cross A hu hv ht) _
 have h₂:knot A^s∣J.Y₀.R*J.down (near A y):=by
  rw[down,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.Y₀.cross A hu hv ht) _
 exact⟨h₁,h₂,(transferred hb (Or.inr h₂) hr' hat hs).1,
  (transferred hb (Or.inl h₁) hr hat hs).2⟩
theorem local_bound(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^(n+1+1)∣A.shift P)(ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)(hs:s≤r+1)
  (hm:m≤r+(n+1))(hm':m≤ s+n)(hm'':m≤1+(s+s)):
  knot A^m∣J.form 0 0:=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=local_terms hat hb hu hv ht hr hr' hs
 have h₅ (z:K):knot A^(n+1)∣sample (near A z) (label z) (slope P):=
  A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
 have h₆ (z:K):knot A^n∣sample (near A z) (label z) (mixed P):=
  A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
 rw[J.offset hu hv (near A z) (near A y),form,blend]
 apply dvd_add
 · apply dvd_sub
   · refine(pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
     · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr' _) _) (h₅ z)
     · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr _) _) (h₅ y)
   · refine(pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
     · exact product (dvd_mul_of_dvd_right h₃ _) (h₆ z)
     · exact product (dvd_mul_of_dvd_right h₄ _) (h₆ y)
 · exact(pow_dvd_pow _ hm'').trans (product
    (by rw[pow_one];exact dvd_mul_of_dvd_right hat _)
    (dvd_add (dvd_add (product h₁ h₃) (product h₁ h₂)) (product h₄ h₂)))
end

/- QuartzSharedIndex -/
section
variable{J}
theorem index{A:I→Frame}{q:I→ℕ}(hh:Exact A P q)
  (ha:Function.Injective fun i=>(A i).α)(hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (h:J.Size a b)(hat:∀i,J.At (A i))(hb:∀i,IsCoprime (knot (A i)) J.b)
  (hn:J.form 0 0≠0):
  2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 unfold cnt
 rw[←Root.unit_sum]
 refine(divisibility_bound ha hn _ ?_).trans (form_degree h (quartic_ht hu))
 intro i
 have h₀ (h₄:4≤q i):=(pow_dvd_pow _ h₄).trans (hh.vanish i)
 have h₁ (h₄:4≤q i):knot (A i)^1∣J.W.R:=by
  rw[pow_one];exact J.W.trace₄ (A i) hu.le hv (h₀ h₄)
 have h₂ (h₄:4≤q i):knot (A i)^1∣J.Y₀.R:=by
  rw[pow_one];exact J.Y₀.trace₄ (A i) hu.le hv (h₀ h₄)
 by_cases h₅:5≤q i
 · have he:Root.units (q i)=5:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₅).trans (hh.vanish i)
   rw[he]
   exact local_bound (n:=3) (hat i) (hb i) hu.le hv ht ((A i).tip_dvd₅ hv ht)
    (h₁ (by omega)) (h₂ (by omega)) Dp Dp Dp Dp
 by_cases h₄:4≤q i
 · have he:Root.units (q i)=3:=by unfold Root.units;split_ifs<;>omega
   rw[he]
   exact local_bound (n:=2) (hat i) (hb i) hu.le hv (h₀ h₄)
    ((A i).tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans (h₀ h₄)))
    (h₁ h₄) (h₂ h₄) Dp Dp Dp Dp
 by_cases h₃:3≤q i
 · have he:Root.units (q i)=2:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₃).trans (hh.vanish i)
   rw[he]
   exact local_bound (n:=1) (r:=0) (hat i) (hb i) hu.le hv ht
    ((A i).tip_dvd₃ hv ht) (by rw[pow_zero];exact one_dvd _)
    (by rw[pow_zero];exact one_dvd _) Dp Dp Dp Dp
 · have he:Root.units (q i)=0:=by unfold Root.units;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Link
end Shared
end Axis

/- QuartzSharedPlan -/
section
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable(d:Stage)
def motionShared:Stage:=⟨⟨100,24,73,86,230,80,0,262144,2225,123950,2052,109720,50525,179300,46072,1428,1404,163048⟩,2,30,175,3125,2832,51,11625,8424,625⟩
theorem motionShared_safe:motionShared.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionShared_match:motionShared.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionShared_valid{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+968≤b)(hb':b≤a+5526)
  (hm:m≤ sites)(hn:n≤ sites)(hj:j≤n)(ht:t+j=n)(hx:n+b≤x)
  (ho:d₀+3*x< m+j+n+n)(hi:2*m+n+2*j≤3*d₀+2*x+3*a+b)
  (hh:motionShared.m*target+motionShared.u*j+motionShared.l*t+motionShared.k*a ≤
   h+motionShared.u*motionShared.μ+motionShared.l*motionShared.ν):
  motionShared.Accounts a m n j t x h:=by
 simp only[Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionShared] at *
 have h₁:131071*100+x≤h+131071+131071:=by linarith
 by_cases hc:131071*100+x≤h
 · rw[Nat.sub_eq_zero_of_le hc,Nat.zero_sub]
   exact⟨h₁,by linarith,by linarith⟩
 have hd:(131071*100+x-h)+h=131071*100+x:=Nat.sub_add_cancel (le_of_not_ge hc)
 by_cases he:131071*100+x-h≤131071
 · rw[Nat.sub_eq_zero_of_le he]
   exact⟨h₁,by linarith,by linarith⟩
 have hf:(131071*100+x-h-131071)+131071=131071*100+x-h:=
  Nat.sub_add_cancel (le_of_not_ge he)
 exact⟨h₁,by linarith,by linarith⟩
end Stage
end Miss
end

/- QuartzSharedPrice -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
variable{f:Decoders}
open Miss.Stage
theorem price(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact (frame r B V F w) P q)(hp:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (ht:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4+B.natDegree≤Pressure.ht P-4*d₀)
  (hr:2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hm:=Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
 have hj:cnt q 5≤cnt q 4:=by have:=Miss.count_four q;omega
 exact motionShared.price motionShared_safe motionShared_match h ho hΓ hg hi hu hv hh hp he hE
  hq (cnt_le q 5) hm (cnt_le q 4) (motionShared_valid ha (show a+968≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) (cnt_le q 3) (cnt_le q 4) hj
   (Miss.count_four q) hn ht hr (motionShared.lower_bound q a))
theorem compatible(h:Input r g t B V F a w)
  (hh:Exact (frame r B V F w) P q)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (hc:¬2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q):
  (Link.join h hs hw).form 0 0=0:=by
 by_contra hn
 exact hc (Link.index hh hg.injective hu hv (Link.join_size h hs hw hz hy)
  (Link.at_join h hs hw) (Link.base_at h hs hw) hn)
end Shared
end Axis
end
end Pressure
end Quartz72
end
end
end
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
 refine⟨Δ,filter_subset ..,by omega,?_⟩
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
  (hc:204990*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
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
     (by omega)
 · exact(deg_mul h.bias (deg_more (deg_mul h₁ hv) (deg_mul h₃ hu))).trans (by omega)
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
     (by omega)
 · exact(deg_mul (deg_mul (deg_mul (deg_mul h₆ h.bias) (deg_pow h.down 2)) hu)
    (coeff_mixed hh (label y))).trans (by omega)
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
 exact(deg_mul (deg_pow h.bias 2) (le_refl _)).trans (by unfold d₀ at *;omega)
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
   omega
 rw[Polynomial.natDegree_mul hn hT] at h₂
 omega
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
def offset (q:I→ℕ):=cnt q 3-(sites-cnt q 2)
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
theorem joint_count{x m v n j a b:ℕ}(hb:a+968≤b)
  (hm:m≤ sites)(hn:n≤ sites)(hj:j≤n)(hx:n+b≤x)
  (hi:2*v+3*m+3*n+4*j≤8*d₀+5*x+6*a+2*b):
  2*sites+3*(m-(sites-v))+3*n+4*j≤8*d₀+5*x+6*a+2*b:=by
 unfold sites d₀ at *
 omega
theorem motionJoint_valid{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+968≤b)(hb':b≤a+5526)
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
 have hs:=joint_count (show a+968≤B.natDegree by have:=h.lower;omega) (cnt_le q 3) (cnt_le q 4) hj hn hr
 have hm':offset q≤ sites:=(Nat.sub_le ..).trans (cnt_le q 3)
 have ht':=lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
  (Nat.add_le_add_right (cnt_le q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
 exact motionJoint.extra_price motionJoint_safe motionJoint_match motionJoint_extra h ho hΓ hg hi hu hv hh hp he hE
  hq (cnt_le q 5) hm (cnt_le q 4) (motionJoint_valid ha (show a+968≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) hm' (cnt_le q 4) hj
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
   · rw[card_erase_of_mem ht];omega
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
  by have:=h.cap;omega,?_⟩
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
