import ProximityPrize.SubmissionLower.PriceKernel7114
import ProximityPrize.SubmissionLower.Arc003
import Mathlib.Algebra.Polynomial.Basis
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisResidual -/
section
namespace Iris71
structure Residual3(R:ℚ) where
 r₁:ℚ
 r₂:ℚ
 r₃:ℚ
 bound:r₁≤1
 step₂:r₂≤r₁
 step₃:r₃≤r₂
 rank:R≤r₃
 hodge₁:r₂≤r₁^2
 hodge₂:r₁*r₃≤r₂^2
structure Residual4(R:ℚ) extends Residual3 R where
 r₄:ℚ
 step₄:r₄≤r₃
 rank₄:R≤r₄
 hodge₃:r₂*r₄≤r₃^2
variable{R:ℚ}
theorem Residual3.pos₃(P:Residual3 R)(hR:0<R):0<P.r₃:=hR.trans_le P.rank
theorem Residual3.pos₂(P:Residual3 R)(hR:0<R):0<P.r₂:=
 (P.pos₃ hR).trans_le P.step₃
theorem Residual3.pos₁(P:Residual3 R)(hR:0<R):0<P.r₁:=
 (P.pos₂ hR).trans_le P.step₂
theorem Residual3.rank₂(P:Residual3 R)(hR:0<R):P.r₁*R≤P.r₂^2:=
 (mul_le_mul_of_nonneg_left P.rank (P.pos₁ hR).le).trans P.hodge₂
theorem Residual3.rank₁(P:Residual3 R)(hR:0<R):R≤P.r₁^3:=by
 apply le_of_mul_le_mul_left _ (P.pos₁ hR)
 calc
  P.r₁*R≤P.r₂^2:=P.rank₂ hR
  _≤(P.r₁^2)^2:=pow_le_pow_left₀ (P.pos₂ hR).le P.hodge₁ _
  _=P.r₁*P.r₁^3:=by ring
namespace Residual4
variable(P:Residual4 R)
theorem rank₂(hR:0<R):P.r₁^2*R≤P.r₂^3:=by
 have h₁:=P.toResidual3.pos₁ hR
 have h₂:=P.toResidual3.pos₂ hR
 have h₃:=P.toResidual3.pos₃ hR
 apply le_of_mul_le_mul_left _ h₂
 calc
  P.r₂*(P.r₁^2*R)=P.r₁^2*(P.r₂*R):=by ring
  _≤P.r₁^2*(P.r₂*P.r₄):=by gcongr;exact P.rank₄
  _≤P.r₁^2*P.r₃^2:=by gcongr;exact P.hodge₃
  _=(P.r₁*P.r₃)^2:=by ring
  _≤(P.r₂^2)^2:=by gcongr;exact P.hodge₂
  _=P.r₂*P.r₂^3:=by ring
theorem rank₃(hR:0<R):P.r₁*R^2≤P.r₃^3:=by
 have h₁:=P.toResidual3.pos₁ hR
 have h₂:=P.toResidual3.pos₂ hR
 have h₃:=P.toResidual3.pos₃ hR
 apply le_of_mul_le_mul_left _ h₃
 calc
  P.r₃*(P.r₁*R^2)=P.r₁*P.r₃*R^2:=by ring
  _≤P.r₂^2*R^2:=by gcongr;exact P.hodge₂
  _≤P.r₂^2*P.r₄^2:=by gcongr;exact P.rank₄
  _=(P.r₂*P.r₄)^2:=by ring
  _≤(P.r₃^2)^2:=pow_le_pow_left₀
   (mul_nonneg h₂.le (hR.le.trans P.rank₄)) P.hodge₃ _
  _=P.r₃*P.r₃^3:=by ring
theorem rank₁(hR:0<R):R≤P.r₁^4:=by
 apply le_of_mul_le_mul_left _ (pow_pos (P.toResidual3.pos₁ hR) 2)
 calc
  P.r₁^2*R≤P.r₂^3:=P.rank₂ hR
  _≤(P.r₁^2)^3:=pow_le_pow_left₀ (P.toResidual3.pos₂ hR).le P.hodge₁ _
  _=P.r₁^2*P.r₁^4:=by ring
theorem root_bounds{w:ℚ}(hR:0<R)(hw:0≤w)(hwR:w^4≤R):
  w≤P.r₁∧w^2≤P.r₂∧w^3≤P.r₃∧w^4≤P.r₄:=by
 have h₁:=le_of_pow_le_pow_left₀ (by decide:4≠(0:ℕ))
  (P.toResidual3.pos₁ hR).le (hwR.trans (P.rank₁ hR))
 refine⟨h₁, ?_, ?_,hwR.trans P.rank₄⟩
 · apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₂ hR).le
   calc
    (w^2)^3=w^2*w^4:=by ring
    _≤P.r₁^2*R:=by gcongr
    _≤P.r₂^3:=P.rank₂ hR
 · apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₃ hR).le
   calc
    (w^3)^3=w*(w^4)^2:=by ring
    _≤P.r₁*R^2:=by gcongr;exact hw.trans h₁
    _≤P.r₃^3:=P.rank₃ hR
theorem pre₃{z ρ:ℚ}(hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ^2):
  P.r₁*z≤P.r₃:=by
 have hR':=hρ.trans_lt hR
 have h₁:=P.toResidual3.pos₁ hR'
 apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₃ hR').le
 calc
  (P.r₁*z)^3=P.r₁^3*z^3:=by ring
  _≤P.r₁^3*ρ^2:=by gcongr
  _≤P.r₁*R^2:=by
   gcongr
   · exact pow_le_of_le_one h₁.le P.bound (by decide:3≠(0:ℕ))
  _≤P.r₃^3:=P.rank₃ hR'
theorem pre₂{z ρ:ℚ}(hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ):
  P.r₁*z≤P.r₂:=by
 have hR':=hρ.trans_lt hR
 have h₁:=P.toResidual3.pos₁ hR'
 apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₂ hR').le
 calc
  (P.r₁*z)^3=P.r₁^3*z^3:=by ring
  _≤P.r₁^3*ρ:=by gcongr
  _≤P.r₁^2*R:=by
   exact mul_le_mul (pow_le_pow_of_le_one h₁.le P.bound (by decide:2≤(3:ℕ))) hR.le hρ (sq_nonneg _)
  _≤P.r₂^3:=P.rank₂ hR'
def post(a d y:ℚ):ℚ:=
 (1-P.r₁)+a*(P.r₁-P.r₂)+a*d*(P.r₂-P.r₃) +
  a*d*y*(P.r₃-P.r₄)
def pre(y:ℚ):ℚ:=
 (P.r₁-P.r₂)+(P.r₂-P.r₃)+y*(P.r₃-P.r₄)
def postUpper(a d y w:ℚ):ℚ:=
 (1-w)*(1+a*w+(a*w)*(d*w)*(1+y*w))
def preUpper(y z ρ:ℚ):ℚ:=
 1-z+y*(z-ρ)
theorem post_le{a d y w:ℚ}(hR:0<R)(hw:0≤w)(hwR:w^4≤R)
  (ha:0≤a)(ha':a≤1)(hd:0≤d)(hd':d≤1)(hy:0≤y)(hy':y≤1):
  P.post a d y≤postUpper a d y w:=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=P.root_bounds hR hw hwR
 have hA:=sub_nonneg.mpr ha'
 have hY:=sub_nonneg.mpr hy'
 have h:=add_nonneg
  (add_nonneg
   (mul_nonneg hA (sub_nonneg.mpr h₁))
   (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hd')) (sub_nonneg.mpr h₂)))
  (add_nonneg
   (mul_nonneg (mul_nonneg (mul_nonneg ha hd) hY) (sub_nonneg.mpr h₃))
   (mul_nonneg (mul_nonneg (mul_nonneg ha hd) hy) (sub_nonneg.mpr h₄)))
 unfold post postUpper
 linarith only[h]
theorem pre_le{y z ρ:ℚ}(hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ^2)
  (hz':z≤1)(hy:0≤y)(hy':y≤1):
  P.pre y≤preUpper y z ρ:=by
 have h₃:=mul_le_mul_of_nonneg_left (P.pre₃ hρ hR hz) (sub_nonneg.mpr hy')
 have h₄:=mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) hy
 have h₁:=mul_le_mul_of_nonneg_right P.bound (show 0≤1-(1-y)*z by
  have h:=mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hy')
  linarith only[h,hy])
 unfold pre preUpper
 linarith only[h₁,h₃,h₄]
theorem coarse_post_le{a w:ℚ}(hR:0<R)(hw:0≤w)(hwR:w^4≤R)
  (ha:0≤a)(ha':a≤1):
  (1-P.r₁)+a*(P.r₁-P.r₂)≤(1-w)*(1+a*w):=by
 obtain⟨h₁,h₂,-⟩:=P.root_bounds hR hw hwR
 have h:=mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha')
 have k:=mul_le_mul_of_nonneg_left h₂ ha
 linarith only[h,k]
theorem coarse_pre_le{z ρ:ℚ}(hρ:0≤ρ)(hR:ρ<R)(hz:z^3≤ρ)
  (hz':z≤1):
  P.r₁-P.r₂≤1-z:=by
 have h:=mul_le_mul_of_nonneg_right P.bound (sub_nonneg.mpr hz')
 linarith only[h,P.pre₂ hρ hR hz]
end Residual4
end Iris71
end
section
open Finset
namespace Iris71

/- IrisLayers -/
section
structure Layers(m:ℚ) where
 n:ℕ
 scale:ℚ
 R:ℕ→ℚ
 pos:0<scale
 lower:∀i<n,0≤R i
 upper:∀i<n,R i≤1
 total:m*scale≤ ∑i∈range n,R i
def strip(N j:ℕ):ℚ:=(j:ℚ)/N
lemma strip_nonneg(N j:ℕ):0≤ strip N j:=by unfold strip;positivity
lemma strip_lt_one{N j:ℕ}(hj:j<N):strip N j<1:=by
 have h:0<(N:ℚ):=by exact_mod_cast Nat.zero_lt_of_lt hj
 simpa[strip,div_lt_iff₀ h] using (show(j:ℚ)<N by exact_mod_cast hj)
lemma strips_lower{N:ℕ}(hN:0<N){R:ℚ}(hR:R≤1):
  (N:ℚ)*R≤ ∑j∈range N,(if strip N j<R then (1:ℚ) else 0):=by
 let S:=(range N).filter (fun j=>strip N j<R)
 have hN':0<(N:ℚ):=by exact_mod_cast hN
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 change (N:ℚ)*R≤(S.card:ℚ)
 by_contra! h
 have hcard:S.card<N:=by
  have h':=h.trans_le (mul_le_of_le_one_right hN'.le hR)
  exact_mod_cast h'
 have hsub:range (S.card+1)⊆S:=by
  intro j hj
  have hj':j≤S.card:=Nat.le_of_lt_succ (mem_range.mp hj)
  refine mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hcard), ?_⟩
  apply(div_lt_iff₀ hN').mpr
  rw[mul_comm R]
  exact lt_of_le_of_lt (by exact_mod_cast hj') h
 simpa using card_le_card hsub
lemma strip_upper{n:ℕ}{R:ℕ→ℚ}{ρ x scale:ℚ}
  (hscale:0<scale)(hx:0≤x)
  (h:∀i<n,ρ<R i→((i:ℚ)+1)/scale≤x):
  ∑i∈range n,(if ρ<R i then (1:ℚ) else 0)≤x*scale:=by
 let S:=(range n).filter (fun i=>ρ<R i)
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 change (S.card:ℚ)≤x*scale
 rcases S.eq_empty_or_nonempty with hS|hS
 · rw[hS,card_empty,Nat.cast_zero]
   exact mul_nonneg hx hscale.le
 have hsub:S⊆range (S.max' hS+1):=
  fun i hi=>mem_range.mpr (Nat.lt_succ_of_le (le_max' S i hi))
 have hc:=card_le_card hsub
 rw[card_range] at hc
 obtain⟨hi,hr⟩:=mem_filter.mp (S.max'_mem hS)
 apply le_trans _ ((div_le_iff₀ hscale).mp (h _ (mem_range.mp hi) hr))
 exact_mod_cast hc
namespace Layers
variable{m:ℚ}(L:Layers m)
def level(i:ℕ):ℚ:=((i:ℚ)+1)/L.scale
theorem level_pos(i:ℕ):0<L.level i:=
 div_pos (by positivity) L.pos
def Width(ρ x:ℚ):Prop:=
 0≤x∧ ∀i<L.n,ρ<L.R i→ L.level i≤x
theorem Width.mono{ρ x y:ℚ}(h:L.Width ρ x)(hxy:x≤y):
  L.Width ρ y:=
 ⟨h.1.trans hxy,fun i hi hr=>(h.2 i hi hr).trans hxy⟩
theorem Width.min{ρ x y:ℚ}(hx:L.Width ρ x)(hy:L.Width ρ y):
  L.Width ρ (min x y):=
 ⟨le_min hx.1 hy.1,fun i hi hr=>le_min (hx.2 i hi hr) (hy.2 i hi hr)⟩
theorem integrate{N:ℕ}(hN:0<N){x:ℕ→ℚ}
  (h:∀j<N,L.Width (strip N j) (x j)):
  (N:ℚ)*m≤ ∑j∈range N,x j:=by
 apply le_of_mul_le_mul_right _ L.pos
 calc
  (N:ℚ)*m*L.scale=N*(m*L.scale):=by ring
  _≤N * ∑i∈range L.n,L.R i:=
   mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)
  _= ∑i∈range L.n,(N:ℚ)*L.R i:=by rw[mul_sum]
  _≤ ∑i∈range L.n, ∑j∈range N,
    (if strip N j<L.R i then (1:ℚ) else 0):=
   sum_le_sum fun i hi=>strips_lower hN (L.upper i (mem_range.mp hi))
  _= ∑j∈range N, ∑i∈range L.n,
    (if strip N j<L.R i then (1:ℚ) else 0):=sum_comm
  _≤ ∑j∈range N,x j*L.scale:=by
   refine sum_le_sum fun j hj=> ?_
   exact strip_upper L.pos (h j (mem_range.mp hj)).1 (h j (mem_range.mp hj)).2
  _=(∑j∈range N,x j)*L.scale:=by rw[sum_mul]
def RelaxedWidth(N:ℕ)(ρ x:ℚ):Prop:=
 0≤x∧((N:ℚ)*m≤x∨L.Width ρ x)
theorem Width.relax{N:ℕ}{ρ x:ℚ}(h:L.Width ρ x):L.RelaxedWidth N ρ x:=
 ⟨h.1,Or.inr h⟩
theorem RelaxedWidth.min{N:ℕ}{ρ x y:ℚ}(hx:L.RelaxedWidth N ρ x)
  (hy:L.Width ρ y):L.RelaxedWidth N ρ (min x y):=by
 rcases le_total x y with h|h
 · rwa[min_eq_left h]
 · rw[min_eq_right h]
   exact Width.relax L hy
theorem integrate_relaxed{N:ℕ}(hN:0<N){x:ℕ→ℚ}
  (h:∀j<N,L.RelaxedWidth N (strip N j) (x j)):
  (N:ℚ)*m≤ ∑j∈range N,x j:=by
 by_cases hfull:∀j<N,L.Width (strip N j) (x j)
 · exact L.integrate hN hfull
 push Not at hfull
 obtain⟨j,hj,hj'⟩:=hfull
 have hx:=(h j hj).2.resolve_right hj'
 exact hx.trans (single_le_sum (f:=x)
  (fun i hi=>(h i (mem_range.mp hi)).1) (mem_range.mpr hj))
theorem integrate_min{N:ℕ}(hN:0<N){x y:ℕ→ℚ}
  (hx:∀j<N,L.RelaxedWidth N (strip N j) (x j))
  (hy:∀j<N,L.Width (strip N j) (y j)):
  (N:ℚ)*m≤ ∑j∈range N,min (x j) (y j):=
 L.integrate_relaxed (x:=fun j=>min (x j) (y j)) hN
  fun j hj=>RelaxedWidth.min L (hx j hj) (hy j hj)
theorem mean_lt{N:ℕ}(hN:0<N){x h:ℕ→ℚ}{z₀ z:ℚ}
  (hx:∀j<N,L.RelaxedWidth N (strip N j) (x j))
  (hy:∀j<N,L.Width (strip N j) (z+h j))
  (htest: ∑j∈range N,min (x j) (z₀+h j)<(N:ℚ)*m):
  z₀<z:=by
 by_contra! hz
 apply htest.not_ge
 exact(L.integrate_min (y:=fun j=>z+h j) hN hx hy).trans
  (sum_le_sum fun j _=>min_le_min le_rfl (add_le_add_left hz _))
theorem mean_lower{N:ℕ}(hN:0<N){x h:ℕ→ℚ}{z₀ z:ℚ}{B:ℕ→Bool}
  (hx:∀j<N,L.RelaxedWidth N (strip N j) (x j))
  (hy:∀j<N,L.Width (strip N j) (z+h j))
  (hB:∃j<N,B j=true)
  (htest: ∑j∈range N,(if B j then z₀+h j else x j)≤(N:ℚ)*m):
  z₀≤z:=by
 by_contra! hz
 apply(L.integrate_min (y:=fun j=>z+h j) hN hx hy).not_gt
 apply lt_of_lt_of_le _ htest
 apply sum_lt_sum
 · intro j _
   split
   · exact(min_le_right _ _).trans (add_le_add_left hz.le _)
   · exact min_le_left _ _
 · obtain⟨j,hj,hBj⟩:=hB
   refine⟨j,mem_range.mpr hj,?_⟩
   simp only[hBj, ↓reduceIte]
   exact lt_of_le_of_lt (min_le_right _ _) (add_lt_add_left hz _)
end Layers
end

/- IrisPressure -/
section
/-- The short clock stops at 0.0564 and starts at 0.0025.
    Only the second threshold in the child flag needs this smaller bound. -/
def childCap(s:ℚ):ℚ:=min s (5322/100000)
theorem childCap_pos{s:ℚ}(hs:0<s):0<childCap s:=
 lt_min hs (by norm_num)
theorem childCap_le(s:ℚ):childCap s≤ s:=min_le_left _ _
def PressureAt(R u s b Q:ℚ):Prop:=
 ∃P:Residual4 R,
  Q*u*min u s*min u (childCap s)/childCap s ≤
   if u≤ s then P.pre (b/(u+b)) else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))
variable{m:ℚ}{L:Layers m}
def Pressure(L:Layers m)(T₀ s b Q:ℚ):Prop:=
 ∀i<L.n,0<L.R i→T₀<L.level i →
  PressureAt (L.R i) (L.level i-T₀) s b Q
open Residual4
theorem preUpper_mono{z ρ y y':ℚ}(hz:ρ≤z)(hyy:y≤y'):
  preUpper y z ρ≤preUpper y' z ρ:=
 add_le_add_right (mul_le_mul_of_nonneg_right hyy (sub_nonneg.mpr hz)) _
theorem postUpper_mono{a a' d d' y y' w:ℚ}(hw:0≤w)(hw':w≤1)
  (ha:0≤a)(hd:0≤d)(hdd:d≤d')(hy:0≤y)(haa:a≤a')(hyy:y≤y'):
  postUpper a d y w≤postUpper a' d' y' w:=by
 have h:=sub_nonneg.mpr hw'
 have ha2:=ha.trans haa
 have hd2:=hd.trans hdd
 unfold postUpper
 gcongr
structure PressureCheck(q s b ρ x w z:ℚ):Prop where
 pos:0≤x
 root₄:w^4≤ρ
 root₃:z^3≤ρ^2
 lo₄:0≤w
 hi₄:w≤1
 lo₃:ρ≤z
 hi₃:z≤1
 pre:x<s→preUpper (b/(x+b)) z ρ≤q*x^2*min x (childCap s)/childCap s
 post:postUpper ((s+b)/(max x s+b)) ((childCap s+b)/(max x s+b)) (b/(max x s+b)) w ≤
  q*max x s*s
variable{R u s b Q q x T₀ w z ρ:ℚ}
theorem PressureAt.le(h:PressureAt R u s b Q)(hu:0<u)(hs:0<s)
  (hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)(hR:ρ<R)
  (hcheck:PressureCheck q s b ρ x w z):u≤x:=by
 by_contra! hxu
 obtain⟨P,hP⟩:=h
 have hR':=hρ.trans_lt hR
 have hub:0<u+b:=by positivity
 have hy:0≤b/(u+b):=by positivity
 have hy':b/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
 have hc:=childCap_pos hs
 have hcs:=childCap_le s
 by_cases h:u≤ s
 · rw[min_eq_left h,ite_eq_left h] at hP
   have hxb:=add_pos_of_nonneg_of_pos hcheck.pos hb
   have hyy:b/(u+b)≤b/(x+b):=by gcongr
   have hP':=(hP.trans (P.pre_le hρ hR hcheck.root₃ hcheck.hi₃ hy hy')).trans
    ((preUpper_mono hcheck.lo₃ hyy).trans (hcheck.pre (hxu.trans_le h)))
   apply hP'.not_gt
   apply(div_lt_div_iff_of_pos_right hc).mpr
   have hx:=hcheck.pos
   have hx':=le_min hx hc.le
   have hu':=lt_min hu hc
   calc
    _≤q*x^2*min u (childCap s):=by gcongr
    _<q*u^2*min u (childCap s):=by gcongr
    _≤Q*u^2*min u (childCap s):=by gcongr
    _=_:=by ring
 · have hsu:=lt_of_not_ge h
   rw[min_eq_right hsu.le,min_eq_right (hcs.trans hsu.le),ite_eq_right h] at hP
   have ha:0≤(s+b)/(u+b):=by positivity
   have ha':(s+b)/(u+b)≤1:=(div_le_one hub).mpr (by gcongr)
   have hxs:=max_lt hxu hsu
   have hx:=hs.trans_le (le_max_right x s)
   have hd:0≤(childCap s+b)/(u+b):=by positivity
   have hd':(childCap s+b)/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
   have hdd:(childCap s+b)/(u+b)≤(childCap s+b)/(max x s+b):=by gcongr
   have haa:(s+b)/(u+b)≤(s+b)/(max x s+b):=by gcongr
   have hyy:b/(u+b)≤b/(max x s+b):=by gcongr
   have hP':=(hP.trans
    (P.post_le hR' hcheck.lo₄ (hcheck.root₄.trans hR.le) ha ha' hd hd' hy hy')).trans
    ((postUpper_mono hcheck.lo₄ hcheck.hi₄ ha hd hdd hy haa hyy).trans hcheck.post)
   apply hP'.not_gt
   calc
    q*max x s*s<q*u*s:=by gcongr
    _≤Q*u*s:=by gcongr
    _=Q*u*s*childCap s/childCap s:=by field_simp
theorem Pressure.width(h:Pressure L T₀ s b Q)(hT₀:0≤T₀)
  (hs:0<s)(hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)
  (hcheck:PressureCheck q s b ρ x w z):L.Width ρ (T₀+x):=by
 refine⟨add_nonneg hT₀ hcheck.pos,fun i hi hR=> ?_⟩
 rcases le_or_gt (L.level i) T₀ with hle|hlt
 · exact hle.trans (le_add_of_nonneg_right hcheck.pos)
 have H:=h i hi (hρ.trans_lt hR) hlt
 have hu:=H.le (sub_pos.mpr hlt) hs hb hq hQ hρ hR hcheck
 linarith only[hu]
theorem Pressure.cap{N:ℕ}{x w z:ℕ→ℚ}(h:Pressure L T₀ s b Q)
  (hT₀:0≤T₀)(hs:0<s)(hb:0<b)(hq:0<q)(hN:0<N)
  (hcheck:∀j<N,PressureCheck q s b (strip N j) (x j) (w j) (z j))
  (htest: ∑j∈range N,(T₀+x j)<(N:ℚ)*m):Q<q:=by
 by_contra! hQ
 exact htest.not_ge (L.integrate (x:=fun j=>T₀+x j) hN
  fun j hj=>h.width hT₀ hs hb hq hQ (strip_nonneg N j) (hcheck j hj))
end

/- IrisUncut -/
section
variable{u s r b q:ℚ}
lemma threshold_min(hu:0≤u)(_hs:0<s)(hr:0≤r)(hrs:r≤ s):
  min u s*r≤ s*min u r:=by
 rcases le_total u r with hur|hru
 · rw[min_eq_left hur,min_eq_left (hur.trans hrs)]
   simpa[mul_comm] using mul_le_mul_of_nonneg_left hrs hu
 · rw[min_eq_right hru]
   exact mul_le_mul_of_nonneg_right (min_le_right u s) hr
lemma charge_surface(hu:0≤u)(hs:0<s)(hr:0≤r)(hrs:r≤childCap s)
  (hq:0≤q):
  (r*q)*u*min u s*min u (childCap s)/childCap s≤q*u*min u s*min u r:=by
 apply(div_le_iff₀ (childCap_pos hs)).mpr
 have hd:=le_min hu hs.le
 have h:=mul_le_mul_of_nonneg_left (threshold_min hu (childCap_pos hs) hr hrs)
  (show 0≤q*u*min u s by positivity)
 linarith only[h]
lemma shift_charge(hu:0≤u)(hs:0<s)(hb:0≤b):
  u*min u s*min u (childCap s)/childCap s ≤
   (u+b)*min (u+b) (s+b)*min (u+b) (childCap s+b)/(childCap s+b):=by
 have hc:=childCap_pos hs
 have hd:=le_min hu hs.le
 have hds:=min_le_right u (childCap s)
 have hm:min u (childCap s)*(childCap s+b)≤(min u (childCap s)+b)*childCap s:=by
  linarith only[mul_le_mul_of_nonneg_right hds hb]
 apply(div_le_div_iff₀ hc (by positivity:0<childCap s+b)).mpr
 rw[min_add_add_right,min_add_add_right]
 have he:=le_min hu hc.le
 rw[mul_assoc,mul_assoc (a:=(u+b)*(min u s+b))]
 gcongr<;>linarith
lemma charge_curve(hu:0≤u)(hs:0<s)(hr:0≤r)(hrs:r≤childCap s)
  (hb:0≤b)(hq:0≤q):
  ((r+b)*b*q)*u*min u s*min u (childCap s)/childCap s ≤
   q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b):=by
 have hc:=childCap_pos hs
 have h:=mul_le_mul_of_nonneg_left (shift_charge hu hs hb)
  (show 0≤(r+b)*b*q by positivity)
 have hh:=mul_le_mul_of_nonneg_left
  (threshold_min (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
   (add_nonneg hr hb) (add_le_add_left hrs b))
  (show 0≤q*(u+b)*min (u+b) (s+b)*b by positivity)
 rw[←mul_div_assoc, ←mul_div_assoc] at h
 apply le_trans (le_of_eq (by ring:_=(r+b)*b*q*(u*min u s*min u (childCap s))/childCap s))
 apply h.trans
 apply(div_le_iff₀ (by positivity:0<childCap s+b)).mpr
 linarith only[hh]
variable{ι κ:Type*}
def charge(C:Finset ι)(L:Finset κ)(rC qC:ι→ℚ)(rL qL:κ→ℚ)(b:ℚ):ℚ:=
 (∑i∈C,rC i*qC i) + ∑i∈L,(rL i+b)*b*qL i
def debit(C:Finset ι)(L:Finset κ)(rC qC:ι→ℚ)(rL qL:κ→ℚ)
  (u s b:ℚ):ℚ:=
 (∑i∈C,qC i*u*min u s*min u (rC i)) +
  ∑i∈L,qL i*(u+b)*min (u+b) (s+b)*b*min (u+b) (rL i+b)
theorem charge_le_debit{C:Finset ι}{L:Finset κ}{rC qC:ι→ℚ}{rL qL:κ→ℚ}
  (hu:0≤u)(hs:0<s)(hb:0≤b)
  (hC:∀i∈C,0≤rC i∧rC i≤childCap s∧0≤qC i)
  (hL:∀i∈L,0≤rL i∧rL i≤childCap s∧0≤qL i):
  charge C L rC qC rL qL b*u*min u s*min u (childCap s)/childCap s≤debit C L rC qC rL qL u s b:=by
 unfold charge debit
 rw[div_eq_mul_inv,add_mul,add_mul,add_mul,add_mul,sum_mul,sum_mul,sum_mul,sum_mul,sum_mul,sum_mul,sum_mul,sum_mul]
 apply add_le_add
 · refine sum_le_sum fun i hi=> ?_
   rw[←div_eq_mul_inv]
   exact
    charge_surface hu hs (hC i hi).1 (hC i hi).2.1 (hC i hi).2.2
 · refine sum_le_sum fun i hi=> ?_
   rw[←div_eq_mul_inv]
   exact
    charge_curve hu hs (hL i hi).1 (hL i hi).2.1 hb (hL i hi).2.2
theorem pressure_of_debit{C:Finset ι}{L:Finset κ}{rC qC:ι→ℚ}{rL qL:κ→ℚ}
  {m T₀:ℚ}{A:Layers m}
  (hs:0<s)(hb:0≤b)
  (hC:∀i∈C,0≤rC i∧rC i≤childCap s∧0≤qC i)
  (hL:∀i∈L,0≤rL i∧rL i≤childCap s∧0≤qL i)
  (H:∀i<A.n,0<A.R i→T₀<A.level i →
   ∃P:Residual4 (A.R i),let u:=A.level i-T₀
    debit C L rC qC rL qL u s b ≤
     if u≤ s then P.pre (b/(u+b)) else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))):
  Pressure A T₀ s b (charge C L rC qC rL qL b):=by
 intro i hi hr ht
 obtain⟨P,hP⟩:=H i hi hr ht
 exact⟨P,(charge_le_debit (sub_nonneg.mpr ht.le) hs hb hC hL).trans hP⟩
end

/- IrisMass -/
section
variable{ι:Type*}
def mean(I:Finset ι)(w t:ι→ℚ):ℚ:=
 (∑i∈I,w i*t i)/(∑i∈I,w i)
structure Mass(I:Finset ι) (w t:ι→ℚ) (T₀ TE:ℚ):Prop where
 nonneg:∀i∈I,0≤w i
 lo:∀i∈I,T₀≤t i
 hi:∀i∈I,t i≤TE
def AtMass(I:Finset ι)(w t:ι→ℚ)(W z:ℚ):Prop:=
 ∀J⊆I,0<(∑i∈J,w i)→ W≤(∑i∈J,w i)→z≤ mean J w t
variable{I J:Finset ι}{w t:ι→ℚ}{T₀ TE W z U:ℚ}
theorem mean_mul(h:0<(∑i∈I,w i)):
  (∑i∈I,w i)*mean I w t= ∑i∈I,w i*t i:=by
 unfold mean
 field_simp
theorem Mass.subset(H:Mass I w t T₀ TE)(hJI:J⊆I):Mass J w t T₀ TE:=
 ⟨fun i hi=>H.nonneg i (hJI hi),fun i hi=>H.lo i (hJI hi),
  fun i hi=>H.hi i (hJI hi)⟩
theorem mean_le(hw:∀i∈I,0≤w i)(ht:∀i∈I,t i≤U)
  (h:0<(∑i∈I,w i)):mean I w t≤U:=by
 apply le_of_mul_le_mul_left _ h
 rw[mean_mul h,sum_mul]
 exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
theorem le_mean(hw:∀i∈I,0≤w i)(ht:∀i∈I,U≤t i)
  (h:0<(∑i∈I,w i)):U≤ mean I w t:=by
 apply le_of_mul_le_mul_left _ h
 rw[mean_mul h,sum_mul]
 exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
theorem AtMass.mono{W' z':ℚ}(h:AtMass I w t W z)(hW:W≤W')(hz:z'≤z):
  AtMass I w t W' z':=
 fun J hJI hp hm=>hz.trans (h J hJI hp (hW.trans hm))
theorem AtMass.prefix(h:AtMass I w t W z)(hw:∀i∈I,0≤w i)
  (hW:0≤W)(hU:U<z):
  (∑i∈I with t i≤U,w i)≤W:=by
 by_contra! hhigh
 let J:=I.filter (fun i=>t i≤U)
 have hJI:J⊆I:=filter_subset _ _
 have ht:∀i∈J,t i≤U:=fun i hi=>(mem_filter.mp hi).2
 have hp:=hW.trans_lt hhigh
 exact hU.not_ge ((h J hJI hp hhigh.le).trans (mean_le (fun i hi=>hw i (hJI hi)) ht hp))
theorem AtMass.single(h:AtMass I w t W z)(hW:0≤W)
  {i:ι}(hi:i∈I)(ht:t i<z):w i≤W:=by
 by_contra! hhigh
 have hp:=hW.trans_lt hhigh
 have hZ:=h {i} (singleton_subset_iff.mpr hi) (by simpa using hp) (by simpa using hhigh.le)
 simp only[mean,sum_singleton] at hZ
 have hEq:w i*t i/w i=t i:=by field_simp
 rw[hEq] at hZ
 exact ht.not_ge hZ
structure Grid(I:Finset ι) (w t:ι→ℚ) (T₀ TE:ℚ)
  (n:ℕ)(weight lower:ℕ→ℚ):Prop where
 first:lower 0≤T₀
 last:TE<lower (n+1)
 row:∀j≤n,AtMass I w t (weight j) (lower (j+1))
theorem Grid.select{n:ℕ}{weight lower:ℕ→ℚ}
  (G:Grid I w t T₀ TE n weight lower)(H:Mass I w t T₀ TE)
  (hJ:J⊆I)(hp:0<(∑i∈J,w i)):
  ∃j≤n,(∑i∈J,w i)≤weight j∧lower j≤ mean J w t:=by
 have HJ:=H.subset hJ
 have hm:=mean_le HJ.nonneg HJ.hi hp
 by_contra! hfail
 have hall:∀j≤n+1,lower j≤ mean J w t:=by
  intro j
  induction j with
  | zero=>exact fun _=>G.first.trans (le_mean HJ.nonneg HJ.lo hp)
  | succ j ih=>
   intro hj
   have hj':=Nat.le_of_succ_le_succ hj
   have hlow:=ih (Nat.le_succ_of_le hj')
   have hwt:weight j≤ ∑i∈J,w i:=by
    by_contra! hsmall
    exact(hfail j hj' hsmall.le).not_ge hlow
   exact G.row j hj' J hJ hp hwt
 exact G.last.not_ge ((hall _ le_rfl).trans hm)
theorem Grid.moment{n:ℕ}{weight lower:ℕ→ℚ}{C:ℚ}
  (G:Grid I w t T₀ TE n weight lower)(H:Mass I w t T₀ TE)
  (hC:0≤C)
  (hc:∀j≤n,weight j*max 0 (U-lower j)≤C):
  ∑i∈I,w i*max 0 (U-t i)≤C:=by
 let J:=I.filter (fun i=>t i<U)
 have hJI:J⊆I:=filter_subset _ _
 have heq: ∑i∈I,w i*max 0 (U-t i)= ∑i∈J,w i*(U-t i):=by
  unfold J
  rw[sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi
    rw[max_eq_right (sub_nonneg.mpr hi.le)]
  · rename_i hi
    rw[max_eq_left (sub_nonpos.mpr (le_of_not_gt hi)),mul_zero]
 rw[heq]
 rcases lt_or_ge 0 (∑i∈J,w i) with hp|hzero
 · obtain⟨j,hj,hw,hl⟩:=G.select H hJI hp
   calc
    _=(∑i∈J,w i)*(U-mean J w t):=by
     simp only[mul_sub,sum_sub_distrib, ←sum_mul,mean_mul hp]
    _≤weight j*max 0 (U-lower j):=by
     exact(mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hl _).trans (le_max_right _ _)) hp.le).trans
      (mul_le_mul_of_nonneg_right hw (le_max_left _ _))
    _≤C:=hc j hj
 · have hw:=(H.subset hJI).nonneg
   have hzero': ∑i∈J,w i=0:=hzero.antisymm (sum_nonneg hw)
   have hwi:=(sum_eq_zero_iff_of_nonneg hw).mp hzero'
   apply le_trans _ hC
   exact le_of_eq (sum_eq_zero fun i hi=>by rw[hwi i hi,zero_mul])
lemma two_cut_tangent{v d r z:ℚ}(hd:d≤v)(hz:z≤d):
  (v-z)*(d-z)+(2*z-v-d)*(r-z)≤ max 0 (v-r)*max 0 (d-r):=by
 by_cases hr:r≤d
 · rw[max_eq_right (sub_nonneg.mpr (hr.trans hd)),max_eq_right (sub_nonneg.mpr hr)]
   linarith only[sq_nonneg (r-z)]
 · rw[max_eq_left (sub_nonpos.mpr (le_of_not_ge hr)),mul_zero]
   have h₁:2*z-v-d≤0:=by linarith
   have h₂:=mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr (le_of_not_ge hr))
   linarith only[h₂,sq_nonneg (d-z)]
theorem two_cut_jensen{v d z:ℚ}(hd:d≤v)(hw:∀i∈I,0≤w i)
  (hz:(∑i∈I,w i*t i)≤(∑i∈I,w i)*z):
  (∑i∈I,w i)*(max 0 (v-z)*max 0 (d-z)) ≤
   ∑i∈I,w i*(max 0 (v-t i)*max 0 (d-t i)):=by
 rcases le_total d z with hdz|hzd
 · rw[max_eq_left (sub_nonpos.mpr hdz),mul_zero,mul_zero]
   exact sum_nonneg fun i hi=>mul_nonneg (hw i hi)
    (mul_nonneg (le_max_left _ _) (le_max_left _ _))
 rw[max_eq_right (sub_nonneg.mpr (hzd.trans hd)),max_eq_right (sub_nonneg.mpr hzd)]
 have h₁:2*z-v-d≤0:=by linarith
 have h₂:=mul_nonneg_of_nonpos_of_nonpos h₁ (sub_nonpos.mpr hz)
 apply le_trans _ (sum_le_sum fun i hi=>
  mul_le_mul_of_nonneg_left (two_cut_tangent (r:=t i) hd hzd) (hw i hi))
 have heq:∀i,w i*((v-z)*(d-z)+(2*z-v-d)*(t i-z)) =
   w i*((v-z)*(d-z))+(2*z-v-d)*(w i*t i-w i*z):=by
  intro i
  ring
 simp only[heq,sum_add_distrib, ←mul_sum,sum_sub_distrib, ←sum_mul]
 exact le_add_of_nonneg_right h₂
end

/- IrisFactor -/
section
structure FactorRate(E t A:ℚ):Prop where
 one:1≤A
 quad:E^2≤t*A^2*(E-1)
 line:1≤t*(A-1)∨E≤A*(E-1)
variable{E t A z:ℚ}
theorem FactorRate.mono{t':ℚ}(H:FactorRate E t A)(he:1≤E)
  (ht:t≤t'):FactorRate E t' A:=by
 refine⟨H.one,H.quad.trans ?_,H.line.imp_left (fun h=>h.trans ?_)⟩
 · have h:=sub_nonneg.mpr he
   gcongr
 · exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr H.one)
theorem FactorRate.linear{E t A:ℚ}(he:2≤E)(ht:E-1≤t)
  (ha:1≤t*(A-1)):FactorRate E t A:=by
 have ht':0<t:=by linarith
 have hA:1≤A:=by
  by_contra! h
  linarith only[ha,mul_nonpos_of_nonneg_of_nonpos ht'.le (sub_nonpos.mpr h.le)]
 refine⟨hA, ?_,Or.inl ha⟩
 have h₁:1≤(E-1)*t:=by
  have h:1≤E-1:=by linarith
  exact one_le_mul_of_one_le_of_one_le h (h.trans ht)
 have h₂:(t+1)^2≤(t*A)^2:=
  pow_le_pow_left₀ (by positivity) (by linarith only[ha]) _
 apply le_of_mul_le_mul_left _ ht'
 have h₃:=mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₁)
 have h₄:=mul_le_mul_of_nonneg_right h₂ (show 0≤E-1 by linarith)
 linarith only[h₃,h₄]
theorem FactorRate.quadratic(he:1<E)(_ht:0<t)(ht':t≤E-1)
  (ha:0≤A)(hq:E^2≤t*A^2*(E-1)):FactorRate E t A:=by
 have h:E≤A*(E-1):=by
  apply le_of_pow_le_pow_left₀ (by decide:2≠(0:ℕ))
   (mul_nonneg ha (sub_nonneg.mpr he.le))
  have hh:=mul_le_mul_of_nonneg_right ht' (mul_nonneg (sq_nonneg A) (sub_nonneg.mpr he.le))
  linarith only[hh,hq]
 refine⟨?_,hq,Or.inr h⟩
 by_contra! ha'
 have hh:=mul_le_mul_of_nonneg_right ha'.le (sub_nonneg.mpr he.le)
 linarith only[hh,h]
theorem FactorRate.affine(H:FactorRate E t A)(he:1<E)(_ht:0<t)
  (hz:1≤z)(hl:A*z≤E):E*z^2≤t*((E+z-1)*(A*z)-E*z):=by
 have he':0<E:=by linarith
 have hz':0<z:=by linarith
 have ha:0<A:=by linarith only[H.one]
 have hcore:E*z≤t*((E+z-1)*A-E):=by
  rcases le_total E (t*A) with h|h
  · have hbase:1≤t*(A-1):=by
     rcases H.line with hh|hh
     · exact hh
     · have h₁:=mul_le_mul_of_nonneg_right h (sub_nonneg.mpr H.one)
       apply le_of_mul_le_mul_left _ ha
       linarith only[hh,h₁]
    have h₁:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
    have h₂:=mul_le_mul_of_nonneg_left hbase he'.le
    linarith only[h₁,h₂]
  · apply le_of_mul_le_mul_left _ ha
    have h₁:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
    linarith only[H.quad,h₁]
 linarith only[mul_le_mul_of_nonneg_right hcore hz'.le]
theorem FactorRate.large(H:FactorRate E t A)(he:1<E)(ht:0<t)
  (hz:1≤z)(hl:E≤A*z):E*z^2≤t*(A*z*(A*z-1)):=by
 have he':0<E:=by linarith
 have hz':0<z:=by linarith
 have ha:0<A:=by linarith only[H.one]
 apply le_of_mul_le_mul_left _ he'
 have h₁:=mul_le_mul_of_nonneg_right H.quad (sq_nonneg z)
 have h₂:=mul_le_mul_of_nonneg_right hl (show 0≤t*A*z by positivity)
 linarith only[h₁,h₂]
theorem FactorRate.support(H:FactorRate E t A)(he:1<E)(ht:0<t)
  (hz:1≤z):
  ∃c:ℚ,0<c∧ ∀m f:ℚ,m*(m-1)≤f→(m≤z∨E*(m-1)≤f) →
   c*(m-A*z)≤t*f-E*z^2:=by
 rcases le_total (A*z) E with hl|hl
 · refine⟨t*(E+z-1),mul_pos ht (by linarith), ?_⟩
   intro m f hq hm
   have hze:z≤E:=by
    have h:=mul_le_mul_of_nonneg_right H.one (show 0≤z by linarith)
    linarith only[h,hl]
   have hbound:(E+z-1)*m-E*z≤f:=by
    rcases hm with hm|hm
    · have h:=mul_nonneg (sub_nonneg.mpr (hm.trans hze)) (sub_nonneg.mpr hm)
      linarith only[h,hq]
    · rcases le_total E m with h|h
      · have hh:=mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hze.trans h))
        linarith only[hh,hq]
      · have hh:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
        linarith only[hh,hm]
   linarith only[H.affine he ht hz hl,mul_le_mul_of_nonneg_left hbound ht.le]
 · refine⟨t*(2*A*z-1),mul_pos ht (by linarith only[he,hl]), ?_⟩
   intro m f hq _
   have h:=mul_nonneg ht.le (sq_nonneg (m-A*z))
   linarith only[H.large he ht hz hl,mul_le_mul_of_nonneg_left hq ht.le,h]
variable{ι:Type*}{I:Finset ι}{weight m f:ι→ℚ}
variable {W a V y «Y» : ℚ}
structure FactorBill (I : Finset ι) (weight m f : ι → ℚ) (E V y «Y» : ℚ) : Prop where
 degree : «Y» ≤ y
 quad:∀i∈I,m i*(m i-1)≤f i
 alt : ∀ i ∈ I, m i ≤ y/«Y» ∨ E*(m i-1) ≤ f i
 bezout:(∑i∈I,weight i*f i)≤E*V*y^2
theorem FactorBill.bound (B : FactorBill I weight m f E V y «Y»)
  (he : 1 < E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : FactorRate E (W/(V*«Y»^2)) (a*«Y»)) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 let t := W/(V*«Y»^2)
 let z := y/«Y»
 have ht:0<t:=by unfold t;positivity
 have hz:1≤z:=(one_le_div hY).mpr B.degree
 obtain⟨c,hc,hs⟩:=H.support he ht hz
 have hlocal:∀i∈I,c*(weight i*m i-weight i*(a*y)) ≤
   t*(weight i*f i)-weight i*(E*z^2):=by
  intro i hi
  have h:=mul_le_mul_of_nonneg_left (hs _ _ (B.quad i hi) (B.alt i hi)) (hw i hi)
  have heq : a*«Y»*z = a*y := by unfold z; field_simp
  rw[←heq]
  change weight i * (c*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
  linarith only[h]
 have hsum:=sum_le_sum hlocal
 simp only[←mul_sum,sum_sub_distrib, ←sum_mul] at hsum
 have he':0<E:=by linarith
 have hbez:t*(∑i∈I,weight i*f i)≤(∑i∈I,weight i)*(E*z^2):=by
  calc
   _≤t*(E*V*y^2):=mul_le_mul_of_nonneg_left B.bezout ht.le
   _=W*(E*z^2):=by unfold t z;field_simp
   _≤_:=mul_le_mul_of_nonneg_right hm (by positivity)
 exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hc)
end

/- IrisStatic -/
section
structure StaticRate(C L A f W a:ℚ):Prop where
 limit:C≤a*L
 cube:A*C^3≤f*a^3*W
theorem StaticRate.bound{C L A f W a M w I:ℚ}
  (H:StaticRate C L A f W a)(hC:0<C)(hf:0<f)(ha:0<a)
  (hI:0≤I)(hW:0<W)(hM:W≤M)(hw:w≤M)
  (hcost:I<L→f*w≤A*I^3):
  C*w≤M*(a*I):=by
 have hM':=hW.trans_le hM
 rcases le_or_gt C (a*I) with h|h
 · exact(mul_le_mul_of_nonneg_left hw hC.le).trans
    ((mul_comm C M).le.trans (mul_le_mul_of_nonneg_left h hM'.le))
 have hIL:I<L:=(mul_lt_mul_iff_right₀ ha).mp (h.trans_le H.limit)
 apply le_of_mul_le_mul_left _ (show 0<f*C^2 by positivity)
 calc
  f*C^2*(C*w)=(f*w)*C^3:=by ring
  _≤A*I^3*C^3:=mul_le_mul_of_nonneg_right (hcost hIL) (by positivity)
  _=(A*C^3)*I^3:=by ring
  _≤f*a^3*W*I^3:=mul_le_mul_of_nonneg_right H.cube (by positivity)
  _=f*W*(a*I)*(a*I)^2:=by ring
  _≤f*M*(a*I)*C^2:=by gcongr
  _=f*C^2*(M*(a*I)):=by ring
theorem StaticRate.group{ι:Type*}{C L A f D W a E y:ℚ}{I J:Finset ι}
  {N weight m:ι→ℚ}
  (H:StaticRate C L A f W a)(hC:0<C)(hf:0<f)(ha:0<a)
  (he:0≤E)(hD:0≤D)(hW:0<W)(hM:W≤ ∑i∈I,weight i)
  (hw:∀i∈I,0≤weight i)(hJ:J⊆I)
  (hprice:∀i∈J,f*weight i≤N i)(hc:D<L→(∑i∈J,N i)≤A*D^3)
  (hdeg:E*D≤C*y)
  (horder:(∑i∈I,weight i*m i)≤E * ∑i∈J,weight i):
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 have hJw:=sum_le_sum_of_subset_of_nonneg hJ (fun i hi _=>hw i hi)
 have hcost:D<L→f*(∑i∈J,weight i)≤A*D^3:=by
  intro h
  rw[mul_sum]
  exact(sum_le_sum hprice).trans (hc h)
 have hbound:=H.bound hC hf ha hD hW hM hJw hcost
 apply le_trans horder
 apply le_of_mul_le_mul_left _ hC
 have ht:=hW.trans_le hM
 have h₁:=mul_le_mul_of_nonneg_left hbound he
 have h₂:=mul_le_mul_of_nonneg_left hdeg
  (show 0≤a*(∑i∈I,weight i) by positivity)
 linarith only[h₁,h₂]
end

/- IrisMoving -/
section
def MovingAt(d:ℕ)(R v z a T:ℚ):Prop:=
 ∃t y:ℚ,0<t∧t≤1∧0≤y ∧
  R≤t*y^(d-1) ∧
  (max 0 (v-z-a*(1-t)))^2≤T^2*t*(t-y)
def Moving{m:ℚ}(L:Layers m)(d:ℕ)(z a T:ℚ):Prop:=
 ∀i<L.n,0<L.R i→MovingAt d (L.R i) (L.level i) z a T
def GoodDim(d:ℕ):Prop:=d=3∨d=4
variable{R v z a T t y k u ρ h:ℚ}{d:ℕ}
theorem Residual3.moving(P:Residual3 R)(hR:0<R)
  (hcost:(max 0 (v-z-a*(1-P.r₁)))^2≤T^2*(P.r₁^2-P.r₂)):
  MovingAt 3 R v z a T:=by
 have ht:=P.pos₁ hR
 have hy:=P.pos₂ hR
 refine⟨P.r₁,P.r₂/P.r₁,ht,P.bound,by positivity, ?_, ?_⟩
 · norm_num
   field_simp
   linarith only[P.rank₂ hR]
 · apply hcost.trans_eq
   field_simp
theorem Residual4.moving(P:Residual4 R)(hR:0<R)
  (hcost:(max 0 (v-z-a*(1-P.r₁)))^2≤T^2*(P.r₁^2-P.r₂)):
  MovingAt 4 R v z a T:=by
 have ht:=P.toResidual3.pos₁ hR
 have hy:=P.toResidual3.pos₂ hR
 refine⟨P.r₁,P.r₂/P.r₁,ht,P.bound,by positivity, ?_, ?_⟩
 · norm_num
   field_simp
   linarith only[P.rank₂ hR]
 · apply hcost.trans_eq
   field_simp
theorem MovingAt.mono{a' T':ℚ}(H:MovingAt d R v z a T)
  (ha:a≤a')(hT:0<T)(hT':T≤T'):MovingAt d R v z a' T':=by
 obtain⟨t,y,ht,ht',hy,hr,h⟩:=H
 refine⟨t,y,ht,ht',hy,hr,?_⟩
 have hty:=nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h)
  (show 0<T^2*t by positivity)
 have hsub:=sub_nonneg.mpr ht'
 calc
  _≤(max 0 (v-z-a*(1-t)))^2:=by gcongr
  _≤T^2*t*(t-y):=h
  _≤_:=by gcongr
theorem GoodDim.agm(hd:GoodDim d){x:ℚ}(hx:0≤x)(hy:0≤y)
  (hk:k^d≤x*y^(d-1)):
  (d:ℚ)*k≤x+((d:ℚ)-1)*y:=by
 rcases hd with rfl|rfl
 · norm_num at hk ⊢
   apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (by positivity)
   have A:=mul_nonneg (sq_nonneg (x-y)) (show 0≤x+8*y by positivity)
   linarith only[A,hk]
 · norm_num at hk ⊢
   apply le_of_pow_le_pow_left₀ (by decide:4≠(0:ℕ)) (by positivity)
   have A:=mul_nonneg (sq_nonneg (x-y))
    (show 0≤x^2+14*x*y+81*y^2 by positivity)
   linarith only[A,hk]
structure Tangent(d:ℕ) (a T ρ h u k:ℚ):Prop where
 pos:0<u
 unit:u≤1
 power:k^d≤ρ*(1-u^2)
 line:2*((d:ℚ)-1)*u*a +
  max 0 (T*(d+((d:ℚ)-2)*u^2)-2*((d:ℚ)-1)*u*a)
   ≤ 2*((d:ℚ)-1)*u*h+d*T*k
theorem tangent_quad(ht:0<t)(hT:0<T)(hu:0<u)
  (hcost:(max 0 (v-z-a*(1-t)))^2≤T^2*t*(t-y)):
  2*u*(v-z-a*(1-t))≤T*(t+t*u^2-y):=by
 let D:=max 0 (v-z-a*(1-t))
 have hD:v-z-a*(1-t)≤D:=le_max_right _ _
 apply le_trans (mul_le_mul_of_nonneg_left hD (show 0≤2*u by positivity))
 apply le_of_mul_le_mul_left _ (mul_pos hT ht)
 change D^2≤_ at hcost
 linarith only[sq_nonneg (D-T*t*u),hcost]
theorem MovingAt.height(H:MovingAt d R v z a T)(hd:GoodDim d)
  (hT:0<T)(hR:ρ<R)(hc:Tangent d a T ρ h u k):
  v≤z+h:=by
 obtain⟨t,y,ht,ht',hy,hr,hcost⟩:=H
 have hd':0<(d:ℚ)-1:=by rcases hd with rfl|rfl<;>norm_num
 have hu:=hc.pos
 have hunit:0≤1-u^2:=by nlinarith only[hu,hc.unit]
 have hk:k^d≤(t*(1-u^2))*y^(d-1):=by
  calc
   k^d≤ρ*(1-u^2):=hc.power
   _≤(t*y^(d-1))*(1-u^2):=
    mul_le_mul_of_nonneg_right (hR.le.trans hr) hunit
   _=_:=by ring
 have ham:=mul_le_mul_of_nonneg_left (hd.agm (mul_nonneg ht.le hunit) hy hk) hT.le
 have hq:=mul_le_mul_of_nonneg_left (tangent_quad ht hT hu hcost) hd'.le
 let B:=T*(d+((d:ℚ)-2)*u^2)-2*((d:ℚ)-1)*u*a
 have hB:B*t≤ max 0 B:=
  (mul_le_mul_of_nonneg_right (le_max_right 0 B) ht.le).trans
   (mul_le_of_le_one_right (le_max_left _ _) ht')
 unfold B at hB
 apply le_of_mul_le_mul_left _ (show 0<2*((d:ℚ)-1)*u by positivity)
 linarith only[ham,hq,hB,hc.line]
theorem Moving.width{m:ℚ}{L:Layers m}(H:Moving L d z a T)
  (hd:GoodDim d)(hT:0<T)(hρ:0≤ρ)(hzh:0≤z+h)
  (hc:Tangent d a T ρ h u k):L.Width ρ (z+h):=
 ⟨hzh,fun i hi hR=>(H i hi (hρ.trans_lt hR)).height hd hT hR hc⟩
end

/- IrisMotion -/
section
structure Motion where
 dim:ℕ
 E:ℚ
 V:ℚ
 «Y» : ℚ
 C:ℚ
 L:ℚ
 A:ℚ
 f:ℚ
 good:GoodDim dim
 heavy:1<E
 volume:0<V
 degree : 0 < «Y»
 constant:0<C
 rate:0<f
 gain:ℚ
structure MotionRate(P:Motion) (W a T:ℚ):Prop where
 weight:0<W
 coefficient:0<a
 scale:0<T
 second:P.E*P.V≤T^2*W
 moving:FactorRate P.E (W/(P.V*P.Y^2)) (a*P.Y)
 fixed:StaticRate P.C P.L P.A P.f W a
structure Profile(d:ℕ) (R r₁ r₂:ℚ):Prop where
 pos:0<r₁
 unit:r₁≤1
 nonneg:0≤r₂
 hodge:r₂≤r₁^2
 rank:R≤r₁*(r₂/r₁)^(d-1)
theorem Residual3.profile{R:ℚ}(P:Residual3 R)(hR:0<R):
  Profile 3 R P.r₁ P.r₂:=by
 have h:=P.pos₁ hR
 refine⟨h,P.bound,(P.pos₂ hR).le,P.hodge₁,?_⟩
 norm_num
 field_simp
 linarith only[P.rank₂ hR]
theorem Residual4.profile{R:ℚ}(P:Residual4 R)(hR:0<R):
  Profile 4 R P.r₁ P.r₂:=by
 have h:=P.toResidual3.pos₁ hR
 refine⟨h,P.bound,(P.toResidual3.pos₂ hR).le,P.hodge₁,?_⟩
 norm_num
 field_simp
 linarith only[P.rank₂ hR]
namespace Motion
variable{ι κ:Type*}
def Factor(P:Motion)(I:Finset ι)(weight N order:ι→ℚ)(y:ℚ):Prop:=
 (0≤y∧ ∀i∈I,order i≤0) ∨
 (∃cost,FactorBill I weight order cost P.E P.V y P.Y) ∨
 (∃J⊆I, ∃D:ℚ,0≤D ∧
  (D<P.L→(∑i∈J,N i)≤P.A*D^3) ∧
  P.E*D≤P.C*y∧(∑i∈I,weight i*order i)≤P.E * ∑i∈J,weight i)
def Layer(κ:Type*)(P:Motion)(I:Finset ι)(weight t N:ι→ℚ)(R v:ℚ):Prop:=
 ∃r₁ r₂,Profile P.dim R r₁ r₂ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.Factor I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤1-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
variable{P:Motion}{I:Finset ι}{weight t N order:ι→ℚ}{y W a T:ℚ}
theorem Factor.bound(F:P.Factor I weight N order y)(H:MotionRate P W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (∑i∈I,weight i*order i)≤(∑i∈I,weight i)*(a*y):=by
 rcases F with ⟨hy,ho⟩|⟨cost,hc⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
 · exact(sum_nonpos fun i hi=>mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
    (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
 · exact hc.bound P.heavy P.volume P.degree H.weight hw hm H.moving
 · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only[P.heavy])
    hD H.weight hm hw hJ (fun i hi=>hprice i (hJ hi)) hc hd ho
theorem sum_order{K:Finset κ}{mult deg:κ→ℚ}{ord:κ→ι→ℚ}
  {x:ℚ}(H:MotionRate P W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i)
  (hfactor:∀j∈K,0≤ mult j∧P.Factor I weight N (ord j) (deg j))
  (hdegree:(∑j∈K,mult j*deg j)≤x):
  (∑i∈I,weight i * ∑j∈K,mult j*ord j i) ≤
   (∑i∈I,weight i)*(a*x):=by
 calc
  _= ∑j∈K,mult j * ∑i∈I,weight i*ord j i:=by
   simp only[mul_sum]
   rw[sum_comm]
   exact sum_congr rfl (fun j _=>sum_congr rfl (fun i _=>by ring))
  _≤ ∑j∈K,mult j*((∑i∈I,weight i)*(a*deg j)):=
   sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
    ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
  _=(∑i∈I,weight i)*(a * ∑j∈K,mult j*deg j):=by
   rw[mul_sum K,mul_sum K]
   exact sum_congr rfl (fun j _=>by ring)
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) (H.weight.le.trans hm)
theorem Layer.moving{R v:ℚ}(F:Layer κ P I weight t N R v)
  (H:MotionRate P W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  MovingAt P.dim R v (mean I weight t) a T:=by
 obtain⟨r₁,r₂,hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let loss:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(1-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=sum_order H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+loss i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,mean_mul hM]
  exact add_le_add_right hStatic _
 have hJ:=two_cut_jensen (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,loss] at hJ
 have ht:=hp.pos
 refine⟨r₁,r₂/r₁,ht,hp.unit,div_nonneg hp.nonneg ht.le,hp.rank,?_⟩
 have hcost:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
 apply le_of_mul_le_mul_left _ hM
 unfold z at hcost
 rw[←sub_sub] at hcost
 apply(hcost.trans hT').trans_eq
 field_simp
end Motion
end

/- IrisCoarse -/
section
def CoarseAt(R u s r T:ℚ):Prop:=
 ∃P:Residual4 R,
  max 0 (u-r)*max 0 (min u s-r)≤T^2 *
   (if u≤ s then P.r₁-P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))
def Coarse{m:ℚ}(L:Layers m)(T₀ s z T:ℚ):Prop:=
 ∀i<L.n,0<L.R i→T₀<L.level i →
  CoarseAt (L.R i) (L.level i-T₀) s (z-T₀) T
structure CoarseCheck(T s r ρ x w c:ℚ):Prop where
 range:r≤x
 root₄:w^4≤ρ
 root₃:c^3≤ρ
 lo₄:0≤w
 hi₄:w≤1
 hi₃:c≤1
 pre:x<s→T^2*(1-c)≤(x-r)^2
 post:T^2*((1-w)*(1+s/max x s*w))≤(max x s-r)*(s-r)
variable{m:ℚ}{L:Layers m}{R u s r r₀ T w c x ρ z z₀ T₀:ℚ}
theorem CoarseAt.le(H:CoarseAt R u s r T)(hs:0<s)(hr:r≤r₀)
  (hr₀:r₀<s)(hρ:0≤ρ)(hR:ρ<R)
  (hc:CoarseCheck T s r₀ ρ x w c):u≤x:=by
 by_contra! hxu
 obtain⟨P,hP⟩:=H
 have hxr:=hc.range
 have hru:=hxr.trans_lt hxu
 have hr':=hr.trans_lt hru
 have hrs:=hr.trans_lt hr₀
 have h:=sub_nonneg.mpr hxr
 rw[max_eq_right (sub_nonneg.mpr hr'.le),
  max_eq_right (sub_nonneg.mpr (le_min hr'.le hrs.le))] at hP
 by_cases hu:u≤ s
 · rw[min_eq_left hu,ite_eq_left hu, ←sq] at hP
   have hP':=hP.trans (mul_le_mul_of_nonneg_left
    (P.coarse_pre_le hρ hR hc.root₃ hc.hi₃) (sq_nonneg _))
   apply(hP'.trans (hc.pre (hxu.trans_le hu))).not_gt
   exact pow_lt_pow_left₀ (by linarith only[hr,hxu]) h (by decide:2≠(0:ℕ))
 · have hsu:=lt_of_not_ge hu
   have hu':=hs.trans hsu
   rw[min_eq_right hsu.le,ite_eq_right hu] at hP
   have ha:0≤ s/u:=by positivity
   have ha':s/u≤1:=(div_le_one hu').mpr hsu.le
   have hP':=hP.trans (mul_le_mul_of_nonneg_left
    (P.coarse_post_le (hρ.trans_lt hR) hc.lo₄ (hc.root₄.trans hR.le) ha ha')
    (sq_nonneg _))
   have hmax:=max_lt hxu hsu
   have hsmax:=hs.trans_le (le_max_right x s)
   have H:T^2*((1-w)*(1+s/u*w))≤T^2*((1-w)*(1+s/max x s*w)):=by
    have hw:=hc.lo₄
    have hw':=sub_nonneg.mpr hc.hi₄
    gcongr
   apply(hP'.trans (H.trans hc.post)).not_gt
   have h₁:max x s-r₀<u-r:=by linarith only[hmax,hr]
   have h₂:s-r₀≤ s-r:=by linarith only[hr]
   exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂
    (sub_nonneg.mpr (hr₀.le.trans (le_max_right _ _))) (sub_pos.mpr hrs)
theorem Coarse.width(H:Coarse L T₀ s z T)(hs:0<s)
  (hT₀:0≤T₀)(hz₀:T₀≤z₀)(hz:z≤z₀)(hzs:z₀-T₀<s)(hρ:0≤ρ)
  (hc:CoarseCheck T s (z₀-T₀) ρ x w c):L.Width ρ (T₀+x):=by
 have h:=hc.range
 refine⟨by linarith,fun i hi hR=> ?_⟩
 by_cases hT:T₀<L.level i
 · have hu:=(H i hi (hρ.trans_lt hR) hT).le hs
    (sub_le_sub_right hz T₀) hzs hρ hR hc
   linarith only[hu]
 · linarith
theorem Coarse.mean_lt {N : ℕ} {«X» x w c : ℕ → ℚ}
  (H:Coarse L T₀ s z T)(hs:0<s)
  (hT₀:0≤T₀)(hz₀:T₀≤z₀)(hzs:z₀-T₀<s)
  (hN : 0 < N) (hX : ∀ j < N, L.RelaxedWidth N (strip N j) («X» j))
  (hc:∀j<N,CoarseCheck T s (z₀-T₀) (strip N j) (x j) (w j) (c j))
  (htest : ∑ j ∈ range N, min («X» j) (T₀+x j) < (N : ℚ)*m) :
  z₀<z:=by
 by_contra! hz
 exact htest.not_ge (L.integrate_min (y:=fun j=>T₀+x j) hN hX
  fun j hj=>H.width hs hT₀ hz₀ hz hzs (strip_nonneg N j) (hc j hj))
def parentDebit{ι:Type*}(I:Finset ι)(weight t:ι→ℚ)(v T₁:ℚ):ℚ:=
 ∑i∈I,weight i*(max 0 (v-t i)*max 0 (min v T₁-t i))
theorem coarse_of_debit{ι:Type*}{I:Finset ι}{weight t:ι→ℚ}{S:ℚ}
  (hs:0<s)(hw:∀i∈I,0≤weight i)
  (hp:0 < ∑i∈I,weight i)
  (hT:S≤T^2 * ∑i∈I,weight i)
  (H:∀i<L.n,0<L.R i→T₀<L.level i →
   ∃P:Residual4 (L.R i),let u:=L.level i-T₀
    parentDebit I weight t (L.level i) (T₀+s)≤S *
     (if u≤ s then P.r₁-P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))):
  Coarse L T₀ s (mean I weight t) T:=by
 intro i hi hr ht
 obtain⟨P,hP⟩:=H i hi hr ht
 let u:=L.level i-T₀
 let r:=mean I weight t-T₀
 let A:=if u≤ s then P.r₁-P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂)
 have hu:0<u:=sub_pos.mpr ht
 have hA:0≤A:=by
  have h₂:=sub_nonneg.mpr P.step₂
  have h₁:=sub_nonneg.mpr P.bound
  unfold A
  split<;>positivity
 have hJ:=two_cut_jensen (v:=L.level i) (d:=min (L.level i) (T₀+s))
  (t:=t) (min_le_left _ _) hw (mean_mul hp (t:=t)).symm.le
 have hEq:u-r=L.level i-mean I weight t:=by unfold u r;ring
 have hMin:min u s-r=min (L.level i) (T₀+s)-mean I weight t:=by
  unfold u r
  rw[sub_sub_eq_add_sub, ←min_add_add_right]
  ring_nf
 refine⟨P,?_⟩
 change max 0 (u-r)*max 0 (min u s-r)≤T^2*A
 rw[hEq,hMin]
 apply le_of_mul_le_mul_left _ hp
 exact((hJ.trans hP).trans (mul_le_mul_of_nonneg_right hT hA)).trans_eq (by ring)
end

/- IrisEnvelope -/
section
variable{ι κ:Type*}{I:Finset ι}{weight t N:ι→ℚ}
variable{n:ℕ}{x:ℕ→ℚ}{m T₀ TE s S W z₀:ℚ}{L:Layers m}{P:Motion}
structure WidthGrid(L:Layers m) (n:ℕ) (x:ℕ→ℚ):Prop where
 pos:0<n
 bound:∀j<n,L.RelaxedWidth n (strip n j) (x j)
theorem WidthGrid.free(L:Layers m)(hn:0<n)
  (hx:∀j<n,0≤x j∧(n:ℚ)*m≤x j):
  WidthGrid L n x:=
 ⟨hn,fun j hj=>⟨(hx j hj).1,Or.inl (hx j hj).2⟩⟩
theorem WidthGrid.pressure{q b Q:ℚ}{w z:ℕ→ℚ}(h:Pressure L T₀ s b Q)
  (hT₀:0≤T₀)(hs:0<s)(hb:0<b)(hq:0<q)(hQ:q≤Q)(hn:0<n)
  (hcheck:∀j<n,PressureCheck q s b (strip n j) (x j-T₀) (w j) (z j)):
  WidthGrid L n x:=by
 refine⟨hn,fun j hj=> ?_⟩
 have H:=h.width hT₀ hs hb hq hQ (strip_nonneg n j) (hcheck j hj)
 rw[add_sub_cancel] at H
 exact Layers.Width.relax L H
structure Motion.Source(κ:Type*) (P:Motion) (L:Layers m) (I:Finset ι)
  (weight t N:ι→ℚ):Prop where
 nonneg:∀i∈I,0≤weight i
 time:∀i∈I,0≤t i
 price:∀i∈I,P.f*weight i≤N i
 layer:∀J⊆I,0<(∑i∈J,weight i)→ ∀i<L.n,0<L.R i →
  Motion.Layer κ P J weight t N (L.R i) (L.level i)
def Motion.Test(P:Motion)(m:ℚ)(n:ℕ)(x:ℕ→ℚ)(W z₀:ℚ):Prop:=
 ∃(a T:ℚ) (h u k:ℕ→ℚ) (B:ℕ→Bool),
  MotionRate P W a T ∧
  (∀j<n,0≤h j∧Tangent P.dim a T (strip n j) (h j) (u j) (k j)) ∧
  (∃j<n,B j=true) ∧
  (∑j∈range n,(if B j then z₀+h j else x j))≤(n:ℚ)*m
theorem Motion.Source.atMass(H:Motion.Source κ P L I weight t N)
  (G:WidthGrid L n x)(hc:P.Test m n x W z₀):
  AtMass I weight t W z₀:=by
 obtain⟨a,T,h,u,k,B,hr,hk,hB,hS⟩:=hc
 intro J hJ hp hm
 have hw:=fun i hi=>H.nonneg i (hJ hi)
 have ht:=fun i hi=>H.time i (hJ hi)
 have hz:=le_mean hw ht hp
 have Hm:Moving L P.dim (mean J weight t) a T:=
  fun i hi hiR=>(H.layer J hJ hp i hi hiR).moving hr hw hm
   (fun j hj=>H.price j (hJ hj))
 exact L.mean_lower G.pos G.bound (fun j hj=>
  Hm.width P.good hr.scale (strip_nonneg n j) (add_nonneg hz (hk j hj).1)
   (hk j hj).2) hB hS
structure CoarseSource(L:Layers m) (T₀ s S:ℚ) (I:Finset ι) (weight t:ι→ℚ):
  Prop where
 nonneg:∀i∈I,0≤weight i
 start:0≤T₀
 gap:0<s
 layer:∀J⊆I,0<(∑i∈J,weight i)→ ∀i<L.n,0<L.R i →
  T₀<L.level i →
  ∃P:Residual4 (L.R i),let u:=L.level i-T₀
   parentDebit J weight t (L.level i) (T₀+s)≤S *
    (if u≤ s then P.r₁-P.r₂ else (1-P.r₁)+(s/u)*(P.r₁-P.r₂))
def CoarseTest(m T₀ s S:ℚ)(n:ℕ)(x:ℕ→ℚ)(W z₀:ℚ):Prop:=
 ∃(T:ℚ) (y w c:ℕ→ℚ),T₀≤z₀∧z₀-T₀<s∧S≤T^2*W ∧
  (∀j<n,CoarseCheck T s (z₀-T₀) (strip n j) (y j) (w j) (c j)) ∧
  (∑j∈range n,min (x j) (T₀+y j))<(n:ℚ)*m
theorem CoarseSource.atMass(H:CoarseSource L T₀ s S I weight t)
  (G:WidthGrid L n x)(hc:CoarseTest m T₀ s S n x W z₀):
  AtMass I weight t W z₀:=by
 obtain⟨T,y,w,c,hz,hzs,hT,hy,hS⟩:=hc
 intro J hJ hp hm
 have hT':=hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have Hc:=coarse_of_debit H.gap (fun i hi=>H.nonneg i (hJ hi)) hp hT'
  (H.layer J hJ hp)
 exact(Hc.mean_lt H.gap H.start hz hzs G.pos G.bound hy hS).le
theorem grid_of_tests{n:ℕ}{mass lower:ℕ→ℚ}{Test:ℚ→ℚ→ Prop}
  (H:Mass I weight t T₀ TE)(h0:lower 0≤T₀)(hEnd:TE<lower (n+1))
  (htest:∀{u z},Test u z→ AtMass I weight t u z)
  (hrow:∀j≤n,lower (j+1)≤T₀ ∨
   (∃k<j,mass k≤ mass j∧lower (j+1)≤lower (k+1)) ∨
   Test (mass j) (lower (j+1))):
  Grid I weight t T₀ TE n mass lower:=by
 refine⟨h0,hEnd,?_⟩
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  intro hj
  rcases hrow j hj with h|⟨k,hk,hw,hl⟩|h
  · intro J hJ hp _
    have HJ:=H.subset hJ
    exact h.trans (le_mean HJ.nonneg HJ.lo hp)
  · exact(ih k hk (hk.le.trans hj)).mono hw hl
  · exact htest h
end
end Iris71

/- IrisKernel -/
section
namespace Iris71.Certificate
def sumN(n:ℕ)(f:ℕ→ℕ):ℕ:=
 Nat.rec 0 (fun i a=>a+f i) n
def allN(n:ℕ)(f:ℕ→Bool):Bool:=
 Nat.rec true (fun i a=>a && f i) n
theorem sumN_eq(n:ℕ)(f:ℕ→ℕ):sumN n f= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[sumN]
 | succ n ih=>
  rw[sum_range_succ, ←ih]
  rfl
theorem allN_eq{n:ℕ}{f:ℕ→Bool}:
  allN n f=true↔ ∀i<n,f i=true:=by
 induction n with
 | zero=>simp[allN]
 | succ n ih=>
  change (allN n f && f n)=true↔_
  rw[Bool.and_eq_true,ih]
  constructor
  · rintro ⟨h,h'⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact h _ hlt
    · exact h'
  · intro h
    exact⟨fun i hi=>h _ (Nat.lt_succ_of_lt hi),h _ (Nat.lt_succ_self _)⟩
def rat(s y:ℕ):ℚ:=(y:ℚ)/s
theorem rat_nonneg(s y:ℕ):0≤rat s y:=by unfold rat;positivity
theorem rat_le{s y z:ℕ}(hs:0<s):rat s y≤rat s z↔y≤z:=by
 have h:0<(s:ℚ):=by exact_mod_cast hs
 simp[rat,div_le_div_iff_of_pos_right h]
theorem rat_add(s y z:ℕ):rat s (y+z)=rat s y+rat s z:=by
 simp[rat,add_div]
theorem rat_mul(s t y z:ℕ):rat (s*t) (y*z)=rat s y*rat t z:=by
 simp[rat,mul_div_mul_comm]
theorem rat_sum(s n:ℕ)(f:ℕ→ℕ):
  rat s (sumN n f)= ∑j∈range n,rat s (f j):=by
 simp only[rat,sumN_eq,Nat.cast_sum,div_eq_mul_inv,sum_mul]
end Iris71.Certificate
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisDualScale -/
section
namespace Iris71.Dual
def val(x:ℕ):ℚ:=Certificate.rat unit x
theorem unit_pos:0<unit:=by decide
theorem unit_q:0<(unit:ℚ):=by exact_mod_cast unit_pos
theorem val_nn(x:ℕ):0≤val x:=Certificate.rat_nonneg _ _
theorem val_pos{x:ℕ}(h:0<x):0<val x:=by
 exact div_pos (by exact_mod_cast h) unit_q
@[simp] theorem val_zero:val 0=0:=by simp[val,Certificate.rat]
@[simp] theorem val_unit:val unit=1:=div_self unit_q.ne'
theorem val_le{x y:ℕ}:val x≤val y↔x≤y:=Certificate.rat_le unit_pos
theorem val_add(x y:ℕ):val (x+y)=val x+val y:=Certificate.rat_add _ _ _
theorem val_sub{x y:ℕ}(h:y≤x):val (x-y)=val x-val y:=by
 unfold val Certificate.rat
 rw[Nat.cast_sub h,sub_div]
theorem val_max(x y:ℕ):val (max x y)=max (val x) (val y):=by
 rcases le_total x y with h|h
 · rw[max_eq_right h,max_eq_right (val_le.mpr h)]
 · rw[max_eq_left h,max_eq_left (val_le.mpr h)]
theorem val_min(x y:ℕ):val (min x y)=min (val x) (val y):=by
 rcases le_total x y with h|h
 · rw[min_eq_left h,min_eq_left (val_le.mpr h)]
 · rw[min_eq_right h,min_eq_right (val_le.mpr h)]
theorem val_ramp(x y:ℕ):val (x-y)=max 0 (val x-val y):=by
 rcases le_total x y with h|h
 · rw[Nat.sub_eq_zero_of_le h,val_zero,max_eq_left (sub_nonpos.mpr (val_le.mpr h))]
 · rw[val_sub h,max_eq_right (sub_nonneg.mpr (val_le.mpr h))]
theorem val_scale(n x:ℕ):val (n*x)=n*val x:=by
 unfold val Certificate.rat
 rw[Nat.cast_mul,mul_div_assoc]
theorem val_whole(n:ℕ):val (n*unit)=n:=by rw[val_scale,val_unit,mul_one]
theorem times_le(x y:ℕ):val (times x y)≤val x*val y:=by
 have h:((x*y/unit:ℕ):ℚ)*unit≤x*(y:ℚ):=by
  exact_mod_cast Nat.div_mul_le_self (x*y) unit
 have hu:=unit_q
 unfold val Certificate.rat times
 field_simp
 linarith only[h]
theorem le_timesUp(x y:ℕ):val x*val y≤val (timesUp x y):=by
 have h:x*(y:ℚ)≤((x*y/unit+1:ℕ):ℚ)*unit:=by
  exact_mod_cast (Nat.lt_mul_div_succ (x*y) unit_pos).le.trans_eq (mul_comm _ _)
 have hu:=unit_q
 unfold val Certificate.rat timesUp times
 field_simp
 linarith only[h]
theorem over_le (x y : ℕ) : val («over» x y)*val y ≤ val x := by
 have h:((x*unit/y:ℕ):ℚ)*y≤x*(unit:ℚ):=by
  exact_mod_cast Nat.div_mul_le_self (x*unit) y
 have hu:=unit_q
 unfold val Certificate.rat «over»
 field_simp
 linarith only[h]
theorem le_overUp(x:ℕ){y:ℕ}(hy:0<y):val x≤val (overUp x y)*val y:=by
 have h:x*(unit:ℚ)≤((x*unit/y+1:ℕ):ℚ)*y:=by
  exact_mod_cast (Nat.lt_mul_div_succ (x*unit) hy).le.trans_eq (mul_comm _ _)
 have hu:=unit_q
 unfold val Certificate.rat overUp «over»
 field_simp
 linarith only[h]
theorem over_div (x : ℕ) {y : ℕ} (hy : 0 < y) : val («over» x y) ≤ val x / val y :=
 (le_div_iff₀ (val_pos hy)).mpr (over_le _ _)
theorem div_over(x:ℕ){y:ℕ}(hy:0<y):val x/val y≤val (overUp x y):=
 (div_le_iff₀ (val_pos hy)).mpr (le_overUp _ hy)
theorem val_half(x:ℕ):val (x/2)≤val x/2:=by
 have hh:=val_le.mpr (Nat.div_mul_le_self x 2)
 rw[mul_comm,val_scale] at hh
 norm_num at hh
 linarith only[hh]
end Iris71.Dual
end
section
open Finset

/- IrisSlices -/
section
namespace Iris71
namespace Layers
variable{m:ℚ}
def count(L:Layers m)(n j:ℕ):ℚ:=
 (∑i∈range L.n,(if strip n j<L.R i then (1:ℚ) else 0))/L.scale
def density(L:Layers m)(n j:ℕ):ℚ:=
 min ((n:ℚ)*m) (L.count n j)
theorem count_bound(L:Layers m){n j:ℕ}{x:ℚ}(hx:L.Width (strip n j) x):
  L.count n j≤x:=
 (div_le_iff₀ L.pos).mpr (strip_upper L.pos hx.1 hx.2)
theorem density_le(L:Layers m){n j:ℕ}{x:ℚ}(hx:L.Width (strip n j) x):
  L.density n j≤x:=
 (min_le_right _ _).trans (L.count_bound hx)
theorem density_relaxed(L:Layers m){n j:ℕ}{x:ℚ}
  (hx:L.RelaxedWidth n (strip n j) x):L.density n j≤x:=by
 rcases hx.2 with h|h
 · exact(min_le_left _ _).trans h
 · exact L.density_le h
theorem integrate_density(L:Layers m)(hm:0≤ m){n:ℕ}(hn:0<n):
  (n:ℚ)*m≤ ∑j∈range n,L.density n j:=by
 have hc:∀j,0≤L.count n j:=by
  intro j
  exact div_nonneg (sum_nonneg (fun _ _=>by split<;>norm_num)) L.pos.le
 by_cases h:∀j<n,L.count n j≤(n:ℚ)*m
 · have heq: ∑j∈range n,L.density n j= ∑j∈range n,L.count n j:=
    sum_congr rfl fun j hj=>min_eq_right (h j (mem_range.mp hj))
   rw[heq]
   apply le_of_mul_le_mul_right _ L.pos
   calc
    (n:ℚ)*m*L.scale=n*(m*L.scale):=by ring
    _≤n * ∑i∈range L.n,L.R i:=
     mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg n)
    _= ∑i∈range L.n,(n:ℚ)*L.R i:=by rw[mul_sum]
    _≤ ∑i∈range L.n, ∑j∈range n,
      (if strip n j<L.R i then (1:ℚ) else 0):=
     sum_le_sum fun i hi=>strips_lower hn (L.upper i (mem_range.mp hi))
    _= ∑j∈range n, ∑i∈range L.n,
      (if strip n j<L.R i then (1:ℚ) else 0):=sum_comm
    _=_:=by
     rw[sum_mul]
     exact sum_congr rfl fun j _=>(div_mul_cancel₀ _ L.pos.ne').symm
 · push Not at h
   obtain⟨j,hj,hj'⟩:=h
   have hnon:∀i∈range n,0≤L.density n i:=
    fun i _=>le_min (by positivity) (hc i)
   apply le_trans _ (single_le_sum hnon (mem_range.mpr hj))
   exact le_min le_rfl hj'.le
end Layers
namespace Certificate
def segment(l r:ℕ)(f:ℕ→ℚ):ℚ:=
 (∑j∈range r,f j) - ∑j∈range l,f j
variable{l r n:ℕ}{f g:ℕ→ℚ}
lemma segment_le(hlr:l≤r)(h:∀j,l≤j→j<r→f j≤g j):
  segment l r f≤ segment l r g:=by
 induction r,hlr using Nat.le_induction with
 | base=>simp[segment]
 | succ r hlr ih=>
  have hprev:=ih (fun j hj hk=>h j hj (Nat.lt_succ_of_lt hk))
  have hlast:=h r hlr (Nat.lt_succ_self _)
  unfold segment at *
  rw[sum_range_succ,sum_range_succ]
  linarith only[hprev,hlast]
lemma segment_eq(hlr:l≤r)(h:∀j,l≤j→j<r→f j=g j):
  segment l r f=segment l r g:=
 le_antisymm (segment_le hlr fun j hj hk=>(h j hj hk).le)
  (segment_le hlr fun j hj hk=>(h j hj hk).ge)
lemma segment_const(l r:ℕ)(a:ℚ):
  segment l r (fun _=>a)=((r:ℚ)-l)*a:=by
 simp[segment,sub_mul]
lemma segment_add(l r:ℕ)(f g:ℕ→ℚ):
  segment l r (fun j=>f j+g j)=segment l r f+segment l r g:=by
 simp only[segment,sum_add_distrib]
 ring
lemma segment_sub(l r:ℕ)(f g:ℕ→ℚ):
  segment l r (fun j=>f j-g j)=segment l r f-segment l r g:=by
 simp only[segment,sum_sub_distrib]
 ring
lemma segment_mul(l r:ℕ)(a:ℚ)(f:ℕ→ℚ):
  segment l r (fun j=>a*f j)=a*segment l r f:=by
 simp only[segment, ←mul_sum,mul_sub]
lemma segment_div(l r:ℕ)(a:ℚ)(f:ℕ→ℚ):
  segment l r (fun j=>f j/a)=segment l r f/a:=by
 simp only[segment,div_eq_mul_inv, ←sum_mul,sub_mul]
def diff(p:ℕ→ℕ)(l r:ℕ):ℕ:=p r-p l
def cell(p:ℕ→ℕ)(i:ℕ):ℕ:=diff p i (i+1)
def monoN(n:ℕ)(p:ℕ→ℕ):Bool:=allN n fun i=>decide (p i≤p (i+1))
theorem monoN.le{p:ℕ→ℕ}(h:monoN n p=true)(hlr:l≤r)(hr:r≤n):
  p l≤p r:=by
 induction r,hlr using Nat.le_induction with
 | base=>exact le_rfl
 | succ r _ ih=>
  exact(ih (Nat.le_of_succ_le hr)).trans
   (of_decide_eq_true (allN_eq.mp h r hr))
theorem segment_cells{p:ℕ→ℕ}(s:ℕ)(h:monoN n p=true)(hlr:l≤r)
  (hr:r≤n):segment l r (fun i=>rat s (cell p i))=rat s (diff p l r):=by
 induction r,hlr using Nat.le_induction with
 | base=>simp[segment,rat,diff]
 | succ r hlr ih=>
  have hprev:=ih (Nat.le_of_succ_le hr)
  have h₁:=monoN.le h hlr (Nat.le_of_succ_le hr)
  have h₂:=monoN.le h (Nat.le_succ _) hr
  have hz:diff p l (r+1)=diff p l r+cell p r:=by
   change p (r+1)-p l=p r-p l+(p (r+1)-p r)
   have h₂x27:p r≤p (r+1):=h₂
   omega
  rw[hz,rat_add,←hprev]
  unfold segment
  rw[sum_range_succ]
  ring
end Certificate
end Iris71
end
namespace Iris71.Certificate

/- IrisRuns -/
section
/- Store the 11-bit endpoint and 2-bit tag together for all runs, then the 35-bit arguments. A plan using no arguments needs only its header and endpoint table. -/
def blocks(p:ℕ):ℕ:=p%16
def stop(p i:ℕ):ℕ:=if i=0 then 0 else (p >>> (4+(i-1)*13))%2048
def tag(p i:ℕ):ℕ:=(p >>> (15+i*13))%4
def arg(p i:ℕ):ℕ:=(p >>> (4+blocks p*13+i*35))%(1 <<< 35)
-- [ag1 esp_quinticrows_nat: runCheck]
private def runCheckLoop(n lim:ℕ)(test:ℕ→ℕ→ℕ→ℕ→Bool)
  (cost:ℕ→ℕ→ℕ→ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→Bool
 | 0,l,_,_,acc=>Nat.beq l n && Nat.ble (Nat.add acc 1) lim
 | rem+1,l,hdr,args,acc=>
  let r:=Nat.land hdr 2047
  let t:=Nat.land (Nat.shiftRight hdr 11) 3
  let q:=Nat.land args 34359738367
  Nat.ble (Nat.add l 1) r && Nat.ble r n && test l r t q &&
  runCheckLoop n lim test cost rem r (Nat.shiftRight hdr 13) (Nat.shiftRight args 35)
   (Nat.add acc (cost l r t q))

def runCheck(n m p:ℕ)(test:ℕ→ℕ→ℕ→ℕ→Bool)
  (cost:ℕ→ℕ→ℕ→ℕ→ℕ):Bool:=
 let bl:=Nat.land p 15
 runCheckLoop n (Nat.mul n m) test cost bl 0
  (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0

theorem segments_telescope(p n:ℕ)(f:ℕ→ℚ):
  (∑i∈range n,segment (stop p i) (stop p (i+1)) f) =
   ∑j∈range (stop p n),f j:=by
 induction n with
 | zero=>simp[stop]
 | succ n ih=>rw[sum_range_succ,ih,segment];ring

private theorem runCheckLoop_sound{n lim s:ℕ}{test:ℕ→ℕ→ℕ→ℕ→Bool}
  {cost:ℕ→ℕ→ℕ→ℕ→ℕ}{f:ℕ→ℚ}(hs:0<s)
  (hblock:∀l r t q,l<r→ r≤n→test l r t q=true →
   segment l r f≤rat s (cost l r t q))
  (rem l hdr args acc:ℕ)
  (h:runCheckLoop n lim test cost rem l hdr args acc=true):
  (∑j∈range n,f j)-(∑j∈range l,f j)+rat s acc<rat s lim:=by
 induction rem generalizing l hdr args acc with
 | zero=>
  unfold runCheckLoop at h
  rw[Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with ⟨rfl,hacc⟩
  rw[sub_self,zero_add]
  have hs':0<(s:ℚ):=by exact_mod_cast hs
  rw[rat,rat,div_lt_div_iff_of_pos_right hs']
  have hlt:acc<lim:=by change acc+1≤lim at hacc;omega
  exact_mod_cast hlt
 | succ rem ih=>
  unfold runCheckLoop at h
  dsimp only at h
  rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  rcases h with ⟨⟨⟨hlr,hrn⟩,htest⟩,hrec⟩
  have hlt:l<Nat.land hdr 2047:=by change l+1≤_ at hlr;omega
  have hih:=ih _ _ _ _ hrec
  have hseg:=hblock _ _ _ _ hlt hrn htest
  unfold segment at hseg
  have hadd:rat s (Nat.add acc (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367))) =
    rat s acc+rat s (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367)):=
   rat_add s acc _
  rw[hadd] at hih
  linarith only[hih,hseg]

theorem runCheck.sound{n m p s:ℕ}{test:ℕ→ℕ→ℕ→ℕ→Bool}
  {cost:ℕ→ℕ→ℕ→ℕ→ℕ}{f:ℕ→ℚ}(hs:0<s)
  (hblock:∀l r t q,l<r→ r≤n→test l r t q=true →
   segment l r f≤rat s (cost l r t q))
  (h:runCheck n m p test cost=true):
  ∑j∈range n,f j<(n:ℚ)*rat s m:=by
 unfold runCheck at h
 dsimp only at h
 have hres:=runCheckLoop_sound hs hblock _ 0 _ _ 0 h
 simp only[Finset.range_zero,Finset.sum_empty,sub_zero,rat,Nat.cast_zero,zero_div,add_zero] at hres ⊢
 have hm:((Nat.mul n m:ℕ):ℚ)/(s:ℚ)=(n:ℚ)*((m:ℚ)/(s:ℚ)):=by
  change ((n*m:ℕ):ℚ)/(s:ℚ)=_
  rw[Nat.cast_mul,mul_div_assoc]
 rwa[hm] at hres
def ceiling(a b:ℕ):ℕ:=(a+b-1)/b
theorem ceiling_le{a b:ℕ}(hb:0<b):(a:ℚ)≤(ceiling a b:ℚ)*b:=by
 have h:a+b-1<(ceiling a b+1)*b:=
  (Nat.div_lt_iff_lt_mul hb).mp (by unfold ceiling;omega)
 rw[Nat.add_mul,Nat.one_mul] at h
 have hh:a≤ceiling a b*b:=by omega
 exact_mod_cast hh
theorem rat_ceil{a b s:ℕ}(hb:0<b):
  (a:ℚ)/b/s≤rat s (ceiling a b):=by
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
 exact(div_le_iff₀ (by exact_mod_cast hb:0<(b:ℚ))).mpr (ceiling_le hb)
end

/- IrisRoots -/
section
variable{n s d i j:ℕ}{R P:ℕ→ℕ}
def rootsCheck(n s d:ℕ)(R P:ℕ→ℕ):Bool:=
 monoN n R && monoN n P && allN n fun i=>
  let w:=cell R i
  let u:=cell P i
  decide (w≤ s∧0<u∧u≤ s ∧
   w^d*n≤ i*s^d∧(s^2-u^2)^(d-1)*n≤ i*(s^2)^(d-1) ∧
   (i+1<n→w≤cell R (i+1)∧cell P (i+1)≤u))
structure Roots(n s d:ℕ) (R P:ℕ→ℕ):Prop where
 count:0<n
 scale:0<s
 rp:monoN n R=true
 pp:monoN n P=true
 root:∀i<n,cell R i≤ s∧rat s (cell R i)^d≤ strip n i
 endpoint:∀i<n,0<cell P i∧cell P i≤ s ∧
  (1-rat s (cell P i)^2)^(d-1)≤ strip n i
 order:∀i j,i≤j→j<n→cell R i≤cell R j∧cell P j≤cell P i
lemma pow_fraction{a b c:ℕ}(hn:0<n)(hs:0<b)
  (h:a^c*n≤ i*b^c):((a:ℚ)/b)^c≤ strip n i:=by
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hs':0<(b:ℚ):=by exact_mod_cast hs
 unfold strip
 rw[div_pow,div_le_div_iff₀ (pow_pos hs' _) hn']
 exact_mod_cast h
lemma rat_complement{a:ℕ}(hs:0<s)(ha:a≤ s):
  1-rat s a^2=rat (s^2) (s^2-a^2):=by
 have h:a^2≤ s^2:=Nat.pow_le_pow_left ha _
 have hs':0<(s:ℚ):=by exact_mod_cast hs
 unfold rat
 rw[Nat.cast_sub h,Nat.cast_pow,Nat.cast_pow]
 field_simp
theorem rootsCheck.sound(hn:0<n)(hs:0<s)(h:rootsCheck n s d R P=true):
  Roots n s d R P:=by
 simp only[rootsCheck,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
 obtain⟨⟨hr,hp⟩,h⟩:=h
 refine⟨hn,hs,hr,hp,?_,?_,?_⟩
 · intro i hi
   obtain⟨h₁,-,-,h₂,-⟩:=h i hi
   exact⟨h₁,pow_fraction hn hs h₂⟩
 · intro i hi
   obtain⟨-,h₁,h₂,-,h₃,-⟩:=h i hi
   refine⟨h₁,h₂,?_⟩
   rw[rat_complement hs h₂]
   exact pow_fraction hn (pow_pos hs _) h₃
 · intro i j hij hj
   induction j,hij using Nat.le_induction with
   | base=>exact⟨le_rfl,le_rfl⟩
   | succ j _ ih=>
    have hj':=Nat.lt_of_succ_lt hj
    obtain⟨hr,hp⟩:=ih hj'
    obtain⟨-,-,-,-,-,ht⟩:=h j hj'
    exact⟨hr.trans (ht hj).1,(ht hj).2.trans hp⟩
theorem Roots.rle(H:Roots n s d R P)(hi:i<n):rat s (cell R i)≤1:=by
 unfold rat
 exact(div_le_one (by exact_mod_cast H.scale:0<(s:ℚ))).mpr
  (by exact_mod_cast (H.root i hi).1)
theorem Roots.ple(H:Roots n s d R P)(hi:i<n):rat s (cell P i)≤1:=by
 unfold rat
 exact(div_le_one (by exact_mod_cast H.scale:0<(s:ℚ))).mpr
  (by exact_mod_cast (H.endpoint i hi).2.1)
theorem Roots.ppos(H:Roots n s d R P)(hi:i<n):0<rat s (cell P i):=
 div_pos (by exact_mod_cast (H.endpoint i hi).1) (by exact_mod_cast H.scale)
theorem Roots.monoR(H:Roots n s d R P)(hij:i≤j)(hj:j<n):
  rat s (cell R i)≤rat s (cell R j):=
 (rat_le H.scale).mpr (H.order i j hij hj).1
theorem Roots.antiP(H:Roots n s d R P)(hij:i≤j)(hj:j<n):
  rat s (cell P j)≤rat s (cell P i):=
 (rat_le H.scale).mpr (H.order i j hij hj).2
end
end Iris71.Certificate
end

/- IrisCheckPressure -/
section
set_option maxHeartbeats 800000
namespace Iris71.Certificate
open Residual4
variable{n S s b v r u w z i:ℕ}
def childCapN(s:ℕ):=min s 5322000
theorem capN_pos(hs:0<s):0<childCapN s:=lt_min hs (by decide)
def preTest(n S s b v r u z i:ℕ):Prop:=
 r*childCapN s*S*(u*n*(S-z)+b*S*(n-i))≤v*u^2*min u (childCapN s)*(u+b)*n
def postTest(S s b v r u w:ℕ):Prop:=
 let D:=u+b
 let f:=w*(s+b)
 let g:=w*(childCapN s+b)
 r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b))≤v*s*u*S^2*D^3
instance:Decidable (preTest n S s b v r u z i):=by unfold preTest;infer_instance
instance:Decidable (postTest S s b v r u w):=by unfold postTest;infer_instance
theorem preTest.sound(hS:0<S)(hn:0<n)(hr:0<r)(hs:0<s)
  (hb:0<b)(hi:i<n)(hz:z≤S)(h:preTest n S s b v r u z i):
  preUpper (rat S b/(rat S u+rat S b)) (rat S z) (strip n i) ≤
   rat r v*rat S u^2*rat S (min u (childCapN s))/rat S (childCapN s):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hs':0<(childCapN s:ℚ):=by exact_mod_cast capN_pos hs
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 unfold preTest at h
 have ht:(r:ℚ)*childCapN s*S*((u:ℚ)*n*(S-(z:ℚ))+b*S*((n:ℚ)-i)) ≤
   v*(u:ℚ)^2*↑(min u (childCapN s))*(u+b)*n:=by
  rw[←Nat.cast_sub hi.le, ←Nat.cast_sub hz]
  exact_mod_cast h
 unfold preUpper rat strip
 rw[←add_div]
 field_simp
 linarith only[ht]
theorem postTest.sound(hS:0<S)(hr:0<r)(hb:0<b)(hw:w≤S)
  (h:postTest S s b v r u w):
  postUpper ((rat S s+rat S b)/(rat S u+rat S b))
   ((rat S (childCapN s)+rat S b)/(rat S u+rat S b))
   (rat S b/(rat S u+rat S b)) (rat S w) ≤
  rat r v*rat S u*rat S s:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 let D:=u+b
 let f:=w*(s+b)
 let g:=w*(childCapN s+b)
 change r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b))≤v*s*u*S^2*D^3 at h
 have ht:(r:ℚ)*(S-(w:ℚ))*(((S:ℚ)*D)^3+f*((S:ℚ)*D)^2+
   f*(g:ℚ)*((S:ℚ)*D+w*b))≤v*s*u*(S:ℚ)^2*D^3:=by
  exact_mod_cast h
 unfold postUpper rat
 rw[←add_div, ←add_div, ←add_div]
 field_simp
 unfold f g D at ht
 push_cast at ht
 linarith only[ht]
def rankTest (n S : ℕ) («Z» : ℕ → ℕ) : Bool :=
 allN n fun i=>
  let z := «Z» i
  decide (z≤S∧i*S≤z*n∧z^3*n^2≤ i^2*S^3)
theorem rankTest.sound {«Z» : ℕ → ℕ} (hn : 0 < n) (hS : 0 < S)
  (h : rankTest n S «Z» = true) (hi : i < n) :
  «Z» i ≤ S ∧ strip n i ≤ rat S («Z» i) ∧ rat S («Z» i)^3 ≤ (strip n i)^2 := by
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hi':=allN_eq.mp h i hi
 simp only[decide_eq_true_eq] at hi'
 obtain⟨h₁,h₂,h₃⟩:=hi'
 refine⟨h₁,?_,?_⟩
 · apply(div_le_div_iff₀ hn' hS').mpr
   exact_mod_cast h₂
 · unfold rat strip
   rw[div_pow,div_pow,div_le_div_iff₀ (pow_pos hS' _) (pow_pos hn' _)]
   exact_mod_cast h₃
def pressureTable (n S T s b v r : ℕ) (R «Z» «X» : ℕ → ℕ) : Bool :=
 monoN n «X» && (decide (S = 100000000) && allN n fun i =>
  let x := cell «X» i
  let u:=x-T
  decide (T ≤ x ∧ (u < s → preTest n S s b v r u («Z» i) i) ∧
   postTest S s b v r (max u s) (cell R i)))
theorem rat_sub{a b s:ℕ}(h:b≤a):rat s (a-b)=rat s a-rat s b:=by
 unfold rat
 rw[Nat.cast_sub h,sub_div]
theorem rat_one{a:ℕ}(hS:0<S)(ha:a≤S):rat S a≤1:=by
 apply(div_le_one (by exact_mod_cast hS:0<(S:ℚ))).mpr
 exact_mod_cast ha
theorem rat_pos{a:ℕ}(hS:0<S)(ha:0<a):0<rat S a:=
 div_pos (by exact_mod_cast ha) (by exact_mod_cast hS)
theorem rat_max{a b:ℕ}(hS:0<S):rat S (max a b)=max (rat S a) (rat S b):=by
 rcases le_total a b with h|h
 · rw[max_eq_right h,max_eq_right ((rat_le hS).mpr h)]
 · rw[max_eq_left h,max_eq_left ((rat_le hS).mpr h)]
theorem rat_min_cap{a b:ℕ}(hS:0<S):rat S (min a b)=min (rat S a) (rat S b):=by
 rcases le_total a b with h|h
 · rw[min_eq_left h,min_eq_left ((rat_le hS).mpr h)]
 · rw[min_eq_right h,min_eq_right ((rat_le hS).mpr h)]
theorem capN_rat(hS:S=100000000):rat S (childCapN s)=childCap (rat S s):=by
 subst S
 unfold childCapN childCap
 rw[rat_min_cap (by decide)]
 norm_num[rat]
theorem pressureTable.sound {T : ℕ} {R P «Z» «X» : ℕ → ℕ}
  (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
  (hs:0<s)(hb:0<b)(hr:0<r)
  (h : pressureTable n S T s b v r R «Z» «X» = true) (hi : i < n) :
  PressureCheck (rat r v) (rat S s) (rat S b) (strip n i) (rat S (cell «X» i)-rat S T)
   (rat S (cell R i)) (rat S («Z» i)) := by
 obtain⟨h₁,h₂,h₃⟩:=rankTest.sound H.count H.scale hZ hi
 simp only[pressureTable,Bool.and_eq_true] at h
 have hscl:=of_decide_eq_true h.2.1
 have hcell:=allN_eq.mp h.2.2 i hi
 simp only[decide_eq_true_eq] at hcell
 obtain⟨hT,hpre,hpost⟩:=hcell
 rw[←rat_sub hT]
 refine⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
  rat_one H.scale h₁,?_,?_⟩
 · intro hlt
   have hu : cell «X» i - T < s :=
    lt_of_not_ge fun hge=>hlt.not_ge ((rat_le H.scale).mpr hge)
   simpa only[rat_min_cap H.scale,capN_rat hscl] using
    preTest.sound H.scale H.count hr hs hb hi h₁ (hpre hu)
 · rw[←rat_max H.scale]
   simpa only[capN_rat hscl] using postTest.sound H.scale hr hb (H.root i hi).1 hpost
structure PayTable {m : ℚ} (L : Layers m) (n S : ℕ) («X» : ℕ → ℕ) : Prop where
 valid : monoN n «X» = true
 width : WidthGrid L n (fun i => rat S (cell «X» i))
theorem pressureTable.pay {T : ℕ} {R P «Z» «X» : ℕ → ℕ} {m Q : ℚ} {L : Layers m}
  (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
  (hs:0<s)(hb:0<b)(hr:0<r)(hv:0<v)
  (h : pressureTable n S T s b v r R «Z» «X» = true)
  (hQ:Pressure L (rat S T) (rat S s) (rat S b) Q)(hq:rat r v≤Q):
  PayTable L n S «X» :=
 ⟨by simp only[pressureTable,Bool.and_eq_true] at h;exact h.1,
   WidthGrid.pressure hQ (rat_nonneg _ _) (rat_pos H.scale hs) (rat_pos H.scale hb)
    (rat_pos hr hv) hq H.count (fun _ hi=>pressureTable.sound H hZ hs hb hr h hi)⟩
end Iris71.Certificate
end

/- IrisPay -/
section
open Finset
namespace Iris71.Certificate
variable {n S l r : ℕ} {«X» : ℕ → ℕ} {m : ℚ} {L : Layers m}
theorem PayTable.segment (H : PayTable L n S «X») (hlr : l ≤ r) (hr : r ≤ n) :
  segment l r (L.density n) ≤ rat S (diff «X» l r) := by
 rw[←segment_cells S H.valid hlr hr]
 exact segment_le hlr fun j _ hj=>
  L.density_relaxed (H.width.bound j (hj.trans_le hr))
theorem PayTable.cap {M : ℕ} {L : Layers (rat S M)} (H : PayTable L n S «X»)
  (hS : 0 < S) (ht : diff «X» 0 n < n*M) : False := by
 have h:=H.segment (Nat.zero_le n) le_rfl
 simp only[Certificate.segment,range_zero,sum_empty,sub_zero] at h
 have h':=(L.integrate_density (rat_nonneg _ _) H.width.pos).trans h
 unfold rat at h'
 rw[←mul_div_assoc,div_le_div_iff_of_pos_right
  (by exact_mod_cast hS:0<(S:ℚ))] at h'
 exact ht.not_ge (by exact_mod_cast h')
def unbounded(n S i:ℕ):ℕ:=i*(n*S)
theorem PayTable.free(hn:0<n)(hS:0<S)(hm:m≤1)(L:Layers m):
  PayTable L n S (unbounded n S):=by
 refine⟨allN_eq.mpr ?_,WidthGrid.free L hn ?_⟩
 · intro i _
   exact decide_eq_true (Nat.mul_le_mul_right _ (Nat.le_succ i))
 · intro j _
   have h:cell (unbounded n S) j=n*S:=by
    simp[cell,diff,unbounded,Nat.add_mul]
   rw[h]
   refine⟨rat_nonneg _ _,?_⟩
   have hS':0<(S:ℚ):=by exact_mod_cast hS
   unfold rat
   rw[Nat.cast_mul,mul_div_cancel_right₀ _ hS'.ne']
   exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm
theorem pressureTable.cap {T s b M v D : ℕ} {R P «Z» : ℕ → ℕ}
  {Q:ℚ}{L:Layers (rat S M)}
  (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
  (hs:0<s)(hb:0<b)(hr:0<D)(hv:0<v)
  (h : pressureTable n S T s b v D R «Z» «X» = true) (ht : diff «X» 0 n < n*M)
  (hQ:Pressure L (rat S T) (rat S s) (rat S b) Q):Q<rat D v:=by
 by_contra! hq
 exact(pressureTable.pay H hZ hs hb hr hv h hQ hq).cap H.scale ht
end Iris71.Certificate
end

/- IrisSupports -/
section
namespace Iris71.Certificate
variable{d n S l r:ℕ}{R P:ℕ→ℕ}{a T u v c w D ρ z m:ℚ}{L:Layers m}
def EndFit(d:ℕ)(a T u:ℚ):Prop:=
 2*((d:ℚ)-1)*u*a≤T*(d+((d:ℚ)-2)*u^2)
theorem EndFit.mono(h:EndFit d a T u)(hd:GoodDim d)(hT:0<T)
  (hu:0<u)(hu':u≤1)(hv:0<v)(hle:v≤u):EndFit d a T v:=by
 have hd':0≤(d:ℚ)-2:=by rcases hd with rfl|rfl<;>norm_num
 have h₁:0≤d-((d:ℚ)-2)*u*v:=by
  have h:=mul_le_of_le_one_right hd' hu'
  have h':=mul_le_of_le_one_right (mul_nonneg hd' hu.le) (hle.trans hu')
  linarith only[h,h']
 have h₂:=mul_nonneg (mul_nonneg hT.le (sub_nonneg.mpr hle)) h₁
 apply le_of_mul_le_mul_left _ hu
 unfold EndFit at *
 linarith only[h₂,mul_le_mul_of_nonneg_left h hv.le]
theorem EndFit.tangent(h:EndFit d a T u)(hd:GoodDim d)
  (hu:0<u)(hu':u≤1)(hc:(1-u^2)^(d-1)≤ρ):
  Tangent d a T ρ (T*u) u (1-u^2):=by
 have hpow:(1-u^2)^d≤ρ*(1-u^2):=by
  have h':(1-u^2)^d=(1-u^2)^(d-1)*(1-u^2):=by
   rcases hd with rfl|rfl<;>ring
  rw[h']
  exact mul_le_mul_of_nonneg_right hc (by nlinarith only[hu,hu'])
 refine⟨hu,hu',hpow,?_⟩
 unfold EndFit at h
 rw[max_eq_right (sub_nonneg.mpr h)]
 exact le_of_eq (by ring)
structure AffineFit(d:ℕ) (a T u c D:ℚ):Prop where
 pos:0<u
 small:u≤1
 coefficient:0≤c
 power:c^d≤1-u^2
 nonneg:0≤D
 bound:D≤a
 line:T*(d+((d:ℚ)-2)*u^2)≤2*((d:ℚ)-1)*u*a
 slope:2*((d:ℚ)-1)*u*D≤d*T*c
theorem AffineFit.tangent(h:AffineFit d a T u c D)(hw:0≤w)(hρ:w^d≤ρ):
  Tangent d a T ρ (a-D*w) u (c*w):=by
 refine⟨h.pos,h.small,?_,?_⟩
 · rw[mul_pow,mul_comm]
   exact mul_le_mul hρ h.power (pow_nonneg h.coefficient _) ((pow_nonneg hw _).trans hρ)
 · rw[max_eq_left (sub_nonpos.mpr h.line)]
   linarith only[mul_le_mul_of_nonneg_right h.slope hw]
theorem end_segment(H:Roots n S d R P)(M:Moving L d z a T)
  (hd:GoodDim d)(hT:0<T)(hz:0≤z)
  (hlr:l<r)(hr:r≤n)(he:EndFit d a T (rat S (cell P l))):
  segment l r (L.density n)≤((r:ℚ)-l)*z+T*rat S (diff P l r):=by
 have hl:=hlr.trans_le hr
 calc
  _≤ segment l r (fun i=>z+T*rat S (cell P i)):=by
   refine segment_le hlr.le fun i hli hir=> ?_
   have hi:=hir.trans_le hr
   have he':=he.mono hd hT (H.ppos hl) (H.ple hl) (H.ppos hi) (H.antiP hli hi)
   have ht:=he'.tangent hd (H.ppos hi) (H.ple hi) (H.endpoint i hi).2.2
   exact L.density_le (M.width hd hT (strip_nonneg _ _)
    (add_nonneg hz (mul_nonneg hT.le (rat_nonneg _ _))) ht)
  _=_:=by
   rw[segment_add,segment_const,segment_mul,segment_cells S H.pp hlr.le hr]
theorem affine_segment(H:Roots n S d R P)(M:Moving L d z a T)
  (hd:GoodDim d)(hT:0<T)(hz:0≤z)
  (hlr:l<r)(hr:r≤n)(ha:AffineFit d a T u c D):
  segment l r (L.density n)≤((r:ℚ)-l)*(z+a)-D*rat S (diff R l r):=by
 calc
  _≤ segment l r (fun i=>(z+a)-D*rat S (cell R i)):=by
   refine segment_le hlr.le fun i _ hir=> ?_
   have hi:=hir.trans_le hr
   have ht:=ha.tangent (rat_nonneg _ _) (H.root i hi).2
   have hD:=(mul_le_of_le_one_right ha.nonneg (H.rle hi)).trans ha.bound
   rw[add_sub_assoc]
   exact L.density_le (M.width hd hT (strip_nonneg _ _) (add_nonneg hz (sub_nonneg.mpr hD)) ht)
  _=_:=by
   rw[segment_sub,segment_const,segment_mul,segment_cells S H.rp hlr.le hr]
theorem moving_increase{z':ℚ}(M:Moving L d z a T)(hz:z≤z'):
  Moving L d z' a T:=by
 intro i hi hR
 obtain⟨t,y,ht,ht',hy,hr,h⟩:=M i hi hR
 refine⟨t,y,ht,ht',hy,hr,le_trans ?_ h⟩
 gcongr
end Iris71.Certificate
end
section
set_option maxHeartbeats 500000
namespace Iris71.Certificate

/- IrisCheckMove -/
section
variable {d n S l r a T u c D z y : ℕ} {R P «X» : ℕ → ℕ}
-- [ag1 esp_quinticrows_nat: moveCheck]
private theorem qr_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem qr_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem qr_sub(a b:ℕ):Nat.sub a b=a-b:=rfl
private theorem qr_div(a b:ℕ):Nat.div a b=a/b:=rfl

def endOK(d S a T u:ℕ):Bool:=
 Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.sub d 1)) u) a) S)
  (Nat.mul T (Nat.add (Nat.mul d (Nat.mul S S)) (Nat.mul (Nat.sub d 2) (Nat.mul u u))))

def affineOK(d S a T u c D:ℕ):Bool:=
 let s2:=Nat.mul S S
 let u2:=Nat.mul u u
 let cd:=match d with
  | 3=>Nat.mul (Nat.mul c c) c
  | 4=>let c2:=Nat.mul c c;Nat.mul c2 c2
  | _=>Nat.pow c d
 let sd2:=match d with
  | 3=>S
  | 4=>s2
  | _=>Nat.pow S (Nat.sub d 2)
 let d1u2:=Nat.mul (Nat.mul 2 (Nat.sub d 1)) u
 Nat.ble 1 u && Nat.ble u S && Nat.ble cd (Nat.mul (Nat.sub s2 u2) sd2) && Nat.ble D a &&
 Nat.ble (Nat.mul T (Nat.add (Nat.mul d s2) (Nat.mul (Nat.sub d 2) u2))) (Nat.mul (Nat.mul d1u2 a) S) &&
 Nat.ble (Nat.mul d1u2 D) (Nat.mul (Nat.mul d T) c)

theorem endOK.sound(hd:GoodDim d)(hS:0<S)
  (h:endOK d S a T u=true):
  EndFit d (rat S a) (rat S T) (rat S u):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have h₁:1≤d:=by rcases hd with rfl|rfl<;>decide
 have h₂:2≤d:=by rcases hd with rfl|rfl<;>decide
 unfold endOK at h
 rw[Nat.ble_eq] at h
 simp only[qr_add,qr_mul,qr_sub] at h
 have h':2*(d-1)*u*a*S≤T*(d*S^2+(d-2)*u^2):=by
  simpa only[sq] using h
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h'
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_one,Nat.cast_ofNat] at hh
 unfold EndFit rat
 field_simp
 linarith only[hh]

theorem affineOK.sound(hd:GoodDim d)(hS:0<S)
  (h:affineOK d S a T u c D=true):
  AffineFit d (rat S a) (rat S T) (rat S u) (rat S c) (rat S D):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have h₁:1≤d:=by rcases hd with rfl|rfl<;>decide
 have h₂:2≤d:=by rcases hd with rfl|rfl<;>decide
 unfold affineOK at h
 dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq] at h
 obtain⟨⟨⟨⟨⟨hu1,hu'⟩,hc0⟩,hD⟩,hl0⟩,hs0⟩:=h
 have hu:0<u:=by omega
 have hc:c^d≤(S^2-u^2)*S^(d-2):=by
  rcases hd with rfl | rfl
  · change c*c*c≤(S*S-u*u)*S at hc0
    have h1:c*c*c=c^3:=by ring
    have h2:S*S=S^2:=by ring
    have h3:u*u=u^2:=by ring
    rw[h1,h2,h3] at hc0;simpa using hc0
  · change c*c*(c*c)≤(S*S-u*u)*(S*S) at hc0
    have h1:c*c*(c*c)=c^4:=by ring
    have h2:S*S=S^2:=by ring
    have h3:u*u=u^2:=by ring
    rw[h1,h2,h3] at hc0;simpa using hc0
 simp only[qr_add,qr_mul,qr_sub] at hl0 hs0
 have hl:T*(d*S^2+(d-2)*u^2)≤2*(d-1)*u*a*S:=by simpa only[sq] using hl0
 have hs:2*(d-1)*u*D≤d*T*c:=hs0
 refine⟨rat_pos hS hu,rat_one hS hu',rat_nonneg _ _, ?_,rat_nonneg _ _,
  (rat_le hS).mpr hD, ?_, ?_⟩
 · rw[rat_complement hS hu']
   unfold rat
   rw[div_pow,div_le_div_iff₀ (pow_pos hS' _) (by positivity)]
   suffices c^d*S^2≤(S^2-u^2)*S^d from by exact_mod_cast this
   have heq:S^d=S^(d-2)*S^2:=by rw[←pow_add,Nat.sub_add_cancel h₂]
   rw[heq, ←mul_assoc]
   exact Nat.mul_le_mul_right _ hc
 · have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_one,Nat.cast_ofNat] at hh
   unfold rat
   field_simp
   linarith only[hh]
 · have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
   simp only[Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_one,Nat.cast_ofNat] at hh
   unfold rat
   field_simp
   linarith only[hh]

def endCost(S z T y l r:ℕ):ℕ:=
 Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) z) S) (Nat.mul T y)) (Nat.sub S 1)) S

def affineCost(S z a D y l r:ℕ):ℕ:=
 Nat.div (Nat.add (Nat.sub (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add z a)) S) (Nat.mul D y)) (Nat.sub S 1)) S

theorem endCost.sound(hS:0<S)(hlr:l≤r):
  ((r:ℚ)-l)*rat S z+rat S T*rat S y≤rat S (endCost S z T y l r):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have heq:endCost S z T y l r=ceiling ((r-l)*z*S+T*y) S:=by
  unfold endCost ceiling;simp only[qr_add,qr_mul,qr_sub,qr_div];congr 1;omega
 rw[heq]
 apply le_trans _ (rat_ceil hS)
 unfold rat
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hlr,Nat.cast_mul]
 field_simp
 exact le_rfl

theorem affineCost.sound(hS:0<S)(hlr:l≤r):
  ((r:ℚ)-l)*(rat S z+rat S a)-rat S D*rat S y ≤
   rat S (affineCost S z a D y l r):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have heq:affineCost S z a D y l r=ceiling ((r-l)*(z+a)*S-D*y) S:=by
  unfold affineCost ceiling;simp only[qr_add,qr_mul,qr_sub,qr_div];congr 1;omega
 rw[heq]
 apply le_trans _ (rat_ceil hS)
 have h:((r-l)*(z+a)*S:ℕ)≤((r-l)*(z+a)*S-D*y)+D*y:=by omega
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sub hlr] at hh
 unfold rat
 field_simp
 linarith only[hh]

def moveTest(d S a T u c D:ℕ)(P:ℕ→ℕ)(l _r t _q:ℕ):Bool:=
 match t with
 | 0=>true
 | 1=>endOK d S a T (Nat.sub (P (Nat.add l 1)) (P l))
 | _=>affineOK d S a T u c D

def moveCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t _q : ℕ) : ℕ :=
 match t with
 | 0 => Nat.sub («X» r) («X» l)
 | 1=>endCost S z T (Nat.sub (P r) (P l)) l r
 | _=>affineCost S z a D (Nat.sub (R r) (R l)) l r

def moveCheck (n S M d z a T u c D p : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
 runCheck n M p (moveTest d S a T u c D P) (moveCost S z a T D R P «X»)

theorem moveCheck.sound{M p:ℕ}{L:Layers (rat S M)}{b:ℚ}
  (H : Roots n S d R P) (hX : PayTable L n S «X») (hd : GoodDim d)
  (hT:0<rat S T)(hM:Moving L d b (rat S a) (rat S T))
  (h : moveCheck n S M d z a T u c D p R P «X» = true) :
  rat S z<b:=by
 by_contra! hb
 have hm:=moving_increase hM hb
 apply(L.integrate_density (rat_nonneg _ _) H.count).not_gt
 apply runCheck.sound H.scale _ h
 intro l r t q hlr hr ht
 unfold moveTest at ht
 unfold moveCost
 rcases t with _ | _ | t
 · exact hX.segment hlr.le hr
 · exact(end_segment H hm hd hT (rat_nonneg _ _) hlr hr
    (endOK.sound hd H.scale ht)).trans (endCost.sound H.scale hlr.le)
 · exact(affine_segment H hm hd hT (rat_nonneg _ _) hlr hr
    (affineOK.sound hd H.scale ht)).trans (affineCost.sound H.scale hlr.le)
end

/- IrisRates -/
section
structure Rates where
 d:ℕ
 y:ℕ
 second:ℕ
 quad:ℕ
 line:ℕ
 cross:ℕ
 base:ℕ
 static:ℕ
structure Rates.Valid(C:Rates) (P:Motion):Prop where
 den:0<C.d
 volume:P.E*P.V≤rat C.d C.second
 degree:rat C.d C.y≤P.Y
 quadratic:P.E^2*P.V≤rat C.d C.quad*(P.E-1)
 linear:P.V*P.Y^2≤rat C.d C.line
 transition:P.E≤rat C.d C.cross*(P.E-1)
 limit:P.C≤rat C.d C.base*P.L
 length:0≤P.L
 cubic:P.A*P.C^3≤P.f*rat C.d C.static
def Rates.check(C:Rates)(S W a T:ℕ):Bool:=
 decide (0<W∧0<a∧0<T ∧
  C.second*S^3≤T^2*W*C.d∧S*C.d≤a*C.y∧C.quad*S^3≤W*a^2*C.d ∧
  (C.line*S^2+W*S*C.d≤W*a*C.y∨C.cross*S≤a*C.y) ∧
  C.base*S≤a*C.d∧C.static*S^4≤a^3*W*C.d)
variable{C:Rates}{S W a T:ℕ}{P:Motion}
theorem Rates.check.sound(hS:0<S)(HC:C.Valid P)
  (h:C.check S W a T=true):MotionRate P (rat S W) (rat S a) (rat S T):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have he:=sub_pos.mpr P.heavy
 have hy:=P.degree
 have hv:=P.volume
 unfold Rates.check at h
 obtain⟨hW,ha,hT,hq,hy',hq',hl,hb,hc⟩:=of_decide_eq_true h
 have hA:=rat_pos hS ha
 have hW':=rat_pos hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 refine⟨hW',hA,rat_pos hS hT,HC.volume.trans ?_,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
 · unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq
   push_cast at hh
   linarith only[hh]
 · apply le_trans _ hy₀
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hy'
   push_cast at hh
   linarith only[hh]
 · have h₁:rat C.d C.quad≤rat S W*rat S a^2:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq'
    push_cast at hh
    linarith only[hh]
   have hh:=HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
   calc
    P.E^2≤rat S W*rat S a^2*(P.E-1)/P.V:=(le_div_iff₀ hv).mpr hh
    _=_:=by field_simp
 · rcases hl with hl|hl
   · left
     have h₁:rat C.d C.line≤rat S W*(rat S a*rat C.d C.y-1):=by
      unfold rat
      field_simp
      have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
      push_cast at hh
      linarith only[hh]
     rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
     exact HC.linear.trans (h₁.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hy₀ _) hW'.le))
   · right
     have h₁:rat C.d C.cross≤rat S a*rat C.d C.y:=by
      unfold rat
      field_simp
      have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
      push_cast at hh
      linarith only[hh]
     exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
 · have h₁:rat C.d C.base≤rat S a:=by
    exact(div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
   exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
 · apply HC.cubic.trans
   rw[mul_assoc]
   apply mul_le_mul_of_nonneg_left _ P.rate.le
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc
   push_cast at hh
   linarith only[hh]
end
end Iris71.Certificate
end
section
open Finset
namespace Iris71.Certificate

/- IrisGrid -/
section
structure Rows where
 last:ℕ
 w:ℕ→ℕ
 z:ℕ→ℕ
-- [ag1 esp_quinticrows_nat: rowsCheck]
def Rows.check(J:Rows)(T₀ TE:ℕ)(test:ℕ→Bool):Bool:=
 Nat.ble (J.z 0) T₀ && Nat.ble (Nat.add TE 1) (J.z (Nat.add J.last 1)) && allN (Nat.add J.last 1) test
def Rows.momentCheck(J:Rows)(S U C:ℕ):Bool:=
 allN (J.last+1) fun i=>decide (J.w i*(U-J.z i)≤C*S)
def Rows.prefixCheck(J:Rows)(n:ℕ)(right cap pick:ℕ→ℕ):Bool:=
 allN n fun i=>decide
  (pick i≤J.last∧J.w (pick i)≤cap i∧right i<J.z (pick i+1))
def Rows.Ready(J:Rows){ι:Type*}(S T₀ TE:ℕ)
  (I:Finset ι)(weight t:ι→ℚ):Prop:=
 Grid I weight t (rat S T₀) (rat S TE) J.last (fun j=>rat S (J.w j))
  (fun j=>rat S (J.z j))
variable{ι κ:Type*}{I:Finset ι}{weight t N:ι→ℚ}
variable{J:Rows}{S T₀ TE U C n:ℕ}
theorem rat_lt{x y:ℕ}(hS:0<S)(h:x<y):rat S x<rat S y:=by
 unfold rat
 rw[div_lt_div_iff_of_pos_right (by exact_mod_cast hS:0<(S:ℚ))]
 exact_mod_cast h
theorem Rows.ready{test:ℕ→Bool}(hS:0<S)(h:J.check T₀ TE test=true)
  (H:∀j≤J.last,test j=true →
   AtMass I weight t (rat S (J.w j)) (rat S (J.z (j+1)))):
  J.Ready S T₀ TE I weight t:=by
 simp only[check,Bool.and_eq_true,Nat.ble_eq,allN_eq] at h
 have hte:TE+1≤J.z (J.last+1):=h.1.2
 exact⟨(rat_le hS).mpr h.1.1,rat_lt hS (by omega),
  fun j hj=>H j hj (h.2 j (Nat.lt_succ_of_le hj))⟩
theorem Rows.Ready.moment(H:J.Ready S T₀ TE I weight t)(hS:0<S)
  (hM:Mass I weight t (rat S T₀) (rat S TE))(h:J.momentCheck S U C=true):
  (∑i∈I,weight i*max 0 (rat S U-t i))≤rat S C:=by
 apply Grid.moment H hM (rat_nonneg _ _)
 intro j hj
 have hj':=allN_eq.mp h j (Nat.lt_succ_of_le hj)
 have hx:J.w j*(U-J.z j)≤C*S:=of_decide_eq_true hj'
 rcases le_total U (J.z j) with hle|hle
 · rw[max_eq_left (sub_nonpos.mpr ((rat_le hS).mpr hle)),mul_zero]
   exact rat_nonneg _ _
 · rw[max_eq_right (sub_nonneg.mpr ((rat_le hS).mpr hle)), ←rat_sub hle]
   have hs':0<(S:ℚ):=by exact_mod_cast hS
   unfold rat
   field_simp
   rw[Nat.mul_comm C] at hx
   exact_mod_cast hx
theorem Rows.Ready.atCap{right cap pick:ℕ→ℕ}
  (H:J.Ready S T₀ TE I weight t)(hS:0<S)
  (h:J.prefixCheck n right cap pick=true){i:ℕ}(hi:i<n):
  ∃z:ℚ,rat S (right i)<z∧AtMass I weight t (rat S (cap i)) z:=by
 have hslot:=allN_eq.mp h i hi
 simp only[decide_eq_true_eq] at hslot
 obtain⟨hj,hw,hz⟩:=hslot
 exact⟨_,rat_lt hS hz,(Grid.row H _ hj).mono ((rat_le hS).mpr hw) le_rfl⟩
theorem Rows.Ready.prefix{right cap pick:ℕ→ℕ}
  (H:J.Ready S T₀ TE I weight t)(hS:0<S)
  (hw:∀i∈I,0≤weight i)
  (h:J.prefixCheck n right cap pick=true){i:ℕ}(hi:i<n):
  (∑j∈I with t j≤rat S (right i),weight j)≤rat S (cap i):=by
 obtain⟨_,hz,ha⟩:=H.atCap hS h hi
 exact ha.prefix hw (rat_nonneg _ _) hz
structure MoveRows extends Rows where
 a:ℕ→ℕ
 T:ℕ→ℕ
 u:ℕ→ℕ
 c:ℕ→ℕ
 D:ℕ→ℕ
 plan:ℕ→ℕ
def MoveRows.check(J:MoveRows)(n S M T₀ TE d:ℕ)(C:Rates)
  (R P «X» : ℕ → ℕ) : Bool :=
 J.toRows.check T₀ TE fun i=>
  C.check S (J.w i) (J.a i) (J.T i) &&
  moveCheck n S M d (J.z (i+1)) (J.a i) (J.T i) (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.ready{J:MoveRows}{M:ℕ}{L:Layers (rat S M)}
  {F : Motion} {C : Rates} {R P «X» : ℕ → ℕ}
  (H : Motion.Source κ F L I weight t N) (hX : PayTable L n S «X»)
  (hR:Roots n S F.dim R P)(hC:C.Valid F)
  (h : J.check n S M T₀ TE F.dim C R P «X» = true) :
  J.toRows.Ready S T₀ TE I weight t:=by
 apply Rows.ready hR.scale h
 intro j _ hj
 rw[Bool.and_eq_true] at hj
 have hr:=Rates.check.sound hR.scale hC hj.1
 intro K hK hp hm
 have hv:Moving L F.dim (mean K weight t) (rat S (J.a j)) (rat S (J.T j)):=
  fun i hi hiR=>(H.layer K hK hp i hi hiR).moving hr
   (fun k hk=>H.nonneg k (hK hk)) hm (fun k hk=>H.price k (hK hk))
 exact(moveCheck.sound hR hX F.good hr.scale hv hj.2).le
end

/- IrisOutput -/
section
structure Table where
 size:ℕ
 left:ℕ→ℕ
 right:ℕ→ℕ
 G:ℕ→ℕ
 H:ℕ→ℕ
 g:ℕ→ℕ
 h:ℕ→ℕ
 B:ℕ→ℕ
 moments:ℕ→ℕ
def Prefix{ι:Type*}(I:Finset ι)(w t:ι→ℚ)(S n:ℕ)
  (right cap:ℕ→ℕ):Prop:=
 ∀i<n,(∑j∈I with t j≤rat S (right i),w j)≤rat S (cap i)
structure Guard{ι:Type*} (I:Finset ι) (w t:ι→ℚ) (S n:ℕ)
  (right cap:ℕ→ℕ)(U₀ U₁ C₀ C₁:ℕ):Prop where
 pref:Prefix I w t S n right cap
 moment₀:(∑j∈I,w j*max 0 (rat S U₀-t j))≤rat S C₀
 moment₁:(∑j∈I,w j*max 0 (rat S U₁-t j))≤rat S C₁
theorem Prefix.single{ι:Type*}{I:Finset ι}{w t:ι→ℚ}{S n:ℕ}
  {right cap:ℕ→ℕ}(h:Prefix I w t S n right cap)
  (hw:∀j∈I,0≤w j){i:ℕ}(hi:i<n){j:ι}
  (hj:j∈I)(ht:t j≤rat S (right i)):w j≤rat S (cap i):=
 le_trans (single_le_sum (f:=w) (fun k hk=>hw k (mem_filter.mp hk).1)
  (mem_filter.mpr ⟨hj,ht⟩)) (h i hi)
def Rows.guardCheck(J:Rows)(S n:ℕ)(right cap pick:ℕ→ℕ)
  (U₀ U₁ C₀ C₁:ℕ):Bool:=
 J.prefixCheck n right cap pick && J.momentCheck S U₀ C₀ && J.momentCheck S U₁ C₁
theorem Rows.Ready.guard{ι:Type*}{I:Finset ι}{w t:ι→ℚ}
  {J:Rows}{S n T₀ TE U₀ U₁ C₀ C₁:ℕ}{right cap pick:ℕ→ℕ}
  (H:J.Ready S T₀ TE I w t)(hS:0<S)
  (hM:Mass I w t (rat S T₀) (rat S TE))
  (h:J.guardCheck S n right cap pick U₀ U₁ C₀ C₁=true):
  Guard I w t S n right cap U₀ U₁ C₀ C₁:=by
 simp only[guardCheck,Bool.and_eq_true] at h
 exact⟨fun _ hi=>H.prefix hS hM.nonneg h.1.1 hi,
  H.moment hS hM h.1.2,H.moment hS hM h.2⟩
end

/- IrisBin -/
section
def Table.ok(A:Table):Bool:=
 decide (0<A.size∧5310000≤A.right (A.size-1)) &&
 allN A.size fun i=>
  decide (250000≤A.left i∧A.left i≤A.right i∧A.right i≤6200000 ∧
   A.left i≤(if i=0 then 250000 else A.right (i-1)) ∧
   A.G i≤413*100000000∧A.H i≤694*100000000∧A.g i≤831*100000000 ∧
   A.h i≤1600*100000000∧A.B i≤1500*100000000)
structure Table.Valid(A:Table):Prop where
 pos:0<A.size
 last:5310000≤A.right (A.size-1)
 row:∀i<A.size,250000≤A.left i∧A.left i≤A.right i∧A.right i≤6200000 ∧
  A.left i≤(if i=0 then 250000 else A.right (i-1)) ∧
  A.G i≤413*100000000∧A.H i≤694*100000000∧A.g i≤831*100000000 ∧
  A.h i≤1600*100000000∧A.B i≤1500*100000000
theorem Table.ok.sound{A:Table}(h:A.ok=true):A.Valid:=by
 simp only[ok,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
 exact⟨h.1.1,h.1.2,h.2⟩
theorem Table.Valid.cover{A:Table}(h:A.Valid){t:ℚ}
  (hlo:rat 100000000 250000≤t)(hhi:t≤rat 100000000 5310000):
  ∃i<A.size,rat 100000000 (A.left i)≤t∧t≤rat 100000000 (A.right i):=by
 have hs:0<(100000000:ℕ):=by decide
 by_contra! hfail
 have hm:∀i<A.size,rat 100000000 (A.right i)<t:=by
  intro i
  induction i with
  | zero=>
   intro hi
   have h₀:=(h.row _ hi).2.2.2.1
   simp only[↓reduceIte] at h₀
   exact hfail 0 hi (((rat_le hs).mpr h₀).trans hlo)
  | succ i ih=>
   intro hi
   have h₀:=(h.row _ hi).2.2.2.1
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] at h₀
   exact hfail _ hi (((rat_le hs).mpr h₀).trans (ih (Nat.lt_of_succ_lt hi)).le)
 exact(hm (A.size-1) (Nat.sub_lt h.pos (by decide))).not_ge
  (hhi.trans ((rat_le hs).mpr h.last))
structure Parameters where
 mass:ℕ
 gap:ℕ
 U₀:ℕ
 U₁:ℕ
 h₀:ℕ
 h₁:ℕ
 B₀:ℕ
 B₁:ℕ
 G:Motion
 H:Motion
 g:Motion
 h:Motion
def Parameters.forHeight(p:Parameters):Parameters:=
 { p with U₀:=p.h₀,U₁:=p.h₁ }
def Parameters.forBoth(p:Parameters):Parameters:=
 { p with U₀:=p.B₀,U₁:=p.B₁ }
structure Bin where
 upper:ℕ
 «X» : ℕ → ℕ
 table:Table
def Bin.Selected(b:Bin){m:ℚ}(L:Layers m)(Q:ℚ):Prop:=
 Q≤rat 200 b.upper∧PayTable L 1024 100000000 b.X
structure Bin.Valid(b:Bin) (p:Parameters):Prop where
 grid:b.table.Valid
 strongG:∀{ι κ:Type*} {I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Source κ p.G L I w t N →
  Prefix I w t 100000000 b.table.size b.table.right b.table.G
 strongH:∀{ι κ:Type*} {I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Source κ p.H L I w t N →
  Prefix I w t 100000000 b.table.size b.table.right b.table.H
 weakG:∀{ι κ:Type*} {I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Source κ p.g L I w t N →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
   (b.table.moments 0) (b.table.moments 1)
 weakH:∀{ι κ:Type*} {I:Finset ι} {w t N:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  Motion.Source κ p.h L I w t N →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
   (b.table.moments 2) (b.table.moments 3)
 coarse:∀{ι:Type*} {I:Finset ι} {w t:ι→ℚ}
  {L:Layers (rat 100000000 p.mass)},PayTable L 1024 100000000 b.X →
  CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
  Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
  Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
   (b.table.moments 4) (b.table.moments 5)
end
end Iris71.Certificate
namespace Iris71.Dual
open Certificate

/- IrisDualMoments -/
section
inductive Family
 | full
 | weak
 | front
 | back
 | base
 deriving DecidableEq,Repr
def Family.useG:Family→Bool
 | .full | .weak=>true
 | _=>false
def Family.useH:Family→Bool
 | .full | .weak | .front=>true
 | _=>false
def Family.strongG:Family→Bool
 | .full=>true
 | _=>false
def Family.strongH:Family→Bool
 | .full | .front=>true
 | _=>false
def Family.strongJ:Family→Bool
 | .full | .back=>true
 | _=>false
structure Entry where
 family:Family
 t:ℚ
 N:ℚ
 Q:ℚ
 G:ℚ
 H:ℚ
 J:ℚ
def Entry.g(z:Entry):=if z.family.useG then z.G else 0
def Entry.h(z:Entry):=if z.family.useH then z.H else 0
def Entry.sG(z:Entry):=if z.family.strongG then z.G else 0
def Entry.sH(z:Entry):=if z.family.strongH then z.H else 0
def Entry.sJ(z:Entry):=if z.family.strongJ then z.J else 0
structure Entry.Basic(z:Entry):Prop where
 time:val 250000≤z.t
 endTime:z.t≤val 5310000
 samples:0≤z.N
 charge:0≤z.Q
 degree:0≤z.G
 height:0≤z.H
 reverse:0≤z.J
structure Pair where
 u:ℕ
 v:ℕ
structure Weights where
 «X» : ℕ
 g:Pair
 h:Pair
 H:Pair
 J:Pair
def Pair.coeff(c:Pair)(p:Parameters)(t:ℚ):=
 val c.u*max 0 (val p.U₀-t)+val c.v*max 0 (val p.U₁-t)
def Pair.objective(c:Pair)(A:Table)(i:ℕ):=
 val c.u*val (A.moments i)+val c.v*val (A.moments (i+1))
def Weights.objective(w:Weights)(b:Bin):=
 val w.X*rat 200 b.upper +
  w.g.objective b.table 0+w.h.objective b.table 2 +
  w.H.objective b.table 4+w.J.objective b.table 4
def Weights.charge(w:Weights)(p:Parameters)(z:Entry):=
 val w.X*z.Q +
  w.g.coeff p z.t*z.g+w.h.coeff p.forHeight z.t*z.h +
  w.H.coeff p.forBoth z.t*z.H+w.J.coeff p.forBoth z.t*z.J
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{p:Parameters}{b:Bin}
def Moment(p:Parameters)(A:Table)(r:ι→Entry)(I:Finset ι)
  (f:Entry→ℚ)(i:ℕ):Prop:=
 (∑z∈I,f (r z)*max 0 (val p.U₀-(r z).t))≤val (A.moments i) ∧
 (∑z∈I,f (r z)*max 0 (val p.U₁-(r z).t))≤val (A.moments (i+1))
structure Totals(p:Parameters) (b:Bin) (r:ι→Entry) (I:Finset ι):Prop where
 Q:(∑z∈I,(r z).Q)≤rat 200 b.upper
 g:Moment p b.table r I Entry.g 0
 h:Moment p.forHeight b.table r I Entry.h 2
 H:Moment p.forBoth b.table r I Entry.H 4
 J:Moment p.forBoth b.table r I Entry.J 4
theorem Moment.charge{A:Table}{f:Entry→ℚ}{i:ℕ}
  (h:Moment p A r I f i)(c:Pair):
  (∑z∈I,c.coeff p (r z).t*f (r z))≤c.objective A i:=by
 unfold Pair.objective
 apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h.1 (val_nn c.u))
  (mul_le_mul_of_nonneg_left h.2 (val_nn c.v)))
 rw[mul_sum,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun z _=>by unfold Pair.coeff;exact le_of_eq (by ring)
theorem Totals.bound{w:Weights}{n:ℚ}
  (h:Totals p b r I)(cost:w.objective b≤n)
  (localBound:∀z∈I,(r z).N≤w.charge p (r z)):
  (∑z∈I,(r z).N)≤n:=by
 apply(sum_le_sum localBound).trans
 simp only[Weights.charge,sum_add_distrib,←mul_sum]
 apply le_trans _ cost
 exact add_le_add (add_le_add (add_le_add (add_le_add
  (mul_le_mul_of_nonneg_left h.Q (val_nn _)) (h.g.charge _)) (h.h.charge _))
  (h.H.charge _)) (h.J.charge _)
def Weights.check(w:Weights)(b:Bin)(n:ℕ):Bool:=
 let term (c:Pair) (i:ℕ):=c.u*b.table.moments i+c.v*b.table.moments (i+1)
 decide (w.X*b.upper*unit +
  200*(term w.g 0+term w.h 2+term w.H 4+term w.J 4)≤n*200*unit)
theorem Weights.check.sound{w:Weights}{n:ℕ}(h:w.check b n=true):
  w.objective b≤val n:=by
 unfold Weights.check at h
 dsimp only at h
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr (of_decide_eq_true h)
 push_cast at hh
 unfold Weights.objective Pair.objective val rat
 have:=unit_q
 field_simp
 norm_num
 linarith only[hh]
end

/- IrisDualWindow -/
section
structure Window where
 l:ℕ
 t:ℕ
 G:ℕ
 H:ℕ
 g:ℕ
 h:ℕ
 C:ℕ
structure Window.Inside(W:Window) (z:Entry):Prop where
 left:val W.l≤z.t
 right:z.t≤val W.t
 G:z.sG≤val W.G
 H:z.sH≤val W.H
 J:z.sJ≤val W.H
 g:z.g≤val W.g
 h:z.h≤val W.h
 front:z.H≤val W.C
 back:z.J≤val W.C
def Window.covers(W:Window)(A:Table)(i:ℕ):Bool:=
 decide (W.l≤A.left i∧A.right i≤W.t∧A.G i≤W.G∧A.H i≤W.H ∧
  A.g i≤W.g∧A.h i≤W.h∧A.B i≤W.C)
def caps{ι:Type*}(I:Finset ι)(r:ι→Entry)(A:Table)
  (f:Entry→ℚ)(bound:ℕ→ℕ):Prop:=
 Prefix I (fun z=>f (r z)) (fun z=>(r z).t) unit A.size A.right bound
structure Upper{ι:Type*} (I:Finset ι) (r:ι→Entry) (A:Table):Prop where
 sG:caps I r A Entry.sG A.G
 sH:caps I r A Entry.sH A.H
 sJ:caps I r A Entry.sJ A.H
 g:caps I r A Entry.g A.g
 h:caps I r A Entry.h A.h
 H:caps I r A Entry.H A.B
 J:caps I r A Entry.J A.B
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{A:Table}{W:Window}
theorem caps.bound{z:ι}{i y:ℕ}{f:Entry→ℚ}{b:ℕ→ℕ}
  (h:caps I r A f b)(hn:∀z∈I,0≤f (r z))
  (hi:i<A.size)(hz:z∈I)(ht:(r z).t≤val (A.right i))(hb:b i≤y):
  f (r z)≤val y:=
 (Prefix.single h hn hi hz ht).trans (val_le.mpr hb)
theorem Upper.in_window(h:Upper I r A)(hn:∀z∈I,(r z).Basic)
  {z:ι}{i:ℕ}(hi:i<A.size)(hz:z∈I)
  (hl:val (A.left i)≤(r z).t)(ht:(r z).t≤val (A.right i))
  (hc:W.covers A i=true):W.Inside (r z):=by
 obtain⟨l,t,G,H,g,w,C⟩:=of_decide_eq_true hc
 refine⟨(val_le.mpr l).trans hl,ht.trans (val_le.mpr t),h.sG.bound ?_ hi hz ht G,
  h.sH.bound ?_ hi hz ht H,h.sJ.bound ?_ hi hz ht H,h.g.bound ?_ hi hz ht g,
  h.h.bound ?_ hi hz ht w,h.H.bound (fun i h=>(hn i h).height) hi hz ht C,
  h.J.bound (fun i h=>(hn i h).reverse) hi hz ht C⟩
 · intro i h
   unfold Entry.sG
   split
   · exact(hn i h).degree
   · exact le_rfl
 · intro i h
   unfold Entry.sH
   split
   · exact(hn i h).height
   · exact le_rfl
 · intro i h
   unfold Entry.sJ
   split
   · exact(hn i h).reverse
   · exact le_rfl
 · intro i h
   unfold Entry.g
   split
   · exact(hn i h).degree
   · exact le_rfl
 · intro i h
   unfold Entry.h
   split
   · exact(hn i h).height
   · exact le_rfl
structure Atlas where
 size:ℕ
 window:ℕ→ Window
def Atlas.covers(D:Atlas)(A:Table)(atRow:ℕ→ℕ):Bool:=
 allN A.size fun i=>
  decide (atRow i<D.size) && (D.window (atRow i)).covers A i
theorem Atlas.exists_window{D:Atlas}{atRow:ℕ→ℕ}(hc:D.covers A atRow=true)
  (hv:A.Valid)(h:Upper I r A)(hn:∀z∈I,(r z).Basic)
  {z:ι}(hz:z∈I):∃j<D.size,(D.window j).Inside (r z):=by
 obtain⟨i,hi,hl,ht⟩:=hv.cover (hn z hz).time (hn z hz).endTime
 obtain⟨hs,hw⟩:=Bool.and_eq_true_iff.mp (allN_eq.mp hc i hi)
 exact⟨atRow i,of_decide_eq_true hs,h.in_window hn hi hz hl ht hw⟩
end
end Iris71.Dual
end
namespace Iris71.Dual

/- IrisDualScore -/
section
open Certificate
structure Score where
 «X» : ℕ
 g:ℕ
 h:ℕ
 H:ℕ
 J:ℕ
def Pair.atTime(c:Pair)(p:Parameters)(t:ℕ):=
 times c.u (p.U₀-t)+times c.v (p.U₁-t)
def Weights.atTime(w:Weights)(p:Parameters)(t:ℕ):Score:=
 ⟨w.X,w.g.atTime p t,w.h.atTime p.forHeight t,w.H.atTime p.forBoth t,w.J.atTime p.forBoth t⟩
def Score.pass(s:Score)(f:Family)(g h j q:ℕ):Bool:=
 decide (unit*unit≤ s.X*q +
  s.g*(if f.useG then g else 0)+s.h*(if f.useH then h else 0)+s.H*h+s.J*j)
structure Lower(z:Entry) (f:Family) (g h j q:ℕ):Prop where
 mode:z.family=f
 degree:val g*z.N≤z.G
 height:val h*z.N≤z.H
 reverse:val j*z.N≤z.J
 charge:val q*z.N≤z.Q
variable{f:Family}{t g h j q:ℕ}{p:Parameters}{z:Entry}{w:Weights}
theorem Pair.atTime_le(c:Pair)(ht:z.t≤val t):
  val (c.atTime p t)≤c.coeff p z.t:=by
 unfold atTime coeff
 rw[val_add]
 apply add_le_add
 · apply(times_le _ _).trans
   rw[val_ramp]
   exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
 · apply(times_le _ _).trans
   rw[val_ramp]
   exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left ht _)) (val_nn _)
theorem Pair.payment {x : ℕ} {«Y» : ℚ} (c : Pair) (ht : z.t ≤ val t) (hn : 0 ≤ z.N)
  (hy : val x * z.N ≤ «Y») :
  val (c.atTime p t)*val x*z.N ≤ c.coeff p z.t * «Y» := by
 have h₀:=mul_nonneg (val_nn x) hn
 rw[mul_assoc]
 exact mul_le_mul (c.atTime_le ht) hy h₀ ((val_nn _).trans (c.atTime_le ht))
theorem Score.pass_one{s:Score}(hs:s.pass f g h j q=true):
  1≤val s.X*val q+val s.g*val (if f.useG then g else 0) +
   val s.h*val (if f.useH then h else 0)+val s.H*val h+val s.J*val j:=by
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr (of_decide_eq_true hs)
 simp only[Nat.cast_mul,Nat.cast_add] at hh
 unfold val rat
 have:=unit_q
 field_simp
 linarith only[hh]
theorem Score.sound(ht:z.t≤val t)(hn:0≤z.N)(hl:Lower z f g h j q)
  (hs:(w.atTime p t).pass f g h j q=true):
  z.N≤w.charge p z:=by
 have hg:val (if f.useG then g else 0)*z.N≤z.g:=by
  unfold Entry.g
  rw[hl.mode]
  split
  · exact hl.degree
  · simp
 have hh:val (if f.useH then h else 0)*z.N≤z.h:=by
  unfold Entry.h
  rw[hl.mode]
  split
  · exact hl.height
  · simp
 have he:=mul_le_mul_of_nonneg_right (pass_one hs) hn
 rw[one_mul] at he
 simp only[add_mul] at he
 apply he.trans
 apply add_le_add _ (w.J.payment (p:=p.forBoth) ht hn hl.reverse)
 apply add_le_add _ (w.H.payment (p:=p.forBoth) ht hn hl.height)
 apply add_le_add _ (w.h.payment (p:=p.forHeight) ht hn hh)
 apply add_le_add _ (w.g.payment ht hn hg)
 rw[mul_assoc]
 exact mul_le_mul_of_nonneg_left hl.charge (val_nn _)
end

/- IrisDualRate -/
section
def reciprocal(z:ℚ):ℚ:=
 let e:=max 0 (1-z/274860000)
 min (10/89) (e^2/(4001/1000*(1+e)))
theorem reciprocal_nn(z:ℚ):0≤reciprocal z:=by
 unfold reciprocal
 dsimp only
 apply le_min<;>positivity
theorem reciprocal_anti{u v:ℚ}(huv:u≤v):reciprocal v≤reciprocal u:=by
 let f:=max 0 (1-u/274860000)
 let e:=max 0 (1-v/274860000)
 have he:0≤e:=le_max_left _ _
 have hef:e≤f:=max_le_max le_rfl (by linarith only[huv])
 have hf:=he.trans hef
 apply min_le_min le_rfl
 change e^2/(4001/1000*(1+e))≤f^2/(4001/1000*(1+f))
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[sq_le_sq' (show -f≤e by linarith only[he,hf]) hef,
  mul_le_mul_of_nonneg_right hef (mul_nonneg he hf)]
theorem reciprocalN_bound(z:ℕ):val (reciprocalN z)≤reciprocal (val z):=by
 let e:=unit-(z/274860000+1)
 have he:val e≤ max 0 (1-val z/274860000):=by
  have h:z≤(z/274860000+1)*274860000:=
   (Nat.lt_mul_div_succ z (show 0<274860000 by decide)).le.trans_eq (mul_comm _ _)
  have h':=val_le.mpr h
  rw[mul_comm,val_scale] at h'
  norm_num at h'
  unfold e
  rw[val_ramp,val_unit]
  exact max_le_max le_rfl (by linarith only[h'])
 have h₁:0<4001*(unit+e):=by have:=unit_pos;positivity
 let y:=1000*e*e/(4001*(unit+e))
 have hy:y*(4001*(unit+e))≤1000*e*e:=Nat.div_mul_le_self _ _
 have hy':val y≤(val e)^2/(4001/1000*(1+val e)):=by
  have hz:=Nat.cast_le (α:=ℚ) |>.mpr hy
  push_cast at hz
  have hu:=unit_q
  unfold val Certificate.rat
  field_simp
  linarith only[hz]
 have hsmall:val 11235955≤10/89:=by norm_num[val,Certificate.rat,unit]
 have hcut:=reciprocal_anti (u:=val z) (v:=274860000*(1-val e))
 by_cases hneg:1-val z/274860000≤0
 · rw[max_eq_left hneg] at he
   have h₀:val e=0:=le_antisymm he (val_nn _)
   rw[h₀] at hy'
   have hh:val y≤0:=by simpa using hy'
   exact le_trans (val_le.mpr (min_le_right _ y)) (hh.trans (reciprocal_nn _))
 · rw[max_eq_right (le_of_not_ge hneg)] at he
   apply le_trans _ (hcut (by linarith only[he]))
   unfold reciprocalN reciprocal
   dsimp only
   rw[val_min,show 1-274860000*(1-val e)/274860000=val e by ring,
    max_eq_right (val_nn _)]
   exact min_le_min hsmall hy'
theorem reciprocalN_le{z:ℕ}{v:ℚ}(h:v≤val z):
  val (reciprocalN z)≤reciprocal v:=
 (reciprocalN_bound _).trans (reciprocal_anti h)
theorem reciprocalN_pos{z:ℕ}(h:0<val (reciprocalN z)):0<reciprocal (val z):=
 h.trans_le (reciprocalN_bound _)
end
end Iris71.Dual
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

namespace Iris71.Certificate
def shadowBase:ℕ:=5698460
def shadowHigh:ℕ:=6760000
def shadowSlope:ℕ:=256
def shadowGate:ℚ:=rat 100000000 (shadowHigh+250100)
def shadowTop:ℕ:=8200000
def shadowEdge(s:ℚ):ℚ:=
 if s=rat 100000000 shadowHigh then rat 100000000 (shadowTop+250100) else shadowGate
def shadowRate(s:ℚ):ℚ:=
 if s=rat 100000000 shadowBase∨s=rat 100000000 shadowHigh then rat 100 shadowSlope else 0
theorem shadowLimit {S s p «X» : ℕ} {w x : ℚ}
  (hS:S=100000000)
  (hc:(s=shadowBase∧100*S+shadowSlope*(shadowHigh+250100) ≤
   100*p + shadowSlope*«X») ∨
   (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p + shadowSlope*«X»))
  (hh : x ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s))) (hx : rat S «X» < w) :
  x≤rat S p:=by
 subst S
 rcases hc with ⟨rfl,r⟩|⟨rfl,r⟩
 · have h:(100:ℚ)*100000000+shadowSlope*(shadowHigh+250100:ℕ) ≤
     (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
   norm_num[rat,shadowRate,shadowGate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
   linarith only[hh,hx,h]
 · have h:(100:ℚ)*100000000+shadowSlope*(shadowTop+250100:ℕ) ≤
     (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
   norm_num[rat,shadowRate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
   linarith only[hh,hx,h]
end Iris71.Certificate
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

namespace Iris71.Residual4
variable{R u s b Q q ρ x p p₂ p₃:ℚ}(P:Residual4 R)

/-- Keep the residual explicit so that pressure and motion can be applied
to the same row of the filtration. -/
def pressureAt(u s b Q:ℚ):Prop:=
 Q*u*min u s*min u (childCap s)/childCap s ≤
  if u≤ s then P.pre (b/(u+b))
  else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))

def postBound(a d y p p₂ p₃ ρ:ℚ):ℚ:=
 1-(1-a)*p-a*(1-d)*p₂-a*d*(1-y)*p₃-a*d*y*ρ

theorem post_bound{a d y:ℚ}(hρ:0≤ρ)(hR:ρ<R)
  (hp:0≤p)(ht:p≤P.r₁)(h₂:p₂^3≤p^2*ρ)(h₃:p₃^3≤p*ρ^2)
  (ha:0≤a)(ha':a≤1)(hd:0≤d)(hd':d≤1)
  (hy:0≤y)(hy':y≤1):
  P.post a d y≤postBound a d y p p₂ p₃ ρ:=by
 have hr:=hρ.trans_lt hR
 have hr₂:p₂≤P.r₂:=by
  apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₂ hr).le
  exact h₂.trans ((mul_le_mul (pow_le_pow_left₀ hp ht 2) hR.le hρ
   (sq_nonneg _)).trans (P.rank₂ hr))
 have hr₃:p₃≤P.r₃:=by
  apply le_of_pow_le_pow_left₀ (by decide:3≠(0:ℕ)) (P.toResidual3.pos₃ hr).le
  exact h₃.trans ((mul_le_mul ht (pow_le_pow_left₀ hρ hR.le 2) (sq_nonneg _)
   (hp.trans ht)).trans (P.rank₃ hr))
 have u₁:=mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')
 have u₂:=mul_le_mul_of_nonneg_left hr₂ (mul_nonneg ha (sub_nonneg.mpr hd'))
 have u₃:=mul_le_mul_of_nonneg_left hr₃ (mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy'))
 have u₄:=mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) (mul_nonneg (mul_nonneg ha hd) hy)
 unfold post postBound
 linarith only[u₁,u₂,u₃,u₄]

theorem pressure_cap(hP:P.pressureAt u s b Q)(hs:0<s)
  (hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)(hR:ρ<R)
  (hx:s≤x)(hu:x<u)(hp:0≤p)
  (h₂:p₂^3≤p^2*ρ)(h₃:p₃^3≤p*ρ^2)
  (ht:postBound ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
   q*x*s):P.r₁<p:=by
 by_contra! hle
 have hsu:=hx.trans_lt hu
 have hx':=hs.trans_le hx
 have hu':=hx'.trans hu
 have hc:=childCap_pos hs
 have hd:=(childCap_le s).trans hx
 unfold pressureAt at hP
 rw[min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
 have hxb:0<x+b:=by positivity
 have ha:(s+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hd':(childCap s+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hy:b/(x+b)≤1:=(div_le_one hxb).mpr (by linarith)
 have hra:=P.post_bound (a:=(s+b)/(x+b)) (d:=(childCap s+b)/(x+b)) (y:=b/(x+b))
  hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
  (by positivity) hy
 have hm:P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b)) ≤
   P.post ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)):=by
  have h₁:=sub_nonneg.mpr P.step₂
  have h₂':=sub_nonneg.mpr P.step₃
  have h₃':=sub_nonneg.mpr P.step₄
  unfold post
  gcongr
 apply(hP.trans (hm.trans (hra.trans ht))).not_gt
 calc
  q*x*s<q*u*s:=by gcongr
  _≤Q*u*s:=by gcongr
  _=Q*u*s*childCap s/childCap s:=by field_simp
end Iris71.Residual4

namespace Iris71.Certificate
open Residual4

variable{n S s b v r x p p₂ p₃ i:ℕ}{R u Q:ℚ}

/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def capTest(n S s b v r x p p₂ p₃ i:ℕ):Prop:=
 let D:=x+b
 let A:=s+b
 let E:=childCapN s+b
 s≤x∧p₂^3*n≤p^2*i*S∧p₃^3*n^2≤p*i^2*S^2 ∧
  r*S^2*n*D^3≤v*x*s*n*D^3+r*S*n*((x-s)*p*D^2+A*(x-childCapN s)*p₂*D +
   A*E*x*p₃)+r*S^2*A*E*b*i

instance:Decidable (capTest n S s b v r x p p₂ p₃ i):=by
 unfold capTest
 infer_instance

private theorem cap_algebra{n S s b v r x p p₂ p₃ i d:ℚ}
  (hn:0<n)(hS:0<S)(hr:0<r)(hD:0<x+b)
  (h:r*S^2*n*(x+b)^3≤v*x*s*n*(x+b)^3 +
   r*S*n*((x-s)*p*(x+b)^2+(s+b)*(x-d)*p₂*(x+b)+(s+b)*(d+b)*x*p₃) +
   r*S^2*(s+b)*(d+b)*b*i):
  postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
   v/r*(x/S)*(s/S):=by
 unfold postBound
 field_simp
 linarith only[h]

theorem capTest.bound(hn:0<n)(hS:S=100000000)(hr:0<r)(hb:0<b)
  (h:capTest n S s b v r x p p₂ p₃ i):
  rat S s≤rat S x ∧
  rat S p₂^3≤rat S p^2*strip n i ∧
  rat S p₃^3≤rat S p*strip n i^2 ∧
  postBound ((rat S s+rat S b)/(rat S x+rat S b))
   ((childCap (rat S s)+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
   (rat S p) (rat S p₂) (rat S p₃) (strip n i)≤rat r v*rat S x*rat S s:=by
 obtain⟨hx,h₂,h₃,ht⟩:=h
 have hS₀:0<S:=by omega
 have hS':0<(S:ℚ):=by exact_mod_cast hS₀
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 refine⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
 · have ht':(p₂:ℚ)^3*n≤(p:ℚ)^2*i*S:=by exact_mod_cast h₂
   unfold rat strip
   field_simp
   linarith only[ht']
 · have ht':(p₃:ℚ)^3*n^2≤(p:ℚ)*i^2*S^2:=by exact_mod_cast h₃
   unfold rat strip
   field_simp
   linarith only[ht']
 · have hd:childCapN s≤x:=(min_le_left _ _).trans hx
   rw[←capN_rat hS]
   unfold rat strip
   rw[←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
    div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
   apply cap_algebra hn' hS' hr' (by positivity)
   rw[←Nat.cast_sub hx,←Nat.cast_sub hd]
   exact_mod_cast ht

theorem capTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)(hv:0<v)
  (h:capTest n S s b v r x p p₂ p₃ i)
  {P:Residual4 R}(hP:P.pressureAt u (rat S s) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:strip n i<R)(hu:rat S x<u):
  P.r₁<rat S p:=by
 have hS₀:0<S:=by omega
 obtain⟨hx,h₂,h₃,ht⟩:=capTest.bound hn hS hr hb h
 exact P.pressure_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hb) (rat_pos hr hv)
  hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht

end Iris71.Certificate
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualTime -/
section
namespace Iris71.Dual
structure Phase where
 C:ℕ
 L:ℕ
 L₀:ℕ
 L₂:ℕ
 base:ℕ
 s:ℕ
 early:ℕ
 late:ℕ
 axis:ℕ
 loss:ℕ
 proper:ℕ
 curve:ℕ
def first:Phase:=
 ⟨1798103000,51786,11434,268708,17449,213520279,4,6,3717994,1251000000,8400,157⟩
def second:Phase:=
 ⟨1713300000,55705,15353,276546,18429,202000000,5,7,3926726,1350000000,12700,270⟩
def Window.r(W:Window):ℕ:=if W.l≤820000 then 0 else W.l-250000
def Active(z:Entry)(r:ℚ):Prop:=
 val 820000<z.t∧0<r∧r≤z.t-val 250000
def Phase.eta(P:Phase)(r:ℚ):=
 if r≤val 1100000 then P.early*r
 else if val 1175000≤r then P.late*(r+val 205000) else P.late*r
def Phase.etaN(P:Phase)(r:ℕ):=
 if r≤1100000 then P.early*r
 else if 1175000≤r then P.late*(r+205000) else P.late*r
def Phase.line(P:Phase)(r d:ℚ):=
 P.base*r*reciprocal (P.L*d)/d
def Phase.lineN(P:Phase)(r d:ℕ):=
 «over» (times (P.base*r) (reciprocalN (P.L*d))) d
/-- On the shorter frames the integer defect vanishes. Round the reduced
    upper bound upward before dividing by the available time. -/
def Phase.narrow(P:Phase):=(100*P.C+100)/101
def Phase.cartSize(P:Phase)(r:ℚ):=
 if val 4000000≤r∧P.C≤2000000000 then P.narrow else P.C
def Phase.cart(P:Phase)(r:ℚ):=P.line r (val (P.cartSize r)/r)
def Phase.cartN(P:Phase)(r:ℕ):=
 P.lineN r (overUp (if 4000000≤r∧P.C≤2000000000 then P.narrow else P.C) r)
def Phase.direct(P:Phase)(r d cap:ℚ):=
 min (P.line r d) (P.base*r/(8*cap))
def Phase.directN(P:Phase)(r d cap:ℕ):=
 min (P.lineN r d) («over» (P.base*r) (8*cap))
def Phase.payout(P:Phase)(r q:ℚ):=min (P.eta r) (max (P.cart r) q)
def Phase.payoutN(P:Phase)(r q:ℕ):=min (P.etaN r) (max (P.cartN r) q)
def Phase.Paid(P:Phase)(z:Entry)(f:ℚ→ℚ):Prop:=
 ∀r,Active z r→ P.payout r (f r)*z.N≤z.Q
def Phase.Plain(P:Phase)(z:Entry):=P.Paid z (fun _=>0)
variable{P:Phase}{r d c q:ℕ}{x y:ℚ}{z:Entry}{W:Window}
theorem Window.active(hw:W.Inside z)(hr:0<W.r):Active z (val W.r):=by
 unfold r at hr
 split at hr
 · omega
 rename_i hn
 have h:=lt_of_not_ge hn
 refine⟨lt_of_lt_of_le ?_ hw.left,?_,?_⟩
 · exact lt_of_not_ge fun hh=>hn (val_le.mp hh)
 · rw[r,ite_eq_right hn]
   exact val_pos hr
 · rw[r,ite_eq_right hn,val_sub (by omega)]
   linarith only[hw.left]
theorem Phase.etaN_eq(P:Phase)(r:ℕ):val (P.etaN r)=P.eta (val r):=by
 unfold etaN eta
 simp only[val_le]
 split
 · rw[val_scale]
 split
 · rw[val_scale,val_add]
 rw[val_scale]
theorem Phase.lineN_le(P:Phase)(r:ℕ)(hx:0<x)(hd:x≤val d):
  val (P.lineN r d)≤P.line (val r) x:=by
 unfold lineN line
 have hr:P.L*x≤val (P.L*d):=by
  rw[val_scale]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
 have hleft:=(over_le (times (P.base*r) (reciprocalN (P.L*d))) d).trans (times_le _ _)
 rw[val_scale] at hleft
 apply(le_div_iff₀ hx).mpr
 exact(mul_le_mul_of_nonneg_left hd (val_nn _)).trans (hleft.trans
  (mul_le_mul_of_nonneg_left (reciprocalN_le hr) (mul_nonneg (Nat.cast_nonneg _) (val_nn _))))
theorem Phase.cartN_le(hP:0<P.C)(hr:0<r):
  val (P.cartN r)≤P.cart (val r):=by
 unfold cartN cart cartSize
 simp only[val_le]
 refine P.lineN_le r (div_pos (val_pos ?_) (val_pos hr)) (div_over _ hr)
 split
 · unfold narrow
   omega
 · exact hP
theorem Phase.directN_le(P:Phase)(r:ℕ)(hx:0<x)(hd:x≤val d)
  (hc:0<c):val (P.directN r d c)≤P.direct (val r) x (val c):=by
 unfold directN direct
 rw[val_min]
 refine min_le_min (P.lineN_le _ hx hd) ?_
 have hh:=over_div (P.base*r) (show 0<8*c by omega)
 rw[val_scale,val_scale] at hh
 norm_num at hh
 exact hh
theorem Phase.Paid.localBound_at{f:ℚ→ℚ}(hP:0<P.C)
  (h:Active z (val W.r)→ P.payout (val W.r) (f (val W.r))*z.N≤z.Q)
  (hb:z.Basic)(hw:W.Inside z)
  (hq:Active z (val W.r)→val q≤f (val W.r)):
  val (P.payoutN W.r q)*z.N≤z.Q:=by
 rcases Nat.eq_zero_or_pos W.r with he|hr
 · simp[payoutN,he,etaN,hb.charge]
 have ha:=Window.active hw hr
 apply le_trans _ (h ha)
 apply mul_le_mul_of_nonneg_right _ hb.samples
 unfold payoutN payout
 rw[val_min,val_max,etaN_eq]
 exact min_le_min le_rfl (max_le_max (cartN_le hP hr) (hq ha))
theorem Phase.Paid.localBound{f:ℚ→ℚ}(hP:0<P.C)(h:P.Paid z f)
  (hb:z.Basic)(hw:W.Inside z)
  (hq:Active z (val W.r)→val q≤f (val W.r)):
  val (P.payoutN W.r q)*z.N≤z.Q:=
 Phase.Paid.localBound_at (f:=f) hP (h _) hb hw hq
theorem Phase.Plain.localBound(hP:0<P.C)(h:P.Plain z)
  (hb:z.Basic)(hw:W.Inside z):
  val (P.payoutN W.r 0)*z.N≤z.Q:=
 Phase.Paid.localBound hP h hb hw (fun _=>val_zero.le)
end Iris71.Dual
end

/- AtlasRees71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable{K L:Type*} [Field K][Field L][Algebra K L]
abbrev Grade:=ℕ×ℕ
abbrev BigRing(L:Type*) [Field L]:=AddMonoidAlgebra L Grade
def cell(A B:Submodule K L)(d:Grade):Submodule K L:=
 A^d.1*B^d.2
variable{A B:Submodule K L}
theorem cell_add(A B:Submodule K L)(d e:Grade):
  cell A B (d+e)=cell A B d*cell A B e:=by
 simp only[cell,Prod.fst_add,Prod.snd_add,pow_add]
 ac_rfl
theorem cell_mul{d e:Grade}{x y:L}(hx:x∈cell A B d)
  (hy:y∈cell A B e):x*y∈cell A B (d+e):=by
 rw[cell_add]
 exact Submodule.mul_mem_mul hx hy
theorem convolution{W U V:Grade→ Submodule K L}{f g:BigRing L}
  (hf:∀d,f.coeff d∈U d)(hg:∀d,g.coeff d∈V d)
  (hm:∀d e x y,x∈U d→y∈V e→x*y∈W (d+e))(n:Grade):
  (f*g).coeff n∈W n:=by
 classical
 rw[coeff_mul]
 simp only[Finsupp.sum]
 apply Submodule.sum_mem
 intro d hd
 apply Submodule.sum_mem
 intro e he
 split
 · next h=>rw[←h];exact hm _ _ _ _ (hf d) (hg e)
 · exact Submodule.zero_mem _
theorem single_system{U:Grade→ Submodule K L}{d:Grade}{x:L}
  (hx:x∈U d):∀n,(single d x:BigRing L).coeff n∈U n:=by
 classical
 intro n
 rw[coeff_single,Finsupp.single_apply]
 split
 · next h=>rwa[←h]
 · exact Submodule.zero_mem _
def rees(A B:Submodule K L):Subalgebra K (BigRing L) where
 carrier:={f | ∀d,f.coeff d∈cell A B d}
 add_mem':=fun hf hg d=>(cell A B d).add_mem (hf d) (hg d)
 zero_mem':=fun d=>(cell A B d).zero_mem
 one_mem':=single_system (d:=0) (x:=1) (by
  simp[cell])
 mul_mem':=fun hf hg=>convolution hf hg (fun _ _ _ _=>cell_mul)
 algebraMap_mem':=fun r=>single_system (d:=0) (x:=algebraMap K L r) (by
  simp[cell])
theorem monomial_mem{d:Grade}{x:L}(hx:x∈cell A B d):
  single d x∈rees A B:=single_system hx
theorem coeff_mem(f:rees A B)(d:Grade):f.val.coeff d∈cell A B d:=
 f.property d
theorem single_linear (d : Grade) :
    ∃ f : L →ₗ[K] BigRing L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
theorem generated_power{d:Grade}{R:Subalgebra K (BigRing L)}
  (h:∀x∈A,single d x∈R)(n:ℕ){y:L}(hy:y∈A^n):
  single (n•d) y∈R:=by
 refine Submodule.pow_induction_on_left' A
  (C:=fun i x _=>single (i•d) x∈R) ?_ ?_ ?_ hy
 · intro r
   rw[zero_smul]
   exact R.algebraMap_mem r
 · intro x y i _ _ hx hy
   rw[single_add]
   exact R.add_mem hx hy
 · intro x hx i y _ hiy
   rw[succ_nsmul,add_comm, ←single_mul_single]
   exact R.mul_mem (h x hx) hiy
theorem generated{R:Subalgebra K (BigRing L)}
  (ha:∀x∈A,single ((1,0):Grade) x∈R)
  (hb:∀x∈B,single ((0,1):Grade) x∈R):rees A B≤R:=by
 intro f hf
 have h:∀d,f.coeff d∈cell A B d:=hf
 rw[←sum_coeff_single f]
 apply Subalgebra.sum_mem
 intro d _
 rcases d with ⟨i,j⟩
 apply Submodule.mul_induction_on (M:=A^i) (N:=B^j)
   (C:=fun u=>single ((i,j):Grade) u∈R) (h (i,j))
 · intro x hx y hy
   have h':=R.mul_mem (generated_power ha i hx) (generated_power hb j hy)
   rw[single_mul_single] at h'
   simpa[Prod.smul_mk] using h'
 · intro x y hx hy
   rw[single_add]
   exact R.add_mem hx hy
theorem generated_span{T:Set L}{d:Grade}{R:Subalgebra K (BigRing L)}
  (ht:∀x∈T,single d x∈R):∀x∈Submodule.span K T,single d x∈R:=by
 obtain⟨f,hf⟩:=single_linear (K:=K) (L:=L) d
 have h:Submodule.span K T≤R.toSubmodule.comap f:=by
  apply Submodule.span_le.mpr
  intro x hx
  change f x∈R
  rw[hf]
  exact ht _ hx
 intro x hx
 rw[←hf]
 exact h hx
theorem rees_finite(A B:Submodule K L)[Module.Finite K A][Module.Finite K B]:
  Algebra.FiniteType K (rees A B):=by
 obtain⟨a,fa,ea⟩:=Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance:Module.Finite K A))
 obtain⟨b,fb,eb⟩:=Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance:Module.Finite K B))
 let T:=(single ((1,0):Grade)) '' a ∪ (single ((0,1):Grade)) '' b
 have finite:T.Finite:=(fa.image _).union (fb.image _)
 have eq:Algebra.adjoin K T=rees A B:=by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · apply monomial_mem
      have hm:x∈A:=ea ▸ Submodule.subset_span hx
      simpa[cell] using hm
    · apply monomial_mem
      have hm:x∈B:=eb ▸ Submodule.subset_span hx
      simpa[cell] using hm
  · apply generated
    · rw[←ea]
      exact generated_span (fun x hx=>Algebra.subset_adjoin (Set.mem_union_left _ ⟨x,hx,rfl⟩))
    · rw[←eb]
      exact generated_span (fun x hx=>Algebra.subset_adjoin (Set.mem_union_right _ ⟨x,hx,rfl⟩))
 rw[←eq]
 exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees(A B:Submodule K L)[Module.Finite K A][Module.Finite K B]:
  IsNoetherianRing (rees A B):=by
 have:=rees_finite A B
 exact Algebra.FiniteType.isNoetherianRing K _
end Atlas71
end
end

/- AtlasColon71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable{K L:Type*} [Field K][Field L][Algebra K L]
def slot(A B:Submodule K L)(n:ℕ)(d:Grade):Submodule K L where
 carrier:={x | (∀b∈B,x*b∈cell A B d) ∧
  (n<d.2→x∈cell A B (d.1,d.2-1))}
 add_mem':=by
  intro x y hx hy
  constructor
  · intro b hb
    rw[add_mul]
    exact Submodule.add_mem _ (hx.1 b hb) (hy.1 b hb)
  · exact fun h=>Submodule.add_mem _ (hx.2 h) (hy.2 h)
 zero_mem':=by simp
 smul_mem':=by
  intro r x hx
  constructor
  · intro b hb
    rw[smul_mul_assoc]
    exact Submodule.smul_mem _ r (hx.1 b hb)
  · exact fun h=>Submodule.smul_mem _ r (hx.2 h)
theorem cell_succ(A B:Submodule K L)(i j:ℕ):
  cell A B (i,j+1)=cell A B (i,j)*B:=by
 simp only[cell,pow_succ,mul_assoc]
variable{A B:Submodule K L}
theorem slot_mul(n:ℕ)(d e:Grade)(x y:L)
  (hx:x∈cell A B d)(hy:y∈slot A B n e):
  x*y∈slot A B n (d+e):=by
 constructor
 · intro b hb
   rw[mul_assoc]
   exact cell_mul hx (hy.1 b hb)
 · rcases d with ⟨i,_|j⟩
   · intro h
     have h':n<e.2:=by simpa using h
     simpa using cell_mul hx (hy.2 h')
   · intro _
     have eq:(((i,j+1)+e:Grade).1,((i,j+1)+e:Grade).2-1) =
       ((i,j):Grade)+e:=by ext<;>simp
     rw[eq]
     rw[cell_succ] at hx
     apply Submodule.mul_induction_on (C:=fun u=>u*y∈cell A B ((i,j)+e)) hx
     · intro a ha b hb
       rw[mul_assoc,mul_comm b]
       exact cell_mul ha (hy.1 b hb)
     · intro a b ha hb
       rw[add_mul]
       exact Submodule.add_mem _ ha hb
def slotIdeal(A B:Submodule K L)(n:ℕ):Ideal (rees A B) where
 carrier:={f | ∀d,f.val.coeff d∈slot A B n d}
 add_mem':=fun hf hg d=>Submodule.add_mem _ (hf d) (hg d)
 zero_mem':=fun _=>Submodule.zero_mem _
 smul_mem':=fun f _ hg=>convolution (coeff_mem f) hg (slot_mul n)
def slotChain(A B:Submodule K L):ℕ →o Ideal (rees A B) where
 toFun:=slotIdeal A B
 monotone':=by
  intro n m h f hf d
  exact⟨(hf d).1,fun k=>(hf d).2 (lt_of_le_of_lt h k)⟩
theorem eventual_colon(A B:Submodule K L)[Module.Finite K A][Module.Finite K B]:
  ∃n, ∀i j:ℕ,n<j→ ∀x∈cell A B (i,j),
   (∀b∈B,x*b∈cell A B (i,j))→x∈cell A B (i,j-1):=by
 have:IsNoetherianRing (rees A B):=noetherian_rees _ _
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr
  (inferInstance:IsNoetherian (rees A B) (rees A B)) (slotChain A B)
 refine⟨n,?_⟩
 intro i j hj x hx hb
 let f:rees A B:=⟨single ((i,j):Grade) x,monomial_mem hx⟩
 have hs:x∈slot A B j (i,j):=⟨hb,fun h=>False.elim (lt_irrefl _ h)⟩
 have hf:f∈slotChain A B n:=by
  rw[hn j hj.le]
  exact single_system hs
 have h:(single ((i,j):Grade) x:BigRing L).coeff (i,j)∈slot A B n (i,j):=
  hf (i,j)
 rw[coeff_single,Finsupp.single_eq_same] at h
 exact h.2 hj
end Atlas71
end
end

/- AtlasAvoid71 -/
section
set_option maxHeartbeats 380000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
theorem avoid{K R W M:Type*} [Field K][Infinite K]
  [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup W][Module K W][AddCommGroup M][Module R M][Module.Finite R M]
  (ρ:W →ₗ[K] R)(h:∀m:M,(∀b,ρ b•m=0)→m=0)
  {ι:Type*} [Finite ι](U:ι→ Submodule K W)(hu:∀i,U i≠ ⊤):
  ∃b:W,(∀i,b∉U i)∧ ∀m:M,ρ b•m=0→m=0:=by
 classical
 let T:=associatedPrimes R M
 have:Finite T:=(associatedPrimes.finite R M).to_subtype
 let bad:T→ Submodule K W:=fun P=>(P.val.restrictScalars K).comap ρ
 have hb:∀P,bad P≠ ⊤ := by
  intro P hp
  obtain⟨prime,x,hx⟩:=isAssociatedPrime_iff.mp P.property
  have hx0:x=0:=by
   apply h
   intro b
   have h1:ρ b∈P.val:=show b∈bad P by simp[hp]
   simpa[hx,Submodule.mem_colon_singleton] using h1
  exact prime.ne_top (by simp[hx,hx0])
 obtain⟨b,hb'⟩:=Submodule.exists_forall_notMem_of_forall_ne_top
  (Sum.elim U bad) (by rintro (i|P);exact hu i;exact hb P)
 refine⟨b,fun i=>hb' (.inl i),?_⟩
 intro m hm
 by_contra hne
 have h1:ρ b∈ ⋃ P∈associatedPrimes R M,(P:Set R):=by
  rw[biUnion_associatedPrimes_eq_zero_divisors]
  exact⟨m,hne,hm⟩
 obtain⟨P,hP,h'⟩:=Set.mem_iUnion₂.mp h1
 exact hb' (.inr ⟨P,hP⟩) h'
theorem avoid_sub{K R W M:Type*} [Field K][Infinite K]
  [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup W][Module K W][AddCommGroup M][Module R M][Module.Finite R M]
  (ρ:W →ₗ[K] R)(S:Submodule R M)
  (h:∀m:M,(∀b,ρ b•m∈S)→m∈S)
  {ι:Type*} [Finite ι](U:ι→ Submodule K W)(hu:∀i,U i≠ ⊤):
  ∃b:W,(∀i,b∉U i)∧ ∀m:M,ρ b•m∈S→m∈S:=by
 have ht:∀m:M ⧸ S,(∀b,ρ b•m=0)→m=0:=by
  intro m
  obtain⟨f,rfl⟩:=S.mkQ_surjective m
  simp only[Submodule.mkQ_apply,←Submodule.Quotient.mk_smul,
   Submodule.Quotient.mk_eq_zero]
  exact h f
 obtain⟨b,hb,reg⟩:=avoid ρ ht U hu
 refine⟨b,hb,?_⟩
 intro m hm
 have h0:=reg (Submodule.Quotient.mk m)
 simpa only[←Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] using
  h0 (by rw[←Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero];exact hm)
variable{K L:Type*} [Field K][Field L][Algebra K L]
open AddMonoidAlgebra
def sectionMap(A B:Submodule K L):B →ₗ[K] rees A B where
 toFun:=fun b=>⟨single ((0,1):Grade) b.val,monomial_mem (by simp[cell])⟩
 map_add':=fun b c=>Subtype.ext (single_add _ b.val c.val)
 map_smul':=by
  intro k b
  apply Subtype.ext
  obtain⟨f,hf⟩:=single_linear (K:=K) (L:=L) (0,1)
  change single ((0,1):Grade) (k•b.val)=k•single ((0,1):Grade) b.val
  rw[←hf,←hf,map_smul]
def tailCell(K L:Type*)[Field K][Field L][Algebra K L](n:ℕ)(d:Grade):
  Submodule K L:=if d.2≤n then ⊥ else ⊤
def tailIdeal(A B:Submodule K L)(n:ℕ):Ideal (rees A B) where
 carrier:={f | ∀d,f.val.coeff d∈tailCell K L n d}
 add_mem':=fun hf hg d=>Submodule.add_mem _ (hf d) (hg d)
 zero_mem':=fun _=>Submodule.zero_mem _
 smul_mem':=by
  intro f g hg
  apply convolution (coeff_mem f) hg
  intro d e x y _ hy
  by_cases h:e.2≤n
  · simp[tailCell,h] at hy
    simp[hy]
  · have h':¬ d.2+e.2≤n:=by omega
    simp[tailCell,h']
def prevCell(A B:Submodule K L)(d:Grade):Submodule K L:=
 if d.2=0 then ⊥ else cell A B (d.1,d.2-1)
def prevIdeal(A B:Submodule K L):Ideal (rees A B) where
 carrier:={f | ∀d,f.val.coeff d∈prevCell A B d}
 add_mem':=fun hf hg d=>Submodule.add_mem _ (hf d) (hg d)
 zero_mem':=fun _=>Submodule.zero_mem _
 smul_mem':=by
  intro f g hg
  apply convolution (coeff_mem f) hg
  intro d e x y hx hy
  rcases e with ⟨i,_|j⟩
  · simp[prevCell] at hy
    simp[hy]
  · simp[prevCell] at hy ⊢
    have ht:=cell_mul hx hy
    rw[show d+((i,j):Grade)=(d.1+i,d.2+j) by rfl] at ht
    exact ht
variable{A B:Submodule K L}
theorem section_at(b:B)(f:rees A B)(d:Grade):
  (sectionMap A B b*f).val.coeff (((0,1):Grade)+d)=b.val*f.val.coeff d:=
 coeff_single_mul_eq_mul_coeff _ (by simp)
theorem tail_prev(n:ℕ)(hc:∀i j:ℕ,n<j→ ∀x∈cell A B (i,j),
   (∀b∈B,x*b∈cell A B (i,j))→x∈cell A B (i,j-1))
  {f:rees A B}(hf:f∈tailIdeal A B n)
  (h:∀b,sectionMap A B b*f∈prevIdeal A B):f∈prevIdeal A B:=by
 rintro ⟨i,j⟩
 by_cases hj:j≤n
 · have hz:=hf (i,j)
   simp[tailCell,hj] at hz
   simp[hz]
 · have h':j≠0:=by omega
   simp only[prevCell,h',ite_false]
   apply hc i j (by omega) _ (coeff_mem f (i,j))
   intro b hb
   have H:=h ⟨b,hb⟩ (((0,1):Grade)+(i,j))
   rw[section_at,mul_comm] at H
   simpa[prevCell] using H
theorem choose_section[Infinite K](A B:Submodule K L)[Module.Finite K A][Module.Finite K B]
  {ι:Type*} [Finite ι](U:ι→ Submodule K B)(hU:∀i,U i≠ ⊤):
  ∃b:B,(∀i,b∉U i)∧ ∃n:ℕ, ∀i j,n≤j→ ∀x∈cell A B (i,j+1),
   b.val*x∈cell A B (i,j+1)→x∈cell A B (i,j):=by
 have:IsNoetherianRing (rees A B):=noetherian_rees A B
 obtain⟨n,hc⟩:=eventual_colon A B
 let T:Submodule (rees A B) (rees A B):=tailIdeal A B n
 let S:=(prevIdeal A B).submoduleOf T
 have ht:∀m:T,(∀b,sectionMap A B b•m∈S)→m∈S:=
  fun f=>tail_prev n hc f.property
 obtain⟨b,hb,reg⟩:=avoid_sub (M:=↥T) (sectionMap A B) S ht U hU
 refine⟨b,hb,n,?_⟩
 intro i j hj x hx hbx
 let d:Grade:=(i,j+1)
 let f:rees A B:=⟨single d x,monomial_mem hx⟩
 have hf:f∈T:=by
  apply single_system (U:=tailCell K L n)
  simp[tailCell,d,show ¬j+1≤n by omega]
 have h0:sectionMap A B b*f∈prevIdeal A B:=by
  change ∀u,(single ((0,1):Grade) b.val*single d x:BigRing L).coeff u∈prevCell A B u
  rw[single_mul_single]
  apply single_system
  simpa[prevCell,d] using hbx
 let z:T:=⟨f,hf⟩
 have h1:=reg z h0
 have h2:(single d x:BigRing L).coeff d∈prevCell A B d:=h1 d
 rw[coeff_single,Finsupp.single_eq_same] at h2
 simpa[prevCell,d] using h2
end Atlas71
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}

/- AtlasMulti71 -/
section
abbrev G(ι:Type*):=ι→ℕ
abbrev RingM(ι L:Type*) [CommRing L]:=AddMonoidAlgebra L (G ι)
def unitAt(i:ι):G ι:=fun j=>if j=i then 1 else 0
def piece(V:ι→ Submodule K L)(d:G ι):Submodule K L:= ∏i,V i^d i
@[simp] theorem piece_zero (V:ι→ Submodule K L):piece V 0=1:=by simp[piece]
@[simp] theorem piece_unit (V:ι→ Submodule K L) (i:ι):
  piece V (unitAt i)=V i:=by
 unfold piece
 rw[prod_eq_single i]
 · simp[unitAt]
 · intro j _ hj
   simp[unitAt,hj]
 · simp
theorem unit_sum(d:G ι): ∑i,d i•unitAt i=d:=by
 funext j
 rw[Finset.sum_apply,sum_eq_single j]
 · simp[unitAt]
 · intro i _ hi
   simp[unitAt,Ne.symm hi]
 · simp
theorem piece_add(V:ι→ Submodule K L)(d e:G ι):
  piece V (d+e)=piece V d*piece V e:=by simp[piece,pow_add,prod_mul_distrib]
theorem cell_mul{d e:G ι}{x y:L}(hx:x∈piece V d)
  (hy:y∈piece V e):x*y∈piece V (d+e):=by
 rw[piece_add]
 exact Submodule.mul_mem_mul hx hy
theorem convolution{W U V:G ι→ Submodule K L}{f g:RingM ι L}
  (hf:∀d,f.coeff d∈U d)(hg:∀d,g.coeff d∈V d)
  (hm:∀d e x y,x∈U d→y∈V e→x*y∈W (d+e))(n:G ι):
  (f*g).coeff n∈W n:=by
 classical
 rw[coeff_mul]
 simp only[Finsupp.sum]
 apply Submodule.sum_mem
 intro d hd
 apply Submodule.sum_mem
 intro e he
 split
 · next h=>rw[←h];exact hm _ _ _ _ (hf d) (hg e)
 · exact Submodule.zero_mem _
theorem single_system{U:G ι→ Submodule K L}{d:G ι}{x:L}
  (hx:x∈U d):∀n,(single d x:RingM ι L).coeff n∈U n:=by
 classical
 intro n
 rw[coeff_single,Finsupp.single_apply]
 split
 · next h=>rwa[←h]
 · exact Submodule.zero_mem _
def rees(V:ι→ Submodule K L):Subalgebra K (RingM ι L) where
 carrier:={f | ∀d,f.coeff d∈piece V d}
 add_mem':=fun hf hg d=>(piece V d).add_mem (hf d) (hg d)
 zero_mem':=fun d=>(piece V d).zero_mem
 one_mem':=single_system (d:=0) (x:=1) (by
  rw[piece_zero];exact Submodule.one_le.mp le_rfl)
 mul_mem':=fun hf hg=>convolution hf hg (fun _ _ _ _=>cell_mul)
 algebraMap_mem':=fun r=>single_system (d:=0) (x:=algebraMap K L r) (by
  simp)
theorem monomial_mem{d:G ι}{x:L}(hx:x∈piece V d):
  single d x∈rees V:=single_system hx
theorem coeff_mem(f:rees V)(d:G ι):f.val.coeff d∈piece V d:=
 f.property d
theorem single_linear (d : G ι) :
    ∃ f : L →ₗ[K] RingM ι L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
omit [Fintype ι] in
theorem generated_power{d:G ι}{R:Subalgebra K (RingM ι L)}
  (h:∀x∈A,single d x∈R)(n:ℕ){y:L}(hy:y∈A^n):
  single (n•d) y∈R:=by
 refine Submodule.pow_induction_on_left' A
  (C:=fun i x _=>single (i•d) x∈R) ?_ ?_ ?_ hy
 · intro r
   rw[zero_smul]
   exact R.algebraMap_mem r
 · intro x y i _ _ hx hy
   rw[single_add]
   exact R.add_mem hx hy
 · intro x hx i y _ hiy
   rw[succ_nsmul,add_comm, ←single_mul_single]
   exact R.mul_mem (h x hx) hiy
theorem generated_span{T:Set L}{d:G ι}{R:Subalgebra K (RingM ι L)}
  (ht:∀x∈T,single d x∈R):∀x∈Submodule.span K T,single d x∈R:=by
 obtain⟨f,hf⟩:=single_linear (K:=K) (L:=L) d
 have h:Submodule.span K T≤R.toSubmodule.comap f:=by
  apply Submodule.span_le.mpr
  intro x hx
  change f x∈R
  rw[hf]
  exact ht _ hx
 intro x hx
 rw[←hf]
 exact h hx
theorem generated{R:Subalgebra K (RingM ι L)}
  (ha:∀i, ∀x∈V i,single (unitAt i) x∈R):rees V≤R:=by
 intro f hf
 have h:∀d,f.coeff d∈piece V d:=hf
 rw[←sum_coeff_single f]
 apply Subalgebra.sum_mem
 intro d _
 have aux (s:Finset ι):∀x∈(∏i∈s,V i^d i),single (∑i∈s,d i•unitAt i) x∈R:=by
  induction s using Finset.induction_on with
  | empty=>
   simp only[prod_empty,sum_empty]
   intro x hx
   obtain⟨r,hr⟩:=Submodule.mem_one.mp hx
   rw[←hr]
   exact R.algebraMap_mem r
  | @insert i s hi ih=>
   rw[prod_insert hi,sum_insert hi]
   intro x hx
   apply Submodule.mul_induction_on (C:=fun u=>
    single (d i•unitAt i + ∑j∈s,d j•unitAt j) u∈R) hx
   · intro a ha' b hb
     rw[←single_mul_single]
     exact R.mul_mem (generated_power (ha i) (d i) ha') (ih _ hb)
   · intro a b ha' hb
     rw[single_add]
     exact R.add_mem ha' hb
 simpa only[unit_sum] using aux univ _ (h d)
theorem rees_finite(V:ι→ Submodule K L) [∀i,Module.Finite K (V i)]:
  Algebra.FiniteType K (rees V):=by
 choose S hS eS using fun i=>Submodule.fg_def.mp
  (Module.Finite.iff_fg.mp (inferInstance:Module.Finite K (V i)))
 let T:= ⋃ i,(single (unitAt i)) '' S i
 have finite:T.Finite:=Set.finite_iUnion fun i=>(hS i).image _
 have eq:Algebra.adjoin K T=rees V:=by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro z hz
    obtain⟨i,x,hx,rfl⟩:=Set.mem_iUnion.mp hz
    apply monomial_mem
    rw[piece_unit,←eS i]
    exact Submodule.subset_span hx
  · apply generated
    intro i
    rw[←eS i]
    exact generated_span (fun x hx=>Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
 rw[←eq]
 exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees(V:ι→ Submodule K L) [∀i,Module.Finite K (V i)]:
  IsNoetherianRing (rees V):=by
 have:=rees_finite V
 exact Algebra.FiniteType.isNoetherianRing K _
end

/- AtlasSheaf71 -/
section
def sheet(V:ι→ Submodule K L)(B:Submodule K L)(d:G ι):=piece V d*B
theorem sheet_mul{d e:G ι}{x y:L}(hx:x∈piece V d)(hy:y∈sheet V B e):
  x*y∈sheet V B (d+e):=by
 rw[sheet,piece_add,mul_assoc]
 exact Submodule.mul_mem_mul hx hy
def moduleM(V:ι→ Submodule K L)(B:Submodule K L):Submodule (rees V) (RingM ι L) where
 carrier:={f | ∀d,f.coeff d∈sheet V B d}
 add_mem':=fun hf hg d=>(sheet V B d).add_mem (hf d) (hg d)
 zero_mem':=fun d=>(sheet V B d).zero_mem
 smul_mem':=fun f _ h=>convolution (coeff_mem f) h (fun _ _ _ _=>sheet_mul)
theorem sheet_mem{d:G ι}{x:L}(h:x∈sheet V B d):single d x∈moduleM V B:=
 single_system h
theorem sheet_coeff(f:moduleM V B)(d:G ι):f.val.coeff d∈sheet V B d:=f.property d
theorem sheet_span(V:ι→ Submodule K L)(B:Submodule K L):
  moduleM V B=Submodule.span (rees V) (single (0:G ι) '' (B:Set L)):=by
 let «Z» := Submodule.span (rees V) (single (0 : G ι) '' (B : Set L))
 apply le_antisymm
 · intro f hf
   have h:∀d,f.coeff d∈sheet V B d:=hf
   rw[←sum_coeff_single f]
   apply Submodule.sum_mem
   intro d _
   apply Submodule.mul_induction_on (M:=piece V d) (N:=B)
    (C:=fun u => single d u ∈ «Z») (h d)
   · intro x hx y hy
     have hm := «Z».smul_mem (⟨single d x,monomial_mem hx⟩ : rees V)
      (Submodule.subset_span (show single (0:G ι) y∈single (0:G ι) '' (B:Set L) from ⟨y,hy,rfl⟩))
     change (single d x : RingM ι L) * single (0 : G ι) y ∈ «Z» at hm
     rwa[single_mul_single,add_zero] at hm
   · intro a b ha hb
     rw[single_add]
     exact «Z».add_mem ha hb
 · apply Submodule.span_le.mpr
   rintro _ ⟨x,hx,rfl⟩
   apply sheet_mem
   simpa[sheet] using (show x∈B from hx)
instance moduleM_finite (V:ι→ Submodule K L) (B:Submodule K L) [Module.Finite K B]:
  Module.Finite (rees V) (moduleM V B):=by
 obtain⟨s,fs,es⟩:=Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance:Module.Finite K B))
 apply Module.Finite.iff_fg.mpr
 rw[sheet_span]
 let «Z» := Submodule.span (rees V) (single (0 : G ι) '' s)
 have eq : Submodule.span (rees V) (single (0 : G ι) '' (B : Set L)) = «Z» := by
  apply le_antisymm
  · obtain⟨f,hf⟩:=single_linear (K:=K) (L:=L) (0:G ι)
    have h : B ≤ («Z».restrictScalars K).comap f := by
     rw[←es]
     apply Submodule.span_le.mpr
     intro x hx
     change f x ∈ «Z»
     rw[hf]
     exact Submodule.subset_span ⟨x,hx,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw[←hf]
    exact h hx
  · exact Submodule.span_mono (Set.image_mono (by rw[←es];exact Submodule.subset_span))
 rw[eq]
 exact Submodule.fg_span (fs.image _)
theorem finite_piece(V:ι→ Submodule K L) [∀i,Module.Finite K (V i)](d:G ι):
  Module.Finite K (piece V d):=by
 suffices ∀s:Finset ι,Module.Finite K (∏i∈s,V i^d i:Submodule K L) from this univ
 intro s
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty];exact Module.Finite.iff_fg.mpr ⟨{1},by simp[Submodule.one_eq_span]⟩
 | @insert i s hi ih=>
  rw[prod_insert hi]
  exact Module.Finite.iff_fg.mpr (((Submodule.FG.of_finite (N:=V i)).pow (d i)).mul Submodule.FG.of_finite)
instance sheet_finite (V:ι→ Submodule K L) [∀i,Module.Finite K (V i)] (B:Submodule K L)
  [Module.Finite K B](d:G ι):Module.Finite K (sheet V B d):=by
 have:=finite_piece V d
 exact Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=piece V d)).mul Submodule.FG.of_finite)
end
section
variable{d e:G ι}{x y:L}{i:ι}

/- AtlasRegular71 -/
section
structure Family(V:ι→ Submodule K L) (B:Submodule K L) where
 sub:G ι→ Submodule K L
 le:∀d,sub d≤ sheet V B d
 mul:∀{d e:G ι} {x y:L},x∈piece V d→y∈sub e→x*y∈sub (d+e)
variable(S:Family V B)
def Family.lift:Submodule (rees V) (moduleM V B) where
 carrier:={f | ∀d,f.val.coeff d∈S.sub d}
 zero_mem':=fun d=>(S.sub d).zero_mem
 add_mem':=fun hf hg d=>(S.sub d).add_mem (hf d) (hg d)
 smul_mem':=fun f _ h=>convolution (coeff_mem f) h (fun _ _ _ _=>S.mul)
def Family.bar(i:ι)(n:ℕ)(d:G ι):Submodule K L where
 carrier:={x | (∀b∈V i,x*b∈S.sub (d+unitAt i))∧(n<d i→x∈S.sub d)}
 add_mem':=fun {x y} hx hy=>⟨fun b hb=>by rw[add_mul];exact(S.sub _).add_mem (hx.1 b hb) (hy.1 b hb),fun h=>(S.sub _).add_mem (hx.2 h) (hy.2 h)⟩
 zero_mem':=by simp
 smul_mem':=fun r x hx=>⟨fun b hb=>by rw[smul_mul_assoc];exact(S.sub _).smul_mem _ (hx.1 b hb),fun h=>(S.sub _).smul_mem r (hx.2 h)⟩
theorem take_one(h:0<d i):∃u:G ι,d=u+unitAt i:=by
 refine⟨d-unitAt i,?_⟩
 funext j
 by_cases hj:j=i
 · simp[unitAt,hj];omega
 · simp[unitAt,hj]
theorem Family.bar_mul{n:ℕ}(hx:x∈piece V d)(hy:y∈S.bar i n e):
  x*y∈S.bar i n (d+e):=by
 constructor
 · intro b hb
   rw[mul_assoc,add_assoc]
   exact S.mul hx (hy.1 b hb)
 intro h
 by_cases hd:d i=0
 · exact S.mul hx (hy.2 (by simpa[hd] using h))
 obtain⟨u,rfl⟩:=take_one (Nat.pos_of_ne_zero hd)
 rw[piece_add,piece_unit] at hx
 rw[add_right_comm,add_assoc]
 apply Submodule.mul_induction_on (C:=fun x=>x*y∈S.sub (u+(e+unitAt i))) hx
 · intro a ha b hb
   rw[mul_assoc,mul_comm b]
   exact S.mul ha (hy.1 b hb)
 · intro a b ha hb
   rw[add_mul]
   exact(S.sub _).add_mem ha hb
def Family.barModule(i:ι)(n:ℕ):Submodule (rees V) (moduleM V B) where
 carrier:={f | ∀d,f.val.coeff d∈S.bar i n d}
 zero_mem':=fun d=>(S.bar i n d).zero_mem
 add_mem':=fun hf hg d=>(S.bar i n d).add_mem (hf d) (hg d)
 smul_mem':=fun f _ h=>convolution (coeff_mem f) h (fun _ _ _ _=>S.bar_mul)
def Family.chain(i:ι):ℕ →o Submodule (rees V) (moduleM V B) where
 toFun:=S.barModule i
 monotone':=by
  intro n m h f hf d
  exact⟨(hf d).1,fun k=>(hf d).2 (lt_of_le_of_lt h k)⟩
theorem Family.saturation[∀i,Module.Finite K (V i)][Module.Finite K B](i:ι):
  ∃n, ∀d:G ι,n<d i→ ∀x∈sheet V B d,
   (∀b∈V i,x*b∈S.sub (d+unitAt i))→x∈S.sub d:=by
 letI:=noetherian_rees V
 letI:=moduleM_finite V B
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr
  (isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)) (S.chain i)
 refine⟨n,?_⟩
 intro d hd x hx hb
 let f:moduleM V B:=⟨single d x,sheet_mem hx⟩
 have hs:x∈S.bar i (d i) d:=⟨hb,fun h=>False.elim (lt_irrefl _ h)⟩
 have hf:f∈S.chain i n:=by
  rw[hn _ hd.le]
  exact single_system hs
 have h:(single d x:RingM ι L).coeff d∈S.bar i n d:=hf d
 rw[coeff_single,Finsupp.single_eq_same] at h
 exact h.2 hd
end

/- AtlasFilter71 -/
section
def lin(V:ι→ Submodule K L)(i:ι):V i →ₗ[K] rees V where
 toFun:=fun b=>⟨single (unitAt i) b.val,monomial_mem (by simp)⟩
 map_add':=fun b c=>Subtype.ext (single_add _ b.val c.val)
 map_smul':=by
  intro r b
  apply Subtype.ext
  obtain⟨f,hf⟩:=single_linear (K:=K) (L:=L) (unitAt i)
  change single (unitAt i) (r•b.val)=r•single (unitAt i) b.val
  rw[←hf,←hf,map_smul]
def tailSpace(K L:Type*)[Field K][CommRing L][Algebra K L](i:ι)
  (n:ℕ)(d:G ι):Submodule K L:=if d i<n then ⊥ else ⊤
def high(V:ι→ Submodule K L)(B:Submodule K L)(i:ι)(n:ℕ):
  Submodule (rees V) (moduleM V B) where
 carrier:={f | ∀d,f.val.coeff d∈tailSpace K L i n d}
 add_mem':=fun hf hg d=>(tailSpace K L i n d).add_mem (hf d) (hg d)
 zero_mem':=fun d=>(tailSpace K L i n d).zero_mem
 smul_mem':=by
  intro f g hg
  apply convolution (coeff_mem f) hg
  intro d e x y _ hy
  by_cases h:e i<n
  · simp[tailSpace,h] at hy
    simp[hy]
  · have h':¬ d i+e i<n:=by omega
    simp[tailSpace,h']
theorem lin_at(i:ι)(b:V i)(f:moduleM V B)(d:G ι):
  (lin V i b•f).val.coeff (unitAt i+d)=b.val*f.val.coeff d:=
 coeff_single_mul_eq_mul_coeff _ (by simp)
variable(S:Family V B)
theorem avoid_inside{K R W M:Type*} [Field K][Infinite K]
  [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup W][Module K W][AddCommGroup M][Module R M][IsNoetherian R M]
  (ρ:W →ₗ[K] R)(T S:Submodule R M)
  (h:∀m∈T,(∀b,ρ b•m∈S)→m∈S):
  ∃b:W, ∀m∈T,ρ b•m∈S→m∈S:=by
 let U:=S.submoduleOf T
 have ht:∀m:T,(∀b,ρ b•m∈U)→m∈U:=fun m=>h m.val m.property
 obtain⟨b,_,reg⟩:=avoid_sub (M:=↥T) ρ U ht (fun _:Empty=> ⊥) (by simp)
 exact⟨b,fun m hm=>reg ⟨m,hm⟩⟩
set_option backward.isDefEq.respectTransparency false in
theorem Family.regular[Infinite K] [∀i,Module.Finite K (V i)][Module.Finite K B](i:ι):
  ∃b∈V i, ∃n:ℕ, ∀d:G ι,n≤d i→ ∀x∈sheet V B d,
   b*x∈S.sub (d+unitAt i)→x∈S.sub d:=by
 have:=noetherian_rees V
 have:=moduleM_finite V B
 have:=isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
 obtain⟨n,hc⟩:=S.saturation i
 let T:=high V B i (n+1)
 have ht:∀m∈T,(∀b,lin V i b•m∈S.lift)→m∈S.lift:=by
  intro f hf h d
  by_cases hd:d i<n+1
  · have hz:f.val.coeff d∈tailSpace K L i (n+1) d:=hf d
    simp[tailSpace,hd] at hz
    rw[hz]
    exact Submodule.zero_mem _
  apply hc d (by omega) _ (sheet_coeff f d)
  intro b hb
  have H:(lin V i ⟨b,hb⟩•f).val.coeff (unitAt i+d)∈S.sub (unitAt i+d):=
   h ⟨b,hb⟩ (unitAt i+d)
  rw[lin_at,mul_comm,add_comm] at H
  exact H
 obtain⟨b,reg⟩:=avoid_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht
 refine⟨b.val,b.property,n+1,?_⟩
 intro d hd x hx hbx
 let f:moduleM V B:=⟨single d x,sheet_mem hx⟩
 have hf:f∈T:=by
  apply single_system (U:=tailSpace K L i (n+1))
  simp[tailSpace,not_lt_of_ge hd]
 have h0:lin V i b•f∈S.lift:=by
  change ∀u,(single (unitAt i) b.val*single d x:RingM ι L).coeff u∈S.sub u
  rw[single_mul_single]
  apply single_system
  rwa[add_comm]
 have h1:=reg f hf h0
 have h2:(single d x:RingM ι L).coeff d∈S.sub d:=h1 d
 rwa[coeff_single,Finsupp.single_eq_same] at h2
end

/- AtlasMRanks71 -/
section
section
variable{W:Type*} [AddCommGroup W][Module K W]
theorem image_rank(A:Submodule K L)[Module.Finite K A](f:L →ₗ[K] W):
  finrank K (A.map f)+finrank K (A⊓LinearMap.ker f:Submodule K L)=finrank K A:=by
 have h:=(f.domRestrict A).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(A.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict A)).map A.subtype=A⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
theorem add_rank(A B C:Submodule K L)[Module.Finite K A][Module.Finite K C]
  (f:L →ₗ[K] L)(he:A⊓C.comap f=B):
  (finrank K (C⊔A.map f:Submodule K L):ℤ) =
   finrank K C+finrank K A-finrank K B:=by
 let g:=C.mkQ.comp f
 have h:=image_rank A g
 have hk:A⊓LinearMap.ker g=B:=by
  rw[←he]
  ext x
  simp[g]
 rw[hk] at h
 have hm:C.map C.mkQ= ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  change Submodule.Quotient.mk x=(0:L ⧸ C)
  rwa[Submodule.Quotient.mk_eq_zero]
 have hv:=image_rank (C⊔A.map f) C.mkQ
 rw[Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,Submodule.map_sup,
  hm,bot_sup_eq] at hv
 unfold g at h
 rw[Submodule.map_comp] at h
 omega
end
end

/- AtlasMPositive71 -/
section
theorem sheet_unit(V:ι→ Submodule K L)(B:Submodule K L)(i:ι)(d:G ι):
  sheet V B (d+unitAt i)=sheet V (V i*B) d:=by
 rw[sheet,piece_add,piece_unit,mul_assoc,sheet]
theorem sheet_scale{b:L}(hb:b∈V i)(hx:x∈sheet V B d):
  b*x∈sheet V B (d+unitAt i):=by
 rw[add_comm]
 exact sheet_mul (by rwa[piece_unit]) hx
variable(S:Family V B)
def Family.deriv(i:ι)(b:L)(hb:b∈V i):Family V (V i*B) where
 sub:=fun d=>S.sub (d+unitAt i)⊔(sheet V B d).map (LinearMap.mulLeft K b)
 le:=by
  intro d
  rw[←sheet_unit]
  apply sup_le (S.le _)
  rintro _ ⟨x,hx,rfl⟩
  exact sheet_scale hb hx
 mul:=by
  intro d e x y hx hy
  obtain⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hy
  rw[mul_add,add_assoc]
  apply Submodule.add_mem_sup (S.mul hx hp)
  exact⟨x*z,sheet_mul hx hz,by simp only[LinearMap.mulLeft_apply];ac_rfl⟩
def Family.h(d:G ι):=(finrank K (sheet V B d):ℤ)-finrank K (S.sub d)
def step(i:ι)(f:G ι→ℤ)(d:G ι):=f (d+unitAt i)-f d
def steps:List ι→(G ι→ℤ)→G ι→ℤ
 | [],f=>f
 | i::l,f=>steps l (step i f)
def High(p:G ι→ Prop):= ∃t:G ι, ∀d≥t,p d
omit [Fintype ι] in
theorem steps_eq{f g:G ι→ℤ}(l:List ι)(h:∀d≥e,f d=g d):
  ∀d≥e,steps l f d=steps l g d:=by
 induction l generalizing f g with
 | nil=>exact h
 | cons i l ih=>
  apply ih
  intro d hd
  rw[step,step,h d hd,h _ (hd.trans (le_add_right (le_refl d)))]
variable[∀i,Module.Finite K (V i)][Module.Finite K B]
instance Family.finite (d:G ι):Module.Finite K (S.sub d):=
 Submodule.finiteDimensional_of_le (S.le d)
theorem Family.slope(i:ι)(b:L)(hb:b∈V i)(d:G ι)
  (h:∀x∈sheet V B d,b*x∈S.sub (d+unitAt i)→x∈S.sub d):
  step i S.h d=(S.deriv i b hb).h d:=by
 have he:sheet V B d⊓(S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b)=S.sub d:=by
  refine le_antisymm (fun _ hx=>h _ hx.1 hx.2) ?_
  intro x hx
  refine⟨S.le d hx,?_⟩
  change b*x∈S.sub (d+unitAt i)
  rw[add_comm]
  exact S.mul (by rwa[piece_unit]) hx
 have hr:=add_rank _ _ _ _ he
 change (finrank K ((S.deriv i b hb).sub d):ℤ) =
  finrank K (S.sub (d+unitAt i))+finrank K (sheet V B d)-finrank K (S.sub d) at hr
 simp only[step,Family.h]
 rw[←sheet_unit V B i d,hr]
 omega
theorem Family.increasing[Infinite K](l:List ι):High (fun d=>0≤ steps l S.h d):=by
 induction l generalizing B with
 | nil=>
  refine⟨0,fun d _=> ?_⟩
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (S.le d)))
 | cons i l ih=>
  obtain⟨b,hb,n,hn⟩:=S.regular i
  have:Module.Finite K (V i*B:Submodule K L):=Module.Finite.iff_fg.mpr
   ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
  obtain⟨t,ht⟩:=ih (S.deriv i b hb)
  refine⟨fun j=>t j+n,?_⟩
  intro d hd
  change 0≤ steps l (step i S.h) d
  rw[steps_eq (e:=fun j=>t j+n) (g:=(S.deriv i b hb).h) l
   (fun u hu=>S.slope i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
  exact ht d (fun j=>(Nat.le_add_right _ _).trans (hd j))
end
end
end Atlas71.Multi
end
end

/- AtlasHigh71 -/
section
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable{ι:Type*}{f g:G ι→ℤ}{a b m n:ℕ}{d e:G ι}{l:List ι}
def Above(n:ℕ)(d:G ι):= ∀i,n≤d i
def Up(f:G ι→ℤ):= ∀l,High (fun d=>0≤ steps l f d)
def Slow(f:G ι→ℤ)(n:ℕ):= ∃a b:ℕ, ∀m≥a,f (fun _=>m)≤(b:ℤ)*m^n
theorem Above.mono(h:Above n d)(ha:a≤n)(he:d≤e):Above a e:=
 fun i=>ha.trans ((h i).trans (he i))
theorem Above.add(h:Above n d)(e:G ι):Above n (d+e):=
 h.mono le_rfl (fun _=>Nat.le_add_right _ _)
theorem steps_append(l r:List ι)(f:G ι→ℤ):
  steps (l++r) f=steps r (steps l f):=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>exact ih (step i f)
theorem Up.partialStep(h:Up f)(i:ι):Up (step i f):=fun l=>h (i::l)
variable[Fintype ι]
theorem High.uniform{P:G ι→ Prop}(h:High P):∃n, ∀d,Above n d→ P d:=by
 obtain⟨t,ht⟩:=h
 exact⟨univ.sup t,fun d hd=>ht d fun i=>(le_sup (mem_univ i)).trans (hd i)⟩
theorem uniform_all{P:ι→G ι→ Prop}(h:∀i,High (P i)):
  ∃n, ∀d,Above n d→ ∀i,P i d:=by
 choose t ht using fun i=>(h i).uniform
 exact⟨univ.sup t,fun d hd i=>ht i d (hd.mono (le_sup (mem_univ i)) le_rfl)⟩
theorem mono_extend(h:∀d,Above n d→ ∀i,f d≤f (d+unitAt i)):
  ∀d,Above n d→ ∀e,d≤e→f d≤f e:=by
 intro d hd e he
 have ha (s:Finset ι):f d≤f (d + ∑i∈s,(e i-d i)•unitAt i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
   rw[sum_insert hi,add_comm _ (∑j∈s,_),←add_assoc]
   refine ih.trans ?_
   generalize e i-d i=r
   induction r with
   | zero=>simp
   | succ r ihr=>
    rw[succ_nsmul,←add_assoc]
    exact ihr.trans (h _ ((hd.add _).add _) i)
 have eq:d+(e-d)=e:=by
  funext i
  exact Nat.add_sub_of_le (he i)
 have hz:=ha univ
 rw[show(∑i,(e i-d i)•unitAt i)=e-d from unit_sum (e-d),eq] at hz
 exact hz
theorem Up.mono(h:Up f)(l:List ι):
  ∃n, ∀d,Above n d→ ∀e,d≤e→steps l f d≤ steps l f e:=by
 have h₁ (i:ι):High (fun d=>steps l f d≤ steps l f (d+unitAt i)):=by
  simpa only[steps_append,show steps [i] (steps l f)=step i (steps l f) from rfl,
   step,sub_nonneg] using h (l++[i])
 obtain⟨n,hn⟩:=uniform_all h₁
 exact⟨n,mono_extend hn⟩
theorem push_one{B:ℤ}{i:ι}(hf:∀d,Above n d→0≤f d)
  (hs:∀d,Above n d→B≤ step i f d)(r:ℕ):
  ∀e,Above (n+r) e→(r:ℤ)*B≤f e:=by
 induction r with
 | zero=>simpa using hf
 | succ r ih=>
  intro e he
  obtain⟨u,rfl⟩:=take_one (show 0<e i by have:=he i;omega)
  have hu:Above (n+r) u:=by
   intro j
   have hh:=he j
   simp only[Pi.add_apply,unitAt] at hh
   split at hh<;>omega
  have h:=hs u (hu.mono (by omega) le_rfl)
  rw[step] at h
  push_cast
  linarith only[h,ih u hu]
theorem Up.push(h:Up f)(l:List ι)(hp:High fun d=>1≤ steps l f d):
  ∃a, ∀q:ℕ, ∀e,Above (a+q*l.length) e→(q:ℤ)^l.length≤f e:=by
 induction l generalizing f with
 | nil=>
  obtain⟨a,ha⟩:=hp.uniform
  exact⟨a,by simpa[steps] using ha⟩
 | cons i l ih=>
  obtain⟨a,ha⟩:=ih (h.partialStep i) hp
  obtain⟨b,hb⟩:=(h []).uniform
  refine⟨a+b,?_⟩
  intro q d hd
  rw[List.length_cons,Nat.mul_add,mul_one,←add_assoc] at hd
  rw[List.length_cons,pow_succ']
  exact push_one (n:=a+b+q*l.length) (fun d h=>hb d (h.mono (by omega) le_rfl))
   (fun d h=>ha q d (h.mono (by omega) le_rfl)) q d hd
theorem Up.zero(h:Up f)(sl:Slow f n)(hl:n<l.length):
  High (fun d=>steps l f d=0):=by
 obtain⟨u,hu⟩:=(h l).uniform
 obtain⟨v,hv⟩:=h.mono l
 refine⟨fun _=>u+v,?_⟩
 intro d hd
 have hd':Above (u+v) d:=hd
 have hn:=hu d (hd'.mono (by omega) le_rfl)
 by_contra hn'
 have hh:High (fun e=>1≤ steps l f e):=
  ⟨d,fun e he=>(show 1≤ steps l f d by omega).trans
   (hv d (hd'.mono (by omega) le_rfl) e he)⟩
 obtain⟨a,ha⟩:=h.push l hh
 obtain⟨r,b,hb⟩:=sl
 let q:=a+r+b*(1+l.length)^n+1
 have hq:0<q:=by unfold q;omega
 have h₁:a≤q:=by unfold q;omega
 have h₂:r≤a+q*l.length:=
  (show r≤q by unfold q;omega).trans
   ((Nat.le_mul_of_pos_right q (by omega)).trans (Nat.le_add_left _ _))
 have he:=(ha q (fun _=>a+q*l.length) (fun _=>le_rfl)).trans (hb _ h₂)
 have he':q^l.length≤b*(a+q*l.length)^n:=by exact_mod_cast he
 have h₃:a+q*l.length≤(1+l.length)*q:=by rw[add_mul 1 l.length q,one_mul,mul_comm l.length q];omega
 have hu':=he'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ n))
 rw[mul_pow,←mul_assoc] at hu'
 have hs:=(Nat.pow_le_pow_right hq hl).trans hu'
 rw[pow_succ'] at hs
 have:=Nat.le_of_mul_le_mul_right hs (pow_pos hq n)
 unfold q at this
 omega
theorem Up.constant(h:Up f)(sl:Slow f n)(hl:n≤l.length):
  ∃c:ℤ,High (fun d=>steps l f d=c):=by
 have hz (i:ι):High (fun d=>steps l f (d+unitAt i)=steps l f d):=by
  simpa only[steps_append,show steps [i] (steps l f)=step i (steps l f) from rfl,
   step,sub_eq_zero] using h.zero sl (l:=l++[i]) (by simp;omega)
 obtain⟨a,ha⟩:=uniform_all hz
 let u:G ι:=fun _=>a
 refine⟨steps l f u,u,?_⟩
 intro d hd
 have h₁:=mono_extend (f:=steps l f) (fun x hx i=>(ha x hx i).ge) u (fun _=>le_rfl) d hd
 have h₂:=mono_extend (f:=fun d=> -steps l f d)
  (fun x hx i=>le_of_eq (by rw[ha x hx i])) u (fun _=>le_rfl) d hd
 omega
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
variable{d e:G ι}{x y:L}{i:ι}

/- AtlasGap71 -/
section
variable(T S:Family V B)
def Family.shift(i:ι):Family V (V i*B) where
 sub:=fun d=>T.sub (d+unitAt i)
 le:=fun d=>(sheet_unit V B i d) ▸ T.le (d+unitAt i)
 mul:=by
  intro d e x y hx hy
  rw[add_assoc]
  exact T.mul hx hy
def Family.grow(i:ι)(b:L)(hb:b∈V i):Family V (V i*B) where
 sub:=fun d=>S.sub (d+unitAt i)⊔(T.sub d).map (LinearMap.mulLeft K b)
 le:=by
  intro d
  rw[←sheet_unit]
  apply sup_le (S.le _)
  rintro _ ⟨x,hx,rfl⟩
  exact sheet_scale hb (T.le _ hx)
 mul:=by
  intro d e x y hx hy
  obtain⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hy
  rw[mul_add,add_assoc]
  apply Submodule.add_mem_sup (S.mul hx hp)
  exact⟨x*z,T.mul hx hz,by simp only[LinearMap.mulLeft_apply];ac_rfl⟩
theorem Family.grow_le(h:∀d,S.sub d≤T.sub d)
  (i:ι)(b:L)(hb:b∈V i)(d:G ι):
  (T.grow S i b hb).sub d≤(T.shift i).sub d:=by
 apply sup_le (h _)
 rintro _ ⟨x,hx,rfl⟩
 change b*x∈T.sub (d+unitAt i)
 rw[add_comm]
 exact T.mul (by rwa[piece_unit]) hx
def Family.gap(d:G ι):=(finrank K (T.sub d):ℤ)-finrank K (S.sub d)
variable[∀i,Module.Finite K (V i)][Module.Finite K B]
theorem Family.gap_step(hs:∀d,S.sub d≤T.sub d)(i:ι)(b:L)(hb:b∈V i)(d:G ι)
  (h:∀x∈sheet V B d,b*x∈S.sub (d+unitAt i)→x∈S.sub d):
  step i (T.gap S) d=(T.shift i).gap (T.grow S i b hb) d:=by
 have he:T.sub d⊓(S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b)=S.sub d:=by
  refine le_antisymm (fun _ hx=>h _ (T.le _ hx.1) hx.2) ?_
  intro x hx
  refine⟨hs d hx,?_⟩
  change b*x∈S.sub (d+unitAt i)
  rw[add_comm]
  exact S.mul (by rwa[piece_unit]) hx
 have hr:=add_rank _ _ _ _ he
 change (finrank K ((T.grow S i b hb).sub d):ℤ) =
  finrank K (S.sub (d+unitAt i))+finrank K (T.sub d)-finrank K (S.sub d) at hr
 simp only[step,Family.gap]
 rw[hr]
 change _=(finrank K (T.sub (d+unitAt i)):ℤ)-_
 omega
theorem Family.gap_up[Infinite K](hs:∀d,S.sub d≤T.sub d):Up (T.gap S):=by
 intro l
 induction l generalizing B with
 | nil=>
  refine⟨0,fun d _=> ?_⟩
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (hs d)))
 | cons i l ih=>
  obtain⟨b,hb,n,hn⟩:=S.regular i
  have:Module.Finite K (V i*B:Submodule K L):=Module.Finite.iff_fg.mpr
   ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
  obtain⟨t,ht⟩:=ih _ _ (T.grow_le S hs i b hb)
  refine⟨fun j=>t j+n,?_⟩
  intro d hd
  change 0≤ steps l (step i (T.gap S)) d
  rw[steps_eq (e:=fun j=>t j+n) (g:=(T.shift i).gap (T.grow S i b hb)) l
   (fun u hu=>T.gap_step S hs i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
  exact ht d (fun j=>(Nat.le_add_right _ _).trans (hd j))
end

/- AtlasMKernel71 -/
section
variable(V B)
def kernel(I:Ideal L):Family V B where
 sub:=fun d=>sheet V B d⊓I.restrictScalars K
 le:=fun _=>inf_le_left
 mul:=fun hx hy=>⟨sheet_mul hx hy.1,Ideal.mul_mem_left _ _ hy.2⟩
def col(I:Ideal L)(B:Submodule K L):ℤ:=
 finrank K (B.map (Ideal.Quotient.mkₐ K I).toLinearMap)
theorem col_eq(I:Ideal L)(B:Submodule K L)[Module.Finite K B]:
  col I B=(finrank K B:ℤ)-finrank K (B⊓I.restrictScalars K:Submodule K L):=by
 have h:=image_rank B (Ideal.Quotient.mkₐ K I).toLinearMap
 rw[show LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap=I.restrictScalars K by
  ext;simp[Ideal.Quotient.eq_zero_iff_mem]] at h
 unfold col
 omega
variable{V B}
theorem lift_mul{g:L}(h:∀x∈A,g*x∈B)(hx:x∈sheet V A d):
  g*x∈sheet V B d:=by
 apply Submodule.mul_induction_on (M:=piece V d) (N:=A)
  (C:=fun x=>g*x∈sheet V B d) hx
 · intro p hp q hq
   rw[mul_left_comm]
   exact Submodule.mul_mem_mul hp (h _ hq)
 · intro p q hp hq
   rw[mul_add]
   exact Submodule.add_mem _ hp hq
def imageFamily(V:ι→ Submodule K L)(I:Ideal L){g:L}(h:∀x∈A,g*x∈B):
  Family V B where
 sub:=fun d=>(kernel V B I).sub d⊔(sheet V A d).map (LinearMap.mulLeft K g)
 le:=fun d=>sup_le ((kernel V B I).le _) (by rintro _ ⟨_,hx,rfl⟩;exact lift_mul h hx)
 mul:=by
  intro d e x y hx hy
  obtain⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hy
  rw[mul_add]
  apply Submodule.add_mem_sup ((kernel V B I).mul hx hp)
  exact⟨x*z,sheet_mul hx hz,by simp only[LinearMap.mulLeft_apply];ac_rfl⟩
variable(V) [∀i,Module.Finite K (V i)][Module.Finite K A][Module.Finite K B]
theorem family_col(I:Ideal L)(B:Submodule K L)[Module.Finite K B](d:G ι):
  col I (sheet V B d)=(finrank K (sheet V B d):ℤ)-finrank K ((kernel V B I).sub d):=
 col_eq I _
theorem image_rank_eq(I:Ideal L){g:L}(h:∀x∈A,g*x∈B)(d:G ι):
  (finrank K ((imageFamily V I h).sub d):ℤ) =
   finrank K ((kernel V B I).sub d)+col (I.colon {g}) (sheet V A d):=by
 have he:sheet V A d⊓((kernel V B I).sub d).comap (LinearMap.mulLeft K g) =
   (kernel V A (I.colon {g})).sub d:=by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    refine⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩
    change x*g∈I
    rw[mul_comm]
    exact hy.2
  · rintro ⟨hx,hy⟩
    refine⟨hx,lift_mul h hx,?_⟩
    change g*x∈I
    rw[mul_comm]
    exact Submodule.mem_colon_singleton.mp hy
 rw[family_col,←add_sub_assoc]
 exact add_rank _ _ _ _ he
variable[Infinite K]
theorem col_up(I:Ideal L)(B:Submodule K L)[Module.Finite K B]:
  Up (fun d=>col I (sheet V B d)):=by
 have h:(fun d=>col I (sheet V B d))=(kernel V B I).h:=funext fun _=>family_col _ _ _ _
 rw[h]
 exact(kernel V B I).increasing
theorem gap_up{I J:Ideal L}(hi:I≤J){g:L}(hg:g∈J)
  (h:∀x∈A,g*x∈B):
  Up (fun d=>col I (sheet V B d)-col J (sheet V B d)-col (I.colon {g}) (sheet V A d)):=by
 have hs:∀d,(imageFamily V I h).sub d≤(kernel V B J).sub d:=by
  intro d
  apply le_inf ((imageFamily V I h).le _)
  apply sup_le (fun x hx=>hi hx.2)
  rintro _ ⟨x,hx,rfl⟩
  exact J.mul_mem_right x hg
 convert (kernel V B J).gap_up (imageFamily V I h) hs using 1
 funext d
 rw[family_col V I,family_col V J,Family.gap,image_rank_eq]
 omega
theorem compare_up(I:Ideal L)(h:A≤B):
  Up (fun d=>col I (sheet V B d)-col I (sheet V A d)):=by
 have hp:I.colon ({1}:Set L)=I:=by
  ext x
  simp[Submodule.mem_colon_singleton]
 have ht (C:Submodule K L) [Module.Finite K C]:col (⊤ : Ideal L) C=0:=by
  rw[col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
 have hq:=gap_up V (le_top:I≤ ⊤) (g:=1) (by trivial)
  (A:=A) (B:=B) (fun x hx=>by rw[one_mul];exact h hx)
 simpa only[ht,hp,sub_zero] using hq
theorem steps_sub(f g:G ι→ℤ)(l:List ι)(d:G ι):
  steps l (fun d=>f d-g d) d=steps l f d-steps l g d:=by
 induction l generalizing f g with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,steps,steps,←ih,show step i (fun d=>f d-g d) =
   fun d=>step i f d-step i g d from funext fun d=>by simp only[step];omega]
theorem steps_mono(I:Ideal L)(h:A≤B)(l:List ι):
  High (fun d=>steps l (fun x=>col I (sheet V A x)) d ≤
   steps l (fun x=>col I (sheet V B x)) d):=by
 simpa only[steps_sub,sub_nonneg] using compare_up V I h l
end
end Atlas71.Multi
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSlow71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
section
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
open Filter
theorem affine_bound(I:Ideal R){n:ℕ}(hd:dim I≤n):
  ∃a b:ℕ, ∀m≥a,affineHilbertFunction I m≤b*m^n:=by
 obtain⟨b,hb⟩:=exists_nat_gt ((affineHilbertPolynomial I).coeff n)
 have hc:Cap (affineHilbertFunction I) n ((affineHilbertPolynomial I).coeff n):=
  ⟨_,hd,le_rfl,(eventually_eval_affineHilbertPolynomial I).mono fun _ h=>h.ge⟩
 obtain⟨a,ha⟩:=eventually_atTop.mp (hc.strict hb)
 exact⟨a,b,fun m hm=>by exact_mod_cast (ha m hm).le⟩
theorem contain_finite{K M:Type*} [Field K][AddCommGroup M][Module K M]
  {A:Submodule K M} [Module.Finite K A]{f:ℕ→ Submodule K M}(hf:Monotone f)
  (h:∀x, ∃n,x∈f n):∃n,A≤f n:=by
 obtain⟨s,hs⟩:=(Submodule.FG.of_finite (N:=A))
 choose e he using h
 refine⟨s.sup e,?_⟩
 rw[←hs]
 exact Submodule.span_le.mpr fun x hx=>hf (le_sup hx) (he x)
omit [Finite σ] in
theorem in_total(A:Submodule K R)[Module.Finite K A]:
  ∃n:ℕ,A≤restrictTotalDegree σ K n:=by
 apply contain_finite
 · intro m n h x hx
   rw[mem_restrictTotalDegree] at *
   exact hx.trans h
 · exact fun x=>⟨x.totalDegree,by rw[mem_restrictTotalDegree]⟩
omit [Finite σ] in
theorem power_cap{A:Submodule K R}{n:ℕ}(ha:A≤restrictTotalDegree σ K n)
  (m:ℕ):A^m≤restrictTotalDegree σ K (n*m):=by
 intro x hx
 refine Submodule.pow_induction_on_left' A
  (C:=fun i x _=>x∈restrictTotalDegree σ K (n*i)) ?_ ?_ ?_ hx
 · intro a
   rw[mem_restrictTotalDegree]
   exact(totalDegree_C a).le.trans (by simp)
 · intro x y i _ _ hx hy
   exact Submodule.add_mem _ hx hy
 · intro x hx i y _ hy
   have h:=ha hx
   rw[mem_restrictTotalDegree] at h hy ⊢
   rw[Nat.mul_succ,add_comm]
   exact(totalDegree_mul x y).trans (Nat.add_le_add h hy)
def product(V:ι→ Submodule K L):=piece V (fun _=>1)
theorem product_pow(V:ι→ Submodule K L)(m:ℕ):
  product V^m=piece V (fun _=>m):=by simp[piece,product,prod_pow]
theorem col_slow(I:Ideal R)(V:ι→ Submodule K R) [∀i,Module.Finite K (V i)]
  {n:ℕ}(hd:dim I≤n):Slow (fun d=>col I (piece V d)) n:=by
 have h:Module.Finite K (product V):=finite_piece V _
 obtain⟨t,ht⟩:=in_total (product V)
 have ht':product V≤restrictTotalDegree σ K (t+1):=by
  intro x hx
  have hh:=ht hx
  rw[mem_restrictTotalDegree] at hh ⊢
  exact hh.trans (Nat.le_succ _)
 obtain⟨a,b,hb⟩:=affine_bound I hd
 refine⟨a,b*(t+1)^n,?_⟩
 intro m hm
 have he:=hb ((t+1)*m) (hm.trans (Nat.le_mul_of_pos_left _ (by omega)))
 rw[mul_pow,←mul_assoc] at he
 have hh:finrank K ((piece V fun _=>m).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
   affineHilbertFunction I ((t+1)*m):=by
  rw[←product_pow]
  exact Submodule.finrank_mono (Submodule.map_mono (power_cap ht' m))
 simp only[col]
 exact_mod_cast hh.trans he
theorem col_piece_up[Infinite K](I:Ideal L)(V:ι→ Submodule K L)
  [∀i,Module.Finite K (V i)]:Up (fun d=>col I (piece V d)):=by
 have:Module.Finite K (1:Submodule K L):=
  Module.Finite.iff_fg.mpr ⟨{1},by simp[Submodule.one_eq_span]⟩
 simpa only[sheet,mul_one] using col_up V I 1
theorem power_inc(h:(1:L)∈A):Monotone (fun j:ℕ=>A^j):=by
 apply monotone_nat_of_le_succ
 intro n x hx
 rw[pow_succ]
 simpa using (Submodule.mul_mem_mul hx h)
theorem power_unit(ha:(1:L)∈A)(n:ℕ):(1:L)∈A^n:=by
 apply power_inc ha (Nat.zero_le n)
 change (1:L)∈A^0
 rw[pow_zero]
 exact Submodule.one_le.mp le_rfl
theorem piece_contains(hv:∀i,(1:L)∈V i)(d:G ι):(1:L)∈piece V d:=by
 suffices ∀s:Finset ι,(1:L)∈(∏i∈s,V i^d i:Submodule K L) from this univ
 intro s
 induction s using Finset.induction_on with
 | empty=>rw[prod_empty];exact Submodule.one_le.mp le_rfl
 | @insert i s hi ih=>
  rw[prod_insert hi]
  simpa only[one_mul] using Submodule.mul_mem_mul (power_unit (hv i) (d i)) ih
theorem piece_mono(hv:∀i,(1:L)∈V i){d e:G ι}(hle:d≤e):
  piece V d≤piece V e:=by
 have he:d+(e-d)=e:=funext fun i=>Nat.add_sub_of_le (hle i)
 have h:piece V d≤piece V (d+(e-d)):=by
  rw[piece_add]
  intro x hx
  simpa using Submodule.mul_mem_mul hx (piece_contains hv (e-d))
 rwa[he] at h
theorem product_unit(hv:∀i,(1:L)∈V i):(1:L)∈product V:=piece_contains hv _
theorem product_le(hv:∀i,(1:L)∈V i)(i:ι):V i≤product V:=by
 rw[←piece_unit V i]
 apply piece_mono hv
 intro j
 simp[unitAt];split<;>omega
def Ample(A:Submodule K L):= ∀B:Submodule K L,Module.Finite K B→ ∃n:ℕ,B≤A^n
omit [Finite σ] in
theorem ample_coords{A:Submodule K R}(ha:(1:R)∈A)(hv:∀i,MvPolynomial.X i∈A):
  Ample A:=by
 intro B hb
 apply contain_finite (power_inc ha)
 intro p
 induction p using MvPolynomial.induction_on with
 | C a=>
  refine⟨0,?_⟩
  change C a∈A^0
  rw[pow_zero]
  exact Submodule.mem_one.mpr ⟨a,rfl⟩
 | add p q h₁ h₂=>
  obtain⟨i,hi⟩:=h₁
  obtain⟨j,hj⟩:=h₂
  exact⟨max i j,Submodule.add_mem _ (power_inc ha (le_max_left _ _) hi)
   (power_inc ha (le_max_right _ _) hj)⟩
 | mul_X p i h=>
  obtain⟨j,hj⟩:=h
  refine⟨j+1,?_⟩
  change p*MvPolynomial.X i∈A^(j+1)
  rw[pow_succ]
  exact Submodule.mul_mem_mul hj (hv i)
end

/- AtlasMove71 -/
section
def move(A:Submodule K L)(f:Submodule K L→ℤ)(D:Submodule K L):=
 f (D*A)-f D
def moves:List (Submodule K L)→(Submodule K L→ℤ)→ Submodule K L→ℤ
 | [],f=>f
 | A::l,f=>moves l (move A f)
theorem moves_append(l r:List (Submodule K L))(f:Submodule K L→ℤ):
  moves (l++r) f=moves r (moves l f):=by
 induction l generalizing f with
 | nil=>rfl
 | cons a l ih=>exact ih (move a f)
theorem moves_sub(l:List (Submodule K L))(f g:Submodule K L→ℤ):
  moves l (fun d=>f d-g d)=fun d=>moves l f d-moves l g d:=by
 induction l generalizing f g with
 | nil=>rfl
 | cons a l ih=>
  rw[moves,show move a (fun d=>f d-g d) =
   (fun d=>move a f d-move a g d) from funext fun d=>by simp only[move];omega,ih]
  rfl
theorem moves_mul(l:List (Submodule K L))(f:Submodule K L→ℤ)(B:Submodule K L):
  moves l (fun d=>f (d*B))=fun d=>moves l f (d*B):=by
 induction l generalizing f with
 | nil=>rfl
 | cons a l ih=>
  rw[moves,show move a (fun d=>f (d*B))=(fun d=>move a f (d*B)) from
   funext fun d=>by simp only[move,mul_right_comm d a B],ih]
  rfl
theorem moves_cons(A:Submodule K L)(l:List (Submodule K L))(f:Submodule K L→ℤ)
  (D:Submodule K L):
  moves (A::l) f D=moves l f (D*A)-moves l f D:=by
 change moves l (fun d=>f (d*A)-f d) D=_
 rw[moves_sub,moves_mul]
theorem moves_perm{l r:List (Submodule K L)}(h:l.Perm r)(f:Submodule K L→ℤ):
  moves l f=moves r f:=by
 induction h generalizing f with
 | nil=>rfl
 | cons a _ ih=>exact ih (move a f)
 | swap a b l=>
  rw[moves,moves,moves,moves]
  congr 1
  funext D
  simp only[move,mul_right_comm D a b]
  omega
 | trans _ _ ih jh=>exact(ih f).trans (jh f)
theorem moves_steps(V:ι→ Submodule K L)(l:List ι)(f:Submodule K L→ℤ)(B:Submodule K L):
  steps l (fun d=>f (sheet V B d))=fun d=>moves (l.map V) f (sheet V B d):=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,show step i (fun d=>f (sheet V B d)) =
   fun d=>move (V i) f (sheet V B d) from funext fun d=>by
    simp only[move,step,sheet,piece_add,piece_unit,mul_right_comm (piece V d) (V i) B],ih]
  rfl
theorem moves_piece(V:ι→ Submodule K L)(l:List ι)(f:Submodule K L→ℤ):
  steps l (fun d=>f (piece V d))=fun d=>moves (l.map V) f (piece V d):=by
 simpa only[sheet,mul_one] using moves_steps V l f 1
def Good(B:Submodule K L):Prop:=(1:L)∈B∧Module.Finite K B
def Valid(V:ι→ Submodule K L):=(∀i,Good (V i))∧Ample (product V)
theorem Good.one:Good (1:Submodule K L):=
 ⟨Submodule.one_le.mp le_rfl,Module.Finite.iff_fg.mpr ⟨{1},by simp[Submodule.one_eq_span]⟩⟩
theorem Good.mul(ha:Good A)(hb:Good B):Good (A*B):=by
 have:=ha.2
 have:=hb.2
 exact⟨by simpa using Submodule.mul_mem_mul ha.1 hb.1,Module.Finite.iff_fg.mpr
  ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)⟩
theorem Good.pow(ha:Good A)(n:ℕ):Good (A^n):=
 ⟨power_unit ha.1 _,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ha.2).pow _)⟩
theorem Valid.product_good(h:Valid V):Good (product V):=by
 have:∀i,Module.Finite K (V i):=fun i=>(h.1 i).2
 exact⟨product_unit fun i=>(h.1 i).1,finite_piece V _⟩
variable[Infinite K]
theorem moved_increase(I:Ideal L)(hV:Valid V)
  (h:A≤B)(ha:Good A)(hb:Good B)(l:List ι):
  High (fun d=>moves (l.map V) (col I) (piece V d*A) ≤
   moves (l.map V) (col I) (piece V d*B)):=by
 have:∀i,Module.Finite K (V i):=fun i=>(hV.1 i).2
 have:=ha.2
 have:=hb.2
 have hw:=steps_mono V I h l
 rw[moves_steps,moves_steps] at hw
 exact hw
def Fixed(V:ι→ Submodule K L)(f:Submodule K L→ℤ)(c:ℤ):=
 High (fun d=>f (piece V d)=c)
theorem fixed_mul(I:Ideal L)(hV:Valid V)(ha:Good A)(l:List ι){c:ℤ}
  (h:Fixed V (moves (l.map V) (col I)) c):
  High (fun d=>moves (l.map V) (col I) (piece V d*A)=c):=by
 obtain⟨n,hn⟩:=hV.2 A ha.2
 obtain⟨u,hu⟩:=moved_increase I hV (Submodule.one_le.mpr ha.1) Good.one ha l
 obtain⟨v,hv⟩:=moved_increase I hV hn ha (hV.product_good.pow n) l
 obtain⟨w,hw⟩:=h
 refine⟨u⊔v⊔w,?_⟩
 intro d hd
 obtain⟨huv,hw'⟩:=sup_le_iff.mp hd
 have hlo:=hu d (le_trans le_sup_left huv)
 have hhi:=hv d (le_trans le_sup_right huv)
 dsimp only at hlo hhi hw
 rw[mul_one,hw d hw'] at hlo
 rw[product_pow,←piece_add,hw (d+fun _=>n) (hw'.trans (fun i=>Nat.le_add_right _ _))] at hhi
 exact le_antisymm hhi hlo
end
section
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K

/- AtlasMixed71 -/
section
def extend(V:ι→ Submodule K L)(A:Submodule K L)(i:Option ι):=i.elim A V
theorem piece_extend(V:ι→ Submodule K L)(A:Submodule K L)(e:G (Option ι)):
  piece (extend V A) e=piece V (fun i=>e (some i))*A^e none:=by
 rw[piece,Fintype.prod_option,mul_comm]
 rfl
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I:Ideal (MvPolynomial σ K)}{c:ℤ}
variable[Infinite K]
theorem exists_fixed(I:Ideal R)(hu:∀i,Good (U i))(l:List ι)
  (hd:dim I≤l.length):
  ∃c:ℤ,Fixed U (moves (l.map U) (col I)) c:=by
 have:∀i,Module.Finite K (U i):=fun i=>(hu i).2
 obtain⟨c,hc⟩:=(col_piece_up I U).constant (col_slow I U hd) (l:=l) le_rfl
 rw[moves_piece] at hc
 exact⟨c,hc⟩
theorem fixed_extend{A:Submodule K R}(hu:Valid U)(ha:Good A)(l:List ι)
  (hd:dim I≤l.length)(hc:Fixed U (moves (l.map U) (col I)) c):
  ∃t:ℕ, ∀n≥t, ∀m≥t,moves (l.map U) (col I) (product U^n*A^m)=c:=by
 have hh:∀i,Good (extend U A i):=by rintro (_|i);exact ha;exact hu.1 i
 obtain⟨b,hb⟩:=exists_fixed I hh (l.map some) (by simpa)
 rw[List.map_map,show extend U A ∘ some=U from rfl] at hb
 obtain⟨t,ht⟩:=High.uniform hb
 have hh' (n m:ℕ) (hn:t≤n) (hm:t≤ m):
   moves (l.map U) (col I) (product U^n*A^m)=b:=by
  let e:G (Option ι):=fun o=>o.elim m (fun _=>n)
  have h:=ht e (by rintro (_|i);exact hm;exact hn)
  rw[product_pow]
  rw[piece_extend] at h
  exact h
 obtain⟨s,hs⟩:=(fixed_mul I hu (ha.pow t) l hc).uniform
 have he:=hs (fun _=>s+t) (fun _=>Nat.le_add_right _ _)
 have he':=hh' (s+t) t (Nat.le_add_left _ _) le_rfl
 rw[product_pow] at he'
 have hbc:b=c:=he'.symm.trans he
 exact⟨t,fun n hn m hm=>(hh' n m hn hm).trans hbc⟩
theorem fixed_eq{κ:Type*} [Fintype κ]{W:κ→ Submodule K R}{b:ℤ}
  (hu:Valid U)(hw:Valid W)(l:List ι)(r:List κ)
  (he:l.map U=r.map W)(hd:dim I≤l.length)
  (hc:Fixed U (moves (l.map U) (col I)) c)
  (hb:Fixed W (moves (r.map W) (col I)) b):c=b:=by
 obtain⟨t,ht⟩:=fixed_extend hu hw.product_good l hd hc
 have hd':dim I≤r.length:=by
  have:=congrArg List.length he
  simp at this
  omega
 obtain⟨s,hs⟩:=fixed_extend hw hu.product_good r hd' hb
 have hl:=ht (s+t) (by omega) (s+t) (by omega)
 rw[he,mul_comm] at hl
 exact hl.symm.trans (hs _ (by omega) _ (by omega))
end
section
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}

/- AtlasSymbol71 -/
section
def ProperList(l:List (Submodule K L)):= ∀A∈l,Good A
theorem list_at{W:ι→ Submodule K L}{t:List (Submodule K L)}
  (h:∀A∈t, ∃i,W i=A):∃l:List ι,l.map W=t:=by
 induction t with
 | nil=>exact⟨[],rfl⟩
 | cons a t ih=>
  obtain⟨i,rfl⟩:=h a (by simp)
  obtain⟨l,rfl⟩:=ih (fun x hx=>h x (by simp[hx]))
  exact⟨i::l,rfl⟩
def canon(l:List (Submodule K R)):=extend l.get (restrictTotalDegree σ K 1)
theorem canon_valid(hl:ProperList l):Valid (canon l):=by
 have hv:∀i,Good (canon l i):=by
  rintro (_|i)
  · change Good (restrictTotalDegree σ K 1)
    exact⟨by simp[mem_restrictTotalDegree],by infer_instance⟩
  · exact hl _ (List.get_mem l i)
 have hu:=fun i=>(hv i).1
 refine⟨hv,ample_coords (product_unit hu) (fun j=>product_le hu none ?_)⟩
 change MvPolynomial.X j∈restrictTotalDegree σ K 1
 simp[mem_restrictTotalDegree]
omit [Finite σ] in
theorem canon_mem(ha:D∈l):∃i,canon l i=D:=by
 obtain⟨i,hi⟩:=List.mem_iff_get.mp ha
 exact⟨some i,hi⟩
def symbol(I:Ideal R)(l:List (Submodule K R)):ℤ:=
 if h:∃c,Fixed (canon l) (moves l (col I)) c then h.choose else 0
variable[Infinite K]
theorem symbol_fixed(hu:Valid U)(he:∀D∈l, ∃i,U i=D)
  (hd:dim I≤l.length):Fixed U (moves l (col I)) (symbol I l):=by
 have hl:ProperList l:=by
  intro D hD
  obtain⟨i,rfl⟩:=he D hD
  exact hu.1 i
 obtain⟨p,hp⟩:=list_at he
 obtain⟨q,hq⟩:=list_at (W:=canon l) (t:=l) (fun _ h=>canon_mem h)
 have hdp:dim I≤p.length:=by simpa using (show dim I≤(p.map U).length by rwa[hp])
 have hdq:dim I≤q.length:=by simpa using (show dim I≤(q.map (canon l)).length by rwa[hq])
 obtain⟨c,hc⟩:=exists_fixed I hu.1 p hdp
 have hQ:=exists_fixed I (canon_valid hl).1 q hdq
 rw[hq] at hQ
 rw[symbol,dif_pos hQ]
 have hb:c=hQ.choose:=fixed_eq hu (canon_valid hl) p q (hp.trans hq.symm)
  hdp hc (by rw[hq];exact hQ.choose_spec)
 rwa[hp,hb] at hc
theorem symbol_value{c:ℤ}(hu:Valid U)(he:∀D∈l, ∃i,U i=D)
  (hd:dim I≤l.length)(h:Fixed U (moves l (col I)) c):
  symbol I l=c:=by
 obtain⟨t,ht⟩:=symbol_fixed hu he hd
 obtain⟨s,hs⟩:=h
 exact(ht (t⊔s) le_sup_left).symm.trans (hs _ le_sup_right)
end

/- AtlasSymbolLaw71 -/
section
omit [Fintype ι] in
theorem High.use{P:G ι→ Prop}(h:High P):∃d,P d:=
 let⟨d,hd⟩:=h
 ⟨d,hd d le_rfl⟩
omit [Fintype ι] in
theorem High.both{P Q:G ι→ Prop}(p:High P)(q:High Q):High (fun d=>P d∧Q d):=by
 obtain⟨u,hu⟩:=p
 obtain⟨v,hv⟩:=q
 exact⟨u⊔v,fun d hd=>⟨hu d (le_sup_left.trans hd),hv d (le_sup_right.trans hd)⟩⟩
omit [Fintype ι] in
theorem High.mp{P Q:G ι→ Prop}(p:High P)(h:∀d,P d→Q d):High Q:=by
 obtain⟨u,hu⟩:=p
 exact⟨u,fun d hd=>h d (hu d hd)⟩
theorem ProperList.cons{t:List (Submodule K L)}(h:ProperList t)(ha:Good A):
  ProperList (A::t):=by
 intro B hb
 rcases List.mem_cons.mp hb with rfl|hh
 · exact ha
 · exact h B hh
variable[Infinite K]
theorem eval_symbol(hu:Valid U)(he:∀D∈l, ∃i,U i=D)
  (hd:dim I≤l.length)(hD:Good D):
  High (fun d=>moves l (col I) (piece U d*D)=symbol I l):=by
 obtain⟨p,rfl⟩:=list_at he
 exact fixed_mul I hu hD p (symbol_fixed hu he hd)
theorem symbol_lower(hl:ProperList l)(hd:dim I≤l.length):0≤ symbol I l:=by
 let V:=canon l
 have hv:Valid V:=canon_valid hl
 have:∀i,Module.Finite K (V i):=fun i=>(hv.1 i).2
 have he:∀D∈l, ∃i,V i=D:=fun _ h=>canon_mem h
 obtain⟨p,hp⟩:=list_at he
 have hw:=col_piece_up I V p
 rw[moves_piece,hp] at hw
 obtain⟨d,h₁,h₂⟩:=(hw.both (symbol_fixed hv he hd)).use
 exact h₁.trans_eq h₂
theorem symbol_drop(hl:ProperList l)(hd:dim I<l.length):symbol I l=0:=by
 let V:=canon l
 have hv:Valid V:=canon_valid hl
 have:∀i,Module.Finite K (V i):=fun i=>(hv.1 i).2
 have he:∀D∈l, ∃i,V i=D:=fun _ h=>canon_mem h
 obtain⟨p,hp⟩:=list_at he
 have hh:dim I<p.length:=by simpa only[List.length_map] using
  (show dim I<(p.map V).length by rwa[hp])
 have hz:=(col_piece_up I V).zero (col_slow I V le_rfl) hh
 rw[moves_piece,hp] at hz
 exact symbol_value hv he hd.le hz
theorem symbol_perm(hl:ProperList l)(hd:dim I≤l.length)(h:l.Perm r):
  symbol I l=symbol I r:=by
 have hv:=canon_valid hl
 have hs:=symbol_fixed hv (l:=r) (fun D hD=>canon_mem (h.mem_iff.mpr hD))
  (hd.trans_eq h.length_eq)
 rw[←moves_perm h] at hs
 exact symbol_value hv (fun _ h=>canon_mem h) hd hs
theorem symbol_mono(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hE:Good E)(hle:D≤E):
  symbol I (D::l)≤ symbol I (E::l):=by
 let V:=canon (D::E::l)
 have hv:Valid V:=canon_valid ((hl.cons hE).cons hD)
 have he:∀A∈D::E::l, ∃i,V i=A:=fun _ h=>canon_mem h
 obtain⟨p,hp⟩:=list_at (t:=l) (W:=V) (fun A h=>he A (by simp[h]))
 have h₁:=symbol_fixed hv (l:=D::l) (I:=I) (fun A h=>he A (by simp at h ⊢;tauto)) hd
 have h₂:=symbol_fixed hv (l:=E::l) (I:=I) (fun A h=>he A (by simp at h ⊢;tauto)) hd
 have h₃:=moved_increase I hv hle hD hE p
 rw[hp] at h₃
 obtain⟨d,ha,hb,hc⟩:=(h₃.both (High.both h₁ h₂)).use
 rw[moves_cons] at hb hc
 rw[←hb,←hc]
 omega
theorem symbol_mul(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hE:Good E):
  symbol I ((D*E)::l)=symbol I (D::l)+symbol I (E::l):=by
 let V:=canon ((D*E)::D::E::l)
 have hv:Valid V:=canon_valid (((hl.cons hE).cons hD).cons (hD.mul hE))
 have he:∀A∈(D*E)::D::E::l, ∃i,V i=A:=fun _ h=>canon_mem h
 have h₁:=symbol_fixed hv (l:=(D*E)::l) (I:=I) (fun A h=>he A (by simp at h ⊢;tauto)) hd
 have h₂:=symbol_fixed hv (l:=D::l) (I:=I) (fun A h=>he A (by simp at h ⊢;tauto)) hd
 have h₃:=eval_symbol hv (l:=E::l) (I:=I) (fun A h=>he A (by simp at h ⊢;tauto)) hd hD
 obtain⟨d,ha,hb,hc⟩:=(High.both h₁ (High.both h₂ h₃)).use
 rw[moves_cons] at ha hb hc
 rw[←ha,←hb,←hc,mul_assoc]
 omega
theorem symbol_pow(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(b:ℕ):
  symbol I ((D^b)::l)=(b:ℤ)*symbol I (D::l):=by
 induction b with
 | zero=>
  have h:=symbol_mul hl hd Good.one hD
  rw[one_mul] at h
  rw[pow_zero,Nat.cast_zero,zero_mul]
  omega
 | succ b ih=>
  rw[pow_succ,symbol_mul hl hd (hD.pow b) hD,ih,Nat.cast_succ,add_mul,one_mul]
end
end
end
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f g:MvPolynomial σ k}{n:ℕ}

/- AtlasTangent71 -/
section
@[simp] theorem thick_at_zero (n:ℕ):thick (0:σ→k) n=M^n:=by
 have h:around (0:σ→k)=AlgHom.id _ _:=by ext;simp[around]
 rw[thick,h]
 rfl
theorem symbol_mul_X(f:R)(i:σ)(n:ℕ):
  homogeneousComponent (n+1) (f*MvPolynomial.X i)=homogeneousComponent n f*MvPolynomial.X i:=by
 ext d
 rw[coeff_homogeneousComponent,coeff_mul_X',coeff_mul_X']
 split_ifs with hd hi hj
 all_goals try rfl
 all_goals
  have he:Finsupp.single i 1≤d:=by
   rw[Finsupp.single_le_iff]
   exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by assumption))
  have hh:=congrArg Finsupp.degree (tsub_add_cancel_of_le he)
  simp only[map_add,Finsupp.degree_single] at hh
  rw[coeff_homogeneousComponent]
  split<;>first | rfl | omega
def Front(I:Ideal R)(f:R):Prop:=
 ∀n,homogeneousComponent n f∈I⊔M^(n+1)
theorem Front.add(h:Front I f)(h':Front I g):Front I (f+g):=by
 intro n
 rw[map_add]
 exact Ideal.add_mem _ (h n) (h' n)
theorem Front.mul_X(h:Front I f)(i:σ):Front I (f*MvPolynomial.X i):=by
 intro n
 cases n with
 | zero=>
  rw[homogeneousComponent_zero,←constantCoeff_eq,map_mul,constantCoeff_X,mul_zero,map_zero]
  exact Ideal.zero_mem _
 | succ n=>
  rw[symbol_mul_X]
  obtain⟨p,hp,q,hq,he⟩:=Submodule.mem_sup.mp (h n)
  rw[←he,add_mul,pow_succ _ (n+1)]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right _ hp))
   (Ideal.mem_sup_right (Ideal.mul_mem_mul hq (show MvPolynomial.X i∈M from Ideal.subset_span ⟨i,rfl⟩)))
theorem Front.mul(h:Front I f)(g:R):Front I (g*f):=by
 induction g using MvPolynomial.induction_on with
 | C a=>
  intro n
  rw[homogeneousComponent_C_mul]
  exact Ideal.mul_mem_left _ _ (h n)
 | add p q hp hq=>rw[add_mul];exact hp.add hq
 | mul_X p i hp=>rw[mul_right_comm];exact hp.mul_X i
def tangent(I:Ideal R):Ideal R where
 carrier:={f | Front I f}
 zero_mem':=by change Front I 0;intro n;simp
 add_mem':=fun ha hb=>Front.add ha hb
 smul_mem':=fun g _ h=>Front.mul h g
theorem symbol_lower(h:f∈M^(n+1)){d:ℕ}(hd:d≤n):
  homogeneousComponent d f=0:=by
 ext a
 rw[coeff_homogeneousComponent]
 change _=(0:k)
 split
 · exact(mem_pow_idealOfVars_iff' _ _).mp h _ (by omega)
 · rfl
theorem symbol_lift(h:f∈M^n):
  f-homogeneousComponent n f∈M^(n+1):=by
 apply(mem_pow_idealOfVars_iff' _ _).mpr
 intro e he
 rw[coeff_sub,coeff_homogeneousComponent]
 split
 · exact sub_self _
 · rw[(mem_pow_idealOfVars_iff' _ _).mp h _ (by omega),sub_zero]
theorem front_symbol{d:ℕ}(h:homogeneousComponent d f∈I⊔M^(d+1)):
  homogeneousComponent d f∈tangent I:=by
 intro n
 by_cases he:d=n
 · subst n
   rwa[show homogeneousComponent d (homogeneousComponent d f)=homogeneousComponent d f
    from by ext;simp[coeff_homogeneousComponent]<;>tauto]
 · rw[show homogeneousComponent n (homogeneousComponent d f)=0 from by
    ext e;simp[coeff_homogeneousComponent];omega]
   exact Ideal.zero_mem _
theorem symbol_mod(h:f∈I⊔M^(n+1)){d:ℕ}(hd:d≤n):
  ∃p∈I,homogeneousComponent d f=homogeneousComponent d p:=by
 obtain⟨p,hp,q,hq,rfl⟩:=Submodule.mem_sup.mp h
 exact⟨p,hp,by rw[map_add,symbol_lower hq hd,add_zero]⟩
theorem tangent_kernel(h:f∈M^n):
  f∈I⊔M^(n+1)↔f∈tangent I⊔M^(n+1):=by
 have hs:=symbol_lift h
 constructor
 · intro hf
   have hh:=(I⊔M^(n+1)).sub_mem hf (Ideal.mem_sup_right hs)
   rw[sub_sub_cancel] at hh
   exact Submodule.mem_sup.mpr ⟨_,front_symbol hh,_,hs,add_sub_cancel _ _⟩
 · intro hf
   obtain⟨p,hp,he⟩:=symbol_mod hf le_rfl
   have hh:homogeneousComponent n f∈I⊔M^(n+1):=he.symm ▸ (show Front I p from hp) n
   simpa using Ideal.add_mem _ hh (Ideal.mem_sup_right hs)
theorem tangent_closed(h:f∈tangent I⊔M^(n+1))(hd:f.totalDegree≤n):
  f∈tangent I:=by
 rw[←sum_homogeneousComponent f]
 apply Ideal.sum_mem
 intro i hi
 have hi':=Finset.mem_range.mp hi
 obtain⟨p,hp,he⟩:=symbol_mod (d:=i) h (by omega)
 rw[he]
 exact front_symbol ((show Front I p from hp) i)
end

/- AtlasGerm71 -/
section
variable[Finite σ]
def fibre(I:Ideal R)(n:ℕ):=
 (Ideal.Quotient.mkₐ k (I⊔M^(n+1))).toLinearMap.domRestrict ((M^n:Ideal R).restrictScalars k)
theorem fibre_rank(I:Ideal R)(n:ℕ):
  finrank k (R ⧸ (I⊔M^n))+finrank k (LinearMap.range (fibre I n)) =
   finrank k (R ⧸ (I⊔M^(n+1))):=by
 have h:I⊔M^(n+1)≤I⊔M^n:=
  sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
 have ht:Module.Finite k (R ⧸ (I⊔M^(n+1))):=by
  rw[←thick_at_zero]
  infer_instance
 let F:=(Ideal.Quotient.factorₐ k h).toLinearMap
 have hs:Function.Surjective F:=Ideal.Quotient.factor_surjective h
 have hk:LinearMap.ker F=LinearMap.range (fibre I n):=by
  ext x
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk _ p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hp
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    refine⟨⟨b,hb⟩,?_⟩
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha),zero_add]
    rfl
  · rintro ⟨⟨q,hq⟩,he⟩
    change Ideal.Quotient.mk _ q=Ideal.Quotient.mk _ p at he
    rw[Ideal.Quotient.eq] at he
    have hx:q∈I⊔M^n:=Ideal.mem_sup_right hq
    simpa using (I⊔M^n).sub_mem hx (h he)
 have hf:=F.finrank_range_add_finrank_ker
 rwa[hk,LinearMap.range_eq_top.mpr hs,finrank_top] at hf
omit [Finite σ] in
theorem fibre_same(I:Ideal R)(n:ℕ):
  finrank k (LinearMap.range (fibre I n)) =
   finrank k (LinearMap.range (fibre (tangent I) n)):=by
 have hk:LinearMap.ker (fibre I n)=LinearMap.ker (fibre (tangent I) n):=by
  ext p
  simp only[LinearMap.mem_ker,fibre,LinearMap.domRestrict_apply,AlgHom.toLinearMap_apply,
   Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact tangent_kernel p.property
 rw[←(fibre I n).quotKerEquivRange.finrank_eq,
  ←(fibre (tangent I) n).quotKerEquivRange.finrank_eq,hk]
theorem tangent_size(I:Ideal R)(n:ℕ):localSize I 0 n=localSize (tangent I) 0 n:=by
 suffices ∀j:ℕ,finrank k (R ⧸ (I⊔M^j))=finrank k (R ⧸ (tangent I⊔M^j)) by
  rw[localSize,localSize,thick_at_zero]
  exact this (n+1)
 intro j
 induction j with
 | zero=>rw[pow_zero,Ideal.one_eq_top,sup_top_eq,sup_top_eq]
 | succ j ih=>rw[←fibre_rank,←fibre_rank,ih,fibre_same]
theorem germ_hilbert(I:Ideal R)(n:ℕ):
  localSize I 0 n=affineHilbertFunction (tangent I) n:=by
 rw[tangent_size,localSize,thick_at_zero]
 let h:tangent I≤tangent I⊔M^(n+1):=le_sup_left
 let F:=(Ideal.Quotient.factorₐ k h).toLinearMap.domRestrict (quotientDegreeLE (tangent I) n)
 have inj:Function.Injective F:=by
  apply(injective_iff_map_eq_zero F).mpr
  rintro ⟨p,hp⟩ he
  obtain⟨a,ha,rfl⟩:=mem_quotientDegreeLE.mp hp
  change Ideal.Quotient.mk (tangent I⊔M^(n+1)) a=0 at he
  apply Subtype.ext
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   (tangent_closed (Ideal.Quotient.eq_zero_iff_mem.mp he) ha)
 have surj:Function.Surjective F:=by
  intro y
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨b,hb,he⟩:=low_part a n
  exact⟨⟨Ideal.Quotient.mk _ b,mk_mem_quotientDegreeLE hb⟩,
   (Ideal.Quotient.eq.mpr (Ideal.mem_sup_right he)).symm⟩
 exact(LinearEquiv.ofBijective F ⟨inj,surj⟩).symm.finrank_eq
end

/- AtlasMultiplicity71 -/
section
open Filter
variable[Finite σ]
def cost(I:Ideal R)(n:ℕ):ℚ:=
 n.factorial*(affineHilbertPolynomial I).coeff n
def localCost(I:Ideal R)(n:ℕ):ℚ:=cost (tangent I) n
theorem cost_nonneg(I:Ideal R)(n:ℕ)(hd:dim I≤n):0≤cost I n:=
 mul_nonneg (Nat.cast_nonneg _) (hp_nonneg n I hd)
theorem cost_drop(hd:dim I<n):cost I n=0:=by
 rw[cost,Polynomial.coeff_eq_zero_of_natDegree_lt hd,mul_zero]
theorem cost_pos(hi:I≠ ⊤):0<cost I (dim I):=
 mul_pos (by exact_mod_cast Nat.factorial_pos _) (leadingCoeff_affineHilbertPolynomial_pos hi)
theorem cost_at_dim(I:Ideal R):cost I (dim I)=affineDegree I:=rfl
theorem cost_decompose(g:R)(hi:dim I≤n):
  cost (I⊔Ideal.span {g}) n+cost (I.colon {g}) n≤cost I n:=by
 rw[cost,cost,cost,←mul_add]
 exact mul_le_mul_of_nonneg_left (hp_step n I g hi) (Nat.cast_nonneg _)
theorem germ_eventual(I:Ideal R):
  ∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial (tangent I)).eval (m:ℚ)=localSize I 0 m:=by
 simp_rw [germ_hilbert]
 exact eventually_eval_affineHilbertPolynomial _
theorem localCost_add{A B:Ideal R}(ha:dim (tangent A)≤n)(hb:dim (tangent B)≤n)
  (h:∀m,localSize I 0 m≤localSize A 0 m+localSize B 0 m):
  dim (tangent I)≤n∧localCost I n≤localCost A n+localCost B n:=by
 let Q:=affineHilbertPolynomial (tangent A)+affineHilbertPolynomial (tangent B)
 have hq:Q.natDegree≤n:=Polynomial.natDegree_add_le_of_degree_le ha hb
 have he:∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial (tangent I)).eval (m:ℚ)≤Q.eval (m:ℚ):=by
  filter_upwards [germ_eventual I,germ_eventual A,germ_eventual B] with m hi hj hk
  rw[hi,show Q=_+_ from rfl,Polynomial.eval_add,hj,hk]
  exact_mod_cast h m
 have hd:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg (tangent I)) he).1.trans hq
 refine⟨hd,?_⟩
 simp only[localCost,cost,←mul_add,←Polynomial.coeff_add]
 exact mul_le_mul_of_nonneg_left
  (Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hd hq he)
  (Nat.cast_nonneg _)
theorem localCost_cut(t:ℕ)(hg:g∈thick 0 t)
  (hi:dim (tangent I)≤n+1)(hj:dim (tangent (I⊔Ideal.span {g}))≤n):
  (t:ℚ)*localCost I (n+1)≤localCost (I⊔Ideal.span {g}) n:=by
 rcases hi.lt_or_eq with hl|he
 · rw[localCost,cost_drop hl,mul_zero]
   exact cost_nonneg _ _ hj
 let J:=I⊔Ideal.span {g}
 let P:=affineHilbertPolynomial (tangent I)
 have hd:P.natDegree=n+1:=he
 have hq:(Polynomial.backwardDifference (t:ℚ) P).natDegree≤n:=
  (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
 have hh:(Polynomial.backwardDifference (t:ℚ) P).coeff n ≤
   (affineHilbertPolynomial (tangent J)).coeff n:=by
  apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hq hj
  obtain⟨k,hk⟩:=eventually_atTop.mp (germ_eventual I)
  filter_upwards [germ_eventual J,eventually_ge_atTop (k+t)] with m hm hmt
  rw[hm,Polynomial.eval_backwardDifference,←Nat.cast_sub (by omega:t≤ m),
   show P=_ from rfl,hk m (by omega),hk (m-t) (by omega),sub_le_iff_le_add]
  have hl:=local_step I I g 0 (m-t) t Ideal.le_colon hg
  rw[Nat.sub_add_cancel (by omega)] at hl
  exact_mod_cast hl
 have hc:=Polynomial.coeff_backwardDifference_natDegree_sub_one (t:ℚ) P
 rw[hd,Nat.add_sub_cancel] at hc
 rw[hc,Polynomial.leadingCoeff,hd] at hh
 unfold localCost cost
 rw[Nat.factorial_succ]
 push_cast
 have h:=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) n.factorial)
 dsimp[P,J] at h
 push_cast at h
 linarith only[h]
end

/- AtlasStrata71 -/
section
variable[Finite σ]
theorem dim_anti(h:I≤J):dim J≤dim I:=
 natDegree_affineHilbertPolynomial_le_of_le h
theorem dim_cut(hi:I.IsPrime)(hg:g∉I):
  dim (I⊔Ideal.span {g})≤dim I-1:=
 (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hi hg le_rfl).1
theorem dim_strict(hi:I.IsPrime)(h:I<J)(hj:J≠ ⊤):dim J<dim I:=by
 obtain⟨g,hg,hn⟩:=SetLike.exists_of_lt h
 have hc:I⊔Ideal.span {g}≤J:=sup_le h.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
 have hd:=dim_cut hi hn
 have hh:=dim_anti hc
 by_contra! hl
 have h0:dim I=0:=by omega
 have hei:dim (I⊔Ideal.span {g})=0:=by omega
 have hpos:=leadingCoeff_affineHilbertPolynomial_pos (ne_top_of_le_ne_top hj hc)
 rw[Polynomial.leadingCoeff,show(affineHilbertPolynomial (I⊔Ideal.span {g})).natDegree=0
  from hei] at hpos
 have he:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hi hn le_rfl).2
 rw[show(affineHilbertPolynomial I).natDegree=0 from h0,
  Nat.zero_sub,Nat.cast_zero,mul_zero,zero_mul] at he
 exact(not_le.mpr hpos) he
theorem prime_eq_of_dim(hi:I.IsPrime)(hj:J≠ ⊤)(h:I≤J)(hd:dim I≤dim J):
  I=J:=eq_of_le_of_not_lt h (fun hl=>not_le_of_gt (dim_strict hi hl hj) hd)
omit [Finite σ] in
theorem split_ideal(ht:I≠ ⊤)(hi:¬ I.IsPrime):
  ∃g:R,I<I⊔Ideal.span {g}∧I<I.colon {g}:=by
 have he:∃f g:R,f*g∈I∧f∉I∧g∉I:=by
  by_contra! h
  exact hi ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=he
 exact⟨g,lt_of_le_not_ge le_sup_left
  (fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))),
  lt_of_le_not_ge Ideal.le_colon
  (fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg)))⟩
omit [Finite σ] in
theorem split_prime(h:I≤J)(hj:J.IsPrime)(g:R):
  I⊔Ideal.span {g}≤J∨I.colon {g}≤J:=by
 by_cases hg:g∈J
 · exact .inl (sup_le h (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg)))
 right
 intro f hf
 exact(hj.mem_or_mem (h (Submodule.mem_colon_singleton.mp hf:f*g∈I))).resolve_right hg
theorem cost_principal(hi:I.IsPrime)(hg:g∉I)(hd:dim I=n+1){b:ℕ}
  (hb:g.totalDegree≤b):cost (I⊔Ideal.span {g}) n≤b*cost I (n+1):=by
 have he:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hi hg hb).2
 rw[Polynomial.leadingCoeff,show(affineHilbertPolynomial I).natDegree=n+1 from hd,
  Nat.add_sub_cancel] at he
 rw[cost,cost,Nat.factorial_succ]
 have h:=mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n.factorial)
 push_cast at h ⊢
 linarith only[h]
end

/- AtlasTests71 -/
section
open Filter
structure JetTest(σ k:Type*) [Field k] [Finite σ] where
 center:Ideal (MvPolynomial σ k)
 prime:center.IsPrime
 extra:ℕ
 rank:Ideal (MvPolynomial σ k)→ℕ→ℕ
 poly:Ideal (MvPolynomial σ k)→ Polynomial ℚ
 formula:∀I, ∀ᶠ m:ℕ in atTop,(poly I).eval (m:ℚ)=rank I m
 base:(poly center).natDegree≤dim center+extra
 off:∀I, ¬ I≤center→poly I=0
 split:∀I g m,rank I m≤rank (I⊔Ideal.span {g}) m+rank (I.colon {g}) m
 order:MvPolynomial σ k→ℕ→ Prop
 first:∀g∈center,order g 1
 cut:∀I g t,order g t→ ∀m,
  rank I (m+t)≤rank (I⊔Ideal.span {g}) (m+t)+rank I m
variable[Finite σ](T:JetTest σ k)
theorem JetTest.positive(I:Ideal R):
  ∀ᶠ m:ℕ in atTop,0≤(T.poly I).eval (m:ℚ):=by
 filter_upwards [T.formula I] with m hm
 rw[hm]
 exact Nat.cast_nonneg _
theorem JetTest.split_eval(I:Ideal R)(g:R):
  ∀ᶠ m:ℕ in atTop,(T.poly I).eval (m:ℚ) ≤
   (T.poly (I⊔Ideal.span {g})+T.poly (I.colon {g})).eval (m:ℚ):=by
 filter_upwards [T.formula I,T.formula (I⊔Ideal.span {g}),T.formula (I.colon {g})]
  with m hi hj hk
 rw[hi,Polynomial.eval_add,hj,hk]
 exact_mod_cast T.split I g m
theorem JetTest.cut_eval(I:Ideal R){g:R}{t:ℕ}(hg:T.order g t):
  ∀ᶠ m:ℕ in atTop,(Polynomial.backwardDifference (t:ℚ) (T.poly I)).eval (m:ℚ) ≤
   (T.poly (I⊔Ideal.span {g})).eval (m:ℚ):=by
 obtain⟨r,hr⟩:=eventually_atTop.mp (T.formula I)
 filter_upwards [T.formula (I⊔Ideal.span {g}),eventually_ge_atTop (r+t)] with m hm hmt
 rw[hm,Polynomial.eval_backwardDifference,←Nat.cast_sub (by omega:t≤ m),
  hr m (by omega),hr (m-t) (by omega),sub_le_iff_le_add]
 have hl:=T.cut I g t hg (m-t)
 rw[Nat.sub_add_cancel (by omega)] at hl
 exact_mod_cast hl
theorem JetTest.dimension (I:Ideal R):(T.poly I).natDegree≤dim I+T.extra:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih =>
  by_cases hc:I≤T.center
  case neg => rw [T.off I hc]; simp
  rcases hc.eq_or_lt with rfl|hl
  · exact T.base
  by_cases hp:I.IsPrime
  · obtain ⟨g,hg,hn⟩:=IsConcreteLE.exists_of_lt hl
    have hi:I<I⊔Ideal.span {g}:=lt_of_le_not_ge le_sup_left
     (fun h => hn (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have ha:=ih _ hi
    have hb:=dim_strict hp hl T.prime.ne_top
    have hd:=dim_cut hp hn
    by_contra! hu
    have he:=Polynomial.natDegree_backwardDifference_eq_and_leadingCoeff_of_ne_zero
     (P:=T.poly I) (by norm_num:(1:ℚ)≠0) (by omega)
    have hne:T.poly I≠0:=by intro h; rw [h] at hu; simp at hu
    have hpos:=Polynomial.leadingCoeff_nonneg_of_eventually_eval_natCast_nonneg (T.positive I)
    have hval:0<(Polynomial.backwardDifference (1:ℚ) (T.poly I)).leadingCoeff:=by
     rw [he.2]
     have h₀:=lt_of_le_of_ne hpos (Polynomial.leadingCoeff_ne_zero.mpr hne).symm
     have h₁:0<(T.poly I).natDegree:=by omega
     positivity
    have heval:=T.cut_eval I (T.first g hg)
    rw [Nat.cast_one] at heval
    have hlt:(T.poly (I⊔Ideal.span {g})).natDegree <
      (Polynomial.backwardDifference (1:ℚ) (T.poly I)).natDegree:=by rw [he.1]; omega
    have hb':=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
     le_rfl hlt.le heval
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hb'
    exact hval.not_ge hb'
  · obtain ⟨g,hg,hf⟩:=split_ideal (ne_top_of_le_ne_top T.prime.ne_top hl.le) hp
    exact (Polynomial.natDegree_le_of_eventually_eval_natCast_le (T.positive I)
     (T.split_eval I g)).1.trans (Polynomial.natDegree_add_le_of_degree_le
      ((ih _ hg).trans (Nat.add_le_add_right (dim_anti hg.le) _))
      ((ih _ hf).trans (Nat.add_le_add_right (dim_anti hf.le) _)))
def JetTest.mass(d:ℕ)(I:Ideal R):ℚ:=
 (d+T.extra).factorial*(T.poly I).coeff (d+T.extra)
theorem JetTest.nonneg(hd:dim I≤n):0≤T.mass n I:=
 mul_nonneg (Nat.cast_nonneg _) (Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
  ((T.dimension I).trans (Nat.add_le_add_right hd _)) (T.positive I))
theorem JetTest.below(hd:dim I<n):T.mass n I=0:=by
 rw[mass,Polynomial.coeff_eq_zero_of_natDegree_lt
  ((T.dimension I).trans_lt (Nat.add_lt_add_right hd _)),mul_zero]
theorem JetTest.away(h:¬ I≤T.center):T.mass n I=0:=by
 simp[mass,T.off I h]
theorem JetTest.split_mass(g:R)(hd:dim I≤n):
  T.mass n I≤T.mass n (I⊔Ideal.span {g})+T.mass n (I.colon {g}):=by
 have ha:=(T.dimension (I⊔Ideal.span {g})).trans (Nat.add_le_add_right
  ((dim_anti le_sup_left).trans hd) T.extra)
 have hb:=(T.dimension (I.colon {g})).trans (Nat.add_le_add_right
  ((dim_anti Ideal.le_colon).trans hd) T.extra)
 simp only[mass,←mul_add,←Polynomial.coeff_add]
 exact mul_le_mul_of_nonneg_left
  (Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
   ((T.dimension I).trans (Nat.add_le_add_right hd _))
   (Polynomial.natDegree_add_le_of_degree_le ha hb) (T.split_eval I g))
  (Nat.cast_nonneg _)
theorem JetTest.cut_mass{t:ℕ}(hg:T.order g t)
  (hi:dim I≤n+1)(hj:dim (I⊔Ideal.span {g})≤n):
  (t:ℚ)*T.mass (n+1) I≤T.mass n (I⊔Ideal.span {g}):=by
 have hd:=(T.dimension I).trans (Nat.add_le_add_right hi T.extra)
 have hd':=(T.dimension (I⊔Ideal.span {g})).trans (Nat.add_le_add_right hj T.extra)
 rcases hd.lt_or_eq with hl|he
 · rw[mass,Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero,mul_zero]
   exact T.nonneg hj
 rw[Nat.add_right_comm] at he
 have hq:(Polynomial.backwardDifference (t:ℚ) (T.poly I)).natDegree≤n+T.extra:=
  (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
 have hh:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hq hd' (T.cut_eval I hg)
 have hc:=Polynomial.coeff_backwardDifference_natDegree_sub_one (t:ℚ) (T.poly I)
 rw[he,Nat.add_sub_cancel] at hc
 rw[hc,Polynomial.leadingCoeff,he] at hh
 unfold mass
 rw[Nat.add_right_comm n 1,Nat.factorial_succ]
 have h:=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) (n+T.extra).factorial)
 push_cast at h ⊢
 linarith only[h]
end
end Atlas71
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}

/- AtlasMixedCut71 -/
section
variable[Infinite K]{g:MvPolynomial σ K}
theorem gap_moves(hu:Valid U)(he:∀D∈l, ∃i,U i=D)
  (hD:Good D)(hi:I≤J)(hg:g∈J)(hg':g∈D):
  High (fun d=>moves l (col J) (piece U d*D) +
   moves l (col (I.colon {g})) (piece U d)≤ moves l (col I) (piece U d*D)):=by
 have:∀i,Module.Finite K (U i):=fun i=>(hu.1 i).2
 have:=hD.2
 have:=(Good.one (K:=K) (L:=R)).2
 obtain⟨p,rfl⟩:=list_at he
 have h:∀x∈(1:Submodule K R),g*x∈D:=by
  intro x hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  rw[mul_comm,←Algebra.smul_def]
  exact D.smul_mem _ hg'
 have ha:=gap_up U hi hg h p
 apply ha.mp
 intro d hd
 simp only[steps_sub,moves_steps] at hd
 simp only[sheet,mul_one] at hd
 omega
theorem symbol_split(hl:ProperList l)(hd:dim I≤l.length)(g:R):
  symbol (I⊔Ideal.span {g}) l+symbol (I.colon {g}) l≤ symbol I l:=by
 let D:=restrictTotalDegree σ K g.totalDegree
 have hg:g∈D:=by simp[D,mem_restrictTotalDegree]
 have hD:Good D:=⟨by simp[D,mem_restrictTotalDegree],by unfold D;infer_instance⟩
 have hv:=canon_valid hl
 have he:∀A∈l, ∃i,canon l i=A:=fun _ h=>canon_mem h
 let J:=I⊔Ideal.span {g}
 have hj:I≤J:=le_sup_left
 have h₀:=gap_moves hv he hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
 have h₁:=eval_symbol hv he hd hD
 have h₂:=eval_symbol hv he ((dim_anti hj).trans hd) hD
 have h₃:=symbol_fixed hv he ((dim_anti (Ideal.le_colon:I≤I.colon {g})).trans hd)
 obtain⟨d,ha,hb,hc,he'⟩:=(h₀.both (h₁.both (h₂.both h₃))).use
 rw[hc,he',hb] at ha
 exact ha
theorem symbol_cut(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hp:I.IsPrime)(hn:g∉I)(hg:g∈D):
  symbol (I⊔Ideal.span {g}) l≤ symbol I (D::l):=by
 have hv:=canon_valid (hl.cons hD)
 have he:∀A∈D::l, ∃i,canon (D::l) i=A:=fun _ h=>canon_mem h
 have hf:∀A∈l, ∃i,canon (D::l) i=A:=fun A h=>he A (by simp[h])
 let J:=I⊔Ideal.span {g}
 have hj:I≤J:=le_sup_left
 have h₀:=gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
 have hh:dim J≤l.length:=(dim_cut hp hn).trans (by omega)
 have h₁:=eval_symbol hv hf hh hD
 have h₂:=symbol_fixed hv he (I:=I) hd
 obtain⟨d,ha,hb,hc⟩:=(h₀.both (h₁.both h₂)).use
 have hk:I.colon {g}=I:=le_antisymm (fun x hx=>
  (hp.mem_or_mem (Submodule.mem_colon_singleton.mp hx:x*g∈I)).resolve_right hn) Ideal.le_colon
 rw[hk,hb] at ha
 rw[moves_cons] at hc
 rw[←hc]
 exact le_sub_iff_add_le.mpr ha
end

/- AtlasJoint71 -/
section
variable[Infinite K]
structure Joint(I:Ideal R) (n:ℕ) (S:List (Ideal R)):Prop where
 has:∀J∈S,J.IsPrime∧I≤J∧dim J=n
 full:∀J:Ideal R,J.IsPrime→I≤J→dim J=n→J∈S
 global:(S.map (fun J=>cost J n)).sum≤cost I n
 germs:∀T:JetTest σ K,T.mass n I≤(S.map (T.mass n)).sum
 budget:∀l:List (Submodule K R),ProperList l→l.length=n →
  (S.map (fun J=>symbol J l)).sum≤ symbol I l
theorem weighted_cycle(I:Ideal R)(hn:dim I≤n):
  ∃S:List (Ideal R),Joint I n S:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  by_cases ht:I= ⊤
  · refine⟨[],?_,?_,?_,?_,?_⟩
    · simp
    · intro J hj hh
      exact(hj.ne_top (top_unique (ht ▸ hh))).elim
    · simpa using cost_nonneg I n hn
    · intro T
      have h:¬ I≤T.center:=fun he=>T.prime.ne_top (top_unique (ht ▸ he))
      simp[T.away h]
    · intro l hl he
      simpa using symbol_lower hl (I:=I) (by omega)
  rcases hn.lt_or_eq with hl|he
  · refine⟨[],?_,?_,?_,?_,?_⟩
    · simp
    · intro J hj hh hJ
      exact((lt_of_le_of_lt (dim_anti hh) hl).ne hJ).elim
    · simp[cost_drop hl]
    · intro T
      simp[T.below hl]
    · intro l hh he
      simp[symbol_drop hh (show dim I<l.length by omega)]
  by_cases hp:I.IsPrime
  · refine⟨[I],?_,?_,?_,?_,?_⟩
    · simp[hp,he]
    · intro J hj hh hJ
      simp[prime_eq_of_dim hp hj.ne_top hh (by omega)]
    · simp
    · simp
    · simp
  obtain⟨g,hg,hf⟩:=split_ideal ht hp
  obtain⟨S,hS⟩:=ih _ hg ((dim_anti hg.le).trans he.le)
  obtain⟨U,hU⟩:=ih _ hf ((dim_anti hf.le).trans he.le)
  refine⟨S++U,?_,?_,?_,?_,?_⟩
  · intro J hJ
    rcases List.mem_append.mp hJ with h|h
    · obtain⟨a,b,c⟩:=hS.has _ h
      exact⟨a,hg.le.trans b,c⟩
    · obtain⟨a,b,c⟩:=hU.has _ h
      exact⟨a,hf.le.trans b,c⟩
  · intro J hj hh hJ
    apply List.mem_append.mpr
    exact(split_prime hh hj g).imp (fun h=>hS.full J hj h hJ) (fun h=>hU.full J hj h hJ)
  · rw[List.map_append,List.sum_append]
    exact(add_le_add hS.global hU.global).trans (cost_decompose g he.le)
  · intro T
    rw[List.map_append,List.sum_append]
    exact(T.split_mass g he.le).trans (add_le_add (hS.germs T) (hU.germs T))
  · intro l hl hn
    rw[List.map_append,List.sum_append]
    exact(add_le_add (hS.budget l hl hn) (hU.budget l hl hn)).trans
     (symbol_split hl (by omega) g)
def mixed(P:Ideal R)(l:List (Submodule K R)):ℚ:=symbol P l
def deg(P:Ideal R)(D:Submodule K R):ℚ:=mixed P (List.replicate (dim P) D)
theorem mixed_list(S:List (Ideal R))(l:List (Submodule K R)):
  (S.map (fun J=>mixed J l)).sum=((S.map (fun J=>symbol J l)).sum:ℤ):=by
 induction S with
 | nil=>simp
 | cons I S ih=>rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Int.cast_add];rfl
structure Divisor(I:Ideal R) (g:R) (n:ℕ) (S:List (Ideal R)):Prop where
 has:∀J∈S,J.IsPrime∧I≤J∧g∈J∧dim J=n
 full:∀J:Ideal R,J.IsPrime→I≤J→ g∈J→dim J=n→J∈S
 globals:∀(l:List (Submodule K R)) (D:Submodule K R),ProperList l→l.length=n →
  Good D→ g∈D→(S.map (fun J=>mixed J l)).sum≤ mixed I (D::l)
 germs:∀(T:JetTest σ K) (t:ℕ),T.order g t →
  t*T.mass (n+1) I≤(S.map (T.mass n)).sum
theorem proper_cut{g:MvPolynomial σ K}(hi:I.IsPrime)(hg:g∉I)(hd:dim I=n+1):
  ∃S,Divisor I g n S:=by
 have ht:=dim_cut hi hg
 rw[hd,Nat.add_sub_cancel] at ht
 obtain⟨S,hS⟩:=weighted_cycle _ ht
 refine⟨S,?_,?_,?_,?_⟩
 · intro J hJ
   obtain⟨hp,hle,he⟩:=hS.has J hJ
   exact⟨hp,le_trans le_sup_left hle,hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)),he⟩
 · intro J hp hle hmem he
   exact hS.full J hp (sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))) he
 · intro l D hl hn hD hmem
   rw[mixed_list,mixed]
   exact_mod_cast (hS.budget l hl hn).trans (symbol_cut hl (by omega) hD hi hg hmem)
 · intro T t ho
   exact(T.cut_mass ho hd.le ht).trans (hS.germs T)
end

/- AtlasPrices71 -/
section
omit [Finite σ] in
theorem ProperList.replicate(hD:Good D)(n:ℕ):ProperList (List.replicate n D):=by
 intro E hE
 exact(List.mem_replicate.mp hE).2.symm ▸ hD
omit [Finite σ] in
theorem ProperList.tail(h:ProperList (D::l)):ProperList l:=
 fun _ ha=>h _ (List.mem_cons_of_mem _ ha)
variable[Infinite K]
theorem mixed_nonneg(hl:ProperList l)(hd:dim I≤l.length):0≤ mixed I l:=by
 unfold mixed
 exact_mod_cast symbol_lower hl hd
theorem mixed_drop(hl:ProperList l)(hd:dim I<l.length):mixed I l=0:=by
 simp[mixed,symbol_drop hl hd]
theorem mixed_perm(hl:ProperList l)(hd:dim I≤l.length)(h:l.Perm r):
  mixed I l=mixed I r:=by rw[mixed,mixed,symbol_perm hl hd h]
theorem mixed_mono(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hE:Good E)(hle:D≤E):
  mixed I (D::l)≤ mixed I (E::l):=by
 simp only[mixed]
 exact_mod_cast symbol_mono hl hd hD hE hle
theorem mixed_mul(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hE:Good E):
  mixed I ((D*E)::l)=mixed I (D::l)+mixed I (E::l):=by
 simp only[mixed]
 exact_mod_cast symbol_mul hl hd hD hE
theorem mixed_pow(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(b:ℕ):
  mixed I ((D^b)::l)=(b:ℚ)*mixed I (D::l):=by
 simp only[mixed]
 exact_mod_cast symbol_pow hl hd hD b
theorem deg_nonneg(hD:Good D)(I:Ideal R):0≤deg I D:=
 mixed_nonneg (ProperList.replicate hD _) (by simp)
theorem mixed_expand(hl:ProperList l)(hd:dim I≤n+l.length)
  (hD:Good D)(b:ℕ):
  mixed I (List.replicate n (D^b) ++ l)=(b:ℚ)^n*mixed I (List.replicate n D ++ l):=by
 induction n generalizing l with
 | zero=>simp
 | succ n ih=>
  have hh:ProperList (List.replicate n (D^b) ++ l):=by
   intro «X» h
   exact (List.mem_append.mp h).elim (ProperList.replicate (hD.pow b) n «X») (hl «X»)
  simp only[List.replicate_succ,List.cons_append]
  rw[mixed_pow hh (by simp only[List.length_append,List.length_replicate];omega) hD]
  rw[mixed_perm (hh.cons hD) (by simp;omega) List.perm_middle.symm,
   ih (hl.cons hD) (by simp;omega),pow_succ',mul_assoc]
  have h':ProperList (List.replicate n D ++ D::l):=by
   intro «X» hx
   exact (List.mem_append.mp hx).elim (ProperList.replicate hD n «X») ((hl.cons hD) «X»)
  rw[mixed_perm h' (by simp;omega) List.perm_middle]
theorem deg_pow(hD:Good D)(I:Ideal R)(b:ℕ):
  deg I (D^b)=(b:ℚ)^dim I*deg I D:=by
 simpa only[List.append_nil,deg] using mixed_expand (l:=[]) (n:=dim I) (I:=I)
  (by simp[ProperList]) (by simp) hD b
end
end Atlas71.Multi
end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasHorner71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
section
open Polynomial Finset
variable{K L:Type*} [Field K][Field L][Algebra K L]
def RegularFrom(A B:Submodule K L)(g:L)(i j:ℕ):Prop:=
 ∀t≥j, ∀x∈cell A B (i,t+1),g*x∈cell A B (i,t+1)→x∈cell A B (i,t)
variable{A B:Submodule K L}{i j:ℕ}{x g:L}
theorem cell_step(hx:x∈cell A B (i,j))(hg:g∈B):
  g*x∈cell A B (i,j+1):=by
 have h:g∈cell A B (0,1):=by simpa[cell] using hg
 simpa[Nat.add_comm] using cell_mul h hx
theorem cell_up(h:(1:L)∈B)(i:ℕ):
  Monotone fun j=>cell A B (i,j):=by
 apply monotone_nat_of_le_succ
 intro j x hx
 simpa only[one_mul] using cell_step hx h
theorem RegularFrom.down(r:RegularFrom A B g i j)(h:(1:L)∈B)
  (hx:∃k,x∈cell A B (i,k))(hp:g*x∈cell A B (i,j+1)):
  x∈cell A B (i,j):=by
 obtain⟨k,hk⟩:=hx
 induction k with
 | zero=>exact cell_up h i (Nat.zero_le _) hk
 | succ k ih=>
  by_cases hj:j≤k
  · exact ih (r k hj x hk (cell_up h i (Nat.succ_le_succ hj) hp))
  · exact cell_up h i (show k+1≤j by omega) hk
def polySum(g:L)(f:ℕ→ L)(n:ℕ):L:= ∑a∈range (n+1),g^a*f a
theorem polySum_succ(g:L)(f:ℕ→ L)(n:ℕ):
  polySum g f (n+1)=f 0+g*polySum g (fun a=>f (a+1)) n:=by
 rw[polySum,polySum,sum_range_succ',Finset.mul_sum]
 simp only[pow_zero,one_mul,pow_succ',mul_assoc,add_comm]
theorem sum_cell(h:(1:L)∈B)(hg:g∈B)
  {f:ℕ→ L}(hf:∀a,f a∈cell A B (i,j))(n:ℕ):
  polySum g f n∈cell A B (i,j+n):=by
 induction n generalizing f with
 | zero=>simpa[polySum] using hf 0
 | succ n ih=>
  rw[polySum_succ, ←Nat.add_assoc]
  apply Submodule.add_mem
  · exact cell_up h i (by omega) (hf 0)
  · exact cell_step (ih (fun a=>hf (a+1))) hg
theorem RegularFrom.last(r:RegularFrom A B g i j)
  (h:(1:L)∈B)(hg:g∈B)
  {f:ℕ→ L}(hf:∀a,f a∈cell A B (i,j+1))
  (n:ℕ)(hs:polySum g f n∈cell A B (i,j)):
  f n∈cell A B (i,j):=by
 induction n generalizing f with
 | zero=>simpa[polySum] using hs
 | succ n ih=>
  refine ih (fun a=>hf (a+1)) (r.down h ⟨_,sum_cell h hg (fun a=>hf (a+1)) n⟩ ?_)
  rw[polySum_succ] at hs
  simpa only[add_sub_cancel_left] using (cell A B (i,j+1)).sub_mem
   (cell_up h i (Nat.le_succ j) hs) (hf 0)
end
section
open Polynomial Finset Module
open scoped IntermediateField.algebraAdjoinAdjoin

/- AtlasFree71 -/
section
variable{K L ι:Type*} [Field K][Field L][Algebra K L]
variable{A B W:Submodule K L}{i j:ℕ}{g:L}
theorem expand_sum(s:Finset ι)(p:ι→K[X])(v:ι→ L)(n:ℕ)
  (h:∀u∈s,(p u).natDegree≤n):
  ∑u∈s,aeval g (p u)*v u =
   polySum g (fun a=> ∑u∈s,(p u).coeff a•v u) n:=by
 unfold polySum
 simp only[Finset.mul_sum]
 rw[Finset.sum_comm (s:=range (n+1))]
 apply Finset.sum_congr rfl
 intro u hu
 rw[aeval_eq_sum_range' (show(p u).natDegree<n+1 by specialize h u hu;omega),
  Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro k _
 rw[smul_mul_assoc,mul_smul_comm]
theorem RegularFrom.independent(r:RegularFrom A B g i j)
  (h:(1:L)∈B)(hg:g∈B)
  (hs:W≤cell A B (i,j+1))(hd:Disjoint (cell A B (i,j)) W)
  {v:ι→ L}(hv:∀u,v u∈W)(hl:LinearIndependent K v):
  LinearIndependent (IntermediateField.adjoin K {g}) v:=by
 classical
 apply LinearIndependent.localization _ (nonZeroDivisors (Algebra.adjoin K {g}))
 rw[linearIndependent_iff']
 intro s f sum0 u hu
 have rep (a:ι):∃p:K[X],aeval g p=(f a:L):=by
  change (f a:L)∈(aeval (R:=K) g).range
  rw[←Algebra.adjoin_singleton_eq_range_aeval]
  exact(f a).property
 choose p hp using rep
 by_contra he
 let t:=s.filter fun a=>p a≠0
 have hmem:u∈t:=by
  refine mem_filter.mpr ⟨hu,fun h0=>he (Subtype.ext ?_)⟩
  rw[←hp,h0,map_zero]
  rfl
 obtain⟨w,hw,maxw⟩:=t.exists_max_image (fun a=>(p a).natDegree) ⟨u,hmem⟩
 let n:=(p w).natDegree
 have hle (a) (ha:a∈s):(p a).natDegree≤n:=by
  by_cases hz:p a=0
  · simp[hz]
  exact maxw a (mem_filter.mpr ⟨ha,hz⟩)
 let c:=fun a=> ∑k∈s,(p k).coeff a•v k
 have hc (a):c a∈W:=W.sum_mem fun k _=>W.smul_mem _ (hv k)
 have eq:polySum g c n=0:=by
  unfold c
  rw[←expand_sum _ _ _ _ hle]
  simp only[hp]
  exact sum0
 have h0:c n∈cell A B (i,j):=r.last h hg (fun a=>hs (hc a)) n
  (by rw[eq];exact Submodule.zero_mem _)
 have hz:c n=0:=(Submodule.disjoint_def.mp hd) _ h0 (hc n)
 have hw0:=linearIndependent_iff'.mp hl s (fun k=>(p k).coeff n) hz w (mem_filter.mp hw).1
 exact(mem_filter.mp hw).2 (leadingCoeff_eq_zero.mp hw0)
theorem trans_powers(h:Transcendental K g):
  LinearIndependent K (fun n:ℕ=>g^n):=by
 let ev:Polynomial K →ₗ[K] L:=(aeval g).toLinearMap
 have inj:Function.Injective ev:=transcendental_iff_injective.mp h
 have hl:=(basisMonomials K).linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr inj)
 simpa[Function.comp_def,monomial_one_right_eq_X_pow,ev] using hl
theorem stable_quotient{V D:Submodule K L} [Module.Finite K V]
  (h:Transcendental K g)(hs:∀x∈D,g*x∈D)
  (hv:∀x∈V,g*x∈V⊔D)
  (hd:∀a∈IntermediateField.adjoin K {g}, ∀x∈D,a*x∈D):
  V≤D:=by
 classical
 intro x hx
 by_contra hn
 have rep (n:ℕ):∃y∈V,g^n*x-y∈D:=by
  induction n with
  | zero=>exact⟨x,hx,by simp⟩
  | succ n ih=>
   obtain⟨y,hy,he⟩:=ih
   obtain⟨z,hz,d,hd',eq⟩:=Submodule.mem_sup.mp (hv y hy)
   refine⟨z,hz,?_⟩
   have ht:=D.add_mem (hs _ he) hd'
   rwa[mul_sub,←eq, ←mul_assoc, ←pow_succ',sub_add_eq_sub_sub,
    sub_add_cancel] at ht
 choose y hy hr using rep
 have hl:LinearIndependent K y:=by
  rw[linearIndependent_iff']
  intro s c h0 u hu
  let a:= ∑n∈s,c n•g^n
  have ha:a∈IntermediateField.adjoin K {g}:=by
   apply IntermediateField.sum_mem
   intro n _
   rw[Algebra.smul_def]
   exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
    (pow_mem (show g∈IntermediateField.adjoin K {g} from IntermediateField.subset_adjoin K _ (Set.mem_singleton g)) n)
  have hm: ∑n∈s,c n•(g^n*x-y n)∈D:=
   D.sum_mem fun n _=>D.smul_mem _ (hr n)
  simp only[smul_sub,sum_sub_distrib,h0,sub_zero,←smul_mul_assoc,←sum_mul] at hm
  have hz:a=0:=by
   by_contra ha0
   have h':=hd _ (IntermediateField.inv_mem _ ha) (a*x) hm
   rw[←mul_assoc,inv_mul_cancel₀ ha0,one_mul] at h'
   exact hn h'
  exact linearIndependent_iff'.mp (trans_powers h) s c hz _ hu
 exact Infinite.not_finite (hl.codRestrict V hy).finite
theorem difference{g:L}(r:RegularFrom A B g i j)
  (ht:Transcendental K g)(h:(1:L)∈B)(hg:g∈B)
  [Module.Finite K (cell A B (i,j))][Module.Finite K (cell A B (i,j+1))]:
  finrank (IntermediateField.adjoin K {g})
    (Submodule.span (IntermediateField.adjoin K {g}) (cell A B (i,j+1):Set L)) +
   finrank K (cell A B (i,j))=finrank K (cell A B (i,j+1)):=by
 let E:=IntermediateField.adjoin K {g}
 let V:=cell A B (i,j)
 let T:=cell A B (i,j+1)
 have sub:V≤T:=cell_up h i (Nat.le_succ j)
 obtain⟨C,dis,eq⟩:=IsModularLattice.exists_disjoint_and_sup_eq sub
 have sub':C≤T:=le_sup_right.trans eq.le
 let D:=Submodule.span E (C:Set L)
 have hc:C≤D.restrictScalars K:=fun _ hx=>Submodule.subset_span hx
 have hd:∀a∈E, ∀x∈D.restrictScalars K,a*x∈D.restrictScalars K:=
  fun a ha _ hx=>D.smul_mem (⟨a,ha⟩:E) hx
 have hv:V≤D.restrictScalars K:=by
  apply stable_quotient ht (hd g (IntermediateField.subset_adjoin _ _ (by simp))) _ hd
  intro x hx
  have h':g*x∈V⊔C:=eq.symm ▸ cell_step hx hg
  exact(sup_le_sup_left hc V) h'
 have eqD:Submodule.span E (T:Set L)=D:=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact show T≤D.restrictScalars K from eq.ge.trans (sup_le hv hc)
  · exact Submodule.span_mono sub'
 have dim:finrank E D=finrank K C:=by
  apply Submodule.finrank_span_eq_finrank_of_linearIndepOn
  intro s hs hl
  exact r.independent h hg sub' dis (fun a:s=>hs a.property) hl
 have:Module.Finite K C:=Submodule.finiteDimensional_of_le sub'
 have hj:=Submodule.finrank_sup_add_finrank_inf_eq V C
 rw[eq,dis.eq_bot,finrank_bot] at hj
 change finrank E (Submodule.span E (T:Set L))+finrank K V=finrank K T
 rw[eqD,dim]
 omega
end

/- AtlasPivot71 -/
section
attribute [local instance] Polynomial.algebra
variable{K L ι:Type*} [Field K][Field L][Algebra K L]
variable{g:L}
theorem polynomial_smul(p:K[X])(f:L[X]):
  p•f=p.map (algebraMap K L)*f:=rfl
theorem independent_C{v:ι→ L}(hl:LinearIndependent K v):
  LinearIndependent K[X] (fun i=>C (v i)):=by
 rw[linearIndependent_iff']
 intro s p h i hi
 ext n
 have hc:=congrArg (fun f:L[X]=>f.coeff n) h
 simp only[finsetSum_coeff,polynomial_smul,coeff_mul_C,coeff_map,coeff_zero,
  ←Algebra.smul_def] at hc
 rw[coeff_zero]
 exact linearIndependent_iff'.mp hl s (fun i=>(p i).coeff n) hc i hi
theorem dependent_eval{f:ι→ L[X]}{T:Set ι}
  (hd:¬LinearIndepOn (IntermediateField.adjoin K {g}) (fun i=>(f i).eval g) T):
  ∃(s:Finset ι) (p:ι→K[X]) (u:ι),u∈s∧u∈T∧p u≠0 ∧
   (∑i∈s,p i•f i).eval g=0:=by
 classical
 have hn:¬LinearIndepOn (Algebra.adjoin K {g}) (fun i=>(f i).eval g) T:=
  fun h=>hd (LinearIndependent.localization _ (nonZeroDivisors (Algebra.adjoin K {g})) h)
 rw[linearIndepOn_iff'] at hn
 push Not at hn
 obtain⟨s,c,hs,h0,u,hu,hn⟩:=hn
 have rep (a:ι):∃p:K[X],aeval g p=(c a:L):=by
  change (c a:L)∈(aeval (R:=K) g).range
  rw[←Algebra.adjoin_singleton_eq_range_aeval]
  exact(c a).property
 choose p hp using rep
 refine⟨s,p,u,hu,hs hu,fun h=>hn (Subtype.ext ?_),?_⟩
 · rw[←hp,h,map_zero];rfl
 · simp only[eval_finsetSum,polynomial_smul,eval_mul,eval_map_algebraMap,hp]
   exact h0
theorem update_independent{R M:Type*} [CommRing R][IsDomain R][AddCommGroup M]
  [Module R M][DecidableEq ι]{f:ι→M}(hl:LinearIndependent R f)
  (s:Finset ι)(p:ι→R)(u:ι)(hu:u∈s)(hp:p u≠0):
  LinearIndependent R (Function.update f u (∑i∈s,p i•f i)):=by
 classical
 let l:ι →₀ R:=Finsupp.onFinset s (fun i=>if i∈s then p i else 0)
  (by intro i hi;by_contra h;simp[h] at hi)
 refine hl.update u _ ⟨1,one_mem _,l,?_,?_⟩
 · simpa[l,mem_nonZeroDivisors_iff,hu] using hp
 · have hs:l∈Finsupp.supported R R (s:Set ι):=by
    intro i hi
    by_contra hn
    have:=Finsupp.mem_support_iff.mp hi
    simp[l,show i∉s from hn] at this
   rw[one_smul,Finsupp.linearCombination_apply_of_mem_supported _ hs]
   apply Finset.sum_congr rfl
   intro i hi
   simp[l,hi]
def live[Fintype ι](g:L)(f:ι→ L[X]):Finset ι:=by
 classical
 exact univ.filter fun i=>(f i).eval g≠0
theorem mem_live[Fintype ι](g:L)(f:ι→ L[X])(i:ι):
  i∈live g f↔(f i).eval g≠0:=by
 classical
 simp[live]
theorem reduce[Fintype ι](g:L)(W:Submodule K[X] L[X])
  {f:ι→ L[X]}(hf:∀i,f i∈W)(hl:LinearIndependent K[X] f):
  ∃p:ι→ L[X],(∀i,p i∈W)∧LinearIndependent K[X] p ∧
   LinearIndepOn (IntermediateField.adjoin K {g}) (fun i=>(p i).eval g)
    (live g p:Set ι):=by
 classical
 let P:=fun n:ℕ=> ∃p:ι→ L[X],(∀i,p i∈W)∧LinearIndependent K[X] p ∧
   (live g p).card=n
 have ex:∃n,P n:=⟨_,f,hf,hl,rfl⟩
 obtain⟨p,hp,ind,hc⟩:=Nat.find_spec ex
 refine⟨p,hp,ind,?_⟩
 by_contra hn
 obtain⟨s,c,u,hu,hu',hn,h0⟩:=dependent_eval hn
 let q:=Function.update p u (∑i∈s,c i•p i)
 have hq:∀i,q i∈W:=by
  intro i
  by_cases he:i=u
  · subst i
    rw[show q u=_ from Function.update_self _ _ _]
    exact W.sum_mem fun i _=>W.smul_mem _ (hp i)
  · simpa[q,he] using hp i
 have hi:LinearIndependent K[X] q:=update_independent ind s c u hu hn
 have ss:live g q⊂live g p:=by
  have hnu:u∉live g q:=by simp[mem_live,q,h0]
  refine⟨?_,fun h=>hnu (h hu')⟩
  intro i hi
  have he:i≠u:=by rintro rfl;contradiction
  simpa[mem_live,q,he] using hi
 have small:=Finset.card_lt_card ss
 rw[hc] at small
 exact Nat.find_min ex small ⟨q,hq,hi,rfl⟩
end
end
end Atlas71
end
namespace Atlas71

/- AtlasSpan71 -/
section
open Module Submodule
variable{K L:Type*} [Field K][Field L][Algebra K L]
theorem scale_rank(W:Submodule K L){c:L}(hc:c≠0):
  finrank K (W.map (LinearMap.mulLeft K c))=finrank K W:=by
 have hi:Function.Injective (LinearMap.mulLeft K c):=fun _ _ h=>mul_left_cancel₀ hc h
 exact(Submodule.equivMapOfInjective _ hi _).symm.finrank_eq
def ConstantBound(K L:Type*)[Field K][Field L][Algebra K L](e:ℕ):Prop:=
 ∀(T:Submodule K L),Module.Finite K T →
  (∀x∈T,IsIntegral K x)→finrank K T≤e
theorem product_bound{e:ℕ}(hc:ConstantBound K L e)
  (U V «Z» : Submodule K L) [Module.Finite K U] [Module.Finite K V] [Module.Finite K «Z»]
  (hu : U ≠ ⊥) (hv : V ≠ ⊥) (prod : ∀ x ∈ U, ∀ y ∈ V, x*y ∈ «Z») :
  finrank K U + finrank K V ≤ finrank K «Z» + e := by
 classical
 obtain⟨v,hvV,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 by_cases st:∀x∈U, ∀y∈V,(v⁻¹*y)*x∈U
 · have bound:finrank K V≤e:=by
    rw[←scale_rank V (inv_ne_zero hv0)]
    apply hc _ (by infer_instance)
    rintro _ ⟨y,hy,rfl⟩
    exact isIntegral_of_smul_mem_submodule U hu
     (Module.Finite.iff_fg.mp inferInstance) _ (fun x hx=>st x hx y hy)
   have sub : U.map (LinearMap.mulLeft K v) ≤ «Z» := by
    rintro _ ⟨x,hx,rfl⟩
    change v*x ∈ «Z»
    rw[mul_comm]
    exact prod x hx v hvV
   have le:=Submodule.finrank_mono sub
   rw[scale_rank U hv0] at le
   exact Nat.add_le_add le bound
 push Not at st
 obtain⟨x,hx,y,hy,hn⟩:=st
 have hx0:x≠0:=by
  rintro rfl
  exact hn (by simp)
 let c:=x*v⁻¹
 have hc0:c≠0:=mul_ne_zero hx0 (inv_ne_zero hv0)
 let W:=V.map (LinearMap.mulLeft K c)
 have hw:x∈W:=⟨v,hvV,by
  change x*v⁻¹*v=x
  rw[mul_assoc,inv_mul_cancel₀ hv0,mul_one]⟩
 have strict:U⊓W<W:=by
  refine lt_iff_le_not_ge.mpr ⟨inf_le_right, ?_⟩
  intro h
  have hm:c*y∈W:=⟨y,hy,rfl⟩
  apply hn
  rw[mul_comm _ x, ←mul_assoc]
  exact(h hm).1
 have hu':U⊔W≠ ⊥ := by
  intro h
  exact hu (le_antisymm (le_sup_left.trans h.le) bot_le)
 have hv':U⊓W≠ ⊥ := by
  intro h
  have hmem:x∈U⊓W:=⟨hx,hw⟩
  rw[h] at hmem
  exact hx0 hmem
 have prod' : ∀ u ∈ U ⊔ W, ∀ z ∈ U ⊓ W, u*z ∈ «Z».map (LinearMap.mulLeft K c) := by
  rintro u hu z hz
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hu
  obtain⟨d,hd,hdb⟩:=hb
  obtain⟨f,hf,hfz⟩:=hz.2
  change c*d=b at hdb
  change c*f=z at hfz
  refine ⟨a*f+z*d,«Z».add_mem (prod a ha f hf) (prod z hz.1 d hd),?_⟩
  change c*(a*f+z*d)=(a+b)*z
  rw[←hdb, ←hfz]
  ring
 have ih := product_bound hc (U ⊔ W) (U ⊓ W) («Z».map (LinearMap.mulLeft K c)) hu' hv' prod'
 rw [Submodule.finrank_sup_add_finrank_inf_eq, scale_rank «Z» hc0] at ih
 change finrank K U+finrank K (V.map (LinearMap.mulLeft K c))≤_ at ih
 rwa[scale_rank V hc0] at ih
termination_by finrank K V
decreasing_by
 have lt:=Submodule.finrank_lt_finrank_of_lt strict
 exact lt.trans_eq (scale_rank V hc0)
end

/- AtlasConstants71 -/
section
open Module Polynomial
variable{K L:Type*} [Field K][Field L][Algebra K L]
theorem pow_independent{x:L}(hx:Transcendental K x)(m:ℕ):
  LinearIndependent (integralClosure K L) (fun i:Fin m=>x^(i:ℕ)):=by
 let S:=integralClosure K L
 let ev:Polynomial S →ₗ[S] L:=(aeval x).toLinearMap
 have inj:Function.Injective ev:=transcendental_iff_injective.mp hx.integralClosure
 have h:=(basisMonomials S).linearIndependent.map' ev (LinearMap.ker_eq_bot.mpr inj)
 have h':=h.comp (fun i:Fin m=>(i:ℕ)) Fin.val_injective
 simpa[Function.comp_def,monomial_one_right_eq_X_pow,ev,S] using h'
theorem constants_rank{x:L}(hx:Transcendental K x)
  (T «Z» : Submodule K L) [Module.Finite K T] [Module.Finite K «Z»]
  (integral:∀t∈T,IsIntegral K t)(m:ℕ)
  (hZ : ∀ i < m, ∀ t ∈ T, t*x^i ∈ «Z») :
  m * finrank K T ≤ finrank K «Z» := by
 let f:(Fin m→T) →ₗ[K] L:=
  { toFun:=fun g=> ∑i,(g i:L)*x^(i:ℕ)
    map_add':=fun _ _=>by simp[add_mul,Finset.sum_add_distrib]
    map_smul':=fun _ _=>by simp[Finset.smul_sum] }
 have sub (g : Fin m → T) : f g ∈ «Z» := by
  change (∑ i, (g i : L) * x ^ (i : ℕ)) ∈ «Z»
  exact «Z».sum_mem (fun i _ => hZ _ i.isLt _ (g i).property)
 have inj:Function.Injective f:=by
  rw[←LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  let u:Fin m→integralClosure K L:=
   fun i=>⟨(g i:L),integral _ (g i).property⟩
  have h0:=Fintype.linearIndependent_iff.mp (pow_independent hx m) u hg
  funext i
  apply Subtype.ext
  exact congrArg (fun z:integralClosure K L=>(z:L)) (h0 i)
 have h:=LinearMap.finrank_le_finrank_of_injective
  (f := f.codRestrict «Z» sub) (by
   intro g g' h
   exact inj (congrArg Subtype.val h))
 simpa[Module.finrank_pi_fintype] using h
theorem constantBound_of_growth{x:L}(hx:Transcendental K x){e:ℕ}
  (growth:∀T:Submodule K L,Module.Finite K T→ ∃b:ℕ,
   ∀ m : ℕ, ∃ «Z» : Submodule K L, Module.Finite K «Z» ∧ finrank K «Z» ≤ e*m+b ∧
    ∀ i < m, ∀ t ∈ T, t*x^i ∈ «Z») :
  ConstantBound K L e:=by
 intro T ft hi
 obtain⟨b,H⟩:=growth T ft
 obtain ⟨«Z»,fz,hz,pr⟩ := H (b+1)
 have h := (constants_rank hx T «Z» hi _ pr).trans hz
 by_contra! hh
 nlinarith [Nat.mul_le_mul_left (b+1) hh]
end

/- AtlasSurface71 -/
section
open Module Finset
theorem drop_square(u t y d:ℕ)(h:d≤u-y):
  2*t*d+(u+t-(y+t))^2≤(u+t-y)^2:=by
 rw[Nat.add_sub_add_right]
 by_cases hy:y≤u
 · rw[show u+t-y=u-y+t by omega]
   nlinarith [Nat.mul_le_mul_left (2*t) h]
 · rw[Nat.sub_eq_zero_of_le (by omega)] at h ⊢
   simp[show d=0 by omega]
theorem layer_square(u t n:ℕ)(f:ℕ→ℕ)
  (h:∀i<n,f i≤u-i*t):
  2*t*(∑i∈range n,f i)+(u+t-n*t)^2≤(u+t)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  specialize ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))
  have hp:=drop_square u t (n*t) (f n) (h _ (Nat.lt_succ_self n))
  rw[sum_range_succ,mul_add,Nat.succ_mul n]
  omega
theorem leading_compare(r s t b c k:ℕ)
  (h:∀m≥k,r*m^2*t≤(m*s+b)^2+t*c*(m+1)):r*t≤ s^2:=by
 let u:=2*s*b+t*c
 let v:=b^2+t*c
 let m:=k+u+v+1
 have hm:k≤ m:=by unfold m;omega
 have ht:u*m+v< m^2:=by
  have hm1:1≤ m:=by unfold m;omega
  have h1:(u+v+1)*m≤ m*m:=Nat.mul_le_mul_right _ (by unfold m;omega)
  nlinarith [Nat.mul_le_mul_left v hm1]
 by_contra! hrt
 have h2:(s^2+1)*m^2≤(r*t)*m^2:=
  Nat.mul_le_mul_right _ hrt
 unfold u v at ht
 nlinarith [h m hm]
variable{K L:Type*} [Field K][Field L][Algebra K L]
def LayerTest(U:Submodule K L)(p q:ℕ):Prop:=
 ∃ V «Z» : Submodule K L, Module.Finite K V ∧ Module.Finite K «Z» ∧ V ≠ ⊥ ∧
  (∀ x ∈ U, ∀ y ∈ V, x*y ∈ «Z») ∧
  finrank K «Z» + q ≤ finrank K V + p
theorem layer_bound{e p q:ℕ}(hc:ConstantBound K L e)
  (U:Submodule K L)[Module.Finite K U](ht:LayerTest U p q):
  finrank K U≤p+e-q:=by
 by_cases h:U= ⊥
 · rw[h,finrank_bot];exact Nat.zero_le _
 obtain ⟨V,«Z»,hv,hz,hv',prod,delta⟩ := ht
 have h' := product_bound hc U V «Z» h hv' prod
 omega
theorem surface_index{r s t e b m₀:ℕ}(hc:ConstantBound K L e)
  (hs:∀m≥m₀, ∃(n:ℕ)(U:ℕ→ Submodule K L),
   (∀i<n,Module.Finite K (U i)) ∧
   (∀i<n,U i≠ ⊥ → LayerTest (U i) (m*s) (i*t)) ∧
   r*m^2≤2*(∑i∈range n,finrank K (U i))+b*(m+1)):
  r*t≤ s^2:=by
 apply leading_compare r s t (e+t) b m₀
 intro m hm
 obtain⟨n,U,finite,test,h⟩:=hs m hm
 have aux:∀i<n,finrank K (U i)≤ m*s+e-i*t:=by
  intro i hi
  by_cases h0:U i= ⊥
  · rw[h0,finrank_bot];exact Nat.zero_le _
  have:=finite i hi
  exact layer_bound hc _ (test i hi h0)
 have hb:=layer_square (m*s+e) t n (fun i=>finrank K (U i)) aux
 rw[Nat.add_assoc (m*s) e t] at hb
 have hm':=Nat.mul_le_mul_right t h
 nlinarith
end
end Atlas71
noncomputable section
namespace Atlas71
section
open Polynomial Finset Module
attribute [local instance] Polynomial.algebra

/- AtlasOrders71 -/
section
variable{K L ι:Type*} [Field K][Field L][Algebra K L]
def line(W:Submodule K L):Submodule K[X] L[X] where
 carrier:={p | ∀n,p.coeff n∈W}
 add_mem':=by
  intro p q hp hq n
  rw[coeff_add]
  exact W.add_mem (hp n) (hq n)
 zero_mem':=by simp
 smul_mem':=by
  intro p q hq n
  rw[polynomial_smul,coeff_mul]
  apply Submodule.sum_mem
  intro a _
  rw[coeff_map,←Algebra.smul_def]
  exact W.smul_mem _ (hq _)
def orders(W:Submodule K L)(g:L)(i:ℕ):Submodule K[X] L[X]:=
 (line W).comap (LinearMap.mulLeft K[X] ((Polynomial.X-C g)^i))
def leading(W:Submodule K L)(g:L)(i:ℕ):
  Submodule (IntermediateField.adjoin K {g}) L:=
 Submodule.span _ (eval g '' (orders W g i:Set L[X]))
variable{W:Submodule K L}{i:ℕ}{g:L}{p:L[X]}
theorem eval_leading(hp:p∈orders W g i):p.eval g∈leading W g i:=
 Submodule.subset_span ⟨p,hp,rfl⟩
theorem C_in_orders{x:L}(hx:x∈W)(g:L):C x∈orders W g 0:=by
 change (Polynomial.X-C g)^0*C x∈line W
 rw[pow_zero,one_mul]
 intro n
 rw[coeff_C]
 split<;>simp[hx]
theorem mem_orders_succ:p∈orders W g (i+1)↔(Polynomial.X-C g)*p∈orders W g i:=by
 change (Polynomial.X-C g)^(i+1)*p∈line W↔(Polynomial.X-C g)^i*((Polynomial.X-C g)*p)∈line W
 rw[pow_succ,mul_assoc]
theorem order_finite{n:ℕ}(h:∀i≥n,leading W g i= ⊥)
  (hi:n≤ i)(hp:p∈orders W g i):p=0:=by
 by_contra hn
 obtain⟨q,eq,hq⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hn g
 have hx:q∈orders W g (i+rootMultiplicity g p):=by
  change (Polynomial.X-C g)^(i+rootMultiplicity g p)*q∈line W
  rw[pow_add,mul_assoc,←eq]
  exact hp
 have he:=eval_leading hx
 rw[h _ (by omega),Submodule.mem_bot] at he
 exact hq (dvd_iff_isRoot.mpr he)
theorem order_step[Fintype ι]{f:ι→ L[X]}(hf:∀a,f a∈orders W g i)
  (hl:LinearIndependent K[X] f)
  [Module.Finite (IntermediateField.adjoin K {g}) (leading W g i)]:
  ∃(s:Finset ι) (q:s→ L[X]),
   (∀a,q a∈orders W g (i+1))∧LinearIndependent K[X] q ∧
   Fintype.card ι≤finrank (IntermediateField.adjoin K {g}) (leading W g i)+s.card:=by
 classical
 obtain⟨p,hp,hind,hres⟩:=reduce g _ hf hl
 let T:=live g p
 let s:=Tᶜ
 have hz (a:s):(Polynomial.X-C g)∣p a:=by
  apply dvd_iff_isRoot.mpr
  have h0:a.val∉live g p:=mem_compl.mp a.property
  rw[mem_live,not_not] at h0
  exact h0
 choose q hq using hz
 refine⟨s,q,?_,?_,?_⟩
 · intro a
   rw[mem_orders_succ,←hq]
   exact hp _
 · apply LinearIndependent.of_comp (LinearMap.mulLeft K[X] (Polynomial.X-C g))
   have heq:LinearMap.mulLeft K[X] (Polynomial.X-C g) ∘ q=p ∘ (fun a:s=>a.val):=by
    funext a
    exact(hq a).symm
   rw[heq]
   exact hind.comp _ Subtype.val_injective
 · have hli:=hres.linearIndependent.codRestrict (leading W g i)
    (fun a=>eval_leading (hp _))
   have hm:=hli.fintype_card_le_finrank
   change Fintype.card ↥T≤_ at hm
   rw[Fintype.card_coe] at hm
   unfold s
   rw[card_compl]
   exact(show Fintype.card ι≤T.card+(Fintype.card ι-T.card) by omega).trans (Nat.add_le_add_right hm _)
theorem sum_orders(g:L){W:Submodule K L} [Module.Finite K W](n:ℕ)
  (finite:∀i,Module.Finite (IntermediateField.adjoin K {g}) (leading W g i))
  (stop:∀i≥n,leading W g i= ⊥):
  finrank K W≤ ∑i∈range n,finrank (IntermediateField.adjoin K {g}) (leading W g i):=by
 classical
 let R:=fun j=>finrank (IntermediateField.adjoin K {g}) (leading W g j)
 have aux (k:ℕ):∀i:ℕ,i+k=n→ ∀{α:Type} [Fintype α] {f:α→ L[X]},
   (∀a,f a∈orders W g i)→ LinearIndependent K[X] f →
   (∑j∈range i,R j)+Fintype.card α≤ ∑j∈range n,R j:=by
  induction k with
  | zero=>
   intro i hi α _ f hf hl
   have empty:IsEmpty α:=⟨fun a=>hl.ne_zero a (order_finite stop (by omega) (hf a))⟩
   simp[show i=n by omega]
  | succ k ih=>
   intro i hi α _ f hf hl
   have:=finite i
   obtain⟨s,q,hq,li,le⟩:=order_step hf hl
   have step:=ih (i+1) (by omega) hq li
   rw[sum_range_succ,Fintype.card_coe] at step
   change Fintype.card α≤R i+s.card at le
   omega
 let b:=Module.finBasis K W
 have hl:LinearIndependent K (fun a=>(b a:L)):=
  b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
 have first:=aux n 0 (by simp) (fun a=>C_in_orders (b a).property g) (independent_C hl)
 simpa[R] using first
end

/- AtlasDivision71 -/
section
variable{K L:Type*} [Field K][Field L][Algebra K L]
variable{A B W:Submodule K L}{g:L}{i j:ℕ}{p:L[X]}
theorem coeff_closure(P:L→ Prop)(h0:P 0)
  (h:∀a b,a-b∈W→ P b→ P a)(hg:∀b,P b→ P (g*b))
  (hp:(Polynomial.X-C g)*p∈line W)(n:ℕ):P (p.coeff n):=by
 have step (k:ℕ):P (p.coeff (k+1))→ P (p.coeff k):=by
  intro hk
  have ht:=hp (k+1)
  rw[sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at ht
  exact h _ _ ht (hg _ hk)
 suffices ∀m k,p.natDegree<k+m→ P (p.coeff k) from this (p.natDegree+1) n (by omega)
 intro m
 induction m with
 | zero=>
  intro k hk
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  exact h0
 | succ m ih=>
  intro k hk
  exact step k (ih _ (by omega))
theorem RegularFrom.divide(r:RegularFrom A B g i j)(h:(1:L)∈B)(hg:g∈B)
  (hp:(Polynomial.X-C g)*p∈line (cell A B (i,j+1))):
  p∈line (cell A B (i,j)):=by
 have ex (n:ℕ):∃k,p.coeff n∈cell A B (i,k):=by
  refine coeff_closure (fun x=> ∃k,x∈cell A B (i,k))
   ⟨0,Submodule.zero_mem _⟩ ?_ ?_ hp n
  · rintro a b ha ⟨k,hb⟩
    refine⟨max (j+1) k,?_⟩
    rw[←sub_add_cancel a b]
    exact Submodule.add_mem _ (cell_up h i (le_max_left _ _) ha)
     (cell_up h i (le_max_right _ _) hb)
  · rintro b ⟨k,hb⟩
    exact⟨k+1,cell_step hb hg⟩
 intro n
 induction n with
 | zero=>
  apply r.down h (ex 0)
  have ht:=hp 0
  rw[sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub] at ht
  simpa only[neg_neg] using (cell A B (i,j+1)).neg_mem ht
 | succ n ih=>
  apply r.down h (ex _)
  have ht:=hp (n+1)
  rw[sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at ht
  simpa only[sub_sub_cancel] using (cell A B (i,j+1)).sub_mem
   (cell_up h i (Nat.le_succ j) ih) ht
theorem RegularFrom.divide_pow(r:RegularFrom A B g i j)(h:(1:L)∈B)(hg:g∈B)
  (n:ℕ)(hp:(Polynomial.X-C g)^n*p∈line (cell A B (i,j+n))):
  p∈line (cell A B (i,j)):=by
 induction n with
 | zero=>simpa using hp
 | succ n ih=>
  rw[pow_succ',mul_assoc,←Nat.add_assoc] at hp
  have r':RegularFrom A B g i (j+n):=
   fun t ht=>r t (by omega)
  exact ih (r'.divide h hg hp)
def «over» (E : Type*) [Field E] [Algebra E L] (V : Submodule K L) : Submodule E L :=
 Submodule.span E (V:Set L)
theorem eval_over(g:L)(hp:p∈line W):
  p.eval g ∈ «over» (IntermediateField.adjoin K {g}) W := by
 rw[eval_eq_sum_range]
 apply Submodule.sum_mem
 intro i _
 rw[mul_comm]
 have hi:g^i∈IntermediateField.adjoin K {g}:=
  pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton g)) _
 exact Submodule.smul_mem («over» (IntermediateField.adjoin K {g}) W)
  (⟨_,hi⟩:IntermediateField.adjoin K {g}) (Submodule.subset_span (hp i))
theorem leading_product(h:(1:L)∈B)(hg:g∈B)
  (m a b n:ℕ)(r:RegularFrom A B g (m+a) b):
  leading (cell A B (m,0)) g n * «over» (IntermediateField.adjoin K {g})
   (cell A B (a,b+n)) ≤ «over» (IntermediateField.adjoin K {g}) (cell A B (m+a,b)) := by
 unfold leading «over»
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨p,hp,rfl⟩,y,hy,rfl⟩
 change p.eval g*y∈_
 rw[←eval_C (x:=g) (a:=y), ←eval_mul]
 apply eval_over
 apply r.divide_pow h hg n
 rw[←mul_assoc]
 intro k
 rw[coeff_mul_C]
 change (Polynomial.X-C g)^n*p∈line (cell A B (m,0)) at hp
 have hy':y∈cell A B (a,b+n):=hy
 have hc:=cell_mul (hp k) hy'
 rwa[show((m,0):Grade)+(a,b+n)=(m+a,b+n) by simp] at hc
end
end

/- AtlasCells71 -/
section
open Module
variable{K L:Type*} [Field K][Field L][Algebra K L]
def Hilb(A B:Submodule K L)(i j:ℕ):=finrank K (cell A B (i,j))
instance finiteCell (A B:Submodule K L) [Module.Finite K A] [Module.Finite K B] (d:Grade):
  Module.Finite K (cell A B d):=Module.Finite.iff_fg.mpr
 (((Submodule.FG.of_finite (N:=A)).pow d.1).mul ((Submodule.FG.of_finite (N:=B)).pow d.2))
variable(E:Type*)[Field E][Algebra E L][Algebra K E][IsScalarTower K E L]
omit [Algebra K E] [IsScalarTower K E L] in
theorem over_mem {V : Submodule K L} {x : L} (h : x ∈ V) : x ∈ «over» E V :=
 Submodule.subset_span h
instance finiteOver (V:Submodule K L) [Module.Finite K V]:
  Module.Finite E («over» E V) := by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=V))
 unfold «over»
 rw[←eq,Submodule.span_span_of_tower]
 exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem over_mul (A B : Submodule K L) : «over» E (A*B) = «over» E A * «over» E B := by
 unfold «over»
 conv_rhs=>rw[Submodule.span_mul_span,←Submodule.span_span_of_tower K E,
  ←Submodule.span_mul_span,Submodule.span_eq,Submodule.span_eq]
theorem over_pow (A : Submodule K L) (n : ℕ) : «over» E (A^n) = «over» E A ^ n := by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero]
  unfold «over»
  rw[Submodule.one_eq_span,Submodule.span_span_of_tower,Submodule.one_eq_span]
 | succ n ih=>rw[pow_succ,pow_succ,over_mul,ih]
theorem over_cell(A B:Submodule K L)(d:Grade):
  «over» E (cell A B d) = cell («over» E A) («over» E B) d := by
 rw[cell,cell,over_mul,over_pow,over_pow]
variable{A B:Submodule K L}
theorem cell_one(ha:(1:L)∈A)(hb:(1:L)∈B)(i j:ℕ):
  (1:L)∈cell A B (i,j):=by
 simpa[cell] using Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha i) (Submodule.pow_mem_pow _ hb j)
theorem hilb_swap(A B:Submodule K L)(i j:ℕ):Hilb A B i j=Hilb B A j i:=by
 exact congrArg (fun M:Submodule K L=>finrank K M) (mul_comm (A^i) (B^j))
structure SectionAt(A B:Submodule K L) (g:L) (t:ℕ):Prop where
 mem:g∈B
 trans:Transcendental K g
 regular:∀i,RegularFrom A B g i t
theorem SectionAt.step[Module.Finite K A][Module.Finite K B]{g:L}{t:ℕ}
  (s:SectionAt A B g t)(hb:(1:L)∈B)
  (i j:ℕ)(hj:t≤j):
  Hilb («over» (IntermediateField.adjoin K {g}) A) («over» (IntermediateField.adjoin K {g}) B)
    i (j+1)+Hilb A B i j=Hilb A B i (j+1):=by
 have r:RegularFrom A B g i j:=fun k hk=>s.regular i k (hj.trans hk)
 unfold Hilb
 rw[←over_cell]
 exact difference r s.trans hb s.mem
theorem has_section[Infinite K](A B:Submodule K L)[Module.Finite K A][Module.Finite K B]
  (ht:∃x∈B,Transcendental K x){ι:Type*} [Finite ι]
  (U:ι→ Submodule K B)(hu:∀i,U i≠ ⊤):
  ∃g:B,(∀i,g∉U i)∧ ∃t,SectionAt A B g.val t:=by
 let D:=((integralClosure K L).toSubmodule).comap B.subtype
 have hn:D≠ ⊤ := by
  obtain⟨x,hx,hh⟩:=ht
  intro he
  have:(⟨x,hx⟩:B)∈D:=by simp[he]
  exact hh (IsIntegral.isAlgebraic (show IsIntegral K x from this))
 obtain⟨g,hg,t,hc⟩:=choose_section A B (Sum.elim U (fun _:Unit=>D))
  (by rintro (i|_);exact hu i;exact hn)
 exact⟨g,fun i=>hg (.inl i),t,g.property,
  fun h=>hg (.inr ()) h.isIntegral,hc⟩
end

/- AtlasIndex71 -/
section
open Module Finset
variable{K L:Type*} [Field K][Field L][Algebra K L]
def Curve(A B:Submodule K L)(s t:ℕ):Prop:=
 ∃k:ℕ, ∀a b:ℕ,k≤a→k≤b→ ∀m n:ℕ,
  Hilb A B (m+a) b+n*t=Hilb A B a (b+n)+m*s
def Quadratic(A B:Submodule K L)(r:ℕ):Prop:=
 ∃b m₀:ℕ, ∀m≥m₀,r*m^2≤2*Hilb A B m 0+b*(m+1)
variable{A B:Submodule K L} [Module.Finite K A][Module.Finite K B]
variable{g:L}{t₀:ℕ}
theorem layer_data(ha:(1:L)∈A)(hb:(1:L)∈B)
  (sec:SectionAt A B g t₀){s t:ℕ}
  (hc : Curve («over» (IntermediateField.adjoin K {g}) A)
   («over» (IntermediateField.adjoin K {g}) B) s t) (m n : ℕ) :
  Module.Finite (IntermediateField.adjoin K {g}) (leading (cell A B (m,0)) g n) ∧
  LayerTest (leading (cell A B (m,0)) g n) (m*s) (n*t):=by
 let E:=IntermediateField.adjoin K {g}
 obtain⟨k,test⟩:=hc
 let b:=k+t₀
 let V := «over» E (cell A B (k,b+n))
 let «Z» := «over» E (cell A B (m+k,b))
 let U:=leading (cell A B (m,0)) g n
 have h1:(1:L)∈V:=over_mem E (cell_one ha hb _ _)
 have hz : U * V ≤ «Z» := leading_product hb sec.mem m k b n
  (fun j hj=>sec.regular _ _ (by unfold b at hj;omega))
 have hu : U ≤ «Z» := by
  intro x hx
  simpa only[mul_one] using hz (Submodule.mul_mem_mul hx h1)
 refine ⟨Submodule.finiteDimensional_of_le hu,V,«Z»,inferInstance,inferInstance,?_,?_,?_⟩
 · intro he
   rw[he,Submodule.mem_bot] at h1
   exact one_ne_zero h1
 · exact fun _ hx _ hy=>hz (Submodule.mul_mem_mul hx hy)
 · unfold V «Z»
   rw[over_cell,over_cell]
   exact(test k b le_rfl (Nat.le_add_right _ _) m n).le
theorem affine_index(ha:(1:L)∈A)(hb:(1:L)∈B)
  (sec:SectionAt A B g t₀){r s t e:ℕ}
  (cc:ConstantBound (IntermediateField.adjoin K {g}) L e)
  (lower:Quadratic A B r)
  (curve : Curve («over» (IntermediateField.adjoin K {g}) A)
   («over» (IntermediateField.adjoin K {g}) B) s t) : r*t ≤ s^2 := by
 by_cases ht:t=0
 · simp[ht]
 obtain⟨b,k,h⟩:=lower
 apply surface_index (b:=b) (m₀:=k) cc
 intro m hm
 let D:=cell A B (m,0)
 let N:=m*s+e+1
 have data:=layer_data ha hb sec curve m
 have stop (i:ℕ) (hi:N≤ i):leading D g i= ⊥ := by
  have ft:=(data i).1
  have h1:=layer_bound cc _ (data i).2
  have h2:i≤ i*t:=by simpa using Nat.mul_le_mul_left i (show 1≤t by omega)
  have h0:finrank (IntermediateField.adjoin K {g}) (leading D g i)=0:=by
   unfold D
   unfold N at hi
   omega
  exact Submodule.finrank_eq_zero.mp h0
 have sum:=sum_orders g (W:=D) N (fun i=>(data i).1) stop
 refine⟨N,leading D g,fun i _=>(data i).1,fun i _ _=>(data i).2,?_⟩
 exact(h m hm).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ sum) _)
end

/- AtlasCover71 -/
section
open Module
variable{K L:Type*} [Field K][Field L][Algebra K L]
def Cover(A:Submodule K L):Prop:=
 ∀s:Set L,s.Finite→ ∃n:ℕ, ∃c:L,c≠0∧ ∀x∈s,c*x∈A^n
def Rk(A:Submodule K L)(m:ℕ):=finrank K (A^m:Submodule K L)
variable{A B:Submodule K L}
theorem hilb_zero_left(A B:Submodule K L)(j:ℕ):Hilb A B 0 j=Rk B j:=by
 have he:cell A B (0,j)=B^j:=by simp[cell]
 exact congrArg (fun M:Submodule K L=>finrank K M) he
theorem hilb_zero_right(A B:Submodule K L)(i:ℕ):Hilb A B i 0=Rk A i:=by
 rw[hilb_swap,hilb_zero_left]
theorem pow_inc(h:(1:L)∈A):Monotone (fun j:ℕ=>A^j):=by
 apply monotone_nat_of_le_succ
 intro j x hx
 rw[pow_succ]
 simpa using Submodule.mul_mem_mul hx h
theorem finite_pow(A:Submodule K L)[Module.Finite K A](n:ℕ):
  Module.Finite K (A^n:Submodule K L):=
 Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).pow n)
theorem rk_inc[Module.Finite K A](h:(1:L)∈A):Monotone (Rk A):=by
 intro i j hij
 have:=finite_pow A j
 exact Submodule.finrank_mono (pow_inc h hij)
theorem Cover.extend(h:Cover A)(E:Type*)[Field E][Algebra E L][Algebra K E]
  [IsScalarTower K E L] : Cover («over» E A) := by
 intro s hs
 obtain⟨n,c,hc,hh⟩:=h s hs
 refine⟨n,c,hc,fun x hx=> ?_⟩
 rw[←over_pow]
 exact over_mem _ (hh x hx)
theorem Cover.clear(h:Cover A)(B:Submodule K L)[Module.Finite K B]:
  ∃n:ℕ, ∃c:L,c≠0∧ ∀x∈B,c*x∈A^n:=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=B))
 obtain⟨n,c,hc,hh⟩:=h s hs
 refine⟨n,c,hc,?_⟩
 have hle:B≤(A^n:Submodule K L).comap (LinearMap.mulLeft K c):=by
  rw[←eq]
  exact Submodule.span_le.mpr (fun x hx=>hh x hx)
 exact fun _ hx=>hle hx
theorem Cover.dominates[Module.Finite K A](ha:(1:L)∈A)(h:Cover A)
  (B:Submodule K L)[Module.Finite K B]:
  ∃n:ℕ,0<n∧ ∀m:ℕ,Rk B m≤Rk A (n*m):=by
 obtain⟨k,c,hc,hcB⟩:=h.clear B
 let n:=k+1
 refine⟨n,Nat.succ_pos _, ?_⟩
 intro m
 have le:(B^m:Submodule K L).map (LinearMap.mulLeft K (c^m))≤A^(n*m):=by
  rintro _ ⟨x,hx,rfl⟩
  change c^m*x∈A^(n*m)
  rw[pow_mul]
  refine Submodule.pow_induction_on_left' B
   (C:=fun j y _=>c^j*y∈(A^n)^j) ?_ ?_ ?_ hx
  · intro r
    simp
  · intro x y i _ _ h1 h2
    rw[mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro x h1 i y _ h2
    rw[pow_succ' c i,pow_succ' (A^n) i,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (pow_inc ha (Nat.le_succ k) (hcB x h1)) h2
 have:=finite_pow A (n*m)
 have bound:=Submodule.finrank_mono le
 rw[scale_rank _ (pow_ne_zero _ hc)] at bound
 exact bound
theorem cover_from_ratios(h:∀x:L, ∃n:ℕ, ∃c:L,c≠0∧c∈A^n∧c*x∈A^n):
  Cover A:=by
 have aux (s:Set L) (hs:s.Finite):
   ∃n:ℕ, ∃c:L,c≠0∧c∈A^n∧ ∀x∈s,c*x∈A^n:=by
  induction s,hs using Set.Finite.induction_on with
  | empty=>exact⟨0,1,one_ne_zero,by simp,by simp⟩
  | @insert a s _ _ ih=>
   obtain⟨m,b,hb,hb',hb''⟩:=h a
   obtain⟨n,c,hc,hc0,hc'⟩:=ih
   refine⟨m+n,b*c,mul_ne_zero hb hc,?_,?_⟩
   · rw[pow_add]
     exact Submodule.mul_mem_mul hb' hc0
   intro x hx
   rw[pow_add]
   rcases Set.mem_insert_iff.mp hx with rfl|hh
   · rw[mul_right_comm]
     exact Submodule.mul_mem_mul hb'' hc0
   · rw[mul_assoc]
     exact Submodule.mul_mem_mul hb' (hc' _ hh)
 intro s hs
 obtain⟨n,c,hc,_,he⟩:=aux s hs
 exact⟨n,c,hc,he⟩
end
section
open Module Finset MvPolynomial

/- AtlasPivots71 -/
section
variable{σ ι K:Type*} [Field K](ord:MonomialOrder σ)
theorem distinct_leaders(f:ι→MvPolynomial σ K)(hne:∀i,f i≠0)
  (hinj:Function.Injective fun i=>ord.degree (f i)):
  LinearIndependent K f:=by
 classical
 refine linearIndependent_iff'.mpr ?_
 intro s c hz a ha
 by_contra h
 let T:=s.filter fun i=>c i≠0
 have hex:T.Nonempty:=⟨a,mem_filter.mpr ⟨ha,h⟩⟩
 obtain⟨b,hb,hmax⟩:=T.exists_max_image (fun i=>ord.toSyn (ord.degree (f i))) hex
 have h1:=congrArg (fun p:MvPolynomial σ K=>p.coeff (ord.degree (f b))) hz
 simp only[MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
  smul_eq_mul,AddMonoidAlgebra.coeff_zero] at h1
 rw[sum_eq_single_of_mem b (mem_filter.mp hb).1] at h1
 · exact mul_ne_zero (mem_filter.mp hb).2
    (ord.coeff_degree_ne_zero_iff.mpr (hne b)) h1
 intro i hi hne'
 by_cases h0:c i=0
 · simp[h0]
 have hlt:=(hmax i (mem_filter.mpr ⟨hi,h0⟩)).lt_of_ne
  (fun he=>hne' (hinj (ord.toSyn.injective he)))
 rw[ord.coeff_eq_zero_of_lt hlt,mul_zero]
def pivots(V:Submodule K (MvPolynomial σ K)):Set (σ →₀ ℕ):=
 {e | ∃f∈V,f≠0∧ord.degree f=e}
theorem pivot_card(V:Submodule K (MvPolynomial σ K))[Module.Finite K V]:
  ∃(T:Finset (σ →₀ ℕ)) (p:T→MvPolynomial σ K),
   finrank K V≤T.card∧ ∀e,p e∈V∧p e≠0∧ord.degree (p e)=e.val:=by
 classical
 let S:=pivots ord V
 choose f hf hn he using fun e:S=>show ∃p∈V,p≠0∧ord.degree p=e.val from e.property
 have li:LinearIndependent K f:=distinct_leaders ord f hn (by
  intro a b h
  simp only[he] at h
  exact Subtype.ext h)
 have hfin:Finite S:=(li.codRestrict V hf).finite
 let T:=(Set.toFinite S).toFinset
 let r:V →ₗ[K] (↥T→K):=
  { toFun:=fun p e=>p.val.coeff e.val
    map_add':=by intro p q;funext e;simp
    map_smul':=by intro c p;funext e;simp }
 have hr:Function.Injective r:=by
  rw[←LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  by_contra hn'
  have hs:ord.degree p.val∈T:=((Set.toFinite S).mem_toFinset).mpr ⟨p.val,p.property,hn',rfl⟩
  exact ord.coeff_degree_ne_zero_iff.mpr hn' (congrFun hp ⟨_,hs⟩)
 refine⟨T,fun e=>f ⟨e.val,((Set.toFinite S).mem_toFinset).mp e.property⟩,?_,?_⟩
 · simpa[finrank_pi] using LinearMap.finrank_le_finrank_of_injective hr
 · exact fun _=>⟨hf _,hn _,he _⟩
end

/- AtlasPadding71 -/
section
variable{σ K L:Type*} [Field K][Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{W:Submodule K L}
variable{c:L} [Fintype σ]
def Padded(φ:MvPolynomial σ K →ₐ[K] L)(W:Submodule K L)
  (c:L)(f:MvPolynomial σ K):Prop:=
 ∀e:σ →₀ ℕ,(∀i,e i≤1)→c*φ (f*monomial e 1)∈W
theorem Padded.pow{f:MvPolynomial σ K}(pad:Padded φ W c f)
  (q:ℕ){e:σ →₀ ℕ}(he:∀i,e i≤q):
  c^q*φ (f^q*monomial e 1)∈W^q:=by
 classical
 induction q generalizing e with
 | zero=>
  have he':e=0:=by ext i;exact Nat.eq_zero_of_le_zero (he i)
  simp[he',MvPolynomial.monomial_zero']
 | succ q ih=>
  let a:=Finsupp.equivFunOnFinite.symm (fun i=>min (e i) 1)
  let b:=Finsupp.equivFunOnFinite.symm (fun i=>e i-1)
  have ha:∀i,a i≤1:=fun _=>min_le_right _ _
  have hb:∀i,b i≤q:=by
   intro i
   change e i-1≤_
   specialize he i
   omega
  have eq:e=a+b:=by
   ext i
   change e i=min (e i) 1+(e i-1)
   omega
  have hm:(monomial e 1:MvPolynomial σ K)=monomial a 1*monomial b 1:=by
   rw[monomial_mul_monomial,one_mul,eq]
  rw[hm,pow_succ' c,pow_succ' f,pow_succ' W,mul_mul_mul_comm f (f^q),map_mul,
   mul_mul_mul_comm c (c^q)]
  exact Submodule.mul_mem_mul (pad a ha) (ih hb)
def residue{q:ℕ}(a:σ→Fin q):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun i=>(a i).val
theorem scaled_injective{q:ℕ}{u v:σ →₀ ℕ}{a b:σ→Fin q}
  (h:q•u+residue a=q•v+residue b):u=v∧a=b:=by
 have aux (i:σ):u i=v i∧(a i).val=(b i).val:=by
  have hh:=DFunLike.congr_fun h i
  change q*u i+(a i).val=q*v i+(b i).val at hh
  have hi:=(a i).isLt
  have hj:=(b i).isLt
  rcases lt_trichotomy (u i) (v i) with h'|h'|h'
  · have hm:=Nat.mul_le_mul_left q (show u i+1≤v i from h')
    rw[Nat.mul_succ] at hm
    omega
  · rw[h'] at hh;omega
  · have hm:=Nat.mul_le_mul_left q (show v i+1≤u i from h')
    rw[Nat.mul_succ] at hm
    omega
 exact⟨Finsupp.ext fun i=>(aux i).1,funext fun i=>Fin.ext (aux i).2⟩
theorem rank_padding(ord:MonomialOrder σ)(hφ:Function.Injective φ)(hc:c≠0)
  (V:Submodule K (MvPolynomial σ K))[Module.Finite K V][Module.Finite K W]
  (hp:∀f∈V,Padded φ W c f)(q:ℕ):
  finrank K V*q^Fintype.card σ≤Rk W q:=by
 classical
 obtain⟨T,p,card,lead⟩:=pivot_card ord V
 let f: ↥T×(σ→Fin q)→MvPolynomial σ K:=
  fun a=>(p a.1)^q*monomial (residue a.2) 1
 have mn (a:σ→Fin q):(monomial (residue a) 1:MvPolynomial σ K)≠0:=by
  simp
 have hn (a):f a≠0:=mul_ne_zero (pow_ne_zero _ (lead _).2.1) (mn _)
 have he (a):ord.degree (f a)=q•a.1.val+residue a.2:=by
  rw[show f a=_ from rfl,ord.degree_mul (pow_ne_zero _ (lead _).2.1) (mn _),
   ord.degree_pow,(lead _).2.2,ord.degree_monomial]
  simp
 have hi:Function.Injective fun a=>ord.degree (f a):=by
  intro a b hab
  simp only[he] at hab
  obtain⟨h1,h2⟩:=scaled_injective hab
  exact Prod.ext (Subtype.ext h1) h2
 let F:MvPolynomial σ K →ₗ[K] L:=(LinearMap.mulLeft K (c^q)).comp φ.toLinearMap
 have hinj:Function.Injective F:=fun _ _ h=>hφ (mul_left_cancel₀ (pow_ne_zero _ hc) h)
 have li:=(distinct_leaders ord f hn hi).map' F (LinearMap.ker_eq_bot.mpr hinj)
 have mem:∀a,(F ∘ f) a∈W^q:=
  fun a=>(hp _ (lead a.1).1).pow q (e:=residue a.2) (fun i=>(a.2 i).isLt.le)
 have:=finite_pow W q
 have hle:=(li.codRestrict (W^q) mem).fintype_card_le_finrank
 apply(Nat.mul_le_mul_right _ card).trans
 simpa[Fintype.card_fun,Rk] using hle
end
end

/- AtlasGrowth71 -/
section
def Upper(f:ℕ→ℕ)(d:ℕ):= ∃k C:ℕ, ∀m≥k,f m≤C*m^d
def Growth(f:ℕ→ℕ)(d:ℕ):=Upper f d∧ ∀j,d=j+1→ ¬Upper f j
variable{f g:ℕ→ℕ}{d:ℕ}
theorem Upper.rescale(h:Upper f d){a:ℕ}(ha:0<a)
  (le:∀n:ℕ,g n≤f (a*n)):Upper g d:=by
 obtain⟨k,C,h⟩:=h
 refine⟨k,C*a^d,fun m hm=> ?_⟩
 have hi:k≤a*m:=hm.trans (by simpa using Nat.mul_le_mul_right m ha)
 have h':=(le m).trans (h _ hi)
 rwa[mul_pow,←mul_assoc] at h'
theorem Upper.raise(h:Upper f 0)(d:ℕ):Upper f d:=by
 obtain⟨k,C,h⟩:=h
 refine⟨k+1,C,?_⟩
 intro m hm
 apply(h m (by omega)).trans
 exact Nat.mul_le_mul_left C (by simpa using Nat.pow_le_pow_left (show 1≤ m by omega) d)
theorem diff_bounds(hg:Monotone g)(t:ℕ)
  (hd:∀k≥t,g (k+1)+f k=f (k+1))(m:ℕ)(hm:t≤ m)(n:ℕ):
  n*g m+f m≤f (m+n)∧f (m+n)≤n*g (m+n)+f m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have h0:=hd (m+n) (by omega)
  have h1:=hg (show m≤ m+n+1 by omega)
  have h2:=Nat.mul_le_mul_left n (hg (show m+n≤ m+n+1 by omega))
  rw[←add_assoc m n 1,Nat.succ_mul,Nat.succ_mul]
  omega
theorem Growth.drop(h:Growth f (d+1))(hg:Monotone g)(t:ℕ)
  (hd:∀k≥t,g (k+1)+f k=f (k+1)):Growth g d:=by
 obtain⟨⟨k,C,hf⟩,low⟩:=h
 constructor
 · refine⟨k+t+1,C*2^(d+1),?_⟩
   intro m hm
   have le:=(diff_bounds hg t hd m (by omega) m).1
   have ub:=hf (m+m) (by omega)
   apply Nat.le_of_mul_le_mul_left _ (show 0< m by omega)
   apply(Nat.le_add_right _ _).trans (le.trans (ub.trans ?_))
   rw[←two_mul m,mul_pow,pow_succ m]
   exact le_of_eq (by ring)
 · rintro j rfl ⟨l,b,hb⟩
   apply low (j+1) rfl
   refine⟨l+t+1,b+f t,?_⟩
   intro m hm
   have hm':=(diff_bounds hg t hd t le_rfl (m-t)).2
   rw[Nat.add_sub_of_le (by omega)] at hm'
   have ub:=Nat.mul_le_mul (Nat.sub_le m t) (hb m (by omega))
   have h1:1≤ m^(j+1):=by simpa using Nat.pow_le_pow_left (show 1≤ m by omega) (j+1)
   have h2:=Nat.mul_le_mul_left (f t) h1
   rw[add_mul,pow_succ' m]
   rw[pow_succ' m] at h2
   nlinarith only[hm',ub,h2]
open Module
variable{K L:Type*} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L} [Module.Finite K A][Module.Finite K B]
theorem Growth.transport(h:Growth (Rk A) d)(ha:(1:L)∈A)(hb:(1:L)∈B)
  (ca:Cover A)(cb:Cover B):Growth (Rk B) d:=by
 obtain⟨n,hn,h1⟩:=ca.dominates ha B
 obtain⟨m,hm,h2⟩:=cb.dominates hb A
 exact⟨h.1.rescale hn h1,fun j he h'=>h.2 j he (h'.rescale hm h2)⟩
theorem Growth.section(h:Growth (Rk B) (d+1))(hb:(1:L)∈B)
  {z:L}{t:ℕ}(sec:SectionAt A B z t):
  Growth (Rk («over» (IntermediateField.adjoin K {z}) B)) d := by
 apply h.drop (rk_inc (over_mem _ hb)) t
 intro k hk
 simpa only[hilb_zero_left] using sec.step hb 0 k hk
theorem Growth.transcendent(h:Growth (Rk A) (d+1)):∃x∈A,Transcendental K x:=by
 classical
 by_contra hn
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
 have hi:∀x∈s,IsIntegral K x:=by
  intro x hx
  have h':x∈A:=eq ▸ Submodule.subset_span hx
  exact IsAlgebraic.isIntegral (by by_contra h0;exact hn ⟨x,h',h0⟩)
 let T:=Algebra.adjoin K s
 have:Module.Finite K T:=Algebra.finite_adjoin_of_finite_of_isIntegral hs hi
 have ht:A≤T.toSubmodule:=eq.ge.trans (Submodule.span_le.mpr Algebra.subset_adjoin)
 apply h.2 d rfl
 apply Upper.raise
 refine⟨0,finrank K T,?_⟩
 intro m _
 have le:A^m≤T.toSubmodule:=by
  intro x hx
  exact Submodule.pow_induction_on_left A (C:=fun x=>x∈T) (T.algebraMap_mem)
   (fun _ _=>T.add_mem) (fun _ h1 _=>T.mul_mem (ht h1)) hx
 rw[pow_zero,mul_one]
 exact Submodule.finrank_mono le
end

/- AtlasEndpoints71 -/
section
open Module
variable{K L:Type*} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L} [Module.Finite K A][Module.Finite K B]
theorem Growth.constants(h:Growth (Rk A) 1)(ha:(1:L)∈A)(ca:Cover A):
  ∃e,ConstantBound K L e:=by
 obtain⟨x,hx,tx⟩:=h.transcendent
 obtain⟨k,C,hk⟩:=h.1
 refine⟨C,constantBound_of_growth tx ?_⟩
 intro T hf
 obtain⟨n,c,hc,le⟩:=ca.clear T
 refine⟨C*(n+k),?_⟩
 intro m
 let «Z» := A^(m+(n+k))
 have : Module.Finite K «Z» := finite_pow A _
 refine ⟨«Z».map (LinearMap.mulLeft K c⁻¹),inferInstance,?_,?_⟩
 · rw[scale_rank _ (inv_ne_zero hc),←mul_add]
   change Rk A (m+(n+k))≤_
   simpa only[pow_one] using hk (m+(n+k)) (by omega)
 · intro i hi t ht
   refine⟨c*t*x^i,?_,?_⟩
   · apply pow_inc ha (show n+i≤ m+(n+k) by omega)
     change c*t*x^i∈A^(n+i)
     rw[pow_add]
     exact Submodule.mul_mem_mul (le t ht) (A.pow_mem_pow hx i)
   · change c⁻¹*(c*t*x^i)=t*x^i
     rw[←mul_assoc,inv_mul_cancel_left₀ hc]
theorem Cover.finrank_le(h:Cover A)(V:Submodule K L)[Module.Finite K V]:
  ∃m,finrank K V≤Rk A m:=by
 obtain⟨m,c,hc,le⟩:=h.clear V
 have:=finite_pow A m
 have h':V.map (LinearMap.mulLeft K c)≤A^m:=by
  rintro _ ⟨x,hx,rfl⟩
  exact le x hx
 have hm:=Submodule.finrank_mono h'
 rw[scale_rank _ hc] at hm
 exact⟨m,hm⟩
theorem hilb_mono(ha:(1:L)∈A)(hb:(1:L)∈B){i j u v:ℕ}
  (hi:i≤u)(hj:j≤v):Hilb A B i j≤Hilb A B u v:=by
 apply Submodule.finrank_mono
 apply Submodule.mul_le.mpr
 intro x hx y hy
 exact Submodule.mul_mem_mul (pow_inc ha hi hx) (pow_inc hb hj hy)
theorem rk_one(ha:(1:L)∈A)(n:ℕ):1≤Rk A n:=by
 have:Module.Finite K (A^n:Submodule K L):=finite_pow A n
 have hh:(1:L)∈A^n:=by simpa using A.pow_mem_pow ha n
 apply Nat.one_le_iff_ne_zero.mpr
 intro h0
 have hz:A^n= ⊥ := Submodule.finrank_eq_zero.mp h0
 rw[hz,Submodule.mem_bot] at hh
 exact one_ne_zero hh
theorem constant_cells(ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)
  (cb:Cover B)(h:Growth (Rk A) 0):
  ∃r k:ℕ,0<r∧ ∀i j:ℕ,k≤ i+j→Hilb A B i j=r:=by
 classical
 obtain⟨l,C,hl⟩:=h.1
 have ub (m:ℕ):Rk A m≤C:=by
  simpa using (rk_inc ha (Nat.le_add_right m l)).trans (hl (m+l) (by omega))
 let S:=Set.range (Rk A)
 have fs:S.Finite:=(Set.finite_Iic C).subset (by rintro _ ⟨m,rfl⟩;exact ub m)
 obtain⟨r,⟨m,hm⟩,maxr⟩:=fs.exists_maximal (Set.range_nonempty _)
 have:=finite_pow A m
 obtain⟨n,hn⟩:=cb.finrank_le (A^m)
 refine⟨r,m+n,hm ▸ rk_one ha m,?_⟩
 intro i j hij
 apply le_antisymm
 · obtain⟨p,hp⟩:=ca.finrank_le (cell A B (i,j))
   apply hp.trans
   exact le_of_not_gt fun h'=>h'.not_ge (maxr ⟨p,rfl⟩ h'.le)
 · rw[←hm]
   by_cases hi:m≤ i
   · rw[←hilb_zero_right A B]
     exact hilb_mono ha hb hi (Nat.zero_le _)
   · apply hn.trans
     rw[←hilb_zero_left A B]
     exact hilb_mono ha hb (Nat.zero_le _) (by omega)
end
end Atlas71
end
end
