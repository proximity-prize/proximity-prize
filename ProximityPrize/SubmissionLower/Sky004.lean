import ProximityPrize.SubmissionLower.PriceKernel7114
import ProximityPrize.SubmissionLower.Arc005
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
namespace Iris71.Certificate
open Residual4
variable{n S s b v r u w z i:ℕ}
set_option maxHeartbeats 800000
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
namespace Iris71.Certificate
section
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
end
section
set_option maxHeartbeats 500000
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
end
end Iris71.Certificate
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
variable {R u s b Q q ρ x p p₂ p₃ : ℚ} (P : Residual4 R)
/-- Keep the residual explicit so that pressure and motion can be applied
to the same row of the filtration. -/
def pressureAt (u s b Q : ℚ) : Prop :=
  Q * u * min u s * min u (childCap s) / childCap s ≤
    if u ≤ s then P.pre (b / (u+b))
    else P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b))
def postBound (a d y p p₂ p₃ ρ : ℚ) : ℚ :=
  1 - (1-a)*p - a*(1-d)*p₂ - a*d*(1-y)*p₃ - a*d*y*ρ
theorem post_bound {a d y : ℚ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hp : 0 ≤ p) (ht : p ≤ P.r₁) (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.post a d y ≤ postBound a d y p p₂ p₃ ρ := by
  have hr := hρ.trans_lt hR
  have hr₂ : p₂ ≤ P.r₂ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₂ hr).le
    exact h₂.trans ((mul_le_mul (pow_le_pow_left₀ hp ht 2) hR.le hρ
      (sq_nonneg _)).trans (P.rank₂ hr))
  have hr₃ : p₃ ≤ P.r₃ := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (P.toResidual3.pos₃ hr).le
    exact h₃.trans ((mul_le_mul ht (pow_le_pow_left₀ hρ hR.le 2) (sq_nonneg _)
      (hp.trans ht)).trans (P.rank₃ hr))
  have u₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')
  have u₂ := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg ha (sub_nonneg.mpr hd'))
  have u₃ := mul_le_mul_of_nonneg_left hr₃ (mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr hy'))
  have u₄ := mul_le_mul_of_nonneg_left (hR.le.trans P.rank₄) (mul_nonneg (mul_nonneg ha hd) hy)
  unfold post postBound
  linarith only [u₁,u₂,u₃,u₄]
theorem pressure_cap (hP : P.pressureAt u s b Q) (hs : 0 < s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hx : s ≤ x) (hu : x < u) (hp : 0 ≤ p)
    (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ht : postBound ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
      q*x*s) : P.r₁ < p := by
  by_contra! hle
  have hsu := hx.trans_lt hu
  have hx' := hs.trans_le hx
  have hu' := hx'.trans hu
  have hc := childCap_pos hs
  have hd := (childCap_le s).trans hx
  unfold pressureAt at hP
  rw [min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
  have hxb : 0 < x+b := by positivity
  have ha : (s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hd' : (childCap s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hy : b/(x+b) ≤ 1 := (div_le_one hxb).mpr (by linarith)
  have hra := P.post_bound (a:=(s+b)/(x+b)) (d:=(childCap s+b)/(x+b)) (y:=b/(x+b))
    hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
    (by positivity) hy
  have hm : P.post ((s+b)/(u+b)) ((childCap s+b)/(u+b)) (b/(u+b)) ≤
      P.post ((s+b)/(x+b)) ((childCap s+b)/(x+b)) (b/(x+b)) := by
    have h₁ := sub_nonneg.mpr P.step₂
    have h₂' := sub_nonneg.mpr P.step₃
    have h₃' := sub_nonneg.mpr P.step₄
    unfold post
    gcongr
  apply (hP.trans (hm.trans (hra.trans ht))).not_gt
  calc
    q * x * s < q * u * s := by gcongr
    _ ≤ Q * u * s := by gcongr
    _ = Q * u * s * childCap s / childCap s := by field_simp
end Iris71.Residual4
namespace Iris71.Certificate
open Residual4
variable {n S s b v r x p p₂ p₃ i : ℕ} {R u Q : ℚ}
/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def capTest (n S s b v r x p p₂ p₃ i : ℕ) : Prop :=
  let D := x+b
  let A := s+b
  let E := childCapN s+b
  s ≤ x ∧ p₂^3*n ≤ p^2*i*S ∧ p₃^3*n^2 ≤ p*i^2*S^2 ∧
    r*S^2*n*D^3 ≤ v*x*s*n*D^3 + r*S*n*((x-s)*p*D^2 + A*(x-childCapN s)*p₂*D +
      A*E*x*p₃) + r*S^2*A*E*b*i
instance : Decidable (capTest n S s b v r x p p₂ p₃ i) := by
  unfold capTest
  infer_instance
private theorem cap_algebra {n S s b v r x p p₂ p₃ i d : ℚ}
    (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) (hD : 0 < x+b)
    (h : r*S^2*n*(x+b)^3 ≤ v*x*s*n*(x+b)^3 +
      r*S*n*((x-s)*p*(x+b)^2 + (s+b)*(x-d)*p₂*(x+b) + (s+b)*(d+b)*x*p₃) +
      r*S^2*(s+b)*(d+b)*b*i) :
    postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
      v/r*(x/S)*(s/S) := by
  unfold postBound
  field_simp
  linarith only [h]
theorem capTest.bound (hn : 0 < n) (hS : S = 100000000) (hr : 0 < r) (hb : 0 < b)
    (h : capTest n S s b v r x p p₂ p₃ i) :
    rat S s ≤ rat S x ∧
    rat S p₂ ^ 3 ≤ rat S p ^ 2 * strip n i ∧
    rat S p₃ ^ 3 ≤ rat S p * strip n i ^ 2 ∧
    postBound ((rat S s+rat S b)/(rat S x+rat S b))
      ((childCap (rat S s)+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
      (rat S p) (rat S p₂) (rat S p₃) (strip n i) ≤ rat r v*rat S x*rat S s := by
  obtain ⟨hx,h₂,h₃,ht⟩ := h
  have hS₀ : 0 < S := by omega
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS₀
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
  · have ht' : (p₂:ℚ)^3*n ≤ (p:ℚ)^2*i*S := by exact_mod_cast h₂
    unfold rat strip
    field_simp
    linarith only [ht']
  · have ht' : (p₃:ℚ)^3*n^2 ≤ (p:ℚ)*i^2*S^2 := by exact_mod_cast h₃
    unfold rat strip
    field_simp
    linarith only [ht']
  · have hd : childCapN s ≤ x := (min_le_left _ _).trans hx
    rw [←capN_rat hS]
    unfold rat strip
    rw [←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
      div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
    apply cap_algebra hn' hS' hr' (by positivity)
    rw [←Nat.cast_sub hx,←Nat.cast_sub hd]
    exact_mod_cast ht
theorem capTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : capTest n S s b v r x p p₂ p₃ i)
    {P : Residual4 R} (hP : P.pressureAt u (rat S s) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hu : rat S x < u) :
    P.r₁ < rat S p := by
  have hS₀ : 0 < S := by omega
  obtain ⟨hx,h₂,h₃,ht⟩ := capTest.bound hn hS hr hb h
  exact P.pressure_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hb) (rat_pos hr hv)
    hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht
end Iris71.Certificate
end
section

end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisTableRoots -/
namespace Iris71.Certificate.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def thirdR:ℕ→ℕ:=(fun i:ℕ=>Nat.mod (Nat.shiftRight 0x11de7e1bc48ec445cfbc74a4f5dca3993ee8951c6ab90958e05c163446eb151f62369a5c5f51aee0fde48d477cc56468bfacd9e33a1c9c551971e690b8c8978210462d007dfa30aa3767917f63d76e8bcbb3a15c5ce2646222db3a5f37167b14e7a8b0e2f71dc56f6c3bd22abe1617715006d3a68a50ebbe5c510d2750227c988837138646c728993e8b2dc4b25907b624d5fde7d120ca1e6488d7267bb4454000a2a21e376f6d10937ef11881aa5458c3f5c792b61ef1f46390f1ade414875e653d64397afb7ea1c0176e2b0da2c031486a2669074339b890661911ff29b0c2b251c085e6a96c4c2dbe232fe16238def50ab40d5d0852b2dfecc27e2cb6ae133623ebd093d79509846ff476242209832961049c1d8907c76953983b4fd00dc1c324be060d5e687070651ddc3882fa47cdcc165d270720a74186f504dcd6fea823fd50c1c108a1617a078ad29270368556398185a4eb440ab91a8e604a29798701f45951e80cbb79b1c04ea35ea601bb684130080e329b80120d4bbbff1d69ad9fed5454e0ff0df34bd7f58a62db3f952b75cdfbf02f81afd9b8a19d7e9f8271dbf38a207fdf90c27a06fc29a7f5f7de6a24963edc3a6a09f6292e6f6fab84d42f7d2e05e5c3e7ff4b4bdf34744b58f9477a6497c75ad78fbe23d1011df0666b3b4f7d72fbf27bbd993543dc7cf6855ed86a2ca6f6676db7b7b05c94d33d6bf003bdeaa7ec2def4f834b3f7a4e3df3cbd1032ecdde7ca48326f389851a77996f75c6bcb4983d79e4edb7a68f21b5f52a78dff5bad3c59200f75e2123b59cf0adc3c47782939431bbfdca7cf1df37d41d8ef40b2d8d7772c229d3ba297a039dc5e82c46edd42cf9476bc90a3dbb478793cdd9864822eec68329027606a4e67baec9a7261d6af250f2eafcc408c7550ff276ba91d056ddd3d91a60ae991e1cf2749b9f9ccba37295c59d10428f08e8278c4ff73e6867d139dca59e25ce305199ee6bdc3f907331b3ff439824537c9cb5d95394e5548938c727d285aa39280844f9c88bf4acce3ebdc7e871c8e3c7038cdeee1a9c5bb70d46e283be3a77114e67c93873f92a01c2ec0a91ce11c2edd9706130b3eb81a273a5dc01dc2c86dfb52ed9e6fadc2a62b7c0792f55bd509a5d6de4ebea246efa9c8ce3766ef25c5ba8492380dce8deaa66e47bea20b70d893ab5b7b9ab410db838f6706d952920136b4478b6db4efe6632da1ed14da6ce2dc41db65b2a356db227448aed8baa4d4d6c30d842d3602315675af5fc6a68d7570a73e6b7f1d5ec35a95d0c85ac996da6cd5f402a376acdabd20b550ad75d1a9d43a7dcd4918ddcd6a1c83d9834f822b0d9a7102e1fcd32fac9a6696ba5b27349fbcdc51a44d49830d1ce5f57968bb119ab34477c1739a18b8da00d06da690c680ac7d08b3ef6080bd9ecafb70ccf0d82c35675ac892e33976a38699c0b93f20cdadf46dd66ab14210b33f995df5994d58220cc4efc0fb65fbaabaf32e7ee116596904901acaf09a29a654c8ca10329068730193d467936c992cf3d2649dba142b23908a3559119b4dc8c8359bcd263ef3356031e1cec33d8e6031e42c6d9005d76340f8a89318abaf3d18ba7dfb3cc57cfd73262930a4e8b133cd567588f0bf570c4219394461e5688b130dd060cd5863ad1dbec2c6c3482613813a2030866538f183861852ec16c8d175608b0bd7c302feafd0980d293cecc012f18b75fde517142fd9977bad7e2045648beb9f12f65f31e4b41af836ad7bd7b6f2e2bcbd618c8f25e85c5e682f2d65346978bf4f3eabc09c43845dd9f54f52ed786b5317610a9b9cbab298b935d2e733602e81cf7de573633ebc4b95c0aa1f5c833fe2aae2c3fb2a170b70f67ab8061a8395bd85b9e02dd6d777dd6e0c1ce06b6b0c8f095b2dc6b172d8196f2616b62684d6b55c167cd5a83816722d2c7e475168b9f2d88b40803bd959d98c09cacd78d9c296612bdae2b2b491495592fe6e4e2c82c516b1636cc9fd6b161bfb80588692448ac2e24dd1560c818f84b00f8fa2f57dd8e759abd9ad15d55e24abd38aebe01a4f5734dbc5aab855de7d95b8283c72ad6d165a5568c7a8312b31377a6158e1a20dcac1cce60c55e46afcdaadd39f509564207e52aacd2a579553cad82d2a89657fd153a3b68e0a97e2adf7549542658aa35ba431d5106af4c4a82fd09ab53ee29f65a9e23867ad4e6af366aa6e21c2d2534764876298ee016b14bd084278a5950e3c652a0f26ba293bb179bd493762dc4a448a76f751fad3f6ca8e8acbac9469f90d58a2fce86f25155097d7a895d2043944090f674a1b1d1e5e50af93552a8432180e94173dfe92a067647fd500a71d4127f09b5c0d3ee003b5a9f1da0eab4f65a5515279e3fc1553c4d7c2b29dd487d624ec12e24ea74c0edcdd39bc4aab89c8c19f394e1d0ca7da6fa08db3d372c709c69b4457f634d794133ea6a82de97d349def66c99fd429304cd5cc23da6567e35193210c877c98b6da8114c32add372604f9ec0d2f84fd3fe9771207914b8fe69f425b3a13cc92cfa8f33e962c1535e4aed76e4f256274563d2a717fcc094e7b97424a4b5f03225117367d927e9d085093a40df2a49a99f596a4c09ea189256382df2926113722490838487a46ff633c522de985f2911ecab5848672a31fa41f7a4f85205b128de8fdd3481a47c67578aa3cf2b26491dd8f2f868e9c519da47261a805237f08ea191b583b3008d5c22d2c468619ade232f13cd9118d8eccae8c1ca8ec945e673676a2df4c03dd165b096368adde4b8d454728140a28fb1c0b113de92984899fd707844a8381c1a24045386111638a0d6886280ab24409a3e91a1f1069fcd0ee9f16b08725e2788436b6be5c21a1f62c7d0c71ca5e685e9fd46b42cd907df215314148909fb1699c84aed1ef94230121eda104608ead0785d7d428374614f44192f136e20b5dbd24905120fc9c823aac44840f62e35ca067861765029fc03c48101b3b0c4059c98c8a0195f96a9002eeaf227fc9787803fbdc3ad81fcb688970fdbf91b7c7e91fb8113f221d0c79f7da129ccfb51b65ee7d5b3db583e86d61e81f3009b26cf8e55abea7c25400193debef5a21ee2a25ec8f67a80b3e7af0035483d51693751e956b6b08f4112a21a79bb88a093cb7442f99e48651420f1a958f0e7887d0dae3c1d80bdd9dfb8f97b4ef430f1047754dcfba3b841f5e99daeeb3434ecde4e74e7622adfe13aeb208fd9d627828d4ea7b191a074f144e0c3a5284d149d1636b5a4e8197101a73c0a2a5639ba4ca429cca271b74e5b95833e7290c850e3922788b61c7e499bf0e35ad0c007161b6ebc388b090b99c329e79a0e0fddcbbe70336f81c37f3feab21be725f7e8dea27e4466f05f3225375d59f221b9be05b14dc48b77dc6dd942e0536c71b6a81b50cde854d9f08a9346cad5fd26363143a001b05eee5c0d799f9b786b824b12d359bd32051abb439a6cd545072526a5805bfc3506ca7af1a70cc4e5cd2f1b51e2692e90fb534722a4171a26894a94d0a005eca6805edeb933ddf307599dc7ad91cce4ffbe3066de1dbaa334a256249992a14504cc01995be65b72196f32b6c1e9f1948fcda68c9b4e0ba06490fab2f3223c938218ff8de678c769d4696636baa45b31913be8e98b654b780c52076de86247318aa30ff1a9a8986d519cecc2d8ca970612391c1a306d65ed9982484e750c092d21a06000cc2f92fdc1e85117dbeee878be4e8ff805edee21dc2f4b4506317938ff34cbc0c06cae5dbdd4da82ebada18d174b685c10b9cb393765c9da5b952e2ade6749703787838b78c29eb85b7e5612a2d9b529e816bbc09e98b54edba0a5a5fe74452d0c376e09674412744b313511a059425ab182c7d8d882162cfa6bbcb0d98d2685825b1c2f2bef55a1e15e5ecc6e0aea1929fe5709ede6f2b6190732959f189500ac6b646ba55ef1091c2ad43eb6d95587e33e8aa37057b254d51b3d82a47612ac15121e02e8a80478cbe53bc0f6a929baf88fd14cbf862d4a5d3c167a52a3ee9f6292f05aa194860db620a3a4e2656518cba69028a38940e94405e60e0a177dee8e5076745b12818841ee93faeac8cc9f4cba2364f611e0fe278df712213b5b355609d23775464e4cb928f2703e2ec39370b86fd89afc19c924d39474eb267a48824932bfa834098d6a4ddc4c26ca31125f128ad412e779fc8496b31bfd84b154387a25688449d12a3374a78949182a304a04b511924e05c38a125f32ddf09271dc58a48f5209632458b15e5921b6d29c490542cb9847e687e5223d184a3c91d7e6a2e48e387771446d8ecd64234ad6f6091949fc0688c1ec03d245cc514a822c4a9469915198fb988a070aebc44c0b72b7223efc8b7910ed2d01487f15b5ee43b6206c421b9d1bf690cc4dbbc885ddb58aa42ac8f097213529e1d908a0a3f1483cc1d77041a40509820b105f75904808dcd881bc97400409c847d0202d6709710064a1a887faf2716a3f960f7f11faa4e2708fc4ce80407da3d14123e90a835a1f27bc6478f839698dc7b9a9a1c03d8c50d1a1ea5b2dba8f42a2f20c7993861aa3c890b8fd1e2432ac78f01f41c7c778e99c823b86dab8b1da33cfca0ec18aabcc758bd9c7e3a85c0a121d22d2f828e816736cc738b4ad6c3985bfaab1ca2f5d178e418a5780718cf1cb83886da4431c23a6c1b0e01f4ab546f90d3986378912ea31ba4e708c8dc2a6d3286d96f54b6368c6c2741b26b7ede0d83a1736c6b9f5c0f83590e89491aa91abf68d44e5345469aa0d2de34968ada91a2c10d390d0672c1ec67b70e0ec339d55b1519af9b8860cc84acc4065c6643ae32a54be171933bc4448c8a6e079463d8155cc31ae7044718b8747620c4cdd2c6c61ec2741630b8c5c54183dc595b0c0f98f7d060029fda42fc44f61417c3b12400bd2a22b745e1b853e82ed11028e174a38abb8b95f98de85c36ddaca2ddf0b40716d15dc180b599feac45a54af8ba2cee43e091659220450b1d9612dc5875016d22bfebd57915e1871e18ae1dcdc8c5697da0f02b107b0a2156a8ec408aa67523e454bd405da2a238074414f43ab728a6b5fcae052e53b7522937d12a4147e8cc4b0a309db9bc510fd2a42284d70d9e140986c6d89f62fdf384f3d0d6de2764634b813952aa5289bc1730d04d6cf38c8267cac63613217a556898254ab384b9f8cf4025965022c12ae77dbe8948e9527c49d4e1d4424b152a96123c254c7890fd63284480cfa9c823cdb837111ca84cb208d71c5f684647dffe622eb852d21159988cd889ebcf5d444859af12220abe10210e962d878866b91b8042c634b4e212b6789a1079e6078882f11ff9c4109b6d70204d866a4100b2487687f7c8db643f502b35e1f711faba0f9d20da387c0def2983d999c0561e963872b0f2fdd980078a5594183be613d361dbcd61220ec35d70007542e1a783a359d8d01ce4fe0cd0e57a329f871e69eccc3888448461c0eb618c0decb1a7706e90a7f3436de147601b3a042220d828be5906b41153cc3537198f81a66ee4e60d1934fe8867f7ffb7c33936076c19957b0010cb0b02b8064b5816d431f2f651018c5b0da60c4900c6786179b57243055e8cba17f796c5a0be22a4ca05e44b7f8c2ebc4624a172b33f3c0b7c3060805b16a66382d261d35016608fe560b1716cca857ef9f5a02b937d7b01597b26f30ab2e1866854cfc2e082a047726214d0a3c020a4f94b11051b73271428791b24a140b6c68309ed34a1404ea61118826f17b3101348155f8098bc5e0b04b9c8393c256da9e301286a80ec092b4d3280489ab074423edbac0611c72e58308cbcf97c045a0c04442271c250e1109b2a1a086d5254b042aeddb4020f9d634c104e3fe01080fdaf6a03fc535c741f860d3ca0f94e1a3f07b36f5a583ce3f80cc1e167f85c0edda427f075815b3a83a0b56db01cab4699a0e289460e06fdd495a0373b879441b447d90a0d75c010006a4b2fc083474c2f5419e2413b60cc535d82064cb8564831b7457001884b05140c170555c05f5ec93e82f034f91c172beba540b6b3f3a805a05832c82c59267ac15d8166440ac1f56d8054c04500029b9146941489565d40a1b3b30d04f8fabb382723695b0133fd45580977254d604a7460db024987bcdc11fbbc6ce08d5ca4730456f1c5602218a9a1c10bd3e93e0837429b504080a65901fa4592a80f848f1b6079ba90b003ba9d9e201d3bfa7840e51e760c07031af64036eba7b281ae008eac0d2586a2a066db8cbf032471a03818910d23c0bffb308005dba694e02dbd591d8164f9f76c0ae0baeb2054d0ca390294fb12f0141c6b04409c8f680604c218754024ff99cd811f831ba808b8c9fae043afdd84020cebfd280fe3d1a3407b0a866c03b7f874a01cbf129a00de04c0a006b11786a03394de52018d2d63900beecf65c05bab53c802bf50aba0150cbd6780a10c593404ce3f5e4024a64838011700fbf80847e90f003ec9f86401db04fb200e00e4f280696664780316fde880171d024300ac4864d004ff1380c024ee1876010f993fb007c21d1480385d754801966cf2000b58d0f900504116a002307efa400f0e2ce80065850a30029b5c9500108e8b4c0064189ba002307548000ab0f8400025d8ba0000000000000000000 (Nat.mul 37 i)) 137438953472)
def fourthR:ℕ→ℕ:=(fun i:ℕ=>Nat.mod (Nat.shiftRight 0x130f7ea538984c491d04c0e5006025fb3e7dd72f7aadbf3978db6c554baf0cd48a5cb9fe2db2dfdd0d9d96cf544e24b4fe197d259c0d44812c8153eba961121dba4af0ce620256c86abe12b05373d795531f9244a91d3455253d0c221f29897b18a94954d96cca32f0543650d9db075280e1fc7193d7ac0e349d425a12e4de3b6027269325931931a3b1dbc975733ee24aee53a8f25188cc77925cfaeadc916d9401a47f9b4917239e55afc919feb9b6c8b857b7c64505d953722248097e90e30d556c859eeb8f24212c287d20ab0dcc69026603f3c7fb9e56d23f2070c851f31fd9a38f69e47f5c79d66a4b63c2ee4afb1db9504ef8ead9a3cb473f47b616393e1eda31c410638d8df1819e646e1419e8e364e1fe4b1ac91fa668d359acbd46835471d6335ee86d719519ce708c79e5ecc46258043de30707914317da7e4aa8bbe6329345c7c528aa2d82d27951663c421a8b0312a97456a23346e2a95f53eb14ed6ebd08a47f4960c50c9a7b7627a9e207113777e6e6898d0917ec4af2b124624be9976d1201f388188d2505844451d50d7a21d41c333108cce5ce8817ca808c3f49881e21eea6ae2f0f180f404875d77baa439775846e1c01862df0da3b686686a35830a433a6c2a3e19196ebd90c2fc484085e96c0d0c2dd7c88921632253bf0abc398e7852fb37a94280a6b4d6134baa54d094915fbb84762ea44c223eac49e1065feb5507d65a22883bcddb5b41c748cdae0d81230bb0664065a28303c0da7c16ac0e5ee0a9d1807b04f21afaa824ad83ec410e53237a07b9de5a50380985cb8192240efc0b1ff9c9204d776b63020f7ed9c80d9a477ec055c667a601f5e1cef009ececbf802159a6b3ff9a79b51ff152059eff2e888df7f6943c8d3f9da34e61fc35330defdbeac7b67eb1630c2bf41b997cdf9561aa2efc4f3af087df9b79eebee5ea8eb9f677d7d26fae0344a27d4241afa3e8a364a7df39a6b578f97198e627c8b016d4be2e9ce2a1f0bdd5eeef8036922e7bd3f7072bdd31e6ed1ede218566f695a55fa7b1d22ad0bd77bb0701eb07334def5284dfc77a66848efbd1c72c341e82d27966f3bb635a079b01cdd7bcc145bbe5e553f5f2cf24ee5d9f78f9ebc96bc66340961e27b9f272f0e2d5de97843f1840bc0b3dc469dfa423f9aef7733cb3778e2e3f23bb06305e9dccd8531eee0c0003b76d8a22cc3b55a3e6fdd9f7c3992eca13aed076234d7f73afb0080f1d722dffa6eb36e4ecd756e306a23aa078ed49d44edb222e9ccfe69a74b94b203ba460d45cdd17bb5deee86387cae74049dd58b9ebbda46dcea97100ce6fa8178d735028be4b9918a2359cbd80d59ae591ebdca729bec0f3b93772dcf9c9078bbd6e429c760871e7e7fd7b8dd77ebf1c637ed014e2c2146f471341cbeab883996b21c36931fd0e15ad375070808a88e3829d7759dc09b5b898dff404de76fcd3192a37d03226b9bdce6a822de8da91986f1a1212fb776a99a09bb025fc3add27c094c6e672c415b71d3deb5db8373c2d6dbc24bc036db48055e36c3ef36c9b56d00a04da5d4b0c86d020e890366abd98a1b2a3adff6d8f8beeb76c4fd713c3611a92d6dafdb452fad794a7cfc6b9dda2fa35b8b21209ad13c7186d631062d56aec1816ab55fd86381aa4d34a28d4cdda78f6a3a9103735071c3f39a7878eb9ad36b2528969894531034ae7dc2c1a4c2d64aed208e6b3368d834db13455fd0c09a1ff0c464d0a71f9106827603dd33fd9a393d9f3c319dacf45d03b36776c796033a55568c99c7a47450cde4f92c166c66b20e334d2eb96599b94e32ccc849adf266164b1c6b2f5264a1996f9475facb24b5d11656667c70b29d3c3a39943a33c6cc9c54a7fa64b6c15fd324570a955917c14658c8665969f64075826731edc3b7658ebeea3c0c707e310463582c5b2b1963584918c02b64c4c5a9e7f3f62a93e3ee313ec631698947799b4c44c6897d61fa8e13230e775dec1868d35306c2ef657fe614c1c1a1309044adc583d3ea15ac192df317609de8968b03932bff5811b99578c036d63315feff3cbf2fe24037157e6444050bedb4b0ca5f423dfe6af8b6d35517badeb302bd803e4775e94c772caf34b9dd2978f88fedabc25b06e45de7906e9aede26517576443354cbacba20d15d3a99380ae87b2b5697390d6800b97213b165c8de21602e315f2c8d70de7a8c4b81905ea15be16b502addb2bdac96e2d20998b6c0794785b35352edad8518e4656b7cc9caeb5686e5ba5a893ffb32d2f266e0568cd77462b410e5b9a59dd8bff12cd9549cb9661f2a348b2b9dff69593219851ac83a395e16371e3c1cb1635da8c5886e8d8bac2e137f5560c5a51dab00d5f68657dbfa4632bd8a47f4d5e1a6f7aaaeb7e5cf257314e1a8ab8356bc655b70440e4ad62f17835686e4a39ab2e2a5da958c72411eac0e8300a55dcbe301aad91f8a89561f10c1caaba9b0705532db0f8aa84366ae153780b5dca9673a2bc54893b9252a2f6f270950d215298a8146111153dfe009d29dac9e7c54e2d2f6bea6c2105ad5336c8c82a98646d6454b895b6f6a57048aec528df6207a931e61c3948e69a826a41f0ab4851e56866ca8dda7e3bd4644edf6ca2ce57158513d1ff00a8898c577143a457226a17e2e7d350951d123a83593a2694104d75f0a02e9198d4fed6024327e1bdf0393e66700a29edf8117c4f45e97de278e0b6cf53bc9228589d90fdab64e9eb9784273a7c453d392cf03709c43080714df7d06d3a6e710a6213691da8849af5a0e034d512eb7ca693c8bd4933f7e2e7a99a8c8ee84caad4b40a640a4b8e1315f0ac76985c80eba4c04c2bf225eda4c7a12ec7539ea9710c993b4b5ef9375259ac918c92c30bee8695c5a3a4d4ab9787c0a54811dc3d299b4e250947b0fdfc4a1440edea4f57f426d270702d9093310f075496f52eea24a3117c592473de8da91e7a1e0b48caaee11a450c8bb9921e1e2d10909ec933a48265529823fea532711f51113648f5685ca54782462d423aca713bd1cc16b55a8e0ed871746de82530235ace92f51a32f2cc48cc7c1f84463b0a02c23091be44917a5a93ce8b814330d4597dda5ca2b78f3c851519904f48a3b5cefa44f4fda6c226628d125128ea9b0888f6100c044526a71a2214e8d8591004f713c87b15d60343b02473e21c3cf89050d7c7a314866d45c8f430e2c1c4a172dd1abd0af534c768529ca265426c81db3212211c5dd086f289a483e6eb5b041cb26225a0d16dc37505ea5774282a4aa4d0412a19652a080f14d6d0366c325a816307e5540895c18820309c9e6100e46d8548022051013fe8eeb2c9fe06ff1bcfe63587007ee1a2bc83f48d1ac21f906b83c4fbe385c9a7da1e1dd63ea9057e49f408f9190f964f77ca7c62c368b3e098aa4a9ef0dc5908f6e7af7a07b244857f3d6a619c79ea15218fcf46bafba079e671a823ccb8ae4a9e51f11128f1f0fa3c478a94059e3c2d06fdf9e02b98220ef7791074776cb57173b8ed66b09db3abad6cecff762907630d1f6c3af0f9b049d64c7d58cea88abb7c74f596f5e3a53715439d160e3df8e81333d0e73bb057e839b63ddf31cc77f2b1ce59f109a272811ea4939195fdbb1c791ae27ce32c444167147e3801387cd7d641c2ae1aaa0e0bad0fd2700f552d337e0a65d79bdcd3cb18de4ab90c06ed774cc83744cc0231b8ef18c94dbdbfeb5e6da04382f36a9495779b413b38e8d96ea44b86c69c27a0360e1ef299af3b11b04d702ac26c6b33f2dff35734d6b49aa6537f08d49818ab069fed5e7834d8d55b91a5922b24cd22eec45668ca6cc8a343eb75ff9a0c1f0364cfc7296d46796b8c0233a4f417899bf48c228cd60d2a3a6663bb0fd330b8c23e1972a03fb4cafbea746653174ff1327280295192625ce8cc8987376063ffe7da631d9d0cec98d9d9c280c636704a062cf14f3f31417ebe1988dbc70d0c3d5e39d2619efda3930a98aa3e1841ce302cc176d027c606fa346f3011f52fb97f60f58c0bf1938ae85f410741e2f7abf14417aa80443cbcbd2001c5e132afe12ee3e9072975f214ddcba6288fe85ce60febb2e4d73c151713f2d27cb809768f25bb9b78182db75ffee16c8f53098b5b1ebaac5a8e233ce2d21ae7f7967e28c86cb35beb56a596354a202c8c6006016338dfbe4b10778a5e58394d3c62bf77559295e9252ec4aeb496ba057100e9e92b62ef431959eeec698ac6348c3655e79a62a2acece91e1554eb2ae8aa139201e54bff22a62a3b14175150b1ac51ca7c575c505399179fb29a7c0a9694c17e00aca578f76c852730c7472914d52221478154b28a32e1a692514dd26332882525fc942ee11438a0e4e23c850296b2ef27f03945113e5e1cdc89e9d527a84f05d8a3d275e8ab92139d17ebfc9c576ec8c4de31c97126cd47a7c935483e55c9a133ae084cc138e7c263c7101c930c2632dc97d0ba8e44ba02f7e825ac07bcb12c3ff4fec958ff1b2a4a80024e5251c0cd35127c0fba989350e44344960b3549248c8145b123457f3949113964b448424499a23fd6619611ecd87e588ed80bec04724b8311236ebc59991a591e13c8c9e495e04608103a122e085177115e84a58c8a6652f1c44ec4edfe2252c16a09117b157a088302d10643d1765a421c5726ee90d118870485fbdc3c842b788edb21389949e108abac67883c965130419e88ec320ac3725b904498ac3c8198cc4cc408678b5820204d3410ffeb2d2087f6a16bee3f6f5ab801f94dcadf0fb909d54c7d3d495c23e593170c1f09e6d3c0f739e572c7b12693583d43ff6c31e7f6cedc0f2e70fcd478e97b7ca3c2fc74731df5704c68ee9826f8076c2858383b1c8baf11d6bf24880ea4d35cb0749d8cbf23a0a4f62b1ce2f443c0e6064765c727a96c8238f91532f1c5a77a8d8e1c3673087059a95c237e8e00361bd27dec08dd84a0e0c6e3aca5fe36d9b2cb81b4b088b90d94a007d06c1dffe0c35cb909701ac4190fe8d513925e46a035016034be7c8711a3db10c60d0e16334c67eac163033b279d3019b7d21f80ccb3800c065d45a59232a78bc9619327df390c889f64ec63c021ba0319db5d1218adb63f20c464d3ca861ae1e7923094fb6a918297cc5a0c04426b505f9e57bec2f8d6030917a5d357e8bc27fdb105d90d4ea42e86e7d9d1722bbd4e8b81067d305b859d94a2d81963a616a0382a70b3fd74a7c597cb99382c7d6f44b161e4a55a0afef34384577630fba2b7a770b7159cf463f8abe5b712055720c24e2a78b1c33151c387428a7e10e4e4537053ada297823c41149c18b6c8a3e14b9685171107d62878d18b8141c976f689fe6812e84f744bca2277abfbe7139db6f5989bf0c1fc04d7a0f1b8267df32b6131f79b6089800219084b8264506258270ccf12a1e233a89414b4318498d55a3024883dcc21224f30900902e8ee40479aedae8238f5f83111a8aee9808c4dc777445ab3774e2297db802112d18a32088727492043be3e65621a1b789010b2331fe0849cadbe441d40e62a20acf99e110380167a080cc8b7983fecb3cae1fb9a7fe80fbe86a2007d022742c3e083b7f01ec7c92bc0f45c61880793d9bac43c26b2ec41dd763eeb0ecdc338c0757f046ec3a48281541ce87f5c20e5681971871c67e7d4386ca99c81bfb22da20de004f1306e14281b8369446cfc1b0f562600d6a5131186a6820f7434bf0fb561a25215b00cf56a70b066c28a43432ed15198193c8cf930c8154fd30632386d4c311e689de1855a1ed50c0e155b505f8b3b4682f531ccb01770699a10b9bb04bd05bf9ce1c02d8b45234168cede170b2a2ad078586f67ed02bc6f638415ab392fe0ab98a31b854ec3391c2a0645c2614cb568890a49d4051051705e59028494abc013ed5193209db0e34104dfc1841426901d7fa131136ab8096d3f04884a8f943c824dad7ea4123712f3609006d2198472b087ac232995822115ef466808949fa61043ceaec0c217c73a3e1088e9f1c0829de2890407ac4cb41fd391b540fb5038db07c030c9283d2f8cc0c1e2f1160c0ee3525d30757a0413839ed4db5c1c8f16d9e0e13e8d1406f035f63036b4544741af3c92de0d46dad2d0689fc0f283384f350c195d52a260c7c3df400624fd8ec0305f84c2817cbe12520bb429aad05c14671a02d446aa14163fa6d1e0aeeb796d055ee3d3282a34103b014b8da94e0a2c03d6c04fde41a30272eeb9d41337b8ee6096c2d6f3049e572f3824357f5fc11bc84e6008af56cb304404ec05021485ce1810478938a07f5a65bb03e3de95a01e68271600ed919d60073f4762d03891cfd601b95961e80d7195cba068c6af9b03302357f018d17bf800c1169c6405dd4968302d90ed070161ccab0c0ab9136a4053223f3902840156a013789cda8096925e80048b475aa023122f92010e6415900822506f203e90f5e501e0a3d5e80e674c73c06e567994034bebf6c0192befdc00bfdb18c005b373c3402b4695d00147bef8e009abebe88048dc82ba02233d3360100054d90077543f2003762afc201995dd1600bc1825b8055e500e0026f21f440118304c8007cbe3bd8036e06d00017c9ce8600a1f41c2004344090001b095ae400a5df7a0003b18390001274217800436f594000000000000000000 (Nat.mul 37 i)) 137438953472)
def thirdP:ℕ→ℕ:=(fun i:ℕ=>Nat.mod (Nat.shiftRight 0xcba2e40cdcba0c87fdcb9dcd5f9cb9a269fbcb95ef22bcb9138153cb8c0da91cb86791b2cb8081bb5cb7a2d81fcb73816e2cb6c81c39cb653232dcb5d95f8bcb55aff3bcb4d82b49cb45108aecb3c5b8f5cb3365ac5cb2a30a2dcb20be113cb170f770cb0d26384cb0303a13caf8a8e7ccaee172f5cae34f89ccad852f8acacd226fdcac1bed5ecab629056caaa61ce2ca9e69f5cca924238aca85eb4a9ca7965d78ca6cb283fca5fd1ed5ca52c4ab1ca458b4e3ca3826626ca2a966e0ca1cdbf25ca0ef76c2ca00e953fc9f2b21dcc9e45239ec9d5ca150c9c71a182c9b842a94c9a9442b0c99a1efd2c98ad37c4c97b6202ac96bcae7cc95c0e80ec94c2d209c93c27174c92bfcb38c91bae416c90b3c0b4c8faa659cc8e9ed736c8d9119d0c8c81319cc8b6f22b7c8a5af121c8944a0c1c882c356ec8711b2e4c85f51cc8c84d676afc83b5c417c8293086fc816e470fc80478341c7f1ec039c7df4011fc7cc7490cc7b989b04c7a67f9fec793568e6c7800ea94c76ca81d8c7592316fc7457fc10c731be45ec71ddecf5c709e1861c6f5c6929c6e18e1c3c6cd3849cc6b8c5416c6a43528ac68f88245c67abe58dc665d7e9dc650d4fa7c63bb5ad4c6267a243c6112280bc5fbaee3dc5e61f6e0c5d0743f3c5baad76dc5a4cb33cc58ecd94bc578b4b7bc56280ba7c54c31ba1c535c7d36c51f4322dc508a3c47c4f1e9d3bc4db156bec4c426a7dc4ad1da20c495fa74ac47ebd395c46766098c44ff4fe7c4386a30dc420c5b8fc40907af0c3f1302b0c3d93f444c3c13511fc3a911ab1c390d5264c3787f99dc360111bfc34789c25c32ee9a2ac31630d22c2fd5f65cc2e475725c2cb730c7c2b258486c299253a4c27fd9f5dc266768ebc24cfb185c23367a5ec219bc4a2c1fff9181c1e61e221c1cc2b7a7c1b221336c197ff5ecc17dc60e5c1637553ac1490d3ffc12e8de4ac113f7528c0f9499a6c0de84ccec0c3a8fa9c0a8b633ac08dac883c0728c084c05754c39c03c06c9bc020a22a4c00526f46bfe995376bfcded024bfb22e63cbf96596acbf7a6e25bbf5e6ca30bf4254f11bf26271e1bf09e337ebeed894c8bed11969bbeb4939d1be97f7f41be7b467c2be5e7f427be41a2542be24afbe4be07a78d9bdea89cefbdcd568f1bdb00dda5bd92afbd4bd753c441bd57b37b0bd3a156e3bd1c6229abcfe99b92bce0bc288bcc2c9836bca4c1d55bc86a529dbc68738c5bc4a2d080bc2bd1a81bc0d61779bbeedc817bbd042d0abbb1946ffbb92d16a1bb73f9c99bb550d991bb360ce30bb16f7b1bbaf7ce0f7bad890066bab93da0aba99d6e83ba7a5be6fba5acca6dba3b29319ba1b7190fb9fba5ce8b9dbc5f3eb9bbd20a6b99bca1b7b97bae307b95b7e529b93b3a8b1b91ae2e30b8fa77636b8d9f8152b8b965012b898be305b87803ab4b857357acb83653a77b8155e39cb7f4553a5b7d338b16b7b208a76b790c524ab76f6e315b74e03d5ab72c8619ab70af5058b6e950a11b6c798f45b6a5ce071b683efe13b661fe8a6b63ffa0a6b61de268cb5fbb7ad2b5d979df1b5b72905fb594c5294b5724e505b54fc4827b52d27c6db50a7824cb4e7b5a35b4c4e049ab4a1f81edb47efd29db45bef719b438cefcfb4159bd2cb3f255f9db3cefd78fb3ab9256cb388149a0b36484494b340e16b1b31d2c060b2f964207b2d589c0db2b19ced8b28d9dacfb2698c055b24567fcfb2213199fb1fce8e29b1d88ddcdb1b4208edb18fa0feab16b0f324b1466b2fab121b4fcab0fcec9f3b0d8121d1b0b3257c1b08e26c1fb06915f47b043f3193b01ebe35daff9774ffafd41e6d3afaeb392faf8936c6caf63a80e1af3e076e5af1854eceaef2908efaeccba59faea6d2531ae80d87fbae5acce4eae34af87dae0e806daade83f9b5adc1ed161ad9b88e2dad751306aad4e8b866ad27f2671ad0147ad8acda8b5e9acb3bd7f2ac8cde13fac65ed21cac3eeaad4ac17d6bb3abf0b1503abc97a70faba232221ab7ad8681ab536d478ab2bf0c4eab0462e4caadcc3ab8aab5131d9aa8d513f5aa657e152aa3d99a35aa15a3ee4a9ed9cfa2a9c584cb4a99d5b65ea97520ce2a94cd5083a92478182a8fc0a022a8d38aca5a8aafa74ba88259055a859a6802a830e2e92a8080e444a7df28958a7b631e0ba78d2a29ca76411747a73ae7c4aa711ad1e1a6e86184aa6bf04fbfa6959787da66c192bfa64289ebea618e9cb6a5ef38ce0a5c576f76a59ba44b0a571c0cc8a547cc7f6a51dc7672a4f3b1874a4c98ae33a49f537e6a4750b5c2a44ab27fea42048ed1a3f5cea6ea3cb43b0da3a0a80e0a375fbc1da34b3ecf7a320713a2a2f593051a2caa4336a29fa4c85a27494c70a24974328a21e430dfa1f3015c6a1c7af20ea19c4c5e7a170d9182a1455550ea119c10bba0ee1c4b7a0c267132a096a165aa06acb45ea03ee4b6aa012edbac9fe6e65529fbace8899f8ea657c9f626dc599f3624d4b9f09cb87d9edd61e1b9eb0e7e509e845d9479e57c2f299e2b180209dfe5cc569dd1913f59da4b57269d77c96129d4acd0e19d1dc07bb9cf0a3ac89cc376a309c96396199c68ebeac9c3b8e40f9c0e206679be0a25db9bb3142919b8575cae9b57c74599b2a089b59afc39ce79ace5ae139aa06bd5e9a726caec9a445d6e09a163e15d99e80ea8799b9cf280998b7f96a995d1ff67992eb049999003092398d1a0d2598a3010bf9874514139845917429816c1a6c97e7e1db097b8f212e9789f2505975ae2956972bc2e3f96fc933de96cd53a51969e041b7966ea4a2d963f353d2960fb5ec195e026b1995b0878f69580d88769551199b395214acca94f16c1d694c17d8f494917f23e946170dcf943152bc2940124c3293d0e6f3993a0994f093703bd73933fce8d9930f5173c92dec48b592ae27d5d927d7b54d924cbf09c921bf2f6291eb171b891ba2b7b591893016f915824eff91270a07a90f5df5f790c4a4f8d90935ad52906200f5b9030975be8fff1e0908fcd94fe68f9bfc3d58f6a53c728f389b9d18f06d3c068ed4fc3248ea314f408e711e06e8e3f176c08e0d012488ddadb31a8da8a59498d76604e78d440b6058d11a6cb58cdf329098cacaeb118c7a1b2e08c47780868c14c54128be202d968baf30d238b7c4f2c78b495de928b165d0948ae34c8dd8ab02c77b8a7cfcc7c8a49bd7ef8a166e9e389e31026689afa2185897c2474e8948973ce8914fa71388e14e12988ad9221e8879c69fd8845eb8d2881200eab87de06b9287a9fcf938775e3aba8741bad11870d826a386d93a77b86a4e2fa386707bf26863c0560e86077f46385d2e9a30859e4477e85698fc568534cb8c184fff7cc784cb14871849621bc784611f6d1842c0d99683f6ec41f83c1bb672838c7b09683572b2928321cbc6c82ec5ce2b82b6de7d5828150970824bb330282160648f81e049e1e81aa7dfb38174a2953813eb7b028108bd4c580d2b36a1809c9a0988066712ae803038ce77ff9f0f467fc3999ce7f8d32c817f56bc7627f2036a747ee9a15b87eb2fc9307e7c484de7e45848c37e0eb14e07dd7ce9367da0dc5c67d69daa907d32c97957cfba8cd47cc478a4d7c8d390007c55e9deb7c1e8b40e7be71d2687baf9f8f77b78127ba7b4075eaf7b08c9dd47ad10e5267a99434a37a6168c487a297ec1379f1853ff79b97c409798163c2d79493bc687911044b578d8bd51078a066d75786800dde782f8b64677f7066a777be71efd7785cdf40774d1a76c77145777a76db84f6376a2a2f207669b16aa7630b05fa75f79fd0975be7fbcf758550243754c1105d7512c261574d964362749ff683b746679496742cec86b73f3503af73b9a4659737fe905e73461e1b4730c43a4f72d259a2572986012b725e56f5672243e49871ea160e771afde437717596e7a713b3ffa47100d97a870c663678708bddc077051488477016a3b2a6fdbef4a26fa12b4a06f6657b166f2b747f46ef081b2a6eb57f4aa6e7a6d4636e3f4ba456e041a6406dc8d98436d8d8903d6d5228e1d6d16b91d16cdb39b486c9faaa6f6c640bf346c285d9846bec9f94d6bb0d1e7b6b74f48fb6b39078b96afd0ada16ac0fe79f6a84e269f6a48b6a8b6a0c7b34f69d0300d56993d530769576a9cf691af051768de664c968a1cc8cd68652310c682869d6f67eba0ddf67aec82436771dfa826734e768466f7df63066bac796d667da0021664068a3366032178865c5ca805658863b90654aed20e650d66b6364cfd077464922a6256454747596416aeaf363d8d90d7639af38e7635cfe306631ef8f1662e0e3cf762a2bec8c626489db562264505461e7f044961a98b973616b16fb3612c926e760edfdeef60af597a96070a50f56031e0aaf5ff30c4b55fb427ee55f753391c5f362f3355ef71ad0e5eb7f66815e78c1f6b5e397d7a65dfa28f0e5dbac457c5d7b4facb5d3bcaed55cfc361725cbc9127b5c7cdc1ca5c3d16f365bfd41a975bbd5c3c45b7d66a945b3d60edd5afd4b0765abd24f355a7ceeaef5a3ca837859fc518a659bbeaa4d597b73840593aec25358fa5485858b9aca225878f478458382c04e57f75345257b66a361577570d4b5734671e056f34d0f056b222a495670e7dba562f9cb1255ee4121d55acd52aa556b58c845529cbf7854e82eb5354a680fdf5464c2ce75422f423653e114f95539f254ce535d251aa531b145f252d8f316e5296c13e452547ed1c52122bcdc51cfc82eb518d53f0d514acf1085108398a050c5935995082dc7b6504014eba4ffd3ca674fba53a7f4f7759ec34f344f6f34ef1342d14eae0821a4e6acb48e4e277d9ec4de41f1f14da0afc5a4d5d2f8e44d199e74b4cd5fc7494c924989b4c4e85af94c0ab0e1e4bc6cb1c34b82d45a04b3ecc96c4afab3cde4ab689fad4a724f18f4a2e0323849e9a615d49a537eb14960b89e8491c282b448d7868c74892d3bd2484e0fb8548093a78f47c453fa0477f5c365473a5328c46f538cc246b00d1b2466ad0108462581a6e45e021d8e459ab0a1045552df9d450f99ddb44c9f447144843d305443e7493c43f89a6ba43b2aeb21436cb16154326a273642e081e26429a4fa8342540bbed420db620241c74ec5f4180d5aa0413a4ac6040f3ae13940acff8c540663f29d401f6ce573fd888b8a3f91929cc3f4a8a8b13f03707cc3ebc446b03e75064ee3e2db62163de653db83d9edf7623d5758ea23d0fc03023cc81540e3c80581503c3888a503bf0a6e963ba8b2da83b60ac70c3b1893a453ad0686d53a882ac3e3a3fdaa0139f777f9c39af02c8d39667b050391de0a6138d533a39388c73f513843a192037fabc71a37b1c48b53768b9d63371f9c49636d66bdbd368d288463643d239f35fa68f3335b0eca6b35675d4b0351dbad6834d4053f9348a3c7c534406082f33f67149633ac6ec58336258ed233182fb5f32cdf31583283a301332393f6e631eec852531a43da2131599f529310eed58b30c427a9230794e387302e60fb22fe35fe592f984aebe2f4d220222f01e51c42eb6942e12e6b2f2b32e1fb60712dd428b512d88872872d3cd15422cf1072b12ca5289ff2c5935a552c0d2e2da2bc1122b12b74e18fb2b289c4d72adc4255f2a8fd39ab2a43500d229f6b79e629aa0a3f6295d47e0e29107073828c383e792876822d328296b34627dc3eece278efd4632741a62f926f43998126a6b76e926591fa1a260b721f925bdaed68256fd5b442521e6a6624d3e19a42485c67ce2437953b123e94dc14239aeffba234c7bd6222fdf13c522af501972260985882211c9e4221c2e4a692173e889e2124d577a20d5ab59020866a16f20371199f1fe7a1ca11f981a8f11f487bd041ef8c57481ea8f76251e59117fa1e0913b211db8fddeb1d68cfea11d1889b851cc82b2d21c77b42b81c27249611bd67c4ec1b85bb3701b34e12fb1ae3ee18f1a92e1d271a41bc3b119f07d313199f24926194db23b818fc2608b18aa7fd561858bf7c21806e4d6d17b4efbe41762e00aa1710b593116be702dd166c0fb03161993ee515c6fcbb8157449e9d15217b4a414ce90aca147b89df7142866b0113d526ea61381ca591132e50c5212dab9f64128705b26123333bdd11df43db4118b35cb61137094d210e2be1d6108e53f6d1039ca91f0fe521a4f0f9058e380f3b6ffeb0ee666a4d0e913c8150e3bf13c70de6847b40d90f5df30d3b450620ce57189d0c8f7afff0c3960f970be3230290b8cc0a240b363959d0adf8ca490a88b9f730a31c0bf509daa062c0983583f0092be7a8408d44de8a087c8a3f108249bde307cc81eb007743b7b4071bc793906c325256066a530c30611500ac05b81ac71055eb1c5f05051365704ab3dd5b04512f0ff03f6e4cab039c5c6a3034192eb702e684c62028b2dc1b022f88b3501d38f13601773842e011a781d600bd3ba0b005f5e100000000000 (Nat.mul 36 i)) 68719476736)
def fourthP:ℕ→ℕ:=(fun i:ℕ=>Nat.mod (Nat.shiftRight 0xae9383e10ae91cb525ae8f5c2ddae8c60dd9ae88ef525ae8515908ae80dd8bdae7c4ecdeae776f4cfae7243e7bae6cd0b1fae671925dae6120459ae5ae8b48ae5474c99ae4dc69b6ae46e00d0ae3fc2d35ae38707ddae30ea7a9ae29321aeae214896eae192f109ae10e6964ae087024aadffcca8aadf6fd010adee01ffbade4dc6afaddb8cfe6add2146b9adc8735b9adbeaa6f3adb4ba3f6adaaa35e7ada066582ad9603b20ad8b7bec4ad80cf818ad75fee7aad6b0a902ad5ff2e80ad54b8587ad495b46aad3ddc143ad323b1f5ad2678c37ad1a95585ad0e91338ad026ca78acf628045ace9c3974acdd3fabdacd09c8aeacc3da7b9acb6f9c2baca9faa34ac9cdd5e5ac8fa2339ac824960bac74d321aac673fb12ac598f487ac4bc21f3ac3dd86bdac2fd2632ac21b0395ac137220bac05184adabf6a2e83abe81227cabd96637cabca9f458abbbbd7d4abacc10a1ab9daa168ab8e78cc2ab7f2d536ab6fc7d46ab6048760ab50af5e9ab40fcb3bab31309a0ab214b35cab114caa7ab01351acaaf104a8faae0bb767aad059a42aabfdf527aaaf4ca14aa9ea1af9aa8dde9c3aa7d03854aa6c1088aaa5b05c33aa49e351daa38a9508aa2757db1aa15ef0cfaa046f00ea9f2d7d15a9e129986a9cf646fba9bd88706a9ab95b36a9998c513a9876c61ea97535fd3a962e93aba95086313a93e0cf78a92b7da43a918d84d4a9061d087a8f34beb3a8e0650aaa8cd687baa8ba5652fa8a72ea4ea893f1855a8809f081a86d3740da859ba42ba8462820ba83280ed8a81ec4bbba80af39d9a7f70da53a7e312e46a7cf036caa7badf4f6a7a6a69dca7925968ca77df7c12a76981b75a754f75bba74058be6a72ba5ef6a716defe6a70203fb1a6ed14f4ca6d811faaa6c2fb1bca6add0670a69891eb2a6833fb69a66dd9d7ba658605cba642d353aa62d32ca6a6177eceba601b76e2a5ebdcb61a5d5eeb3fa5bfed74da5a9d905ba593b1737a57d76caca56729184a550c8686a53a54c78a523ce41da50d34e35a4f688b80a4dfc9cbca4c8f82a4a4b213df1a49b1cf5aa48413795a46cf7755a455c8f4ea43e8802fa42734aa6a40fcef60a3f856f07a3e0cca45a3c9301c4a3b181628a399c0815a381ed82fa36a08716a3521156ca33a083cfa321ed2d9a309c0327a2f181554a2d9309f8a2c0ce1a9a2a859cfea28fd3c88a2773c0dda25e92a8da245d7a2aa22d0b042a2142cd62a1fb3d214a1e23bee6a1c929460a1b00530da196cfb71a17d88e15a16430b7ba14ac7428a1314c8a0a117c0963a0fe236f1a0e4751c9a0cab5a6aa0b0e5150a097036f8a07d10bdba0630d073a048f8539a02ed2aa5a0149c12e9ffa549499fdffc36b9fc5930079fab18f8f9f908e2759f75f292a9f5b4641e9f40893bf9f25bb87c9f0add2c29eefee2fb9ed4ee9949eb9de6f69e9ebdb8b9e838c7bc9e684abf09e4cf888e9e3195dfd9e1622ca19dfa9f4de9ddf0b7179dc3673b09da7b2b0b9d8bedd879d7018b859d54335669d383db889d1c37e489d0021e049ce3fbb199cc7c55e29cab7eeba9c8f285fb9c72c1bff9c564b11f9c39c45b39c1d2da129c0086e949be3d038d9bc7099539baa3303b9b8d4c8999b70562bf9b534ff039b3639db49b1913f249afbde3a59ade98b869ac1437179aa3de6a69a8669a829a68e52f89a4b510559a2dad2e79a0ff9af999f2368d599d463cc799b68171899988f813997a8dfff995c7cf25993e5c5ce99202c4409901ecac198e39d99998c53f10c98a6d115f988853ad89869c6dba984b2aa49982c7f0c7980dc417797eef9c9a97d02027397b13734297923ef479773376c29754209f39734fa9179715c546e96f680c3596d72d0a996b7ca2099698580909678d6c7a9659466029639a6d649619f82db95fa3a6a095da6d8ec95ba919fa959aa6a02957aac93c955aa37e0953a8b625951a6444394fa2e27194d9e90e494b994fd2949931f709478bfff394583f18f9437af4789417108e293f662f0193d5a670793b4db125939400d8f937317c7793521fe0b93311927f931003a0292eedf4c492cdac2f492ac6a4c3928b19a5f9269ba3f592484c1b59226cf3cc920543a6791e3a95b391c2005dd91a048b11917e8257b915cad546913ac9a9d9118d75ab90f6d669b90d4c6d9690b2a8ac590907be54906e4086a904bf693090299e0ce900736f6c8fe4c15328fc23d2478f9faa6d28f7d092f98f5a596e38f379b2b58f14ce6958ef1f32a98ecf097158eac113fe8e890a9888e65f57d88e42d1f108e1f9ff548dfc5f8c68dd910b8b8db5b37c48d9247d938d6ecdd198d4b456778d27ae9d08d04097448ce055ef38cbc940fe8c98c3d838c74e54a48c50f867f8c2cfd3328c08f3add8be4dbd9e8bc0b5b938b9c814d98b783e98e8b53ed9d08b2f8e5bb8b0b20d6d8ae6a51018ac21b0928a9d82c3d8a78dc41e8a542784f8a2f648eb8a0a9360d89e5b3fcf89c0c664c899bca99c8976c09d98951a871c892c8217f89074d91b88e20ae0788bcba05a88975b02e8871edd9a884c728b58826e919588015185287dbabd0287b5f7fbc879036095876a65fa2874487cfb871e9b8b386f8a12df86d298b9486ac822e686865d8ea86602adb28639ea15486139b3e185ed3e56d85c6d360b85a05a5cd8579d34c585533e306852c9b0a18505e9da884df2aa2c84b85d63f8491821f0846a98d518443a1871841c9c36083f588e2e83ce678ec83a7383a8837ffae718358af9568331564658309eefac82e279b3b82baf671e829365363826bc6017824418d47821c5db0081f49494f81ccbd84081a4d87df817ce58388154e4956812cd5b458104b8e1180dc8e1c380b455666808c0ec058063ba2aa803b57a5f8012e732d7fea68d1f7fc1dc83d7f99424917f709a2237f47e40fb7f1f201227ef64e2a07ecd6e57c7ea4809be7e7b84f6e7e527b6927e2963f337e003e9557dd70b5007dadca23a7d847b1087d5b1e1717d31b337a7d083a7287cdeb3c807cb51f3877c8b7cc417c61cc6b37c380e2e17c0e420ce7be46807e7bba801f57b908a5367b6686a437b3c751207b12559ce7ae8284517abded0a97a93a3eda7a694cee47a3ee80c97a147548a79e9f4a2779bf661a27994c9afa796a1f630793f673447914a123578e9cd30378beeb5ad7893fba337868fe092783df28ca7812d92d977e7b1ebd77bc7cc73779139bfb7765e8d50773a8a070770f1d55876e3a2c0576b81a473768c83e9e7660dfa8376352d81e76096d76875dd9f85f75b1c3afd7585d9f3d7559e251a752ddcc8e7501c959374d5a802374a978c39747d3b9cd7450f08d874249795473f830b3973cbbbe80739f393217372a891573460a05373195d8d272eca328a72bfdad727293049827266206af72392e4f1720c2e43d71df2048971b2045cb7184da7f87157a2b06712a5cee970fd0939670cfa790270a237f217074ba5e870472ed4a70199553a6febeddac6fbe386926f9074fe06f62a39886f34c437d6f06d6db06ed8db8146eaad229a6e7cbad346e4e957d16e20622656df220cde6dc3d172e6d95741446d6708b106d388f4826d0a07d896cdb726146caccee126c7e1d5726c4f5dc236c20902126bf1b472e6bc2cab636b93d2e9f6b64cd0cf6b35b91e06b06971be6ad7670566aa828d946a78dc9646a49823b16a1a19c6669eaa336f69bb1e8b6698b8bc25695beada7692c3bd2768fc7ea8c68ccb35c2689cd9eb0686cf2540683cfc95a680cf8ae767dce69cf67acc65fa677c97f4f674c5b5b5671c1091466ebb795166bb50654668adb002665a576426629c58f865f92580b65c87735f6597baad96566efe5d653616dd065052f91564d43a01064a3362a46472240b5644103a24640fd4ed563de97ea963ad4c982637bf2f42634a8afc9631914afa62e7900b462b5fd0d862845bb466252abfdd6220ede7d61ef2170561bd46954618b5d548615965ac061275f99960f54b1b060c3282e46090f6d11605eb7014602c68bc85ffa0c00a5fc7a0cb55f95271a55f629eeb55f30083bf5efd6309d5ecaaf52a5e97ed1405e651c4b75e323cf695dff4f12e5dcc529de5d99479525d662df615d3305be25cffceeac5ccc897965c99356765c65d2b225c326156f5bfee15325bcb52a415b97b54705b64093935b304e77e5afc850035ac8accf65a94c5e295a60d03705a2ccbc9b59f8b897d59c4969e5599065da5595c2648e5927d7e6e58f37ab1658bf0ea56588a93bfb585609fd45821715af57ecc9d5a57b8136a257834e153574e79d3a571996a2356e4a47d956afa3628567a934da5645743ba56104629155db0912955a5bcf4b557061cbf553af794e55057e4bf54cff5eda549a5e7645464b7e26542f022e453f93d56453c36956b538d862be535793d2053219245652eb8182252b561847527f324875248f3ca55212a606151dc48f7c51a5dc9b6516f60ed05138d5e8851023b89d50cb91ccd5094d8ad7505e1027750273836a4ff050d6d4fb95a03b4f8253b8f4f4b3df234f1418ab34edce3df74ea59f8a94e6e4ba804e36e83354dff752804dc7f28164d90603af4d58be5004d210cbbe4ce94b79d4cb17a8524c7999d8f4c41a97084c09a946e4bd1995744b99799ca4b614a1204b290ab274af0bb78d4ab85c6004a7fed62e4a476e7c54a0edfa7149d640dde499d921b74964d35a6492c0495648f325c7048ba36e9c488137f82484828eca480f09c1a47d5da717479c9af6647634b4ac4729eb68d46f07b4ab46b6faea8467d6a4254643c94c4460a1802445d0565e44596845a3455ca1efe4522af19344e8abcfc44ae980d5447473cb9443a3f04043fff9b0443c5a3c9c438b3d4a04350c62a543163e64142dba5f0842a0fcc8e426642e66422b7842141f09cd5041b5b0983417ab3849413fa5930410486bc640c956f96408e1642b4052c4910401761dce3fdbee1ee3fa0694f73f64d366f3f292c5db3eed742bf3eb1aac9f3e75d02fc3e39e45583dfde73323dc1d8c0a3d85b8f5d3d4987ca73d0d453643cd0f130e3c948bb1f3c5814b0e3c1b8c2523bdef20613ba2464af3b6588eae3b28b9dd13aebd91893aaee69453a71e24723a34cc27e39f7a42d439ba6a4de397d1e804393fc0bae390250f4338c4cf22638873b3ba384995361380bdd07c37ce12a6937903608537524722c371445eb836d63258136980c5df3659d3f27361b890ad35dd2b9c3359ebb9b9356038fde3521a3b8034e2fbbe934a4410633465738363426932a833e79fefc33a899c76336980a56332a547da32eb1543f32abc2ebf326c5d692322ce4af031ed58b0d31adb961b316e06b4b312e409ca30ee670c530ae79f65306e794d1302e6502f2fee3d0a22fae0154a2f6db1d462f2d4e7b22eecd73a62eac4c0392e6bacc7f2e2af978a2dea320692da9566282d68667d12d276246a2ce649af72ca51ca7a2c63db1f12c22850572be11a4a42b9f9adce2b5e06ac62b1c5da7c2ada9fbdb2a98ccdcc2a56e4f342a14e7ef529d2d5bec2990ae4f5294e718e6290c1f69428c9b7cce28873aa5f2844a7e112801ff6a727bf412e1277c6d17c27398313026f6830af26b36ceaa2670409cc262cfe0ba25e9a521725a635c802562afe8d251f136d224db603dd2497964382453b5666240fbd8e623cbaea322387888be23434b2f822fef674822ba8a4112276067af22316b07821ecb7cbc21a7ecac52163098d5211e0e52820d8fadf32093cf164204e8ada220092e0cb1fc3b88f71f7e2a4361f388308f1ef2c2c011eace94831e66f68031e20ea4661ddac47881d9484f3d1d4e2b94d1d07b83761cc12ab6e1c7a82ee01c33c0b6a1bece3ea21ba5ec6101b5ed9f321b17ac7791ad063c4b1a88ffaff1a41800e119f9e4b2e19b22d715196a5a1b719226a82518da5e763189235c631849f040718018db2117b90de70177070aa11727b5c5016dedd0031695e622d164cd0f2c16039d34915ba4aab51570d918b1527483ce14dd97d661493c7a231449d75b713ffc6bbb13b5957a8136b434d91320cfe8912d63afd1128b843a71240ab4de11f5afe2111aa919f3115f502ae1113eb28010c862368107cb4f351030e2f830fe4ebdb90f98cf3050f4c8c85a0f002366b0eb3935a90e66dbe400e19fc8100dccf4aac0d7fc3d510d32696e40ce4e4dec0c97358890c495ac700bfb53ee10bad204a20b5ebf1f10b102fa7e0ac17115e0a72828fe0a236331609d41209909848e1a40934d656808e4e9a150894c6cc108446c94b07f3d9a3807a30c88d075203ba30700bd8f006af383cd065d71d29060b6833405b9190f5056681dc805139fcbf04c06fbdc046cee31504191731003c4e63770370560ba031b608f902c5fe79f027026edb0219ced8701c2e7e6c016b5ea3b011316aba00b9e167f005f5e100000000000 (Nat.mul 36 i)) 68719476736)
def twoThirds:ℕ→ℕ:=(fun i:ℕ=>Nat.mod (Nat.shiftRight 0xbe9c54b7cf90d6f972d85f1e715be1d0cb7bfa682f775635edebd6bd9d9a17afb6daf57742de9ef40bd1dfc979fc1d2f37876de5f151bc9e33f78fc762f178fdde1f208bc1e40177fc78aef78d6dddf164bb9e20976fc23aed78015d9ef61bb1dd5375fb76eeb767c5d5ebfeba9d5dd74fa722e974465d1e73aba1cba373f914ae7715edcde111b99bea172f75dee56dc4dc9d984b91aed171f54dae369775c5d08eb899c3370f2e32e16474dc1c630b8186bf6ff01e2df5ebd5bdba65b796e756eecfdedd584f5b9ad2eb71534f6de9822db5129db59e87b6935476ce5aa2d9494bdb18e6eb61145d6be175ad740b3dad7ce1b58f0896adce3ed53761da969dfb50c9c969d7f46d32d53da55565b48a01968d2a6ed122895a13f71b40737367ccfa6cf1700d9d2802b3843d566c6eeacd0ab9d990f13b30113965c0832cafdb2d94f4a5b27db9b64b9b76c8efea590d8b4b1fa2f763b28a6c6e16058cbb3db17674762aafc2c4d2125889c40b0f288761a30bac2c2005847bb9b06e6b5609ab8ac0b128d8059a7afea1c95f92026be9f8a57c3607af659c15e88e82bc8d2457810d6aee0e975d7f69eba79f4d73ea12ae5c0455c75866b865fb56fc1b9add6ec95b6b3d2b6513656b97c9ad51a1b5a608deb43ba45676c3faccc239595577eb225445633f18ac4671b5849fa6b00e1555f1052abc08bf573e14eadf61655adfeaab3a71f5631c66abdd44d56addfaab423555250eea9c3a0d527a2daa2d9fd5417ed2a7a92854e44d1a9a6e6f530a60ea58dda54a0dcaa91ff8b51fc696a371b5545d514a898d4550ee05aa154b7d419aaca81179d4fdf3569f36e0d3d5e91a789e8b4ecff7e9d182e53920bfa70220b4dc04c29af89fd34e133a67a2174cb031a98d8335309feba5f1ea74b9fa7e96b6e7d2c5ce3a5697b74a8eade9494bb528181aa4e0d43497d42e9271acd23d18ba457f41486b666904dbad1f8934a3cedaf47591768e28e351b3f13a34588546465568c0325d16f323a2bbfbf45331f689dc7fd12a563a232355441f74e87b4efd0e55cea1a833f430b54e858c74d0a0462a11df7b41f6bea83630d505b11ca09380140e1b1a8138b75015bf8a008cc93fcc2c67f0d70cfd04f39f7ddcd3eb62ee7ce1394f8ac0a9ef2b073d9fb7e7ab40dcf451399e674733c88c667885edceff47e9ddba053b7159e7656d74eb95d59d4fbbb3a5971a7426c7ce7353a9cc398b39410c671f5bece2d2aa9c3736f38282966fc3b9cde6e219baa95f370ec7a6d90b6cda079c9b1db5735f4e6a6b5cb4cd59f179a9094d34da8526927b14d1348f9a0333933bfa2666f1aacccc800997591732a43d264ba9f4c8596698e7adb318854e62828ccc3e8bd9859881306be8a6049714bf760297cb1ff2f4ef725e0f4bcbb0130973c7512e317f65bd4194b68a4496ad8692d1380e5997d7cb21139961e5452bf4fa2575a85cad960d958edd92ad5ea2551c214a918b994ff21d29b650252dca7ca4993c946f20b28962ae509c17ca0178f93ded99277579a4e5a6e49b93af934e4bf26543ae4c17a9c970d9892bd77325326da49d3c7c928545922c5ad2410112478ec6c8dfab2919af6522ed23a4548a34896dda910949121c9a4a43015c484deb8907752920a592e40b8eec804d498fe51231f80ece3e6f5847bb9878f528751e5bb1a3c2496c77236e8ebfb151d35e0239d8a7c728af98e2c8fb1c0f76a378b8946df0238d9921d1ae874a353d37c6952e78d0566f19c0d8632edb1c64b33f8c715e91898a0a309cf446011288bdd081176fcc22e4afcc5b6c9b8b4862b164659e2bf7c8c56c5948ab36dd151c48229a3554521c0c8a1e28d13f195e274da044d7000898892f12c641a24f6a6448c16988f2ab9119a49e229e64c441041885c721106dad62044d8c3f5c8387c5e590f406aa1de9ffc3aa62a872f0570e128061b8dd6c35ed2f8697d0d0ce3ece19305ac31318d86004730bb4aee16d188c2c733d856867b0a84c4a14715dc27b23984d031909542ca120fd6c22ee7c8437a3f0822e5a0facf041e27ff839ebe306f0eda0d48a7c195ebb83057f505be4320ae2f941492aa826be6b048ae4e087be1c0fc3c681d1f370356d0a06135e40af2078137a4b022205203a96ac061d67809cf9900ec806013e0440145e08001f12ffb640dfed1273fc6b697f668aafe7f449fc62cfbf78dfc7ecac54fd4789df9f2fa3f2ad927e2e9fefc0f0edf781a3bedca227d9219afad5d19f50ec7be8e3a67cf531af99bd05f29a62be3fa167c57e6cf861095f02470bdf0d6b7bba384f7257a1edacedbda1d9b7b1c252f5e920deb33d5bd52a9f7a7dac2f4abfbde8b924bd0347079decc6f36e089e63cd6bcb3b04793f84cf22f451e3bee73c63e53789fd46f0efaf9e13f51bc13e5477ffb9eefaf455debe12bbc3aff775f346ee6e045dc3b24bb7344a76be42aed2bea5d9b683bb22a2d761ce38ebe8f51d7302abad1c9e757b15eeaa5225d4a8153a80b9474d8d8ae9606f5d21e3eba2f70474362a4e81ad9dcf92a1b9ddee6739309ce6d45f9cd0539b98c32e72ef75ee58cfd9ca7601393a3d3724b6d4e444b15c7e4f338e80cb71a6ee8e2fb789c5520a3895a0a7101f88e1b1505c2bd413842f86705c89ae066361c02692b7f01346fb6a0cdf1a269bd8df8379cf086f103c4ddcd1f5baf36cb7498f76e695acdc7f1d5b856eab6f5ef56dc1facdb301d9b5b86b36a20f66d1a1acd9e01d1b317e9364deee6c71b92d88f18db0755d35f98d06bc8d48d73d0d5add0c235a4e906b1f6b0d5e9f79ab2a10355001f6a757b4d495d45a8814234fad7269cb036d340a01a5d65034a567a692001cd1ea575a32933344fb29687474ad092f6da079e533f9b7167c85a2cf3a7a99dc85db3a3744671bb08cde0df19b1495b34ce92666e75ecc86209985e8632f614c65c0a82cb2a3b595a626b29ef62651245ac9cd2ad92eb6f32478c664634c0c86eebd902e5831efd6563b3b98c70f7998d6ed8b197d2f63038bcc5aecfd8aace8b13f8146252c0ec44cea987e87eb0e6e0061a1566c2e9c51852192b08dee460ef4a2c1855b182581ab034aab603c99cc01fa797f8c0d2fdb1435f8942ebeb8a5d7cbd612f812985ed5432bd5050d79ec0c2f26e975e2097cbbe6a3d7718042ecc52a5d6b3e8ba7b99574413f2e7163d5cb5348b90f2c17167b1ae161bb5bfe770b7a15696e8b50adba78c5b47036b6321356bac11ad5e79b5a8ed6ab4c15c968c9e82d021cf59d5edeb34f2c165e4c82ca5611591c462b1db7bd62fca62c484475861dc0b06645d6011752beac5957a6acaaeef8315d2327ab8ce2c56eab48ad772d55a31b02b2e9a5562df04abfd3dd573d01aacfea755705c4aa81ad154450daa70d1754b1f52a90473d5149c52a114d753f2b70a7858b14e4b18a9b15c853329e2a604ea94b48f9a950fcb5271a66a4828a548435728f02c051afcbca2fe629453a20a88ee8450ed0a2a1786a5422d45282d2f550295d09ff098d3f1cb327cafef4f64bfe9e66e513c0857a76854e4e9f2e29cdb45d38f02027052eb4dd8a2e9b4db1135d3f8a6a189e4d1119299be1cd32b3cd263d63e4c488be982c7e92f8f88a5d8ba24b7ef589698cbd2c6715257389c4ab450a9502f91293a5ba50dcff49e8976936afa926094524a789c491bc3e91d0c4522d3b9a440b42484dcfe90344a11f999ea3d94bd477eb4e8e957e91c5adaa3714d846ae6c28cf45411917522308b5b45dceec8b50bcd15cee8229f80e450a35689aaa9d12817fa235ab4443638a88020bd0f2ef9a1cb30f4360f048656d310bd73521600dd428a54684a8ee9087a1120f43da41b25c082f84d105176a2087bbf40d8fe88144dc501af1b201a8423ffe3247f8e898fe40fe1fac9133f21ed67dd5404faccea1f3dde33e4425a7c18ebcf752b51ece65a3d64d007a59764f3d2321e5e2203c83e167896c8cf04b339ded0d53ba14d876d0ca8ecbd871d7b2163abd0807507628e928fa1d0857a39d7038733a75ce58d551c94a9338ef3207169e7ce1ea5f1c200ec380584c6f959a8de3fdb9baa80a3719ec26dbd6e8da8d899b33f6a362c5786be141cd6d3251abc681353cb566a00f10d310661a43cbe344af32681c564cf44ff19ca1833356fcc6633494cb709e994f42a3260bd664459f0c792ed18d340231681e46253298c3ab8d985604d306d074605bb7cbfba1b97d78402f6f5ea5e5f150bbbe2c9757aff2e6f0885c5d08cb7b74c96d67a12d6be705a55564b3a5001653d292c65d9e5847bb8af86c095cfa842b5cbe45633f18ab5bfd1549e8b2a506e45419aaca7241794c27fa2940c0c51f8934a2de641439573282d88e4fd04f09e8a2713ae57527169544da079c9a2691932165925fbb004b68a4495b2c1929264f24dc9d64928544912dbb120135223b91b646df0208c9667916db262290e06448c16887eb9010d7b4b216399e422ee7c832bd7103f0f12030eb23fc6b687e55b20fa38e91ef86b43d52a9c7967608f04f951db9a243ad1c9c745ee08e630cb1c740643842f846f39e10dbd7bd1b26f7635a4e9069f5ae0d13eca19d1ba232f614c648f188c65f4b18737003034aa85f02530bb314a170b0dc2d5e798594ac20afab1615974d22a70d145362b90a3c0b0141697a276854c4d431389762e81286e7e2440b4046e29b08a7e0310e598620f43d840350807cf7780f2f1101d7b21439295206eaa020d5e34019ca18031a68005f5e100b6b3d015cfa842984ff04eb95d0949326116db24207e1e03c13e506debde0c65f4815f562825d8ba03e7bbc05f5e1007827c8000000 (Nat.mul 27 i)) 134217728)
theorem thirdRoots:Roots 1024 100000000 3 thirdR thirdP:=
 rootsCheck.sound (by decide) (by decide) (by decide+kernel)
theorem fourthRoots:Roots 1024 100000000 4 fourthR fourthP:=
 rootsCheck.sound (by decide) (by decide) (by decide+kernel)
theorem twoThirdsValid:rankTest 1024 100000000 twoThirds=true:=by decide+kernel
end Iris71.Certificate.Data
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCoarseFit -/
namespace Iris71.Certificate
set_option maxHeartbeats 1250000
structure CoarseFit(s r T k:ℚ):Prop where
 low:0≤r
 high:r<s
 scale:0<T
 pos:0≤k
 bound:T^2≤k*(s-r)
variable{s r T k w p ρ q x a b:ℚ}
theorem CoarseFit.pre(H:CoarseFit s r T k)
  (hw:0≤w)(hw':w≤1)(hr:w^4≤ρ)(hp:0≤p)(hc:(1-p^2)^3≤ρ)
  (h:k*(1-w^2)≤ s-r):
  CoarseCheck T s r ρ (min s (r+T*p)) w (1-p^2):=by
 have hsr:=H.high
 have ht:=H.scale
 have h₁:=sub_pos.mpr H.high
 have hs:=H.low.trans_lt H.high
 refine⟨le_min hsr.le (le_add_of_nonneg_right (by positivity)),hr,hc,hw,hw',
  sub_le_self _ (sq_nonneg _),?_,?_⟩
 · intro hl
   have h':r+T*p<s:=lt_of_not_ge (fun hge=>
    hl.not_ge (le_min le_rfl hge))
   rw[min_eq_right h'.le]
   exact le_of_eq (by ring)
 · rw[max_eq_right (min_le_left _ _),div_self hs.ne']
   have h₂:0≤1-w^2:=by nlinarith only[hw,hw']
   have h₃:=mul_le_mul_of_nonneg_right H.bound h₂
   have h₄:=mul_le_mul_of_nonneg_right h h₁.le
   linarith only[h₃,h₄]
def highRoot(a b q:ℚ):ℚ:=
 a/2+(a^2+4*b+q^2)/(4*q)
theorem highRoot.ge(_ha:0≤a)(hb:0≤b)(hq:0<q):
  a≤highRoot a b q:=by
 unfold highRoot
 field_simp
 linarith only[sq_nonneg (a-q),hb]
theorem highRoot.upper(hq:0<q):
  a*highRoot a b q+b≤highRoot a b q^2:=by
 unfold highRoot
 field_simp
 linarith only[sq_nonneg (a^2+4*b-q^2)]
theorem highRoot.above(ha:0≤a)(hb:0≤b)(hq:0<q)(hs:0<s)
  (hl:s^2≤a*s+b):s≤highRoot a b q:=by
 by_contra! hh
 have h₁:=highRoot.ge ha hb hq
 have h₂:0<s+highRoot a b q-a:=by linarith only[h₁,hs]
 have h₃:=mul_pos (sub_pos.mpr hh) h₂
 linarith only[h₃,highRoot.upper (a:=a) (b:=b) hq,hl]
def highModel(s r k w q:ℚ):ℚ:=
 highRoot (r+k*(1-w)) (k*(1-w)*s*w) q
theorem CoarseFit.post(H:CoarseFit s r T k)
  (hw:0≤w)(hw':w≤1)(hr:w^4≤ρ)(hρ:0≤ρ)(hq:0<q)
  (h:s-r≤k*(1-w^2)):
  CoarseCheck T s r ρ (highModel s r k w q) w 0:=by
 let a:=r+k*(1-w)
 let b:=k*(1-w)*s*w
 let x:=highRoot a b q
 have hs:=H.low.trans_lt H.high
 have hk:=H.pos
 have hw₀:=sub_nonneg.mpr hw'
 have ha:0≤a:=add_nonneg H.low (mul_nonneg hk hw₀)
 have hb:0≤b:=by unfold b;positivity
 have hlow:s^2≤a*s+b:=by
  unfold a b
  linarith only[mul_le_mul_of_nonneg_right h hs.le]
 have hxs:s≤x:=highRoot.above ha hb hq hs hlow
 have hx:=hs.trans_le hxs
 have hu:a*x+b≤x^2:=highRoot.upper hq
 have hbound:k*((1-w)*(1+s/x*w))≤x-r:=by
  unfold a b at hu
  field_simp
  linarith only[hu]
 change CoarseCheck T s r ρ x w 0
 refine⟨H.high.le.trans hxs,hr,by simpa using hρ,hw,hw',zero_le_one,?_,?_⟩
 · exact fun hlt=>False.elim (hlt.not_ge hxs)
 · rw[max_eq_left hxs]
   have h₁:=mul_le_mul_of_nonneg_right H.bound
    (show 0≤(1-w)*(1+s/x*w) by positivity)
   have h₂:=mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr H.high.le)
   linarith only[h₁,h₂]
end Iris71.Certificate
/- IrisQuad -/
namespace Iris71.Certificate
variable{n S l r:ℕ}{R P U V:ℕ→ℕ}
def quadCheck(n S:ℕ)(R U V:ℕ→ℕ):Bool:=
 monoN n U && monoN n V && allN n fun i=>
  decide (cell U i=S-cell R i∧cell V i=cell U i^2)
structure Quad(n S:ℕ) (R P U V:ℕ→ℕ):Prop where
 roots:Roots n S 4 R P
 up:monoN n U=true
 vp:monoN n V=true
 first:∀i<n,rat S (cell U i)=1-rat S (cell R i)
 second:∀i<n,rat (S^2) (cell V i)=(1-rat S (cell R i))^2
theorem quadCheck.sound(H:Roots n S 4 R P)(h:quadCheck n S R U V=true):
  Quad n S R P U V:=by
 simp only[quadCheck,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
 have hu:∀i<n,rat S (cell U i)=1-rat S (cell R i):=by
  intro i hi
  rw[(h.2 i hi).1,rat_sub (H.root i hi).1]
  have hs:0<(S:ℚ):=by exact_mod_cast H.scale
  unfold rat
  rw[div_self hs.ne']
 refine⟨H,h.1.1,h.1.2,hu,?_⟩
 intro i hi
 rw[(h.2 i hi).2,←hu i hi]
 unfold rat
 rw[Nat.cast_pow,Nat.cast_pow,div_pow]
def quadSum(T₀ s v k q m u w:ℚ):ℚ:=
 (2*q*((2*T₀+v)*m+k*u)+m*(v^2+q^2)+2*v*k*u+k^2*w+4*k*s*(u-w))/(4*q)
theorem Quad.integral(H:Quad n S R P U V)
  (hlr:l≤r)(hr:r≤n)(T₀ s v k q:ℚ)(hq:0<q):
  segment l r (fun j=>T₀+highModel s v k (rat S (cell R j)) q) =
   quadSum T₀ s v k q ((r:ℚ)-l) (rat S (diff U l r)) (rat (S^2) (diff V l r)):=by
 let a:=T₀+v/2+(v^2+q^2)/(4*q)
 let b:=k/2+(2*v*k+4*k*s)/(4*q)
 let c:=(k^2-4*k*s)/(4*q)
 calc
  _=segment l r (fun i=>a+b*rat S (cell U i)+c*rat (S^2) (cell V i)):=by
   refine segment_eq hlr fun i _ hi=> ?_
   rw[H.first i (hi.trans_le hr),H.second i (hi.trans_le hr)]
   unfold highModel highRoot a b c
   field_simp
   ring
  _=_:=by
   rw[segment_add,segment_add,segment_const,segment_mul,segment_mul,
    segment_cells S H.up hlr hr,segment_cells (S^2) H.vp hlr hr]
   unfold a b c quadSum
   field_simp
   ring
variable{m T₀ s z v T k q:ℚ}{L:Layers m}
theorem Quad.post_segment(H:Quad n S R P U V)(M:Coarse L T₀ s z T)
  (F:CoarseFit s v T k)(h₀:0≤T₀)(hz:z≤T₀+v)(hq:0<q)
  (hlr:l<r)(hr:r≤n)
  (h:s-v≤k*(1-rat S (cell R (r-1))^2)):
  segment l r (L.density n) ≤
   quadSum T₀ s v k q ((r:ℚ)-l) (rat S (diff U l r)) (rat (S^2) (diff V l r)):=by
 rw[←H.integral hlr.le hr _ _ _ _ _ hq]
 apply segment_le hlr.le
 intro i _ hi
 have hin:=hi.trans_le hr
 have hw:=H.roots.monoR (show i≤r-1 by omega) (show r-1<n by omega)
 have h':=h.trans (mul_le_mul_of_nonneg_left
  (sub_le_sub_left (pow_le_pow_left₀ (rat_nonneg _ _) hw 2) _) F.pos)
 have hc:=F.post (rat_nonneg _ _) (H.roots.rle hin) (H.roots.root i hin).2
  (strip_nonneg _ _) hq h'
 have hF:=F.high
 have hv:=F.low
 have Hc:=M.width (hv.trans_lt hF) h₀ (le_add_of_nonneg_right hv) hz
  (by linarith only[hF]) (strip_nonneg n i) (by rw[show T₀+v-T₀=v by ring];exact hc:
    CoarseCheck T s (T₀+v-T₀) (strip n i) (highModel s v k (rat S (cell R i)) q)
     (rat S (cell R i)) 0)
 exact L.density_le Hc
theorem Quad.pre_segment(H:Quad n S R P U V)(M:Coarse L T₀ s z T)
  (F:CoarseFit s v T k)(h₀:0≤T₀)(hz:z≤T₀+v)
  (hlr:l<r)(hr:r≤n)
  (h:k*(1-rat S (cell R l)^2)≤ s-v):
  segment l r (L.density n)≤((r:ℚ)-l)*(T₀+v)+T*rat S (diff P l r) ∧
  segment l r (L.density n)≤((r:ℚ)-l)*(T₀+s):=by
 have hW:∀i,l≤ i→i<r →
   L.density n i≤T₀+min s (v+T*rat S (cell P i)):=by
  intro i hli hi
  have hin:=hi.trans_le hr
  have hw:=H.roots.monoR hli hin
  have h':=(mul_le_mul_of_nonneg_left
   (sub_le_sub_left (pow_le_pow_left₀ (rat_nonneg _ _) hw 2) 1) F.pos).trans h
  have hc:=F.pre (rat_nonneg _ _) (H.roots.rle hin) (H.roots.root i hin).2
   (rat_nonneg _ _) (H.roots.endpoint i hin).2.2 h'
  have hF:=F.high
  have hv:=F.low
  have Hc:=M.width (hv.trans_lt hF) h₀ (le_add_of_nonneg_right hv) hz
   (by linarith only[hF]) (strip_nonneg n i) (by rw[show T₀+v-T₀=v by ring];exact hc:
     CoarseCheck T s (T₀+v-T₀) (strip n i) (min s (v+T*rat S (cell P i)))
      (rat S (cell R i)) (1-rat S (cell P i)^2))
  exact L.density_le Hc
 constructor
 · calc
    _≤ segment l r (fun i=>(T₀+v)+T*rat S (cell P i)):=by
     apply segment_le hlr.le
     intro i hi hj
     rw[add_assoc]
     exact(hW i hi hj).trans (add_le_add_right (min_le_right _ _) _)
    _=_:=by
     rw[segment_add,segment_const,segment_mul,segment_cells S H.roots.pp hlr.le hr]
 · rw[←segment_const]
   exact segment_le hlr.le fun i hi hj=>
    (hW i hi hj).trans (add_le_add_right (min_le_left _ _) _)
end Iris71.Certificate
/- IrisCheckCoarse -/
namespace Iris71.Certificate
variable {S n T₀ s v T k q l r u w : ℕ} {R P «X» U V : ℕ → ℕ}
set_option maxHeartbeats 1250000
def quadNum(S T₀ s v k q m u w:ℕ):ℕ:=
 2*q*S*((2*T₀+v)*m*S+k*u)+m*(v^2+q^2)*S^2 +
 2*v*k*S*u+k^2*w+4*k*s*(S*u-w)
def postCost(S T₀ s v k q m u w:ℕ):ℕ:=
 ceiling (quadNum S T₀ s v k q m u w) (4*q*S^2)
theorem postCost.sound(hS:0<S)(hq:0<q)(hlr:l≤r):
  quadSum (rat S T₀) (rat S s) (rat S v) (rat S k) (rat S q)
   ((r:ℚ)-l) (rat S u) (rat (S^2) w) ≤
   rat S (postCost S T₀ s v k q (r-l) u w):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hq':0<(q:ℚ):=by exact_mod_cast hq
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr (show S*u≤(S*u-w)+w by omega)
 simp only[Nat.cast_add,Nat.cast_mul] at hh
 have hkw:=mul_le_mul_of_nonneg_left hh (show 0≤(k:ℚ)*s by positivity)
 unfold postCost
 apply le_trans _ (rat_ceil (by positivity:0<4*q*S^2))
 unfold quadSum rat quadNum
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hlr,Nat.cast_ofNat]
 field_simp
 linarith only[hkw]
def preOK(S s v k w:ℕ):Bool:=
 decide (k*S^2+v*S^2≤ s*S^2+k*w^2)
def postOK(S s v k w q:ℕ):Bool:=
 decide (0<q∧s*S^2+k*w^2≤k*S^2+v*S^2)
theorem preOK.sound(hS:0<S)(h:preOK S s v k w=true):
  rat S k*(1-rat S w^2)≤rat S s-rat S v:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr (of_decide_eq_true h)
 push_cast at hh
 unfold rat
 field_simp
 linarith only[hh]
theorem postOK.sound(hS:0<S)(h:postOK S s v k w q=true):
  0<q∧rat S s-rat S v≤rat S k*(1-rat S w^2):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 unfold postOK at h
 obtain⟨hq,hr⟩:=of_decide_eq_true h
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hr
 push_cast at hh
 refine⟨hq,?_⟩
 unfold rat
 field_simp
 linarith only[hh]
def coarseTest(S s v k:ℕ)(R:ℕ→ℕ)(l r t q:ℕ):Bool:=
 if t=0 then true else if t≤2 then preOK S s v k (cell R l)
 else postOK S s v k (cell R (r-1)) q
def coarseCost (S T₀ s v T k : ℕ) (P «X» U V : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
 if t = 0 then diff «X» l r
 else if t≤2 then
  if t=1 then endCost S (T₀+v) T (diff P l r) l r else (r-l)*(T₀+s)
 else postCost S T₀ s v k q (r-l) (diff U l r) (diff V l r)
-- [ag1 esp_quinticrows_nat: coarseCheck]
private theorem cc_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem cc_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem cc_sub(a b:ℕ):Nat.sub a b=a-b:=rfl
private theorem cc_div(a b:ℕ):Nat.div a b=a/b:=rfl
private def coarseLoopFast(n lim S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4:ℕ)
  (R P «X» U V : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0,l,_,_,acc=>Nat.beq l n && Nat.ble (Nat.add acc 1) lim
 | rem+1,l,hdr,args,acc=>
  let r:=Nat.land hdr 2047
  let t:=Nat.land (Nat.shiftRight hdr 11) 3
  let q:=Nat.land args 34359738367
  let ok:=
   match t with
   | 0=>true
   | 1=>
    let w:=Nat.sub (R (Nat.add l 1)) (R l)
    Nat.ble kv2 (Nat.add ss2 (Nat.mul k (Nat.mul w w)))
   | 2=>
    let w:=Nat.sub (R (Nat.add l 1)) (R l)
    Nat.ble kv2 (Nat.add ss2 (Nat.mul k (Nat.mul w w)))
   | _=>
    let w:=Nat.sub (R r) (R (Nat.sub r 1))
    Nat.ble 1 q && Nat.ble (Nat.add ss2 (Nat.mul k (Nat.mul w w))) kv2
  let c:=
   match t with
   | 0 => Nat.sub («X» r) («X» l)
   | 1=>
    let num:=Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))
    Nat.div (Nat.add num (Nat.sub S 1)) S
   | 2=>Nat.mul (Nat.sub r l) t0s
   | _=>
    let m:=Nat.sub r l
    let u:=Nat.sub (U r) (U l)
    let w:=Nat.sub (V r) (V l)
    let su:=Nat.mul S u
    let qn:=
     Nat.add
      (Nat.add
       (Nat.add
        (Nat.add
         (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul t2v m) S) (Nat.mul k u)))
         (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) s2))
        (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
       (Nat.mul k2 w))
      (Nat.mul ks4 (Nat.sub su w))
    let den:=Nat.mul (Nat.mul 4 q) s2
    Nat.div (Nat.add qn (Nat.sub den 1)) den
  Nat.ble (Nat.add l 1) r && Nat.ble r n && ok &&
  coarseLoopFast n lim S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4 R P «X» U V rem r
   (Nat.shiftRight hdr 13) (Nat.shiftRight args 35) (Nat.add acc c)
def coarseCheck (n S M T₀ s v T k p : ℕ) (R P «X» U V : ℕ → ℕ) : Bool :=
 let bl:=Nat.land p 15
 let s2:=Nat.mul S S
 let ss2:=Nat.mul s s2
 let kv2:=Nat.mul (Nat.add k v) s2
 let t2v:=Nat.add (Nat.mul 2 T₀) v
 let t0s:=Nat.add T₀ s
 let k2:=Nat.mul k k
 let ks4:=Nat.mul (Nat.mul 4 k) s
 coarseLoopFast n (Nat.mul n M) S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4 R P «X» U V bl 0
  (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0
private theorem coarseLoopFast_sound {n lim S T₀ s v T k : ℕ} {R P «X» U V : ℕ → ℕ}
  {f:ℕ→ℚ}(hS:0<S)
  (h0 : ∀ l r, l < r → r ≤ n → segment l r f ≤ rat S (diff «X» l r))
  (h1:∀l r,l<r→ r≤n→(k+v)*(S*S)≤ s*(S*S)+k*(cell R l*cell R l) →
   segment l r f≤rat S (ceiling ((r-l)*(T₀+v)*S+T*diff P l r) S))
  (h2:∀l r,l<r→ r≤n→(k+v)*(S*S)≤ s*(S*S)+k*(cell R l*cell R l) →
   segment l r f≤rat S ((r-l)*(T₀+s)))
  (h3:∀l r q,l<r→ r≤n→0<q→s*(S*S)+k*(cell R (r-1)*cell R (r-1))≤(k+v)*(S*S) →
   segment l r f≤rat S (ceiling (2*q*S*((2*T₀+v)*(r-l)*S+k*diff U l r) +
    (r-l)*(v*v+q*q)*(S*S)+2*v*k*(S*diff U l r)+k*k*diff V l r +
    4*k*s*(S*diff U l r-diff V l r)) (4*q*(S*S))))
  (rem l hdr args acc:ℕ)
  (h:coarseLoopFast n lim S T₀ s v T k (Nat.mul S S) (Nat.mul s (Nat.mul S S))
   (Nat.mul (Nat.add k v) (Nat.mul S S)) (Nat.add (Nat.mul 2 T₀) v) (Nat.add T₀ s)
   (Nat.mul k k) (Nat.mul (Nat.mul 4 k) s) R P «X» U V rem l hdr args acc = true) :
  (∑j∈Finset.range n,f j)-(∑j∈Finset.range l,f j)+rat S acc<rat S lim:=by
 induction rem generalizing l hdr args acc with
 | zero=>
  unfold coarseLoopFast at h
  rw[Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with ⟨rfl,hacc⟩
  rw[sub_self,zero_add]
  have hS':0<(S:ℚ):=by exact_mod_cast hS
  rw[rat,rat,div_lt_div_iff_of_pos_right hS']
  have hlt:acc<lim:=by change acc+1≤lim at hacc;omega
  exact_mod_cast hlt
 | succ rem ih=>
  unfold coarseLoopFast at h
  dsimp only at h
  rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  rcases h with ⟨⟨⟨hlr,hrn⟩,hok⟩,hrec⟩
  set r:=Nat.land hdr 2047
  set q:=Nat.land args 34359738367
  have hlt:l<r:=by change l+1≤r at hlr;omega
  have hih:=ih r _ _ _ hrec
  clear hrec
  generalize Nat.land (Nat.shiftRight hdr 11) 3=tv at hok hih
  match tv with
  | 0=>
   change (∑j∈Finset.range n,f j)-(∑j∈Finset.range r,f j) +
    rat S (Nat.add acc (Nat.sub («X» r) («X» l))) < rat S lim at hih
   have hseg:=h0 l r hlt hrn
   unfold segment diff at hseg
   rw[cc_add,cc_sub,rat_add] at hih
   linarith only[hih,hseg]
  | 1=>
   change Nat.ble (Nat.mul (Nat.add k v) (Nat.mul S S))
    (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l)))))=true at hok
   change (∑j∈Finset.range n,f j)-(∑j∈Finset.range r,f j) +
    rat S (Nat.add acc (Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))) (Nat.sub S 1)) S))<rat S lim at hih
   have hp:(k+v)*(S*S)≤ s*(S*S)+k*(cell R l*cell R l):=by
    rw[Nat.ble_eq] at hok;simp only[cc_add,cc_mul,cc_sub] at hok;exact hok
   have hc:Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))) (Nat.sub S 1)) S =
     ceiling ((r-l)*(T₀+v)*S+T*diff P l r) S:=by
    unfold ceiling diff;simp only[cc_add,cc_mul,cc_sub,cc_div];congr 1;omega
   have hseg:=h1 l r hlt hrn hp
   rw[←hc] at hseg
   unfold segment at hseg
   rw[cc_add,rat_add] at hih
   linarith only[hih,hseg]
  | 2=>
   change Nat.ble (Nat.mul (Nat.add k v) (Nat.mul S S))
    (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l)))))=true at hok
   change (∑j∈Finset.range n,f j)-(∑j∈Finset.range r,f j) +
    rat S (Nat.add acc (Nat.mul (Nat.sub r l) (Nat.add T₀ s)))<rat S lim at hih
   have hp:(k+v)*(S*S)≤ s*(S*S)+k*(cell R l*cell R l):=by
    rw[Nat.ble_eq] at hok;simp only[cc_add,cc_mul,cc_sub] at hok;exact hok
   have hseg:=h2 l r hlt hrn hp
   unfold segment at hseg
   rw[cc_add,cc_mul,cc_sub,cc_add,rat_add] at hih
   linarith only[hih,hseg]
  | _+3=>
   change (Nat.ble 1 q && Nat.ble (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R r) (R (Nat.sub r 1))) (Nat.sub (R r) (R (Nat.sub r 1))))))
    (Nat.mul (Nat.add k v) (Nat.mul S S)))=true at hok
   change (∑j∈Finset.range n,f j)-(∑j∈Finset.range r,f j) +
    rat S (Nat.add acc (
     let m:=Nat.sub r l
     let u:=Nat.sub (U r) (U l)
     let w:=Nat.sub (V r) (V l)
     let su:=Nat.mul S u
     let qn:=
      Nat.add
       (Nat.add
        (Nat.add
         (Nat.add
          (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 T₀) v) m) S) (Nat.mul k u)))
          (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) (Nat.mul S S)))
         (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
        (Nat.mul (Nat.mul k k) w))
       (Nat.mul (Nat.mul (Nat.mul 4 k) s) (Nat.sub su w))
     let den:=Nat.mul (Nat.mul 4 q) (Nat.mul S S)
     Nat.div (Nat.add qn (Nat.sub den 1)) den))<rat S lim at hih
   rw[Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hok
   simp only[cc_add,cc_mul,cc_sub] at hok
   have hqpos:0<q:=by omega
   have hpost:s*(S*S)+k*(cell R (r-1)*cell R (r-1))≤(k+v)*(S*S):=by
    have hr1:r-1+1=r:=by omega
    have hcR:cell R (r-1)=R r-R (r-1):=by
     unfold cell diff;rw[hr1]
    rw[hcR];exact hok.2
   have hdenpos:0<4*q*(S*S):=by positivity
   have hc:(let m:=Nat.sub r l
     let u:=Nat.sub (U r) (U l)
     let w:=Nat.sub (V r) (V l)
     let su:=Nat.mul S u
     let qn:=
      Nat.add
       (Nat.add
        (Nat.add
         (Nat.add
          (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 T₀) v) m) S) (Nat.mul k u)))
          (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) (Nat.mul S S)))
         (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
        (Nat.mul (Nat.mul k k) w))
       (Nat.mul (Nat.mul (Nat.mul 4 k) s) (Nat.sub su w))
     let den:=Nat.mul (Nat.mul 4 q) (Nat.mul S S)
     Nat.div (Nat.add qn (Nat.sub den 1)) den) =
     ceiling (2*q*S*((2*T₀+v)*(r-l)*S+k*diff U l r) +
      (r-l)*(v*v+q*q)*(S*S)+2*v*k*(S*diff U l r)+k*k*diff V l r +
      4*k*s*(S*diff U l r-diff V l r)) (4*q*(S*S)):=by
    unfold ceiling diff
    dsimp only
    simp only[cc_add,cc_mul,cc_sub,cc_div]
    congr 1;omega
   have hseg:=h3 l r q hlt hrn hqpos hpost
   rw[←hc] at hseg
   unfold segment at hseg
   rw[cc_add,rat_add] at hih
   linarith only[hih,hseg]
theorem coarseCheck.sound{M p:ℕ}{L:Layers (rat S M)}{z:ℚ}
  (H : Quad n S R P U V) (hX : PayTable L n S «X»)
  (F:CoarseFit (rat S s) (rat S v) (rat S T) (rat S k))
  (hM:Coarse L (rat S T₀) (rat S s) z (rat S T))
  (h : coarseCheck n S M T₀ s v T k p R P «X» U V = true) :
  rat S T₀+rat S v<z:=by
 by_contra! hz
 have hS:=H.roots.scale
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hpre_of:∀w:ℕ,(k+v)*(S*S)≤ s*(S*S)+k*(w*w) →
   rat S k*(1-rat S w^2)≤rat S s-rat S v:=fun w hw=>by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr hw
  push_cast at hh;unfold rat;field_simp;linarith only[hh]
 have hpost_of:∀w:ℕ,s*(S*S)+k*(w*w)≤(k+v)*(S*S) →
   rat S s-rat S v≤rat S k*(1-rat S w^2):=fun w hw=>by
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr hw
  push_cast at hh;unfold rat;field_simp;linarith only[hh]
 apply(L.integrate_density (rat_nonneg _ _) H.roots.count).not_gt
 unfold coarseCheck at h
 dsimp only at h
 have hres:=coarseLoopFast_sound hS
  (fun l r hlr hr=>hX.segment hlr.le hr)
  (fun l r hlr hr ht=>by
   obtain⟨h₁,_⟩:=H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (hpre_of _ ht)
   rw[←rat_add] at h₁
   refine h₁.trans (le_trans ?_ (rat_ceil hS))
   unfold rat
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hlr.le]
   field_simp;exact le_rfl)
  (fun l r hlr hr ht=>by
   obtain⟨_,h₂⟩:=H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (hpre_of _ ht)
   apply h₂.trans_eq
   rw[←rat_add]
   unfold rat
   rw[Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc])
  (fun l r q hlr hr hq ht=>by
   have hseg:=H.post_segment hM F (rat_nonneg _ _) hz (rat_pos hS hq) hlr hr (hpost_of _ ht)
   refine hseg.trans ?_
   have hq':0<(q:ℚ):=by exact_mod_cast hq
   have hden:0<4*q*(S*S):=by positivity
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr (show S*diff U l r≤(S*diff U l r-diff V l r)+diff V l r by omega)
   simp only[Nat.cast_add,Nat.cast_mul] at hh
   have hkw:=mul_le_mul_of_nonneg_left hh (show 0≤(k:ℚ)*s by positivity)
   apply le_trans _ (rat_ceil hden)
   unfold quadSum rat
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hlr.le,Nat.cast_ofNat]
   field_simp
   linarith only[hkw])
  _ 0 _ _ 0 h
 simp only[Finset.range_zero,Finset.sum_empty,sub_zero,rat,Nat.cast_zero,zero_div,add_zero] at hres ⊢
 have hm:((Nat.mul n M:ℕ):ℚ)/(S:ℚ)=(n:ℚ)*((M:ℚ)/(S:ℚ)):=by
  change ((n*M:ℕ):ℚ)/(S:ℚ)=_
  rw[Nat.cast_mul,mul_div_assoc]
 rwa[hm] at hres
end Iris71.Certificate
/- IrisCoarseRows -/
namespace Iris71.Certificate
structure CoarseRows extends Rows where
 T:ℕ→ℕ
 k:ℕ→ℕ
 plan:ℕ→ℕ
def coarseRate(C:Rates)(S T₀ s W z T k:ℕ):Bool:=
 let v:=z-T₀
 decide (T₀≤z∧v<s∧0<T∧T^2+k*v≤k*s∧C.second*S^3≤T^2*W*C.d)
variable{n S T₀ s W z T k:ℕ}{C:Rates}{F:Motion}
theorem coarseRate.sound(hS:0<S)(HC:C.Valid F)
  (h:coarseRate C S T₀ s W z T k=true):
  T₀≤z∧CoarseFit (rat S s) (rat S (z-T₀)) (rat S T) (rat S k) ∧
  F.E*F.V≤rat S T^2*rat S W:=by
 simp only[coarseRate,decide_eq_true_eq] at h
 obtain⟨hz,hv,hT,hb,hs⟩:=h
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 refine⟨hz,⟨rat_nonneg _ _,rat_lt hS hv,rat_pos hS hT,rat_nonneg _ _,?_⟩,
  HC.volume.trans ?_⟩
 · have hh:=Nat.cast_le (α:=ℚ) |>.mpr hb
   simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hh
   unfold rat
   field_simp
   linarith only[hh]
 · have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
   push_cast at hh
   unfold rat
   field_simp
   linarith only[hh]
def CoarseRows.check(J:CoarseRows)(n S M T₀ TE s:ℕ)(C:Rates)
  (R P «X» U V : ℕ → ℕ) : Bool :=
 J.toRows.check T₀ TE fun i=>
  coarseRate C S T₀ s (J.w i) (J.z (i+1)) (J.T i) (J.k i) &&
  coarseCheck n S M T₀ s (J.z (i+1)-T₀) (J.T i) (J.k i) (J.plan i) R P «X» U V
theorem CoarseRows.ready{ι:Type*}{I:Finset ι}{weight t:ι→ℚ}
  {J : CoarseRows} {M TE : ℕ} {L : Layers (rat S M)} {R P «X» U V : ℕ → ℕ}
  (H:CoarseSource L (rat S T₀) (rat S s) (F.E*F.V) I weight t)
  (hX : PayTable L n S «X») (hR : Quad n S R P U V) (hC : C.Valid F)
  (h : J.check n S M T₀ TE s C R P «X» U V = true) :
  J.toRows.Ready S T₀ TE I weight t:=by
 apply Rows.ready hR.roots.scale h
 intro j _ hj
 rw[Bool.and_eq_true] at hj
 obtain⟨hz,hF,hT⟩:=coarseRate.sound hR.roots.scale hC hj.1
 intro K hK hp hm
 have hT':=hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have Hc:=coarse_of_debit H.gap (fun i hi=>H.nonneg i (hK hi)) hp hT'
  (H.layer K hK hp)
 have hb:=coarseCheck.sound hR hX hF Hc hj.2
 rw[rat_sub hz,add_sub_cancel] at hb
 exact hb.le
end Iris71.Certificate
/- IrisTableQuad -/
namespace Iris71.Certificate.Data
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def cumU:ℕ→ℕ:=entry 40 0x4c8055ac804c804fb6004c8043c8004c8031e1504c801a00d04c7ffc25604c7fd84de04c7fae79304c7f7ea6304c7f48d3c04c7f0d00c04c7ecb2c004c7e8354604c7e3578c04c7de198004c7d87b1004c7d27c2904c7cc1cb804c7c55cac04c7be3bf104c7b6ba7604c7aed82704c7a694f304c79df0c604c794eb8f04c78b853a04c781bdb504c77794ed04c76d0acf04c7621f4904c756d24804c74b23b904c73f138904c732a1a504c725cdfa04c718987504c70b010404c6fd079304c6eeac0f04c6dfee6504c6d0ce8204c6c14c5304c6b167c404c6a120c204c690773a04c67f6b1904c66dfc4c04c65c2abe04c649f65d04c6375f1504c62464d304c611078304c5fd471104c5e9236a04c5d49c7b04c5bfb22f04c5aa647304c594b33404c57e9e5d04c56825db04c551499a04c53a098604c522658b04c50a5d9504c4f1f19004c4d9216804c4bfed0904c4a6545f04c48c575604c471f5da04c4572fd604c43c053604c42075e604c40481d204c3e828e504c3cb6b0b04c3ae483004c390c03f04c372d32304c35480c804c335c91a04c316ac0304c2f7296f04c2d7414a04c2b6f37f04c2963ff804c27526a204c253a76704c231c23204c20f76ef04c1ecc58804c1c9ade904c1a62ffc04c1824bac04c15e00e504c1394f9104c114379a04c0eeb8ec04c0c8d37104c0a2871404c07bd3c004c054b95f04c02d37dc04c0054f2104bfdcff1904bfb447ae04bf8b28cb04bf61a25a04bf37b44504bf0d5e7704bee2a0d904beb77b5604be8bedd804be5ff84a04be339a9504be06d4a304bdd9a65e04bdac0fb104bd7e108504bd4fa8c304bd20d85604bcf19f2804bcc1fd2204bc91f22e04bc617e3504bc30a12104bbff5adc04bbcdab4f04bb9b926404bb69100304bb36241704bb02ce8904bacf0f4104ba9ae62a04ba66532c04ba31563104b9fbef2104b9c61de604b98fe26804b9593c9104b9222c4a04b8eab17b04b8b2cc0d04b87a7be904b841c0f804b8089b2304b7cf0a5204b7950e6d04b75aa75e04b71fd50c04b6e4976104b6a8ee4404b66cd99e04b630595704b5f36d5804b5b6158904b57851d204b53a221b04b4fb864c04b4bc7e4d04b47d0a0604b43d295f04b3fcdc4004b3bc229104b37afc3904b339692104b2f7693004b2b4fc4d04b272226004b22edb5104b1eb270704b1a7056a04b162766104b11d79d304b0d80fa804b09237c704b04bf21704b0053e7f04afbe1ce604af768d3304af2e8f4d04aee6231c04ae9d488604ae53ff7104ae0a47c504adc0216804ad758c4104ad2a883704acdf153004ac93331204ac46e1c404abfa212d04abacf13304ab5f51bc04ab1142ae04aac2c3ef04aa73d56604aa2476f904a9d4a88d04a9846a0904a933bb5204a8e29c4f04a8910ce504a83f0cfa04a7ec9c7304a799bb3704a746692a04a6f2a63304a69e723604a649cd1904a5f4b6c204a59f2f1504a54935f804a4f2cb5104a49bef0404a444a0f604a3ece10c04a394af2b04a33c0b3804a2e2f51804a2896cb004a22f71e404a1d5049904a17a24b404a11ed21904a0c30cac04a066d45204a00a28ef049fad0a68049f4f78a1049ef1737e049e92fae3049e340eb4049dd4aed5049d74db29049d149395049cb3d7fd049c52a844049bf1044e049b8eebfe049b2c5f38049ac95de0049a65e7d8049a01fd0504999d9d49049938c8880498d37ea504986dbf830498078b040497a0e10c049739c17e0496d22c3d04966a212b049601a02b049598a92004952f3bec0494c5587104945afe920493f02e32049384e73304931929770492acf4e004924049500491d326a90491658ccd0490f77b9e049088f2fe049019f2ce048faa7af0048f3a8b46048eca23b1048e594413048de7ec4d048d761c40048d03d3ce048c9112d8048c1dd93f048baa26e4048b35fba7048ac1576a048a4c3a0e0489d6a373048960937a0488ea0a0304887306ef0487fb8a1f048783937204870b22ca0486923806048618d30604859ef3ab04852499d40484a9c56104842e76320483b2ac2704833667200482b9a6fc04823c6b9b0481beb4dc048140829e0480c1d4c1048042ab24047fc305a6047f42e426047ec24683047e412c9c047dbf9650047d3d837d047cbaf402047c37e7be047bb45e8f047b305853047aabd4e9047a26d42f0479a1560304791b5a44047894e0cf04780de982047786743b0476fe80d80476760f360475ed1f33047563b0ac0474d9c37f04744f57890473c46ca704733902b60472ad1993047220b11c047193c92d04710661a30470787a5a046fea132f046f5b2bff046ecbc4a6046e3bdd00046dab74ea046d1a8c40046c8922dd046bf7389e046b64cd5f046ad1e0fb046a3e734e0469aa8434046916138804688121250467ebace7046755b6a90466bf3e46046628439a046590c67f0464f8c6cf04646044660463c73f1e04632db6d2046293ab5c0461f91c9704615e0a5d0460c274880460265af2045f89bd74045eec9be9045e4ef62b045db0cc13045d121d7a045c72ea3a045bd3322d045b32f52b045a92330e0459f0ebaf04594f1ee70458accc8e045809f47d045766968d0456c2b29604561e487104557957f60454d3e0fd04542de35e0453875ef20452e05390045238c10f045190a7480450e8061204503edd44044f952cb6044eeaf43e044e4033b4044d94eaef044ce919c6044c3cc00f044b8fdda1044ae27253044a347dfb044986006f0448d6f98504482769140447774ef10446c6aaf20446157ced044563c4b80444b182270443feb51104434b5d4a0442977aa80441e30cff04412e14240440788fed043fc2802d043f0be4b9043e54bd66043d9d0a08043ce4ca73043c2bfe7a043b72a5f2043ab8c0af0439fe4e840439434f44043887c2c30437cba8d404370f014a043651cbf804359408b10434d5b748043416d78f04335769590432976c780431d6e0be043115c5fd0430541c07042f91e2ae042ecf19c3042e0bc118042d47d87f042c835fc8042bbe56c5042af8bd46042a32931c04296bd8180428a48c0b0427dcaec5042714401604264b3fce042581adbd0424b789b30423ecd37f0423218af1042255afd804218942040420bc4143041feead65041f208638041e51cb8b041d827d2c041cb29aea041be22493041b1119f5041a3f7add04196d471a04189a7e780417c720c60416f32dd004161ea564041549874e041473d35b04139d89580412c6a9110411ef325304111724e904103e80a0040f654543040e8b729e040db1087c040cd606a8040bfa6cee040b1e3b19040a4170f30409640e4704088612df0407a77e860406c851060405e88a2804050829b70404272f7c0403459b400402636ccc040180a3ea04009d406203ffb941fd03fed4a88403fdef73bf03fd09a37603fc23377103fb3c2f7703fa548b5103f96c4ac503f8836d9b03f799f39a03f6afdc8903f5c5282e03f4d9d65003f3ede6b503f301592303f2142d5f03f126633003f037fa5b03ef48f2a503ee594bd303ed6905ab03ec781ff003eb869a6803ea9474d603e9a1aeff03e8ae48a703e7ba419103e6c5998003e5d0503803e4da657c03e3e3d90f03e2ecaab303e1f4da2a03e0fc673703e003519c03df09991b03de0f3d7503dd143e6b03dc189bbe03db1c553003da1f6a8103d921db7103d823a7c103d724cf3003d625517e03d5252e6b03d42465b603d322f71e03d220e26203d11e274103d01ac57803cf16bcc603ce120ce903cd0cb59f03cc06b6a503cb000fb803c9f8c09403c8f0c8f703c7e8289d03c6dedf4203c5d4eca203c4ca507903c3bf0a8203c2b31a7903c1a6801803c0993b1a03bf8b4b3903be7cb02f03bd6d69b703bc5d778a03bb4cd96103ba3b8ef503b92997ff03b816f43803b703a35803b5efa51703b4daf92d03b3c59f5103b2af973a03b198e0a003b0817b3803af6966ba03ae50a2db03ad372f5103ac1d0bd103ab02381103a9e6b3c603a8ca7ea403a7ad986003a69000ad03a571b73f03a452bbca03a3330e0103a212ad9703a0f19a3e039fcfd3a8039ead5988039d8a2b8e039c66496d039b41b2d5039a1c67760398f667010397cfb1270396a8459603958023fe0394574c0f03932dbd7603920377e30390d87b03038facc684038e805a13038d53355d038c25580f038af6c1d60389c7725d0388976950038766a65a0386352927038502f1600383cffeb003829c50c1038167e73d038032c1cc037efce017037dc641c7037c8ee684037b56cdf5037a1df7c20378e463910377aa110903766effd00375332f8c0373f69fe20372b9507803717b40f103703c70f2036efce01f036dbc8e1b036c7b7a89036b39a50c0369f70d450368b3b2d603676f956103662ab4870364e50fe803639ea72403625779da03610f87aa035fc6d032035e7d5311035d330fe5035be8064b035a9c35e003594f9e400358023f070356b417d1035565283a0354156fdb0352c4ee4f035173a3300350218e17034eceae9d034d7b045a034c268ee5034ad14dd603497b40c403482467460346ccc0f10345744d5a03441b0c160342c0fcb90341661ed803400a7205033eadf5d3033d50a9d5033bf28d9c033a93a0b9033933e2bc0337d35336033671f1b703350fbdcd0333acb707033248dcf20330e42f1c032f7ead11032e18565e032cb12a8e032b49292c0329e051c3032876a3dc03270c1f010325a0c2ba0324348e8f0322c782070321599ca9031feaddfc031e7b4584031d0ad2c7031b998549031a275c8e0318b45818031740776a0315cbba050314561f6b0312dfa71b0311685096030ff01b5a030e7706e6030cfd12b7030b823e4a030a06891b030889f2a603070c7a6603058e1fd403040ee26a03028ec1a003010dbcef02ff8bd3cd02fe0905b102fc85521002fb00b85f02f97b381202f7f4d09d02f66d817202f4e54a0202f35c29bf02f1d2201802f0472c7d02eebb4e5c02ed2e852302eba0d03f02ea122f1c02e882a12502e6f225c402e560bc6202e3ce646802e23b1d3d02e0a6e64902df11bef102dd7ba69a02dbe49ca802da4ca07e02d8b3b17e02d719cf0902d57ef88002d3e32d4202d2466cad02d0a8b61f02cf0a08f402cd6a648802cbc9c83502ca28335402c885a53d02c6e21d4802c53d9acb02c3981d1b02c1f1a38d02c04a2d7302bea1ba2002bcf848e402bb4dd90f02b9a269f002b7f5fad402b6488b0702b49a19d502b2eaa68802b13a306902af88b6bf02add638d102ac22b5e502aa6e2d3e02a8b89e1f02a70207ca02a54a697f02a391c27d02a1d8120102a01d5748029e61918e029ca4c00c029ae6e1fa029927f690029767fd030295a6f4870293e4dc50029221b38f02905d7974028e982d2d028cd1cde8028b0a5ad0028941d31002877835d00285ad82370283e1b76a028214d48e028046d8c5027e77c330027ca792ee027ad6471c027903ded6027730593702755bb557027385f24c0271af0f2c026fd70b0a026dfde4f7026c239c03026a482f3c02686b9dae02668de6630264af08630262cf02b40260edd45b025f0b7c5a025d27f9b2025b434b6102595d706402577667b502558e304c0253a4c91f0251ba3123024fce6749024de16a81024bf339b8024a03d3d902481337cd024621647b02442e58c702423a139302404493bf023e4dd827023c55dfa6023a5ca91502386233480236667d13023469854602326b4aaf02306bcc19022e6b084d022c68fe10022a65ac24022861114a02265b2c3f022453fbbe02224b7e7d022041b331021e36988b021c2a2d3a021a1c6fe802180d5f3e0215fcf9e00213eb3e700211d82b8c020fc3bfcf020dadf9d0020b96d82302097e59590207647bfe0205493e9c02032c9fb802010e9dd501feef377001fcce6b0401faac370701f88899eb01f663921f01f43d1e0c01f2153c1a01efebeaa901edc1281801eb94f2c001e96748f501e738290801e507914401e2d57ff001e0a1f34f01de6ce99e01dc36611501d9fe57e801d7c4cc4501d589bc5601d34d263e01d10f081d01cecf600b01cc8e2c1c01ca4b6a5e01c80718da01c5c1359201c379be8201c130b1a001bee60cdd01bc99ce2301ba4bf35501b7fc7a5001b5ab60ea01b358a4f301b104443401aeae3c6d01ac568b5a01a9fd2ead01a7a2241101a545692b01a2e6fb9601a086d8e6019e24fea8019bc16a5f01995c19860196f5099001948c37e6019221a1e9018fb544f1018d471e4c018ad72b3e01886569020185f1d4c901837c6bb90181052aed017e8c0f77017c11165e0179943c9c0177157f20017494dace0172124c7e016f8dd0fb016d076503016a7f05480167f4ae6f0165685d0e0162da0dae016049bcca015db766cd015b23081501588c9cef0155f42198015359923e0150bceafd014e1e27e1014b7d44e40148da3dee0146350ed301438db3560140e42725013e3865db013b8a6afd0138da31fa013627b62d013372f2d90130bbe329012e028231012b46caec012888b83a0125c844e30123056b9101204026d3011d78711b011aae44bd0117e19bed01151270c0011240bd28010f6c7af6010c95a3d70109bc31530106e01ccc0104015f7b01011ff27100fe3bce9300fb54ec9b00f86b451400f57ed05900f28f869400ef9d5fba00eca8538b00e9b0598d00e6b5690d00e3b7791900e0b6808100ddb275d000daab4f4d00d7a102f600d493867a00d182cf3b00ce6ed24500cb57844c00c83cd9a800c51ec65000c1fd3dd300bed8335400bbaf998600b88362a300b553806500b21fe40200aee87e2000abad3ece00a86e157d00a52af0f200a1e3bf3d009e986dae009b48e8c70097f51c2c00949cf29600914055c0008ddf2e56008a7963dc00870edc9c00839f7d8700802b2a1b007cb1c4430079332c310075af4036007225dc94006e96db48006b0213d00067675ae60063c6823000601f57e4005c71a65e0058bd33a3005501c0ca00513f094e004d74c2380049a2991f0045c832ea0041e52a49003df90dc8003a035d5e00360387380031f8e385002de2aec00029c001bd00258fc63e002150a5e0001d00ef4700189e69300014260070000f931ed1000ade049b0005f5e1000000000000
def cumV:ℕ→ℕ:=entry 65 0x98ee08ce4ee995c04c7704660b01f8e0263b8230cc3bec70131dc115e53774c6098ee088b87fda2304c770429e8630a90263b8200e1a7e448131dc0f2c531ca32098ee0707370fc1904c770329150d0140263b815c9ec6dca0131dc08c73eed130098ee03210a70a7404c7700d31662fa80263b7ffb9d2a3b00131dbfbea9b83b80098edfbb6206e94f04c76fc96292ecb70263b7d94d20f6378131dbe64cc35208a098edefa0fe35f2c04c76f5df3c0e5658263b79de8a7620ec131dbc59ed07b0a4098edddb988aa68104c76ec19ed467240263b748e6b3b0cbc131db978c95f4dde098edc4d4fd34b6b04c76deb085600a38263b6d596db19d18131db59bc83766ca098eda3c5e95aa6504c76cd0bf454baa8263b63f3ddfd0c70131db09cf999d806098ed795c1bc6c2204c76b693c9ab4208263b5811583930c4131daa5615e3ae9a098ed4464a5f140404c769aae354a7b18263b4964c7611e08131da2a07bcc56fc098ed03a9ca1533e04c7678bffd61b7e8263b37a061f59b50131d995530307820098ecb5f2fbcaf4f04c76502c81b55878263b2275a926c82c131d8e4cdcccf216098ec5a04ccf464704c762055ae017ab0263b0995652470d4131d815fcdf42b4a098ebeea0e87739504c75e89bfbca30a0263aecafa34be60c131d7265f381aefe098eb72861150efe04c75a85e6b986b70263acb73b53dd554131d6136dde029e2098eae47006bdcd804c755efa7d56b4c0263aa59029986d5c131d4da9bc4f94e6098ea431784b002204c750bcc2fde6090263a7ab2d0067008131d37955e517004098e98d3240e3f0204c74ae2df900eb90263a4a88b1914824131d1ed02fd168ca098e8c172d8bcd0c04c744578c60de158263a14be1333846c131d033039f4e984098e7de88c683a7e04c73d103ec4013682639d8fe6c557374131ce48b1f388f08098e6e320538888b04c7350252c93bad0263996f46b9239d8131cc2b61ce5edba098e5cde299119e404c72c230ad2632d826394e49ed64bba8131c9d8607627452098e49d756f1ecc004c722678eb9a9e002638fea7fe8eb43c131c74cf4a5cd2fe098e3507b58a192e04c717c4ec472d7502638a7b6d52c4744131c4865e5cf7010098e1e593859247804c70c301609a5db82638491dd2900ab8131c181d702d142a098e05b59c9189d504c6ff9de3dbb18e02637e2837d1d974c131be3c910f5cfe4098deb066855da3904c6f20311fdb43a82637738d7ec2ebc4131bab3b805f33d0098dce34e9a78fe404c6e35440353a9002636fbe09f95cc9c131b6e47074e34c6098daf2a37083bca04c6d385f2c38570826367b20c6d96d44131b2cbd7be1589a098d8dcf2d135de404c6c28c90b4ecd002635f0f0f2a905f0131ae670416491d8098d6a0c6ec8a0bb04c6b05c642e8b95826355cf33aa52248131a9b30449a69d2098d43ca64144d3004c69ce999e4d23782634bec8c8ba0b7c131a4acdfe05d036098d1af1396663db04c6882840bb01e5026341611d77d3f181319f5196bd0635a098cef68dfca50ad04c6720c492d768a02633626dad7e6c40131999e2127980fe098cc11909b1ccce04c65a8984eaecb682632a37a9bcf78a4131938f6fc3ab232098c8fe92c2a423804c64193a6dc7f7f82631d8d5faecd1781318d226b5ccb30a098c5bc07e9d46a404c6271e4255523002631021c23f6d09c1318653f4bd0cdbc098c2485f66e0b3a04c60b1cca6f7bc4826301ee86f233e201317f20e4a08ec4e098bea204a2e295604c5ed829252ba428262f2ed536348c9013177860bb966646098bac75ee08c77204c5ce42cb590d408262e317bbfd9c3001316f8032390163e098b6b6d1359ccdf04c5ad5086529d4f8262d26745184e6f8131670c18209d0ea098b26eba94d430c04c58a9eb1dcf8158262c0d5618172b1c1315e2674c67e0fc098aded75980e22d04c566201a7481b48262ae5b736cd80c013154cbf70bb58de098a93158925536f04c53fc76a03b49782629af2cb3026ef81314af944d9a492a098a438b5568b9f104c51787260fac4802628694a746e22b013140aafb48919e60989f01d9665316304c4ed51b170b9cd0262713a345bc1ea413135ddae7056e8a098998b0d9b96d1404c4c1194a3638c802625adc8d127f7301312a8de937e497609893d29645d649704c492d009b92da302624374b981eda081311eb82d5c648020988dd6b31241eb004c46267e384f22382622afbae7bf9adc1311258f3057654e09887959ee8e6bd604c42fd2a57358e68262116a4e5ec67a4131056ca8dde3060098810d8fefcb0ff04c3fb01f73115778261f6b967e9f5918130f7efb3e0517ea0987a3cb766bc3ec04c3c3e75872af518261dae1b64b13448130e9de6f0c4c4520987321418b6f4e004c38a74220a1df78261bddbe0b0f3318130db352bae688040986bb955c88421e04c34e9984102d2e82619fa07a04406d0130cbf0307cefb680986403162e8d37404c3104885aee0720261802800fe333ac130bc0bba64814240985bfc9fe4a603904c2cf720545b7e802615f6adf5cfc0b0130ab83fb71d0fc609853a40a9d49cb204c28c06b61dca0082613d61699b4c4e01309a551b78f06be0984af768f5cd2be04c245f721f9c73e82611a03ded1a4bb4130887b370864aba09841f4c7ccbbb1d04c1fd33a4da23b60260f54a681145c2013075f26016bfc10098389a2ebb4d4e404c1b1ac70d183520260cf2d1841e999013062b69d4de78f60982ee59fbc22a6b04c163518a14f8750260a7a3ec6e2c6841304ec3ea461e23a09824d5172391a1c04c11212c7dfdcee02607ea6c9e601c601303a1636c8a992e0981a668b72abf5304c0bddfd314dfa98260542d7fb4e136813024a96772c64940980f97ed68cd53104c066a8252a02780260282fc44df83c01300e79548baddde098046727c964cdf04c00c5b09304de7025ffaa53779bab3812ff781cae0043ba097f8d21f52f6ccd04bfaee797d21316025fcb855f4e708b012fdfbe8a7337258097ecd6b28f594a804bf4e3cb9955be2025f9ac7a9b85ec2c12fc72b47299ab0e097e072b9e68a86304beea4924ecc3dd025f68636bf44d3d812fadc3a868e9124097d3a4076dbcb2104be82fb5e6b8f64025f344fe190648fc12f938348b36b76c097c66866c2562a604be1841b4eeb066825efe842bd49027012f7865b579b5696097b8bd9cf2c31bb04bdaa0a4479045d825ec6f7519ac5f4812f5c666eeaf5324097aaa16884cc38204bd3842f339e1c1025e8da03fe3864a412f3f80e7e35cd300979c11811303aef04bcc2d970c41827025e5275c6e034f5412f21b0854381b480978d0b97706089404bc49bb364316e9825e156e9ce302d4812f02f09e94f889c0977d8d55907538504bbccd5843ed49e025dd6815a9f7fce012ee33c7cc377e700976d945e20a696f04bb4c15624ebd7f025d95a47cf2151b812ec28f5a833f50a0975d1e4cac3556c04bac7679e4a71ae025d52ce633de32ec12ea0e463de15d560974c28b562b06c704ba3eb8ca733fd1825d0df54f3fca04c12e7e36b61f21f240973ab1250dd401904b9b1f53eadc978025cc70f65afe64fc12e5a815f9e101ec09728b520e60167204b9210915153b34825c7e12ab7d0ace012e35bf5f01ba29e09716322654e40eb04b88be0291228b3825c32f506a5af21812e0feba3488037a0970325aad7b1a6c04b7f26616f8f4a5825be5ac3d8364b9c12de9010bd5d802c096ef8d1c1671edd04b754863bafbaee825b962df60e2e3b012dc0fa6764f7290096db65df815d76404b6b22bb2b0a340025b446fb5f63a8dc12d97d274c475d6c096c6ad52559f53504b60b415480b712825af066e155a9cf012d6d83e1c523130096b160c95b2250804b55fb1b6dd695f825a9a08ba31a4eec12d42094af7eb96e0969b7d90b1e666e04b4af672a0d016f025a414a60472881412d155d3c039120a0968500ec0fdb9f404b3fa4bb868eada0259e620cf5a3fc9012ce77a2e5db49800966de815e4a812704b340492561260182598880e0c8aa32812cb85a8a38809cc09656303ff503ae204b28148eb368cb48259285f4804a819412c87f8a470d7c4a0963dd69279666b404b1bd3439e9eb5a0258c5b093d6c982c12c564ebfca2640e09624d82c6e13abe04b0f3f3f6beb2be825860692d87824f412c23570c5f9cc980960b322371c352b04b02570ba81fa158257f87d575e7ef6812bef0ba641ea502095f0e183290776804af5192cf25fc9b82578de12d04941d812bb9669670585cc095d5e34d925316204ae7842307fe63082572088a24dd4ec012b8261d19a4b898095ba347a655568804ad9966888ae3e20256b067815043e1012b49f737a538a400959dd1f714c5d8704acb4e72cd1327b02563d716b126909412b10209406679c209580b8a6bccf11d04abcaab21d2896e8255c799d6f0c393412ad4d79cf4e80d209562e561ba9ee8804aada99146f66df82554ed4104c056f812a9815f2c00934a0954454f582a0eac04a9e4975a9b7c458254d3133794aea9c12a59d51ffdfbbec0952504248c16f7204a8e88bf2100af08254544a3f8fc2a2012a1a0e988608d6e09504efa5e3836b704a7e65c7b7145138253d26bee0b894f8129d8bbb943b1d74094e41425422e20104a6ddee3dd704e802534d6ada201064012995d5c80b2a40e094c26e426f2fece04a5cf261fb937670252c5396b77c57341295155f286d11580949ffa913e1324804a4b9e8a6d91202025239c9d879b994c1290b354e04e92840947cb599607759104a39e19f90081168251ab0e281dd11b0128c36cd7a678290094589bd6365fbc704a27b9dd6d1a1b1825118f82d79a09c812879f572814f57209433a9b60d2788004a152579a3366878250837988d0ae8f81282ec7e88a7086a0940ddb9aad4773404a0222a35755428024fea83a606f4100127e1dce8a9c2f2e093e72dd83382873049eeaf830f6a669024f4e07bc374e248127932d07da7a6e2093bf9cb59f9030d049daca3a71d843e824eadf6ca1db66e412742b0be69a229009397246ba4ed9b8049c670e429a241b824e0a41978fe4ecc126f060697a9ab940936dc125548fce1049b1a193fd47ad0024d62d8b43d172701269c34499c01616093436eff67351870499c5a567323fa3824cb7ac76004e2f81264624821f76474093182a07b44e2760498699309956f09024c08acf5e5fc208125ee29186e58d3c092ebee3d2970df5049705c20016a8f6024b55ca113f3f8ec1259439f358a926e092beb78f731595304959a11a949de41024a9ef368496f2e4125384edb0313cc00929081dea3071dc04942660e4ba8d260249e4185a3a4fca0124da5f7723c07de0926148fa82e064b0492aa8e1296f15d82492528072e321ec1247a634f8cb83140923108a2f4f818a049126770f07ac83024862114cfe99c941241851cb0463b18091ffbc870d5af7c048f99f931cbe57602479ac2c5bb78da0123b4222da16d650091cd6044920d74f048e04f146cb7e0f0246cf2ac691172141234dcb99c674f6809199ef687a36f9b048c673b911be7bb8245ff375f18c674c122e5450dcb99a8609165656d32b425f048ac0b3c19a272f02452ad655830fcf41227a85641404dc80912fbdbb8ddea6004891134f9049143824451f527a3bed0c1220d8351c571a66090f8f3a9377589204875899be3ecbac82437481059b887d41219e3565b3a3b62090c10278f633771048596bc014d906c02429266d4b9222601212c9208ab202a809087e55a1f866c30483cb7516ff14418241ab932af6fca7c120b88f7ba3b42fc0904d97684537d3e0481f69db09fa1970240bff24caef73141204223d699d576a0901213aa291c2640480180ddc1237dd823fcf702bb2e8f8811fc94507dbfe5c208fd55511dd8833d047e2f9d001dcb6c823ed9f866678b7c011f4de8d3d386e5808f97567beefd38b047c3d21d4ae7945823ddf76436b5662c11ed004d2d78aed408f5812af06907a6047a407262cd6a1e823cdfd4af8fe111011e4f8e70291140808f17845b4aa9ff404783963feaeb2d9823bdafe3ed35d78811dcc7aea2e3b43c08ed5a619fb9f555047627cb428949f8823ad0dd275661f3411d46bf506caa0c808e92726cef6135404740b7c0d6fde858239c15b3f33c759c11cbe50812c82e1c08e4de3bd431330e0471e44977dd9a3e8238ac61fad8880b011c33232af167fb608e07f45bf5a671a046fb205d77b3d8b023791da6bd5a5d5411ba52bc90b2f5e208dc09e802e3a2b1046d7482b1424364023671ad3a6b790dc11b145ea33668d4e08d77dc472c99243046b2b90ba0346c902354bc2a64e7264811a80afcba1d7a2208d2da7b390c4b2d0468d6ffd1b4cb0e82342002844d09030119ea131f0f99ed008ce1faac7a195280466769ef92ed3920232ee54392c0ab8c119507c4172dc8fe08c94cefd0aaa47f04640a3c4f424a3f8231b69eb71549a18118b3de9dbbc1c0408c461e537dfcbf2046191a50cb69264823078c87ca54e614118142d644552c1808bf5e2403834e3b045f0ca57859d12b822f34b79012d3598117715b88f25db0408ba41435cd06982045c7b08e71948af022dea517bdb92474116cb5bc182f9dba08b50ad86e71019c0459dc99b0da6611822c997b4bf3b39fc1162220834dc8cbc08afba766685bc1e045731212bd9357e822b42198a5094e30115759c0383b824608aa4fae68d3fd2304547867a47393110229e4103c87e7104114c5c0331bfd5ba08a4ca0f702427190451b23454c0a73402287f42dc19d9cdc114127ebe26af91c089f2926547bb82a044ede4d61dd70008227139457f5f0d401135bc909a0d14a008996c7dab9fa52f044bfc77cd410c8f8225a0e70c8f8f4f8112a19031899268a0893939dc0a5ba4504490c7771a9835e0224271cc119f9b6c111e3c5069bd3164088d9e0c7f43e75104460e0ef7843f888222a616a2e67818011122580b5a69ca008878b4d5e83f16c044300ffccaeacc402211db541421015c1105d3973d0bc0ac08815ae15ebdd26d043fe50a1d3ba12e821f8dd8893510c6410f945921ea20820087b0c46e4b8a75f043cb9ecc856359f021df65fbf482cf1410ec7a6a1fa4f44208749ef9aa405f6004397f65561844a8021c57297c485bfb010df7112aac54dd8086e1272ae65deac0436352fe9355035821ab013a4d6a436c10d228797d84c06e086766282062537e0432db073fca17bf021900fb6877b533410c49f8695eaaad20860998d3cb60a58042f70a497a5ab8b821749bd378f3ca1c10b6d51c0127898c0859ac1248d2a855042bf5bfb3ca711882158a34c239752a010a8c815a8735a5e08529d2471bb0e4e04286a0ec27c1c850213c23cebe257c18109a774917620d9a084b6c2db1b003bc0424cd465be234d60211f1afcbdd1878c108be18555e4444408441894b243ec3904211f196709b93a82101866a13e289c4107d0592ac003b80083ca1bcbe18cc77041d5f391aa9a037020e3639cd1711928106de2325df9929208350705914db76504198d54e3fdeb20820c4b00cdfd84220105e761e8d764348082d47cb51fdf52b0415a91a5bfe9a01020a569233c76ac08104ec009d6f782fc082563665eea386d0411b23539a518fe020858c39cbee7a8c103ebe9f40bd05e4081d592b3b7503b9040da84f3f83fdbc82065169a8deab3d4102e7081bd92d8180815286a5beab3cc04098b10248eea2182044057f31b328fc101dd44c12cba34c080cd0701b4deb4204055a1d8ee47a7f020225610908aac94100ce89084020d02080450847fb5ed810401151af4692634020000565f60199600ffbabd87c6c239007fba7eb22de712703fcbba9905add5f01fdd10849d40f0740fea1ca44715d54807f2d5e2fc8edaa403f84d684865efb001fb9745efb90bdf00fd8396ab962203007e9d9a640390db703f3c9f399d3129981f952dd40514488c0fc60098d4e90dc407e0b26a2da77a8103ef30e581ac31ac01f7039ae84341f7c0fb37091666eed4c07d75f5ee03625a603ea81d56737aa0e81f4a94a46018a4b00fa087acae3512a607cddfaf1c87491203e5bc57fb025d3081f243b55ac2d3d440f8d4437f994891007c43280261e403703e0dfff2dc3f2bb01efd2a4c2c896fc80f79a4753f7cf79c07ba56f17a939a9503dbec59fe53e10281ed55df9e8af4f140f65a69a87cecc6807b04c1ca4087d7003d6e0f46f0ce34601eacd2b8bbe31a300f5148d19997fa2607a61114ea2ea7c203d1bd5757dfa25f01e8384c8fd1db8140f3c89376dda6e82079ba4e72ab6120803cc81085579c23c01e597050f6f9063c0f2765dbc44ea79c07910699902dcdbd03c72b899dfdbea201e2e915b3d4130ec0f11dcc05975e6760786352b32db687703c1bc59d939b6e981e02e3d5ee3f03a80efbebd8a08375b4077b2f93ee8353a103bc32f4066eb6f001dd663915c108b400ee59108e23d714e076ff4c3fb198ae303b68ecf44f2a2dd01da90c3eab12b7e40ececa25bfbd122a076483a3a6f43fd103b0cf5ebafbdb2081d7ad96ed0b765400eb794f388a8671e0758db1301307b5603aaf4115d0ae8ae81d4bc690d908d5640e9fef2562bef292074cf9e9625a1f9803a4fc51bbf32a3a01d1bcef0460339c00e87d65c8c932a580740def52875cd48039ee785dd661acf81ceaedb3de30e63c0e6f4827a7cbbb7c073488fb3562fc3d0398b50efc6d5eb201cb91ddbbb6a06cc0e564201c55472340727f6b68f9ba6da0392644955cfcb6d01c865a3f72201b680e3cc1517e296ad2071b26d7e34e8d40038bf48be9d2b01801c529d8c285e717c0e22c367ee9fa74c070e1804fef702a2038565283bcf252f01c1de242b9355ce80e08457fcce97cf20700c8d8528dba79037eb56a0bd2fc0001be822b55290d0000ded44bc2e663ef806f337e05f537a130377e497117ca8c181bb15905291b3b480dd1be275ee9481c06e5639f1eba54150370f1eeab1b2a0a81b797f20175819d00db5aeb1a5ffd70606d74a8950fb3b820369dca9842e16a101b408ebdbd87de840d99132fe2d8333006c8eb05e74eb1f70362a3f94d80347301b06815d1e04abf40d7be85a392bd5da06ba436d3331dd49035b47084c6bc08481acb50411f3e0ce00d5e2aca55c795ee06ab52081d452a670353c4f8f538721181a8ef46d28bfb64c0d3fd6f9c8b5b606069c150f50bed373034c1ce58793b49981a5166a24bfce0c80d20e9407e977422068c8aaa5ab2b3e803444ddf918aa67781a129f5af6804b180d015dd27d269b6a067cb0eea5274dd1033c56ef6fb371a0819d296c7082842e00ce130be1895be50066c85de6fcfdd8403343713c23a97858199144c740da38280cc05de975bc0712065c07679e1464f9032bed40dc8520aa8194ea0e8e1d5c6d00c9ee110543e86e0064b33628d1d928c03237860209d22040190aa2604c75cc200c7cb5c167c12ff0063a0790bd010e6f031ad74f56044d37018c540039a122e140c59d75b73b228420628819b52acd5c8031208dfe4a47e220187e7044532b04d00c36410a2f2663d606169f118e288e1203090bd60ff6204101836292948a5e1e40c11edc3182c3ad206045d671ae152d902ffdee8124e0cb8017ec6046f5d342b00becd84192b4399605f1b9f219e606aa02f680bd2c443c35017a10ab82a3345c40bc6fb033317201005deb1e94612c1f802ecefec980b3f34017541d155ac0049c0ba050431e10298c05cb4261886a3b7502e32afc683304c6017058b6b26967f0c0b78d1f568fb7d4405b7684ba13d9c6202d9306040daee10816b549304a08eb740b5079c1d936437805a320717c0318b802cefe7801f7265401663493a555621a00b2740fe262b4ed0058e6773318bafe402c4938e3d62a1ad8160f7db113da90dc0afd20a7640e4ce6057939c3b3bb6c5a02b9edd683552bdb015b9d800d9ae3d940ad2115b310781c8056393a54293443302af0b6b9096fe650156248cb6d5cbf840aa60b4fbffd41a2054d71256a3b9a2d02a3ea4d36f3b0ba01508bfd694d0a1d00a79064b205502e00536ce1865d0049f0298885e0e86d657014ad2bf9b06bb1280a4af9997c87cecc051fa6143cdf6b5d028ce360e4ee1d8e8144f7b07e8eb53100a1bdc022aa680000507f46b18fc41f00280f8f5d9fa269f813ef99b900d8b0fc09eba3bb844f135e04efb424f1a96f4b0274c69717b9e56d0138d738de9254f5809ba465ceff1ff8c04d6dff8747fd582026849952e117e4101328f2b2d5cf5de40987b8cf40952e7204bd7242d9ce44a0025b7f12db31e057812c1ffdc59b4e7b80953ef3adea1abdc04a364fec5418ade024e64004fe5c76a8125882205fffaa54091edcf3853e41e20488b1b9b3e269600240f515c1aa5ede011ec5ec8eb5b7cec08e87460bf266856046d5187e60f862202332ecd184d88df0117d79200c88939408b0a6e322b413b804513cf667e2687b02250d5aba8adf8b8110bb233dccd9a4c087764b4f4c2211404346bfae16e6e6102168ca52722ad6881096e8907ebd0744083c9cc5e908a3220416d5e09e8298f80207a83b0a768a9a0101ef7ee09d7368c08003c9043635ebe03f871324ad0325b01f85b47b2e13f0d80fa3b8cf86e82e5c07c22fe64dd0c52e03d9339f98da3cae01e8a0853e56293700f25001002fa02a8078260b6504ad5d203b911ddc12396d901d8722c2dbb1bd400ea29e58cbe6101c0740b6c261e7ff460397ff81d07d8b1f01c7c9df8fb3d56f80e1c5f7a882106b806fd1748900c822a0375eed260ee4f7c01b6a094bf706eec00d9209a1c159b4dc06b764983824aa660352d08f8022153301a4ee75c3784a5180d035c5c1626e98c066f7d8d131ed804032e93ac569a44f90192aabc1f853fb400c700f5dd7a88d6006253ce921be03ae030924f74665c573017fcb822af404a100bd7d0f58b6740c805d87881918743e402e26ea961c494e9016c45872f5034f400b3a440c776220900589002dc417f5b602ba57d4935673d701580be1492dd2c700a96fd895ace282805369c60567c278c0290c3a2e8b5082501430f95c05dd256009ed80d29abb6acc04e10c44d1d219a402659051b3580461012d3f0be0a74f440093d3b067db4ea9004880327030f6f80023895c821223fdc01168547f05cbedc008857c406113b6e0042b24c4057cabfe0209a391c5af206f00fec8cea37d7d17807c56dcb3bb663ac03c9ffdf2109a1a401d87dddfa5a1e4e00e5e9f9dfb837df006fc033ec5129df8036405ee6c56e33401a4d8d35737d03600cbc056ac8964d300627e2ab2b70de0802f87d91bcf245d2016e50d6cbed26f800b01637a43d5174005473bc20815b41002866ae4f0d0d12601345cbaff56219a0092a09775c2d62c804577afd5204cd60020c61a368168ee800f632207d33b9d00072ee48d945255380354a3f9b736ac3801881dc7d8293a0a00b283f196a0d40400503daeda2298c000237935ade65283c00f555761f8267fc0066aed2b0e4a3fe0028e1bfcc57e19e800ee6a3f5692ff6400470de4df8200000000000000000000
theorem commonQuad:Quad 1024 100000000 fourthR fourthP cumU cumV:=
 quadCheck.sound fourthRoots (by decide+kernel)
end Iris71.Certificate.Data
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualTime -/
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
/- AtlasRees71 -/
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable{K L:Type*} [Field K][Field L][Algebra K L]
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
/- AtlasColon71 -/
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable{K L:Type*} [Field K][Field L][Algebra K L]
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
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
/- AtlasAvoid71 -/
noncomputable section
namespace Atlas71
set_option maxHeartbeats 380000
set_option maxRecDepth 12000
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
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
/- AtlasHigh71 -/
noncomputable section
namespace Atlas71.Multi
section
open Finset
open scoped Classical
variable{ι:Type*}{f g:G ι→ℤ}{a b m n:ℕ}{d e:G ι}{l:List ι}
set_option maxHeartbeats 600000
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
end
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
variable{d e:G ι}{x y:L}{i:ι}
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
end
end Atlas71.Multi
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
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f g:MvPolynomial σ k}{n:ℕ}
set_option maxHeartbeats 750000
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
theorem JetTest.dimension(I:Ideal R):(T.poly I).natDegree≤dim I+T.extra:=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
 | h I ih=>
  by_cases hc:I≤T.center
  case neg=>rw[T.off I hc];simp
  rcases hc.eq_or_lt with rfl|hl
  · exact T.base
  by_cases hp:I.IsPrime
  · obtain⟨g,hg,hn⟩:=IsConcreteLE.exists_of_lt hl
    have hi:I<I⊔Ideal.span {g}:=lt_of_le_not_ge le_sup_left
     (fun h=>hn (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have ha:=ih _ hi
    have hb:=dim_strict hp hl T.prime.ne_top
    have hd:=dim_cut hp hn
    by_contra! hu
    have he:=Polynomial.natDegree_backwardDifference_eq_and_leadingCoeff_of_ne_zero
     (P:=T.poly I) (by norm_num:(1:ℚ)≠0) (by omega)
    have hne:T.poly I≠0:=by intro h;rw[h] at hu;simp at hu
    have hpos:=Polynomial.leadingCoeff_nonneg_of_eventually_eval_natCast_nonneg (T.positive I)
    have hval:0<(Polynomial.backwardDifference (1:ℚ) (T.poly I)).leadingCoeff:=by
     rw[he.2]
     have h₀:=lt_of_le_of_ne hpos (Polynomial.leadingCoeff_ne_zero.mpr hne).symm
     have h₁:0<(T.poly I).natDegree:=by omega
     positivity
    have heval:=T.cut_eval I (T.first g hg)
    rw[Nat.cast_one] at heval
    have hlt:(T.poly (I⊔Ideal.span {g})).natDegree <
      (Polynomial.backwardDifference (1:ℚ) (T.poly I)).natDegree:=by rw[he.1];omega
    have hb':=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
     le_rfl hlt.le heval
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hb'
    exact hval.not_ge hb'
  · obtain⟨g,hg,hf⟩:=split_ideal (ne_top_of_le_ne_top T.prime.ne_top hl.le) hp
    exact(Polynomial.natDegree_le_of_eventually_eval_natCast_le (T.positive I)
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
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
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
