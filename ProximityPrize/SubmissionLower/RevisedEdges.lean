import ProximityPrize.SubmissionLower.Sky101
import ProximityPrize.SubmissionLower.RevisedPrincipal
import ProximityPrize.SubmissionLower.RevisedRegister
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Atlas71.Multi
section
open Iris71 Finset
variable{a b m q x y d v μ:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
/-- A supporting line for the cost of a family with two starting times. -/
theorem rising_tangent(hb:0≤b)(hm:b< m)(ha:b<a)(hq:0≤q)
  (hx:0≤x)(hy:1-b*y>0)(hd:0≤d)
  (hx':a*x=a*y+(b*q/m)*(a-m))
  (hd':d*(1-b*y)=(m-b)*b*q/m^2)
  (hv:v≤1)(h:(a-b*v)*x≤1-v):
  (a-b)*(y+d)-(m-b)*d≤(1-v)*(1-b*y):=by
 have hp:=hb.trans_lt ha
 have hn:=hb.trans_lt hm
 have ht:(a-b)*x≤(1-v)*(1-b*x):=by linarith only[h]
  -- The residual denominator is positive.
 have hr:0<1-b*x:=by
  by_contra! hu
  have h₁:=ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hu)
  have h₂:=nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
  rw[le_antisymm h₂ hx] at hu
  norm_num at hu
 have hw:(1-b*x)*d*(a-m)≤(a-b)*(x-y):=by
  have he:a*((a-b)*(x-y)-(1-b*x)*d*(a-m)) =
    ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2:=by
   have he':a*(x-y)=b*q/m*(a-m):=by linarith only[hx']
   calc
    _=((a-b)+b*d*(a-m))*(a*(x-y))-a*(d*(1-b*y))*(a-m):=by ring
    _=_:=by rw[he',hd'];field_simp;ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (show 0 ≤
    ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 by positivity)) hp)
 apply le_of_mul_le_mul_left _ hr
 linarith only[hw,mul_le_mul_of_nonneg_left ht hy.le]

theorem mixed_integral(hb:0≤b)(hm:b< m)(hu:m<μ)
  (hx:0≤x)(hq:0≤q)
  (h:∀i<rows.n,b<rows.level i→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (1-b/rows.level i*v)*(rows.level i*x+(rows.level i-b)*q)≤1-v):
  (m-b+1673/10000*b)*(x+((m-b)/m)*q)≤1673/10000:=by
 have hp:=hb.trans_lt hm
 let y:=x+((m-b)/m)*q
 have hn:0≤y:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
 have hh:∃i<rows.n,0<rows.R i∧m<rows.level i:=by
  by_contra! hs
  have he:∀j<1,rows.Width (strip 1 j) m:=by
   intro j hj
   have he':j=0:=by omega
   exact⟨hp.le,fun i hi hr=>hs i hi (by simpa[he',strip] using hr)⟩
  exact hu.not_ge (by simpa using rows.integrate (by decide:0<1) he)
 obtain⟨i,hi,hv,ha⟩:=hh
 have hy:0<1-b*y:=by
  have he:=h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
  simp only[mul_zero,sub_zero,one_mul] at he
  have h₀:m*y≤1:=by
   have h₁:m*y=m*x+(m-b)*q:=by unfold y;field_simp
   rw[h₁]
   linarith only[he,mul_le_mul_of_nonneg_right ha.le hx,
    mul_le_mul_of_nonneg_right ha.le hq]
  by_cases h':y=0
  · simp[h']
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
 let d:=(m-b)*b*q/m^2/(1-b*y)
 have hd:0≤d:=by unfold d;have:=sub_pos.mpr hm;positivity
 by_cases hz:y+d=0
 · change _*y≤_
   rw[show y=0 by linarith only[hz,hn,hd]]
   norm_num
 have hs:=lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
 let z:=b+(m-b)*d/(y+d)
 have hl:b≤z:=le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
 have he (a:ℚ):(a-z)*(y+d)=(a-b)*(y+d)-(m-b)*d:=by
  unfold z
  rw[sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
 have ht:(μ-z)*(y+d)≤1673/10000*(1-b*y):=by
  apply fifth_integral (rows:=rows) (hb.trans hl) hs.le hy.le
  intro j hj h₀ v hv hw hr
  rw[he]
  let a:=rows.level j
  have ha:b<a:=hl.trans_lt h₀
  have h₁:=hb.trans_lt ha
  let u:=x+((a-b)/a)*q
  have hu':0≤u:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
  refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
  · unfold u y;field_simp;ring
  have hw':(a-b*v)*u=(1-b/a*v)*(a*x+(a-b)*q):=by unfold u;field_simp
  rw[hw']
  exact h j hj ha v hv hw hr
 rw[he] at ht
 change _*y≤_
 linarith only[ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Focus.blended{m₀:ℚ}(L₁:ι→ℚ)(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hp:∀i∈U,0≤L₁ i)(hm:b₀< m₀)(hu:m₀<μ)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i+(a-b₀)*L₁ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (m₀-b₀+1673/10000*b₀)*((∑i∈U,ℓ i)+((m₀-b₀)/m₀)*∑i∈U,L₁ i)≤1673/10000:=by
 apply mixed_integral (rows:=rows) hb hm hu (sum_nonneg ho) (sum_nonneg hp)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.stage he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.leak hu hl hv hw hr.le)
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hc
 exact hc
end
section
open Iris71 Finset
variable{a b m q x y d v μ:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem offset_integral{s:ℚ}(hs₀:0≤ s)(hb:0≤b)(hm:b< m)(hu:m<μ-s)
  (hx:0≤x)(hq:0≤q)
  (h:∀i<rows.n,b<(rows.level i-s)→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (1-b/(rows.level i-s)*v)*((rows.level i-s)*x+((rows.level i-s)-b)*q)≤1-v):
  (m-b+1673/10000*b)*(x+((m-b)/m)*q)≤1673/10000:=by
 have hp:=hb.trans_lt hm
 let y:=x+((m-b)/m)*q
 have hn:0≤y:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
 have hh:∃i<rows.n,0<rows.R i∧m<(rows.level i-s):=by
  by_contra! hs
  have he:∀j<1,rows.Width (strip 1 j) (m+s):=by
   intro j hj
   have he':j=0:=by omega
   exact⟨add_nonneg hp.le hs₀,fun i hi hr=>sub_le_iff_le_add.mp (hs i hi (by simpa[he',strip] using hr))⟩
  exact hu.not_ge (sub_le_iff_le_add.mpr (by simpa using rows.integrate (by decide:0<1) he))
 obtain⟨i,hi,hv,ha⟩:=hh
 have hy:0<1-b*y:=by
  have he:=h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
  simp only[mul_zero,sub_zero,one_mul] at he
  have h₀:m*y≤1:=by
   have h₁:m*y=m*x+(m-b)*q:=by unfold y;field_simp
   rw[h₁]
   linarith only[he,mul_le_mul_of_nonneg_right ha.le hx,
    mul_le_mul_of_nonneg_right ha.le hq]
  by_cases h':y=0
  · simp[h']
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
 let d:=(m-b)*b*q/m^2/(1-b*y)
 have hd:0≤d:=by unfold d;have:=sub_pos.mpr hm;positivity
 by_cases hz:y+d=0
 · change _*y≤_
   rw[show y=0 by linarith only[hz,hn,hd]]
   norm_num
 have hs:=lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
 let z:=b+(m-b)*d/(y+d)
 have hl:b≤z:=le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
 have he (a:ℚ):(a-z)*(y+d)=(a-b)*(y+d)-(m-b)*d:=by
  unfold z
  rw[sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
 have ht:(μ-s-z)*(y+d)≤1673/10000*(1-b*y):=by
  rw[sub_sub]
  apply fifth_integral (rows:=rows) (add_nonneg hs₀ (hb.trans hl)) hs.le hy.le
  intro j hj h₀ v hv hw hr
  rw[←sub_sub,he]
  let a:=(rows.level j-s)
  have ha:b<a:=hl.trans_lt (by unfold a;linarith only[h₀])
  have h₁:=hb.trans_lt ha
  let u:=x+((a-b)/a)*q
  have hu':0≤u:=add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
  refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
  · unfold u y;field_simp;ring
  have hw':(a-b*v)*u=(1-b/a*v)*(a*x+(a-b)*q):=by unfold u;field_simp
  rw[hw']
  exact h j hj ha v hv hw hr
 rw[he] at ht
 change _*y≤_
 linarith only[ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Focus.offset{m₀:ℚ}(L₁:ι→ℚ)(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,z i=x₀∨(z i=b₀∧k i=4))
  (hb:0≤x₀)(hs:x₀≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hp:∀i∈U,0≤L₁ i)(hm:b₀< m₀)(hu:m₀<μ)
  (hg:∀a>b₀, ∀i∈U,(a-x₀)*ℓ i+(a-b₀)*L₁ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (m₀-b₀+1673/10000*(b₀-x₀))*((∑i∈U,ℓ i)+((m₀-b₀)/(m₀-x₀))*∑i∈U,L₁ i)≤1673/10000:=by
 have hh':=offset_integral (rows:=rows) hb (sub_nonneg.mpr hs)
  (show b₀-x₀< m₀-x₀ by linarith) (show m₀-x₀<μ-x₀ by linarith) (sum_nonneg ho) (sum_nonneg hp)
 rw[sub_sub_sub_cancel_right] at hh'
 apply hh'
 intro i hi ht₀ v hv hw hr
 have h₀:b₀<rows.level i:=by linarith only[ht₀]
 obtain⟨t,d,ht,he,hw'⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hn':=sub_pos.mpr (hs.trans_lt h₀)
 have hu':=div_nonneg (sub_nonneg.mpr hs) hn'.le
 have hl:=(div_le_one hn').mpr (sub_le_sub h₀.le (le_refl x₀))
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hw'.stage he hn (by rw[hw'.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu')
  (by
   intro j hj
   rcases ha j hj with h|⟨h,he⟩
   · rw[h]
     exact Balance.drop (hs.trans_lt h₀) hs (hq _ h₀ j hj)
   rw[h,he]
   refine⟨h₀,?_,fun _ _ _ _=>le_rfl⟩
   intro l hl hl'
   rw[show l=4 by omega]
   simp[dropScale])
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu' hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hw'.leak hu' hl hv hw hr.le)
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hc
 rw[sub_sub_sub_cancel_right]
 exact hc
end
end Atlas71.Multi
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
section
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}  {F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{a τ m₀:ℚ}{I₀:Finset (Ideal R)}{ω:Ideal R→ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def beginAt:=value 215000
def median:=value 900000
theorem begin_lt:beginAt< median:=by norm_num[beginAt,median,value,rat]
theorem last_lt:lastAt<beginAt:=by norm_num[lastAt,beginAt,value,rat]
def stair(z τ a:ℚ):ℕ→ℚ
| 1=>lastAt
| 2=>beginAt
| 3=>τ
| 4=>z
| _=>a
def markAt:ℕ→ℚ
| 0=>0
| 1=>lastAt
| _=>beginAt
structure Late(N:Net Ω (Fin 5)) (C:ℕ) (z:ℚ) (P:Ideal R) (d:ℕ) (τ:ℚ):Prop where
 prime:P.IsPrime
 dimP:dim P=d
 lower:median≤τ
 upper:τ≤z
 top:age N C P≤ markAt d
 above:∀J:Ideal R,J.IsPrime→J<P→dim J<5→stair z τ 0 (dim J)≤age N C J
theorem Late.site(hl:Late N C z P d τ)(hs:ScaleEq G C E)(hd:d+b₁≤5)
  (hq:Nonempty (Probe N whole P 5 (normal5 b₁ G C d)))(a:ℚ):
  Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P (markAt d) (fiveCost b₁ E P d) d
   (stair z τ a):=by
 refine⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=dim_strict hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change stair z τ a (dim J)≤age N C J
 have he:stair z τ a (dim J)=stair z τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
theorem Late.raw(hl:Late N C z P d τ)(q:Weigh N G C)(hd:d≤5):
  Nonempty (Probe N whole P 5 (normal5 0 G C d)):=by
 letI:=hl.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hl.dimP,normal5]
theorem Late.both(hl:Late N C z P d τ)(q:Weigh N G C)(hd:d≤3)
  (ht:TwoLight P):Nonempty (Probe N whole P 5 (normal5 2 G C d)):=by
 obtain⟨Q,_⟩:=q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
 change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
 rw[normal5,pow_two,show 5-d-2=3-d by omega,←hl.dimP]
 exact⟨Q⟩
def width5(z:ℚ)(d:ℕ)(τ:ℚ):=
 match d with
 | 0=>lastAt*beginAt*τ*z
 | 1=>(beginAt-lastAt)*(τ-lastAt)*(z-lastAt)
 | _=>(τ-beginAt)*(z-beginAt)
theorem width5_pos(hz:median<z)(ht:median≤τ)(d:ℕ):0<width5 z d τ:=by
 have h₁:=lastAt_pos
 have h₂:=h₁.trans last_lt
 have h₃:=h₂.trans (begin_lt.trans_le ht)
 have h₄:=(lastAt_pos.trans (last_lt.trans (begin_lt.trans hz)))
 have hv:=sub_pos.mpr last_lt
 have hw:=sub_pos.mpr (last_lt.trans (begin_lt.trans_le ht))
 have hx:=sub_pos.mpr (last_lt.trans (begin_lt.trans (hz)))
 have hy:=sub_pos.mpr (begin_lt.trans_le ht)
 have hz:=sub_pos.mpr (begin_lt.trans (hz))
 unfold width5;split<;>positivity
theorem mark_le(hz:median<z)(hd:d≤2):markAt d≤z:=by
 have h₀:=(lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))).le
 have h₁:=(begin_lt.trans (hz)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases d<;>assumption
theorem reach(hz:median<z)(hd:d≤2)(ht:median≤τ)(ha:z<a)
  (j:ℕ)(hj:j<5)(hl:d≤j):markAt d≤ stair z τ a (j+1):=by
 have h₀:=lastAt_pos.le
 have h₁:=last_lt.le
 have h₂:=begin_lt.le.trans ht
 have h₃:=begin_lt.le.trans (hz.le)
 have h₄:=ha.le
 interval_cases d<;>interval_cases j<;>simp[markAt,stair]<;>linarith
theorem under(hz:median<z)(ht:τ≤z)(j:ℕ)(hj:j<4):stair z τ a (j+1)≤z:=by
 have h₁:=(begin_lt.trans (hz)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases j<;>first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq(hz:median<z)(hd:d≤2)(ht:τ≤z)(ha:z<a)(x:ℚ):
  (a-markAt d)*(x*width5 z d τ)=rise a (markAt d) (stair z τ a) x d 5:=by
 have h₁:=(begin_lt.trans (hz)).le.trans ha.le
 have h₂:=last_lt.le.trans h₁
 interval_cases d <;>
  simp[width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
   min_eq_right (ht.trans ha.le),min_eq_right ha.le]<;>ring
def jointShare(z E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(fiveCost 2 E P d*width5 z d x)

theorem joint_nonneg(hz:median<z)(he:0<E)(ht:median≤τ):0≤jointShare z E P d τ:=by
 have hh:=mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos hz ht d).le
 unfold jointShare
 split<;>exact mul_nonneg (by norm_num) hh

theorem joint_le(hz:median<z)(he:0<E)(hd:d≤1)(ht:median≤τ)(hu:τ≤z)
  (ha:z<a):a*jointShare z E P d τ ≤
   rise a (markAt d) (stair z τ a) (fiveCost 2 E P d) d 5:=by
 rw[←stair_eq hz (by omega) hu ha,jointShare, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (fiveCost_nn he) (width5_pos hz ht _).le)
 have hx:2*lastAt≤z:=by
  exact(show 2*lastAt≤ median by norm_num[lastAt,median,value,rat]).trans hz.le
 interval_cases d<;>simp[markAt]<;>linarith

theorem blended_total(ss:WindowSurvey N G C E rows)(hz:median<z)
  (hm:z< m₀)(hu:m₀<value M)
  (hp:∀i∈I₀,Pick N C z i)
  (hl:∀i∈I₀,dim i≠4→dim i≤1∧TwoLight i∧Late N C z i (dim i) (ω i)):
  (m₀-z+1673/10000*z) *
   ((∑i∈I₀,if dim i=4 then 0 else jointShare z E i (dim i) (ω i)) +
   ((m₀-z)/m₀)*∑i∈I₀,if dim i=4 then divWeight E i else 0)≤1673/10000:=by
 have hb:z≤z:=le_rfl
 have hpos:0<z:=lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
 refine Focus.blended (L:=id) (U:=I₀) (b₀:=z)
  (z:=fun i=>if dim i=4 then z else markAt (dim i))
  (q:=fun i=>if dim i=4 then divWeight E i else fiveCost 2 E i (dim i))
  (k:=dim)
  (y₀:=fun i a j=>if dim i=4 then a else stair z (ω i) a j)
  (ℓ:=fun i=>if dim i=4 then 0 else jointShare z E i (dim i) (ω i))
  (fun i=>if dim i=4 then divWeight E i else 0) ss.five
  (fun i hi j hj=>(hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
  (hpos.le.trans hb) ?_ ?_ hm hu ?_
 · intro a ha i hi
   by_cases hd:dim i=4
   · simp only[hd,ite_true]
     exact(hp i hi).divSite ss hd le_rfl a
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact ht.site ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
 · intro a ha i hi j hj hk
   by_cases hd:dim i=4
   · simpa only[hd,ite_true] using ha.le
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact reach hz (by omega) ht.lower (hb.trans_lt ha) j hj hk
 · intro a _ i _;split<;>exact le_rfl
 · intro a ha i hi j hj hk hx
   by_cases hd:dim i=4
   · omega
   simp only[if_neg hd]
   exact(under hz (hl i hi hd).2.2.upper j hx).trans hb
 · intro i hi
   split
   · exact⟨hpos.le.trans hb,le_rfl⟩
   rename_i hd
   have he:=(hl i hi hd).1
   refine⟨?_,(mark_le hz (by omega)).trans hb⟩
   rcases he.eq_or_lt with h|h
   · rw[h];exact lastAt_pos.le
   rw[show dim i=0 by omega];exact le_rfl
 · intro i hi;split
   · exact le_rfl
   rename_i hd
   exact joint_nonneg hz ss.scale.large (hl i hi hd).2.2.lower
 · intro i _;split
   · exact fiveCost_nn ss.scale.large
   exact le_rfl
 intro a ha i hi
 by_cases hd:dim i=4
 · simp only[hd,ite_true,mul_zero,zero_add]
   simp[rise,mul_comm]
 simp only[if_neg hd,mul_zero,add_zero]
 obtain⟨hn,_,ht⟩:=hl i hi hd
 exact joint_le hz ss.scale.large hn ht.lower ht.upper (hb.trans_lt ha)
end
section
variable{g:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{J P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem full_face : stageBox = «Y» * S^3120000 * T^276800 := by
 rw[←seedBox]
 change boxSpace slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
theorem wide_ge(hp:P.IsPrime):1≤deg P stageBox:=by
 have hh:0<deg P stageBox:=deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω Atlas71.Physical.Revised.limits)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) stageBox):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) stageBox) by omega)
theorem area5_line(hp:dim P=1):
  area5 P 1=lineH P+Settlement.A*lineN P+Settlement.B*lineR P:=by
 have h₀:ProperList ([]:List System):=by simp[ProperList]
 rw[area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
  mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
  mixed_plus h₀ hp.le jet_good S_good]
 unfold lineH lineN lineR Settlement.A Settlement.B
 push_cast;ring
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
def lineError(P:Ideal R)(τ:ℚ):=
 35*lineR P+lineN P+710000000*(17/10000)*timeL τ*lineH P
def lineBill(I:Finset (Ideal R))(t₀:Ideal R→ℚ):=
 ∑P∈curvePart I,lineError P (t₀ P)

theorem curve_debit(hp:dim P=1)(hn:median≤τ)(hz:median<z):
  lineError P τ≤710000000/(z-lastAt)*(area5 P 1*width5 z 1 τ):=by
 have h₁:0≤lineN P:=lineN_nn hp.le
 have h₂:0≤lineR P:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.le
 have he:171/20000≤timeL τ:=by
  unfold timeL
  norm_num[median,lastAt,value,rat] at hn ⊢
  linarith
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold lineError
 rw[area5_line hp]
 change _≤_*(_*((beginAt-lastAt)*timeL τ*(z-lastAt)))
 rw[←mul_assoc _ _ (z-lastAt),←mul_assoc _ _ (z-lastAt)]
 have hpos:=sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
 rw[mul_right_comm _ _ (z-lastAt),div_mul_cancel₀ _ hpos.ne']
 norm_num[lastAt,beginAt,value,rat,Settlement.A,Settlement.B]
 linarith only[hu,hv,h₁,h₂]

theorem joint_point(he:0<E)(hz:median<z)(hP:P.IsPrime)
  (hp:house*E^3/(lastAt*beginAt*median*z)≤b₀):
  1≤b₀*jointShare z E P 0 median:=by
 have hh:1≤area5 P 0:=by simpa[area5] using wide_ge hP
 have hn:=house_pos
 have hd:=width5_pos hz (le_refl median) 0
 have hv:0<b₀:=lt_of_lt_of_le (div_pos (mul_pos hn (pow_pos he _)) hd) hp
 rw[jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 have h₀:=(div_le_iff₀ hd).mp hp
 exact h₀.trans (mul_le_mul_of_nonneg_left (by simpa using (mul_le_mul_of_nonneg_right hh hd.le)) hv.le)
theorem joint_line(he:0<E)(hz:median<z)
  (hp:2*(house*E^2*710000000/(z-lastAt))≤b₀)
  (hP:dim P=1)(ht:median≤τ):
  lineError P τ≤b₀*jointShare z E P 1 τ:=by
 apply(curve_debit hP ht hz).trans
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (joint_nonneg hz he ht))
 rw[jointShare,ite_eq_right (by decide:¬(1:ℕ)=0),fiveCost]
 have hn:=house_pos
 have hd:=sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
 exact le_of_eq (by norm_num;field_simp)
theorem Pick.late(q:Pick N C z P)(hz:median<z)(hd:dim P≤2):
  Late N C z P (dim P) median:=by
 refine⟨q.prime,rfl,le_rfl,hz.le,?_,?_⟩
 · have hh:=q.small
   interval_cases he:dim P
   · exact hh
   · exact(show age N C P≤value 45000 from hh).trans (by norm_num[markAt,lastAt,value,rat])
   exact hh
 intro J hj hl hv
 have hx:=q.pure J hj hl hv
 have h₀:=dim_strict hj hl q.prime.ne_top
 have hpos:1≤dim J:=by omega
 interval_cases he:dim J
 · exact(show age N C J>value 45000 from hx).le.trans' (by norm_num[stair,lastAt,value,rat])
 · exact hx.le
 · exact hx.le
 exact hx.le

theorem Chosen.late{F₀:Ideal R}(h:Chosen N C i₁ P F₀)(q:Pick N C (gateTime j₁) P)
  (hc:median<value i₁.stop)(hu:value i₁.stop≤gateTime j₁)(hd:dim P≤2):
  Late N C (gateTime j₁) P (dim P) (closeTime i₁ N C F₀):=by
 have hq:=q.late (hc.trans_le hu) hd
 refine⟨q.prime,rfl,(h.low hc q hd).le,(h.high hc).trans hu,hq.top,?_⟩
 intro J hj hl hv
 have h₀:=hq.above J hj hl hv
 by_cases he:dim J=3
 · rw[he]
   have hh:=h.least J hj he hl.le
   change closeTime i₁ N C F₀≤_
   unfold closeTime;split<;>rename_i hn
   · rwa[ite_eq_left hn] at hh
   rw[ite_eq_right hn] at hh
   exact max_le (begin_lt.le.trans (q.over 3 (by decide) J hj hl he)) hh
 interval_cases hh:dim J<;>first | exact h₀ | omega
end
section
variable{g J:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def pointsOnly(Γ:Finset K)(cut:K→Ideal R):=Γ.filter fun z=>dim (cut z)=0
theorem Regular.mixed_bill{p₁:ℚ}(q:Regular N C i₁ j₁ g w₀ Γ Δ cut)
  (ss:WindowSurvey N G C E rows)(hsTime:value i₁.stop<gateTime j₁)
  (hb₀:house*E^3/(lastAt*beginAt*median*gateTime j₁)≤b₀)
  (hb₁:2*(house*E^2*710000000/(gateTime j₁-lastAt))≤b₀)
  (hm:gateTime j₁< m₀)(hu:m₀<value M)
  (hc:p₁*Census.scale≤b₀*((m₀-gateTime j₁)/m₀))
  (hmax:b₀*(1673/10000)≤x*Census.scale*(m₀-gateTime j₁+1673/10000*gateTime j₁)):
  ((pointsOnly Γ cut).card:ℚ)+lineBill (kids Δ cut)
   (fun i=>closeTime i₁ N C (seating N C i₁ i)) +
   p₁*Census.scale*(∑i∈(divisors Γ cut).image cut,divWeight E i)≤x*Census.scale:=by
 have hz:median<gateTime j₁:=q.time.trans hsTime
 let picks₀:=(pointsOnly Γ cut).image cut
 let picks₁:=curvePart (kids Δ cut)
 let t':=fun i=>closeTime i₁ N C (seating N C i₁ i)
 let ω:=fun i=>if dim i=0 then median else t' i
 have hs (v) (hv:v∈pointsOnly Γ cut):cut v=stamp g w₀ v:=by
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact prime_eq_of_dim (q.has v h).prime (stamp_prime g w₀ v).ne_top (q.onMark v h)
   (by rw[h'];exact Nat.zero_le _)
 have hx (i) (hi:i∈picks₀):Pick N C (gateTime j₁) i∧dim i=0∧TwoLight i:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h',by rw[hs v hv];exact stamp_light ..⟩
 have hy (i) (hi:i∈picks₁):Pick N C (gateTime j₁) i∧dim i=1∧TwoLight i∧Late N C (gateTime j₁) i 1 (t' i):=by
  have hv:i∈kids Δ cut:=(mem_filter.mp hi).1
  obtain⟨h₀,hd,hu,hc⟩:=q.kid hv
  have hb:=(mem_filter.mp hi).2
  unfold rankKid at hb
  have hi₁:dim i=1:=by omega
  have hline:Line i:=by
   rcases hc with hl|hl
   · exact hl.2
   have:=hl.2.size
   omega
  have hl:=(seated N C i₁ i).late h₀ q.time hsTime.le hu
  rw[hi₁] at hl
  exact⟨h₀,hi₁,hline.light,hl⟩
 have pick (i) (hi:i∈picks₀ ∪ picks₁):Pick N C (gateTime j₁) i∧dim i≤1∧TwoLight i ∧
   Late N C (gateTime j₁) i (dim i) (ω i):=by
  dsimp only[ω]
  rcases mem_union.mp hi with h|h
  · obtain⟨hp,hd,hl⟩:=hx i h
    rw[ite_eq_left hd]
    exact⟨hp,by omega,hl,hp.late hz (by omega)⟩
  obtain⟨hp,hd,hl,ht⟩:=hy i h
  rw[hd,ite_eq_right (by decide:¬(1:ℕ)=0)]
  exact⟨hp,le_rfl,hl,ht⟩
 let divs:=(divisors Γ cut).image cut
 have hv (i) (hi:i∈divs):Pick N C (gateTime j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h'⟩
 have ha (i) (hi:i∈picks₀ ∪ picks₁):dim i≠4:=by
  have:=(pick i hi).2.1
  omega
 have hd:Disjoint (picks₀ ∪ picks₁) divs:=
  disjoint_left.mpr (fun i hi hj=>ha i hi (hv i hj).2)
 have hh:=blended_total (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) ss hz hm hu
  (fun i hi=>(mem_union.mp hi).elim (fun h=>(pick i h).1) (fun h=>(hv i h).1))
  (fun i hi hn=>(pick i ((mem_union.mp hi).resolve_right (fun h=>hn (hv i h).2))).2)
 have split_sum (u w:Ideal R→ℚ):
   (∑i∈(picks₀ ∪ picks₁) ∪ divs,if dim i=4 then u i else w i) =
   (∑i∈picks₀ ∪ picks₁,w i) + ∑i∈divs,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (ha i hi))
   (sum_congr rfl fun i hi=>if_pos (hv i hi).2)
 rw[split_sum (fun _=>0) (fun i=>jointShare (gateTime j₁) E i (dim i) (ω i)),
  split_sum (divWeight E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
 have hx':0<gateTime j₁:=lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
 have hn:0≤b₀:=le_trans (div_nonneg (mul_nonneg house_pos.le (pow_nonneg ss.scale.large.le _))
  (width5_pos hz (le_refl median) 0).le) hb₀
 have hb:b₀*((∑i∈picks₀ ∪ picks₁,jointShare (gateTime j₁) E i (dim i) (ω i))+
    ((m₀-gateTime j₁)/m₀)*∑i∈divs,divWeight E i)≤x*Census.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-gateTime j₁+1673/10000*gateTime j₁ from
   add_pos (sub_pos.mpr hm) (by positivity))
  linarith only[hmax,mul_le_mul_of_nonneg_left hh hn]
 have hdis:Disjoint picks₀ picks₁:=by
  refine disjoint_left.mpr fun i hi hj=> ?_
  have h:=(hx i hi).2.1
  have h':=(hy i hj).2.1
  omega
 have hcard:picks₀.card=(pointsOnly Γ cut).card:=by
  apply card_image_of_injOn
  intro i hi j hj he
  rw[hs i hi,hs j hj] at he
  exact stamp_inj g w₀ he
 rw[mul_add,mul_sum,←mul_assoc] at hb
 refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
  (sum_nonneg (s:=divs) (fun i _=>show 0≤divWeight E i from fiveCost_nn ss.scale.large)))) hb
 rw[sum_union hdis]
 refine add_le_add ?_ ?_
 · rw[←hcard,show(picks₀.card:ℚ)= ∑_∈picks₀,(1:ℚ) by simp]
   refine sum_le_sum fun i hi=> ?_
   have hd:=(hx i hi).2.1
   rw[show ω i=median by exact ite_eq_left hd,hd]
   exact joint_point ss.scale.large hz (hx i hi).1.prime hb₀
 unfold lineBill
 refine sum_le_sum fun i hi=> ?_
 obtain⟨_,hd,_,hl⟩:=hy i hi
 rw[show ω i=t' i by exact ite_eq_right (by omega),hd]
 exact joint_line ss.scale.large hz hb₁ hd hl.lower
end
section
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{I₀ J₀:Finset (Ideal R)}{m₀ τ:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def quickStep(z:ℚ)(a:ℚ)(j:ℕ):=if j=4 then z else a
structure Quick(N:Net Ω (Fin 5)) (C:ℕ) (z τ:ℚ) (P:Ideal R):Prop where
 prime:P.IsPrime
 dimP:dim P=3
 early:age N C P≤τ
 clear:∀J:Ideal R,J.IsPrime→J<P→dim J=4→z<age N C J
theorem Quick.advance_raw(hf:Quick N C z τ P)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 0 G C 3)):=by
 letI:=hf.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hf.prime q.valid
  (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hf.dimP]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hf.dimP,normal5]
theorem Quick.advance_one(hf:Quick N C z τ P)(q:Weigh N G C)(hh:OneLight P):
  Nonempty (Probe N whole P 5 (normal5 1 G C 3)):=by
 obtain⟨Q,_⟩:=q.one (π:=whole) (restriction_id ..) hf.prime hh hf.dimP (n:=5) (r:=0) rfl rfl
 rw[normal5,show 5-3-1=1 from rfl,pow_one,pow_one,mul_comm]
 exact⟨Q⟩
theorem Quick.advance(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(a:ℚ):
  Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P τ (fiveCost (divLevel P) E P 3)
   3 (quickStep z a):=by
 have hb:3+divLevel P≤5:=by unfold divLevel;split<;>decide
 have hq:Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 3)):=by
  unfold divLevel
  split
  · exact hf.advance_one ss.weights (by assumption)
  exact hf.advance_raw ss.weights
 refine⟨hf.dimP,fiveCost_nn ss.scale.large,⟨_,hq,(five_mass ss.scale hb).le⟩,hf.early,?_⟩
 intro J hj hJ hu
 have hd:=dim_strict hj hJ hf.prime.ne_top
 rw[hf.dimP] at hd
 have he:dim J=4:=by omega
 rw[he]
 exact(hf.clear J hj hJ he).le

theorem speed(ss:WindowSurvey N G C E rows)(hs₀:0≤τ)(hs:τ≤z)
  (hm:z< m₀)(hu:m₀<value M)
  (h₃:∀i∈I₀,Quick N C z τ i)
  (h₄:∀i∈J₀,Pick N C z i∧dim i=4):
  (m₀-z+1673/10000*(z-τ))*
   ((∑i∈I₀,fiveCost (divLevel i) E i 3*(z-τ))+
   ((m₀-z)/(m₀-τ))*∑i∈J₀,divWeight E i)≤1673/10000:=by
 have hn:∀i∈I₀ ∪ J₀, ∀j∈I₀ ∪ J₀,i≤j→i=j:=by
  intro i hi j hj h
  rcases mem_union.mp hi with hi|hi<;>rcases mem_union.mp hj with hj|hj
  · exact prime_eq_of_dim (h₃ i hi).prime (h₃ j hj).prime.ne_top h
     (by rw[(h₃ i hi).dimP,(h₃ j hj).dimP])
  · exact prime_eq_of_dim (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
     (by rw[(h₃ i hi).dimP,(h₄ j hj).2];decide)
  · by_contra hh
    obtain⟨hp,hd⟩:=h₄ i hi
    have ht:=hp.small
    rw[hd,atDim] at ht
    exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
  exact(h₄ i hi).1.antichain (h₄ j hj).1 h
 have hd:Disjoint I₀ J₀:=by
  refine disjoint_left.mpr (fun i hi hj=> ?_)
  have:=(h₃ i hi).dimP
  have:=(h₄ i hj).2
  omega
 have hh (i) (hi:i∈I₀ ∪ J₀) (h:i∉J₀):=h₃ i ((mem_union.mp hi).resolve_right h)
 have split_sum (u w:Ideal R→ℚ):
   (∑i∈I₀ ∪ J₀,if i∈J₀ then u i else w i) =
   (∑i∈I₀,w i) + ∑i∈J₀,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (disjoint_left.mp hd hi))
   (sum_congr rfl fun i hi=>if_pos hi)
 have hv:=Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=z) (x₀:=τ)
  (z:=fun i=>if i∈J₀ then z else τ)
  (q:=fun i=>if i∈J₀ then divWeight E i else fiveCost (divLevel i) E i 3)
  (k:=fun i=>if i∈J₀ then 4 else 3)
  (y₀:=fun i a j=>if i∈J₀ then a else quickStep z a j)
  (ℓ:=fun i=>if i∈J₀ then 0 else fiveCost (divLevel i) E i 3*(z-τ))
  (fun i=>if i∈J₀ then divWeight E i else 0) ss.five hn
  (by
   intro a ha i hi
   by_cases hj:i∈J₀
   · simp only[if_pos hj]
     exact(h₄ i hj).1.divSite ss (h₄ i hj).2 le_rfl a
   simp only[if_neg hj]
   exact(hh i hi hj).advance ss a)
  (by
   intro a ha i hi j hj hk
   split
   · exact ha.le
   unfold quickStep
   split
   · exact hs
   exact hs.trans ha.le)
  (by intro a _ i _;split<;>exact le_rfl)
  (by
   intro a ha i hi j hj hk hx
   split<;>rename_i hv
   · rw[if_pos hv] at hk
     omega
   rw[if_neg hv] at hk
   rw[show j=3 by omega]
   rfl)
  (by intro i _;split<;>simp[*])
  hs₀ hs
  (by intro i _;split;exact le_rfl;exact mul_nonneg (fiveCost_nn ss.scale.large) (sub_nonneg.mpr hs))
  (by intro i _;split;exact fiveCost_nn ss.scale.large;exact le_rfl)
  hm hu (by
   intro a ha i _
   by_cases hj:i∈J₀<;>simp[hj,quickStep,rise,min_eq_right ha.le]<;>exact le_of_eq (by ring))
 rw[split_sum (fun _=>0) (fun i=>fiveCost (divLevel i) E i 3*(z-τ)),
  split_sum (divWeight E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
 exact hv
end
section
variable{g J:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def badOwner(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 P≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>badOwner N C (home N C i₁ cut z)
def failsLine(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>dim (cut z)=1∧ ¬Line (cut z)
def failsSurface(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>dim (cut z)=2∧ ¬Surface (cut z)
def keepOnly(N:Net Ω (Fin 5))(C:ℕ)(i₁:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 Γ.filter fun z=>Usable N C i₁ (cut z)
def extra3(P:Ideal R):ℚ:=
 if OneLight P then 371882391*area5 P 3 else 6700000*area5 P 3

theorem Assignment.keep(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (hc:median<value i₁.stop):Regular N C i₁ j₁ g w₀ Γ (keepOnly N C i₁ Γ cut) cut:=
 ⟨sel,hc,Finset.filter_subset ..,fun _ h=>(mem_filter.mp h).2⟩
theorem Assignment.cover(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)(i₁:Bin):(Γ.card:ℚ)≤(keepOnly N C i₁ Γ cut).card+(Section.divisors Γ cut).card +
  (drops N C i₁ Γ cut).card+(pointsOnly Γ cut).card +
  (failsLine Γ cut).card+((failsSurface Γ cut).card:ℚ):=by
 have hc:Γ⊆keepOnly N C i₁ Γ cut ∪ (Section.divisors Γ cut ∪ (drops N C i₁ Γ cut ∪
   (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))):=by
  intro z hz
  simp only[keepOnly,Section.divisors,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
  by_cases ht:dim (cut z)=4
  · exact .inr (.inl ht)
  by_cases hb:badOwner N C (home N C i₁ cut z)
  · exact .inr (.inr (.inl hb))
  by_cases h₀:dim (cut z)=0
  · exact .inr (.inr (.inr (.inl h₀)))
  by_cases hl:dim (cut z)=1∧ ¬Line (cut z)
  · exact .inr (.inr (.inr (.inr (.inl hl))))
  by_cases hs:dim (cut z)=2∧ ¬Surface (cut z)
  · exact .inr (.inr (.inr (.inr (.inr hs))))
  have h₅:=(sel.has z hz).proper
  left
  refine⟨by omega,by omega,?_,fun he=>Classical.byContradiction fun h=>hb ⟨he,h⟩⟩
  intro hd
  have hh:dim (cut z)=1∨dim (cut z)=2:=by omega
  rcases hh with hh|hh
  · exact .inl ⟨by rw[rankKid,hh],Classical.byContradiction fun h=>hl ⟨hh,h⟩⟩
  exact .inr ⟨by rw[rankKid,hh],Classical.byContradiction fun h=>hs ⟨hh,h⟩⟩
 have hu:=Finset.card_le_card hc
 have hv:Γ.card≤(keepOnly N C i₁ Γ cut).card+((Section.divisors Γ cut).card +
   ((drops N C i₁ Γ cut).card+((pointsOnly Γ cut).card +
   ((failsLine Γ cut).card+(failsSurface Γ cut).card)))):=by
  apply le_trans hu
  iterate 4
   apply le_trans (card_union_le _ _)
   apply Nat.add_le_add_left
  exact card_union_le _ _
 simp only[←add_assoc] at hv
 exact_mod_cast hv
theorem Assignment.quick_bill(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (ss:WindowSurvey N G C E rows)(hg:value i₁.stop≤gateTime j₁)
  (hd:∀P:Ideal R,Quick N C (gateTime j₁) (value i₁.stop) P→(¬∃axis,Parent P axis) →
   ∀Δ⊆Γ,On g w₀ P Δ→(Δ.card:ℚ)≤extra3 P)
  (hm:gateTime j₁< m₀)(hu:m₀<value M)
  {u w:ℚ}(hp:0≤u)
  (hq:371882391*(house*E)≤u*Census.scale*(gateTime j₁-value i₁.stop))
  (hr:6700000*(house*E^2)≤u*Census.scale*(gateTime j₁-value i₁.stop))
  (hc:w≤u*((m₀-gateTime j₁)/(m₀-value i₁.stop)))
  (hx:u*(1673/10000)≤x*(m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop))):
  ((drops N C i₁ Γ cut).card:ℚ) +
   w*Census.scale*(∑i∈(Section.divisors Γ cut).image cut,divWeight E i)≤x*Census.scale:=by
 let B₀:=drops N C i₁ Γ cut
 let R₀:=B₀.image (home N C i₁ cut)
 have hh (P) (hP:P∈R₀):Quick N C (gateTime j₁) (value i₁.stop) P∧ ¬∃axis,Parent P axis:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hne,hbad⟩:=mem_filter.mp hz
  have h₀:=seated N C i₁ (cut z)
  obtain⟨hp,hd,hv⟩:=h₀.real hne
  refine⟨⟨hp,hd,hv,?_⟩,?_⟩
  · intro J hj hJ he
    have h:=(sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
    rw[he] at h
    exact h
  rintro ⟨axis,h⟩
  exact hbad (by rw[h.axis_eq];exact h)

 let V₀:=(Section.divisors Γ cut).image cut
 have hv (i) (hi:i∈V₀):Pick N C (gateTime j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨sel.has v h,h'⟩
 have hh':=speed ss (by unfold value rat;positivity) hg hm hu (fun i hi=>(hh i hi).1) hv
 have hs:0≤Census.scale:=by norm_num[Census.scale]
 have he:u*Census.scale*((∑i∈R₀,fiveCost (divLevel i) E i 3*(gateTime j₁-value i₁.stop))+
   ((m₀-gateTime j₁)/(m₀-value i₁.stop))*∑i∈V₀,divWeight E i)≤x*Census.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop) from
   add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
  linarith only[mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
 rw[mul_add,mul_sum] at he
 refine le_trans (add_le_add ?_ ?_) he
 swap
 ·
  rw[←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _=>fiveCost_nn ss.scale.large))
  linarith only[mul_le_mul_of_nonneg_right hc hs]
 rw[←fiber_sum (I₀:=R₀) B₀ (home N C i₁ cut) (fun i hi=>mem_image_of_mem _ hi)]
 refine le_trans (b:=∑i∈R₀,extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
 ·
  intro P hP
  refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
  · exact fun _ hz=>(mem_filter.mp (fiber_mem.mp hz).1).1
  intro z hz f hf
  obtain⟨hz,he⟩:=fiber_mem.mp hz
  rw[←he] at hf
  exact sel.onMark z (mem_filter.mp hz).1 ((seated N C i₁ (cut z)).cover hf)
 let y:=u*Census.scale
 intro i hi
 rw[fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
 apply(le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
 have ha:=area5_nn i 3

 have ht₁:=mul_le_mul_of_nonneg_left hq ha
 have ht₀:=mul_le_mul_of_nonneg_left hr ha
 by_cases hv':OneLight i <;>
  norm_num[divLevel,hv',extra3,y]<;>linarith only[ht₁,ht₀]
end
end Iris71.Certificate.Corridor.Section
end
section
/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
theorem full_simplex(a:ℕ)(ha:a≤14448):standard (Fin 5) Ω^a≤ stageBox:=by
 rw[standard_pow]
 intro f hf
 rw[MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
 rw[stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
 intro m hm
 have hh:=(Finset.sup_le_iff.mp hf) m hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hh
 change m 0+m 1+m 2≤88024∧m 1+2*m 2≤28896∧_
 refine⟨by omega,by omega,?_⟩
 intro i
 fin_cases i
 · change m 3≤3119999+1;omega
 change m 4≤276799+1;omega
theorem degree_power_sub{a:ℕ}(P:Ideal R)(h:standard (Fin 5) Ω^a≤ stageBox):
  (a:ℚ)^dim P*deg P (standard (Fin 5) Ω)≤deg P stageBox:=by
 rw[←deg_pow (standard_good _ _)]
 exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω Atlas71.Physical.Revised.limits) h
theorem area5_standard(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤area5 P d:=by
 have h:=degree_power_sub P (full_simplex 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,area5]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor(hp:P.IsPrime)(hd:dim P=d):
  (14448/88024:ℚ)^d≤area5 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable{n p:ℕ}{j:σ}

/- AtlasPowerBase71 -/
section
def PowersFree(π:R →ₐ[K] S)(J:Ideal S)(n:ℕ)(j:σ):Prop:=
 ∀r:Fin n→R,(∑i,π (r i)*MvPolynomial.X j^i.val)∈J→ ∀i,π (r i)∈J
theorem PowersFree.indep(hp:PowersFree π (RingHom.ker δ) n j)
  (hm:Ratios θ)(h:δ.comp π=castTo θ L):
  LinearIndependent E (fun i:Fin n=>δ (MvPolynomial.X j)^i.val):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 choose a b hb ha using fun i=>hm (c i)
 let D:= ∏i,b i
 let f:=fun i=>a i * ∏j∈univ.erase i,b j
 have hn:θ D≠0:=by
  unfold D;rw[map_prod];exact prod_ne_zero_iff.mpr fun i _=>hb i
 have hh (i):θ (f i)=θ D*c i:=by
  have hx:b i*(∏j∈univ.erase i,b j)=D:=mul_prod_erase _ b (mem_univ _)
  rw[←ha i,←hx,map_mul]
  rw[map_mul]
  field_simp [hb i]
 have hv (i):δ (π (f i))=algebraMap E L (θ D*c i):=by
  rw[←hh,←AlgHom.comp_apply,h]
  rfl
 have ht:(∑i,π (f i)*MvPolynomial.X j^i.val)∈RingHom.ker δ:=by
  rw[RingHom.mem_ker,map_sum]
  simp only[Algebra.smul_def] at hc
  simp only[map_mul,hv,map_pow,mul_assoc]
  rw[←mul_sum]
  exact mul_eq_zero_of_right _ hc
 have hz:=RingHom.mem_ker.mp (hp f ht i)
 change δ (π (f i))=0 at hz
 rw[hv] at hz
 exact(mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size(hp:PowersFree π (RingHom.ker δ) n j)
  (hm:Ratios θ)(h:δ.comp π=castTo θ L){m:ℕ}(he:n≤ m):
  n≤extensionSize E δ m:=by
 have:=((standard_good σ K).pow m).2
 let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
 have hu (i:Fin n):δ (MvPolynomial.X j)^i.val∈U:=by
  apply over_mem
  refine⟨MvPolynomial.X j^i.val,?_,map_pow δ _ _⟩
  change MvPolynomial.X j^i.val∈standard σ K^m
  rw[standard_pow,mem_restrictTotalDegree]
  exact((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
 haveI:Module.Finite E U:=by unfold U;infer_instance
 simpa[extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end

/- AtlasPowerFloor71 -/
section
variable[Infinite K]
theorem powers_projection(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hd:dim (RingHom.ker δ)=dim (RingHom.ker θ))(hfree:PowersFree π (RingHom.ker δ) n j):
  ∃d:ℕ,n≤d∧ ∀l:List (Submodule K R),ProperList l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (l.map (carry π))=(d:ℚ)*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:ProperList p:=ProperList.replicate (standard_good _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0< mixed I p:=deg_positive (RingHom.ker_isPrime θ).ne_top
  (standard_good _ _) (standard_ample _ _)
 obtain⟨r,hr⟩:=horizontal hm h hp (hd.le.trans hq) hq
 refine⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
 intro l hl hd'
 obtain⟨s,hs⟩:=horizontal hm h hl (hd.le.trans hd') hd'
 have he:=(hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
 rw[hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor(hj:J.IsPrime)
  (π:R →ₐ[K] S)(hd:dim J=dim (J.comap π))(hfree:PowersFree π J n j):
  ∃d:ℕ,n≤d∧ ∀l:List (Submodule K R),ProperList l →
   dim (J.comap π)≤l.length →
   mixed J (l.map (carry π))=(d:ℚ)*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(geomPoint J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (ker_geomPoint J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(geomPoint J).comp π=castTo (geomPoint I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw[ker_geomPoint,ker_geomPoint];exact hd)
  (by rw[ker_geomPoint];exact hfree)
 rw[ker_geomPoint,ker_geomPoint] at hh
 exact hh
end

/- AtlasPowerTangent71 -/
section
theorem derivation_free[CharP K p](hp:J.IsPrime)(D:Derivation K S S)
  (hj:D (MvPolynomial.X j)∉J)(hπ:∀r,D (π r)=0)
  (hD:∀f∈J,D f∈J)(h:n≤p):PowersFree π J n j:=by
 induction n with
 | zero=>exact fun _ _ i=>Fin.elim0 i
 | succ n ih=>
  intro r hr i
  let x:=(MvPolynomial.X j:S)
  let g:Fin n→R:=fun i=>(i.succ.val:R)*r i.succ
  have he:D (∑i,π (r i)*x^i.val)=D x*(∑i,π (g i)*x^i.val):=by
   rw[Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
   apply sum_congr rfl
   intro b _
   rw[Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
    nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
   unfold g
   rw[map_mul,map_natCast,Fin.val_succ]
   ring
  have hm:=hD _ hr
  rw[he] at hm
  have ht:=ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
  have hs (v:Fin n):π (r v.succ)∈J:=by
   have hn:(v.succ.val:K)≠0:=by
    rw[Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
   have hh:=ht v
   unfold g at hh
   rw[map_mul,map_natCast] at hh
   refine(hp.mem_or_mem hh).resolve_left ?_
   rw[←map_natCast (algebraMap K S)]
   exact fun hz=>hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
    ((isUnit_iff_ne_zero.mpr hn).map _))
  refine Fin.cases ?_ hs i
  rw[Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
  exact(J.add_mem_iff_left (J.sum_mem fun v _=>Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename{f:ι→σ}(D:Derivation K S S)
  (hx:∀i,D (MvPolynomial.X (f i))=0)(a:R):
  D (rename f a)=0:=by
 induction a using MvPolynomial.induction_on with
 | C c=>rw[rename_C];exact D.map_algebraMap _
 | add a b ha hb=>rw[map_add,map_add,ha,hb,add_zero]
 | mul_X a i ha=>rw[map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R

/- AtlasPowerJet71 -/
section
theorem one_free(h:¬ OneLight P)(hf:F∈P):pderiv 3 F∈P∧pderiv 4 F∈P:=
 ⟨Classical.byContradiction fun h'=>h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h'=>h ⟨F,hf,Or.inr h'⟩⟩
theorem seed_normal (hp : P.IsPrime) (h : ¬TwoLight P) :
    ∃ D : Derivation Ω R R, (∀ f ∈ P, D f ∈ P) ∧
      (∀ i, D (MvPolynomial.X (xSlot slots i)) = 0) ∧ ∃ j, D (MvPolynomial.X j) ∉ P := by
  by_cases hh : OneLight P
  · obtain ⟨F,hF,h'⟩ := hh
    let D : Derivation Ω R R := (pderiv 3 F) • pderiv 4 - (pderiv 4 F) • pderiv 3
    have he (i : Fin 5) : D (MvPolynomial.X i) = pderiv 3 F * pderiv 4 (MvPolynomial.X i : R) -
        pderiv 4 F * pderiv 3 (MvPolynomial.X i : R) := rfl
    refine ⟨D,fun f hf => Classical.byContradiction fun hn => h ⟨F,hF,f,hf,hn⟩,?_,?_⟩
    · intro i
      rw [he,pderiv_X_of_ne (show xSlot slots i ≠ 4 by fin_cases i <;> decide),
        pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),mul_zero,mul_zero,sub_zero]
    rcases h' with h'|h'
    · exact ⟨4,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (4:Fin 5) ≠ 3 by decide)]
                  simpa using h'⟩
    exact ⟨3,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (3:Fin 5) ≠ 4 by decide)]
                simpa using h'⟩
  refine ⟨pderiv 3,fun f hf => (one_free hh hf).1,fun i =>
    pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),3,?_⟩
  rw [pderiv_X_self]
  exact hp.one_notMem
theorem powers_jet(hp:P.IsPrime)(h:¬ TwoLight P):
  ∃j,PowersFree fromJet P p7000 j:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 obtain⟨D,hd,hv,j,hj⟩:=seed_normal hp h
 exact⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound(hp:P.IsPrime)(h:¬ TwoLight P)(hd:dim P=dim (jetIdeal P)):
  (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
 obtain⟨j,hj⟩:=powers_jet hp h
 obtain⟨a,ha,he⟩:=projection_floor hp fromJet hd hj
 have hh:=he _ (ProperList.replicate jet_box_good (dim P)) (by
  rw[List.length_replicate];exact hd.ge)
 rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
 rw[deg,deg,hh,hd]
 exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end
/- AtlasPowerAxis71 -/
section
def jetMass(P:Ideal R):=deg (jetIdeal P) jetBox/88024^(dim (jetIdeal P))
theorem jetMass_nn(P:Ideal R):0≤jetMass P:=
 div_nonneg (deg_nonneg jet_box_good _) (by positivity)
theorem jetMass_top(hp:P.IsPrime)(hd:dim (jetIdeal P)=3):
  jetMass P=Dual.V:=by
 have hz:jetIdeal P= ⊥ := (prime_eq_of_dim (show(⊥ : Ideal JetRing).IsPrime from inferInstance)
  (hp.comap fromJet).ne_top bot_le (by rw[dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
 let V:=boxSpace threeSlots Ω 88021 28892 (rest orderBoth limits)
 have hn:V≠ ⊥ := by
  have he:(1:JetRing)∈V:=box_one threeSlots
  intro h
  rw[h,Submodule.mem_bot] at he
  exact one_ne_zero he
 obtain⟨d,q⟩:=data_exists (E:=threeSlots) (A:=rest orderBoth limits) MonomialOrder.lex
  (Fintype.card_fin 3) le_rfl hn le_rfl
 have he:d 0=spaceMass 3 (rest orderBoth limits):=q.volume
 rw[jetMass,hd,hz,jetBox,q.stage.dim_deg.2,he,base_mass]
 ring
theorem jet_wide : «Y» ≤ stageBox := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
 apply(box_mem slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem jet_cost(hp:P.IsPrime)(h:¬TwoLight P)(hd:dim P=dim (jetIdeal P)):
  (p7000:ℚ)*jetMass P≤area5 P (dim P):=by
 have hh:=(jet_bound hp h hd).trans (deg_mono _ jet_good (padded_good ..) jet_wide)
 rw[area5,jetMass,←hd,←mul_div_assoc]
 exact div_le_div_of_nonneg_right hh (by positivity)
end
end Iris71.Certificate.Corridor.Section
end
end
end
end
section
/- AtlasCylinder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n i:ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable{P:Ideal (MvPolynomial (Fin (n+1)) k)}{F:MvPolynomial (Fin (n+1)) k}
open Atlas71.Multi Koala73.Geometry Algebra
variable{I:Ideal (MvPolynomial (Fin n) k)}
variable{U:Submodule k (MvPolynomial (Fin n) k)}
section
abbrev incl(k:Type) [Field k] (n:ℕ):
  MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n+1)) k:=rename Fin.castSucc
def axes(I:Ideal B):A →ₐ[k] Polynomial (B ⧸ I):=
 (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ k I)).comp (roll k n).toAlgHom
def cyl(I:Ideal B):=RingHom.ker (axes I)
def base(P:Ideal A):=P.comap (incl k n)
theorem axes_eq(f:A):axes I f=Polynomial.map (Ideal.Quotient.mk I) (roll k n f):=rfl
theorem cylinder_prime(hp:I.IsPrime):(cyl I).IsPrime:=RingHom.ker_isPrime _
theorem cylinder_mem(f:A):f∈cyl I↔ ∀i,(roll k n f).coeff i∈I:=by
 rw[cyl,RingHom.mem_ker,axes_eq,Polynomial.ext_iff]
 simp only[Polynomial.coeff_zero,Polynomial.coeff_map,Ideal.Quotient.eq_zero_iff_mem]
theorem cylinder_dim(hp:I.IsPrime):dim (cyl I)=dim I+1:=by
 have hs:Function.Surjective (axes I):=(Polynomial.map_surjective (Ideal.Quotient.mk I)
  Ideal.Quotient.mk_surjective).comp (roll k n).surjective
 have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ cyl I) (A':=Polynomial (B ⧸ I))
  (Ideal.quotientKerAlgEquivOfSurjective (f:=axes I) hs)
 rw [←trdeg_add_eq k (B ⧸ I) («A»:=Polynomial (B ⧸ I)),Polynomial.trdeg_of_isDomain,quotient_dimension hp,
  quotient_dimension (cylinder_prime hp)] at he
 exact_mod_cast he
theorem roll_X:roll k n (MvPolynomial.X (Fin.last n))=Polynomial.X:=by
 rw[roll_eq,rename_X,finRotate_last,finSuccEquiv_X_zero]
theorem cyl_le(P:Ideal A):cyl (base P)≤P:=by
 intro f hf
 have hh:=(cylinder_mem f).mp hf
 have he:f= ∑i∈(roll k n f).support,
   incl k n ((roll k n f).coeff i)*MvPolynomial.X (Fin.last n)^i:=by
  apply(roll k n).injective
  rw[map_sum]
  simp only[map_mul,map_pow,roll_X,incl,roll_rename]
  exact Polynomial.as_sum_support_C_mul_X_pow _
 rw[he]
 exact P.sum_mem (fun i _=>Ideal.mul_mem_right _ _ (hh i))
theorem base_step(hp:P.IsPrime):dim P≤dim (base P)+1:=
 (dim_anti (cyl_le P)).trans_eq (cylinder_dim (hp.comap (incl k n)))
theorem cylinder_of_dim(hp:P.IsPrime)(hd:dim (base P)<dim P):cyl (base P)=P:=
 prime_eq_of_dim (cylinder_prime (hp.comap _)) hp.ne_top (cyl_le P)
  (by rw[cylinder_dim (I:=base P) (hp.comap (incl k n))];exact hd)
end
section
local notation "tₓ" => (MvPolynomial.X (Fin.last n) : A)

/- AtlasCylinderCut71 -/
section
theorem axes_surj(I:Ideal B):Function.Surjective (axes I):=
 (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
  (roll k n).surjective
theorem axes_t(I:Ideal B):axes I tₓ=Polynomial.X:=by
 rw[axes_eq,roll_X,Polynomial.map_X]
theorem axes_incl(I:Ideal B)(f:B):
  axes I (incl k n f)=Polynomial.C (Ideal.Quotient.mk I f):=by
 rw[axes_eq,incl,roll_rename,Polynomial.map_C]
theorem cyl_comap(I:Ideal B):base (cyl I)=I:=by
 ext f
 rw[base,Ideal.mem_comap,cyl,RingHom.mem_ker,axes_incl,Polynomial.C_eq_zero,
  Ideal.Quotient.eq_zero_iff_mem]
def atZero(I:Ideal B):A →ₐ[k] B ⧸ I:=
 ((Polynomial.aeval 0).restrictScalars k).comp (axes I)
theorem atZero_eq(I:Ideal B)(f:A):
  atZero I f=Polynomial.eval 0 (axes I f):=rfl
theorem atZero_comap(I:Ideal B):base (RingHom.ker (atZero I))=I:=by
 ext f
 rw[base,Ideal.mem_comap,RingHom.mem_ker,atZero_eq,axes_incl,
  Polynomial.eval_C,Ideal.Quotient.eq_zero_iff_mem]
theorem atZero_cut(I:Ideal B):cyl I⊔Ideal.span {tₓ}=RingHom.ker (atZero I):=by
 apply le_antisymm
 · apply sup_le
   · intro f hf
     have hh:axes I f=0:=hf
     rw[RingHom.mem_ker,atZero_eq,hh,Polynomial.eval_zero]
   rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,atZero_eq,axes_t,Polynomial.eval_X]
 intro f hf
 rw[RingHom.mem_ker,atZero_eq,←Polynomial.coeff_zero_eq_eval_zero] at hf
 obtain⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr hf
 obtain⟨u,rfl⟩:=axes_surj I g
 have he:f-tₓ*u∈cyl I:=by
  rw[cyl,RingHom.mem_ker,map_sub,map_mul,axes_t,hg,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,he,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),sub_add_cancel _ _⟩
theorem atZero_dim(hp:I.IsPrime):dim (RingHom.ker (atZero I))=dim I:=by
 have hs:Function.Surjective (atZero I):=by
  intro z
  obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact⟨incl k n y,by rw[atZero_eq,axes_incl,Polynomial.eval_C]⟩
 have he := AlgEquiv.trdeg_eq (R:=k) («A»:=A ⧸ RingHom.ker (atZero I)) (A':=B ⧸ I)
  (Ideal.quotientKerAlgEquivOfSurjective hs)
 rw[quotient_dimension (RingHom.ker_isPrime _),quotient_dimension hp] at he
 exact_mod_cast he
end

/- AtlasCylinderSize71 -/
section
variable[Infinite k]
variable{l:List (Submodule k (MvPolynomial (Fin n) k))}
def ray(k:Type)[Field k](n:ℕ):=varied k (MvPolynomial.X (Fin.last n):
 MvPolynomial (Fin (n+1)) k)
theorem cylinder_cut(hp:I.IsPrime)(hl:ProperList l)(hd:dim I≤l.length):
  mixed I l≤ mixed (cyl I) (ray k n :: l.map (carry (incl k n))):=by
 have ht:tₓ∉cyl I:=by
  rw[cyl,RingHom.mem_ker,axes_t]
  exact Polynomial.X_ne_zero
 have hh:NZ (cyl I) tₓ:=fun _ h=>((cylinder_prime hp).mem_or_mem h).resolve_left ht
 have h₀:ProperList (l.map (carry (incl k n))):=by
  intro B₀ h
  obtain⟨V,hV,rfl⟩:=List.mem_map.mp h
  exact carry_good _ (hl _ hV)
 have hx:=hh.mixed_cut h₀ (by rw[cylinder_dim hp,List.length_map];omega)
  (varied_good tₓ) (Submodule.subset_span (by simp))
 rw[atZero_cut] at hx
 apply le_trans _ hx
 obtain⟨a,ha,he⟩:=projection_degree (RingHom.ker_isPrime (atZero I)) (incl k n)
  ((atZero_dim hp).trans (congrArg dim (atZero_comap I).symm))
 have hv:=he l hl ((congrArg dim (atZero_comap I)).le.trans hd)
 change _=_*mixed (base (RingHom.ker (atZero I))) l at hv
 rw[atZero_comap] at hv
 rw[hv]
 exact le_mul_of_one_le_left (mixed_nonneg hl hd) (by exact_mod_cast (show 1≤a from ha))
theorem cylinder_bound(hp:P.IsPrime)(he:dim P=dim (base P)+1)
  (hl:ProperList l)(hd:dim (base P)≤l.length):
  mixed (base P) l≤ mixed P (ray k n :: l.map (carry (incl k n))):=by
 have h:=cylinder_cut (I:=base P) (hp.comap _) hl hd
 rwa[cylinder_of_dim hp (by omega)] at h
end
end
end Atlas71.Last
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last

/- AtlasExtraSeed71 -/
section
abbrev Ring4:=MvPolynomial (Fin 4) Ω
def retainVar(i:Fin 5):Fin 4→Fin 5:= ![0,1,2,i]
def projectVar(i:Fin 5):Ring4 →ₐ[Ω] R:=rename (retainVar i)
def removeOne(i:Fin 5)(P:Ideal R):=P.comap (projectVar i)
def segment(i:Fin 5):=varied Ω (MvPolynomial.X i:R)
theorem projectVar_cast(i:Fin 5):
  (projectVar i).comp (incl Ω 3)=fromJet:=by
 ext j:1
 simp only[projectVar,incl,fromJet,AlgHom.comp_apply,MvPolynomial.rename_X]
 fin_cases j<;>rfl
theorem projectVar_s:projectVar 3=incl Ω 4:=by
 have he:retainVar 3=Fin.castSucc:=by funext i;fin_cases i<;>rfl
 rw[projectVar,he]
theorem first_base(P:Ideal R):removeOne 3 P=base (n:=4) P:=by
 rw[removeOne,projectVar_s];rfl
theorem extra_base(P:Ideal R)(i:Fin 5):base (n:=3) (removeOne i P)=jetIdeal P:=by
 ext f
 change (projectVar i).comp (incl Ω 3) f∈P↔fromJet f∈P
 rw[projectVar_cast]
theorem roll_project(f:Ring4):
  roll Ω 4 (projectVar 4 f)=Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 f):=by
 let h:=(roll Ω 4).toAlgHom.comp (projectVar 4)
 let h':=(Polynomial.mapAlgHom (incl Ω 3)).comp (roll Ω 3).toAlgHom
 have he:h=h':=by
  ext i:1
  change roll Ω 4 (projectVar 4 (MvPolynomial.X i)) =
   Polynomial.map (incl Ω 3).toRingHom (roll Ω 3 (MvPolynomial.X i))
  induction i using Fin.lastCases with
  | last=>
   rw[projectVar,MvPolynomial.rename_X,roll_X,Polynomial.map_X]
   exact roll_X (n:=4)
  | cast i=>
   rw[projectVar,MvPolynomial.rename_X]
   have hh:retainVar 4 i.castSucc=i.castSucc.castSucc:=by fin_cases i<;>rfl
   rw[hh,←MvPolynomial.rename_X,roll_rename,←MvPolynomial.rename_X,roll_rename,Polynomial.map_C]
   rfl
 exact AlgHom.congr_fun he f
theorem extra_t(hp:P.IsPrime)(hd:dim (removeOne 3 P)<dim P):
  removeOne 4 P=cyl (n:=3) (jetIdeal P):=by
 rw[first_base] at hd
 have hc:=cylinder_of_dim (n:=4) hp hd
 ext f
 rw[removeOne,Ideal.mem_comap,cylinder_mem]
 conv_lhs=>rw[←hc]
 rw[cylinder_mem,roll_project]
 simp only[Polynomial.coeff_map,←extra_base P 3,first_base]
 rfl
theorem jet_steps(hp:P.IsPrime)(i:Fin 5):
  dim (jetIdeal P)≤dim (removeOne i P)∧dim (removeOne i P)≤dim (jetIdeal P)+1:=by
 have h:(removeOne i P).IsPrime:=hp.comap _
 rw[←extra_base P i]
 exact⟨dim_pullback _ h,base_step h⟩
theorem select_seed(hp:P.IsPrime)(hd:dim (jetIdeal P)<dim P):
  dim (removeOne 3 P)=dim (jetIdeal P)+1∨dim (removeOne 4 P)=dim (jetIdeal P)+1:=by
 by_cases he:dim (removeOne 3 P)<dim P
 · right;rw[extra_t hp he,cylinder_dim (I:=jetIdeal P) (hp.comap _)]
 exact Or.inl (le_antisymm (jet_steps hp 3).2 (by omega))
end

/- AtlasExtraPower71 -/
section
theorem carry_ray(i:Fin 5):
  carry (projectVar i) (ray Ω 3)=segment i:=by
 simp[carry,projectVar,ray,varied,segment,Submodule.map_span]
 rfl
theorem carry_jet(i:Fin 5):
  carry (projectVar i) (carry (incl Ω 3) jetBox) = «Y» := by
 have h : carry ((projectVar i).comp (incl Ω 3)) jetBox = «Y» := by
  rw[projectVar_cast];exact jet_box_eq
 rw[carry,carry,←Submodule.map_comp]
 exact h
theorem independent_seed(hp:P.IsPrime)(h:¬OneLight P)(hs:i₀=3∨i₀=4):
  ∃j,PowersFree (projectVar i₀) P p7000 j:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 rcases hs with rfl | rfl
 · exact⟨4,derivation_free hp (pderiv 4) (by rw[pderiv_X_self];exact hp.one_notMem)
    (kills_rename (f:=retainVar 3) _ (fun i=>pderiv_X_of_ne (by fin_cases i<;>decide)))
    (fun _ hf=>(one_free h hf).2) le_rfl⟩
 exact⟨3,derivation_free hp (pderiv 3) (by rw[pderiv_X_self];exact hp.one_notMem)
   (kills_rename (f:=retainVar 4) _ (fun i=>pderiv_X_of_ne (by fin_cases i<;>decide)))
   (fun _ hf=>(one_free h hf).1) le_rfl⟩
theorem seed_deg(hp:P.IsPrime)(he:dim P=dim (jetIdeal P)+1)
  (hd:dim P=dim (removeOne i₀ P))(hs:i₀=3∨i₀=4)
  (hn:n=1∨(n=p7000∧ ¬ OneLight P)):
  (n:ℚ)*deg (jetIdeal P) jetBox ≤ mixed P (segment i₀::List.replicate (dim (jetIdeal P)) «Y») := by
 have ha:∃a:ℕ,n≤a∧ ∀l:List (Submodule Ω Ring4),ProperList l →
   dim (removeOne i₀ P)≤l.length →
   mixed P (l.map (carry (projectVar i₀)))=(a:ℚ)*mixed (removeOne i₀ P) l:=by
  rcases hn with rfl | ⟨rfl,hn⟩
  · exact projection_degree hp (projectVar i₀) hd
  obtain⟨j,hj⟩:=independent_seed hp hn hs
  exact projection_floor hp _ hd hj
 obtain⟨a,ha,hm⟩:=ha
 have hp':(removeOne i₀ P).IsPrime:=hp.comap _
 have hc:=cylinder_bound (n:=3) hp' (by rw[extra_base,←hd,he])
  (ProperList.replicate jet_box_good (dim (jetIdeal P))) (by rw[extra_base,List.length_replicate])
 rw[extra_base,List.map_replicate] at hc
 have hm':=hm _ ((ProperList.replicate (carry_good (incl Ω 3) jet_box_good)
  (dim (jetIdeal P))).cons (varied_good (MvPolynomial.X (Fin.last 3):Ring4))) (by
   rw[List.length_cons,List.length_replicate,←hd,he])
 change mixed P ((ray Ω 3::List.replicate (dim (jetIdeal P))
  (carry (incl Ω 3) jetBox)).map (carry (projectVar i₀)))=_ at hm'
 rw[List.map_cons,List.map_replicate,carry_jet,carry_ray] at hm'
 rw[hm']
 exact mul_le_mul (Nat.cast_le.mpr ha) hc (deg_nonneg jet_box_good _) (by positivity)
end

/- AtlasExtraFloor71 -/
section
theorem jet_simplex(hk:k≤14448):standard (Fin 3) Ω^k≤jetBox:=by
 rw[standard_pow]
 intro f hf
 rw[MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
 rw[jetBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
 intro m hm
 have hh:=(Finset.sup_le_iff.mp hf) m hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three] at hh
 change m 0+m 1+m 2≤88024∧m 1+2*m 2≤28896∧_
 exact⟨by omega,by omega,fun i=>Fin.elim0 i⟩
theorem jetSimplex_power{J:Ideal JetRing}(h:standard (Fin 3) Ω^k≤jetBox):
  (k:ℚ)^dim J*deg J (standard (Fin 3) Ω)≤deg J jetBox:=by
 rw[←deg_pow (standard_good ..)]
 exact deg_mono _ ((standard_good ..).pow k) jet_box_good h
theorem jetMass_floor(hp:P.IsPrime):
  (14448/88024:ℚ)^dim (jetIdeal P)≤jetMass P:=by
 let D:=standard (Fin 3) Ω
 have hh:0<deg (jetIdeal P) D:=deg_positive
  (show(jetIdeal P).IsPrime from hp.comap _).ne_top (standard_good ..) (standard_ample _ _)
 have h:1≤deg (jetIdeal P) D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol (jetIdeal P) (List.replicate (dim (jetIdeal P)) D) by omega)
 have he:=jetSimplex_power (J:=jetIdeal P) (k:=14448) (jet_simplex le_rfl)
 rw[jetMass,div_pow]
 apply div_le_div_of_nonneg_right _ (by positivity)
 push_cast at he
 exact(le_mul_of_one_le_right (by positivity) h).trans he
theorem segment_wide(hk:k≤276800)(hs:i₀=3∨i₀=4):segment i₀^k≤ stageBox:=by
 have hb (f:R) (a:Fin 2→ℕ) (ha:∀i,a i≤Atlas71.Physical.Revised.limits i+1)
   (hf:f∈boxSpace slots Ω 0 0 a):f∈stageBox:=by
  obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
  apply(box_mem slots).mpr
  exact⟨h₁.trans (by decide),h₂.trans (by decide),fun i=>(h₃ i).trans (ha i)⟩
 rcases hs with rfl | rfl
 · rw[segment,←S_varied,S,seeds_pow]
   exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[Atlas71.Physical.Revised.limits];omega) hf
 rw[segment,←T_varied,T,seeds_pow]
 exact fun f hf=>hb f _ (by intro i;fin_cases i<;>simp[Atlas71.Physical.Revised.limits];omega) hf
theorem segment_mass_aux(hk:k≤276800)(hs:i₀=3∨i₀=4)(hd:dim P=d+1):
  (k:ℚ)*mixed P (segment i₀::List.replicate d «Y») ≤ deg P stageBox := by
 have h₁:=ProperList.replicate jet_good d
 have h₂:Good (segment i₀):=varied_good _
 have h₃:Good stageBox:=padded_good ..
 have hv:=mixed_mono (I:=P) h₁ (by simp[hd]) (h₂.pow k) h₃ (segment_wide hk hs)
 rw[mixed_pow h₁ (by simp[hd]) h₂] at hv
 rw[deg,hd,List.replicate_succ]
 refine le_trans hv ?_
 have h₄:ProperList [stageBox]:=by simpa[ProperList] using h₃
 have hh:=replicate_mono (I:=P) (n:=d) h₄ (by simp[hd]) jet_good h₃ jet_wide
 rw[mixed_perm (h₁.cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm,
   mixed_perm ((ProperList.replicate h₃ d).cons h₃) (by simp[hd]) (List.perm_append_singleton _ _).symm]
 exact hh
end

/- AtlasExtraLight71 -/
section
theorem seed_price(hp:P.IsPrime)(he:dim P=dim (jetIdeal P)+1)
  (hn:n=1∨(n=p7000∧ ¬ OneLight P)):
  Settlement.B*(n:ℚ)*jetMass P≤area5 P (dim P):=by
 have ha (i:Fin 5) (hs:i=3∨i=4) (hd:dim (removeOne i P)=dim (jetIdeal P)+1):
   Settlement.B*(n:ℚ)*jetMass P≤area5 P (dim P):=by
  have hh:=(mul_le_mul_of_nonneg_left (seed_deg hp he (he.trans hd.symm) hs hn)
   (show(0:ℚ)≤(276800:ℕ) by norm_num)).trans (segment_mass_aux (by decide:276800≤276800) hs he)
  push_cast at hh
  unfold Settlement.B jetMass area5
  rw[he,pow_succ]
  apply(le_div_iff₀ (by positivity)).mpr
  convert hh using 1
  field_simp
 rcases select_seed hp (by omega) with h|h
 · exact ha 3 (.inl rfl) h
 exact ha 4 (.inr rfl) h
/-- In dimension three there are two copies of the chosen segment in
the linear part of the expansion with one fixed jet factor. -/
private theorem twice_segment_aux(hu:Good U)(hv:Good V)(hd:dim P=3)
  (e : stageBox = «Y» * U^k * V^n) (hn : 276800 ≤ n) :
  (553600:ℚ) * mixed P [V,«Y»,«Y»] ≤ deg P stageBox := by
 have hw:Good stageBox:=padded_good ..
 have h₀:=mixed_mono (I:=P) (repeat_pair hw hw) hd.le jet_good hw jet_wide
 rw[deg,hd]
 refine le_trans ?_ h₀
 rw[e,full_seed jet_good (jet_good.mul (hu.pow k)) hv hd]
 have h₁:=mixed_nonneg (I:=P)
  ((repeat_pair (jet_good.mul (hu.pow k)) jet_good).cons (jet_good.mul (hu.pow k))) hd.le
 have h₂:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hv) hd.le
 have h₃:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons hu) hd.le
 have h₄:=mixed_nonneg (I:=P) ((repeat_pair jet_good hv).cons jet_good) hd.le
 have h₅:(553600:ℚ)≤2*(n:ℚ):=by exact_mod_cast (show 553600≤2*n by omega)
 have he:=mixed_perm (I:=P) ((repeat_pair jet_good jet_good).cons hv) hd.le
  ((List.Perm.swap «Y» V [«Y»]).trans ((List.Perm.swap «Y» V []).cons «Y»))
 rw[he,mixed_plus (repeat_pair jet_good hv) hd.le jet_good hu]
 linarith only[h₁,mul_nonneg (sq_nonneg (n:ℚ)) h₂,
  mul_nonneg (show 0≤2*(n:ℚ) by positivity) (mul_nonneg (Nat.cast_nonneg k) h₃),
  mul_le_mul_of_nonneg_right h₅ h₄]
private theorem twice_segment(hs:i₀=3∨i₀=4)(hd:dim P=3):
  (553600:ℚ) * mixed P [segment i₀,«Y»,«Y»] ≤ deg P stageBox := by
 rcases hs with rfl | rfl
 · rw[segment,←S_varied]
   exact twice_segment_aux T_good S_good hd
    (show stageBox = «Y» * T^276800 * S^3120000 by rw [full_face,mul_right_comm]) (by decide)
 rw[segment,←T_varied]
 exact twice_segment_aux S_good T_good hd full_face (by decide)
theorem double_seed_price(hp:P.IsPrime)(hd:dim P=3)(hj:dim (jetIdeal P)=2)
  (hn:¬ OneLight P):
  2*Settlement.B*(p7000:ℚ)*jetMass P≤area5 P 3:=by
 have he:dim P=dim (jetIdeal P)+1:=by omega
 have ha (i:Fin 5) (hs:i=3∨i=4) (h:dim (removeOne i P)=dim (jetIdeal P)+1):
   2*Settlement.B*(p7000:ℚ)*jetMass P≤area5 P 3:=by
  have hs':=seed_deg hp he (he.trans h.symm) hs (.inr ⟨rfl,hn⟩)
  rw[hj] at hs'
  have h₁:=(mul_le_mul_of_nonneg_left hs' (show(0:ℚ)≤553600 by norm_num)).trans
   (twice_segment hs hd)
  rw[Settlement.B,jetMass,area5,hj]
  apply(le_div_iff₀ (by norm_num)).mpr
  convert h₁ using 1
  ring
 rcases select_seed hp (by omega) with h|h
 · exact ha 3 (.inl rfl) h
 exact ha 4 (.inr rfl) h
theorem jet_dimension(hp:P.IsPrime):
  dim (jetIdeal P)≤dim P∧dim P≤dim (jetIdeal P)+2:=by
 have hh:=base_step (n:=4) hp
 rw[←first_base] at hh
 exact⟨dim_pullback _ hp,by have:=(jet_steps hp 3).2;omega⟩
end
end Iris71.Certificate.Corridor.Section
end
end
end
/- AtlasGraphPower71 -/
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
theorem power_colon(h:NZ P F)(n:ℕ):
  (P⊔Ideal.span {F^(n+1)}).colon {F}=P⊔Ideal.span {F^n}:=by
 ext x
 rw[Submodule.mem_colon_singleton]
 constructor
 · intro hx
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
   obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
   have hu':x-y*F^n∈P:=by
    apply h
    rw[show F*(x-y*F^n)=u by rw[pow_succ] at he;linear_combination -he]
    exact hu
   simpa using Submodule.add_mem_sup hu' (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩:y*F^n∈Ideal.span {F^n})
 intro hx
 obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
 obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
 rw[smul_eq_mul,add_mul,mul_assoc,←pow_succ]
 exact Submodule.add_mem_sup (P.mul_mem_right _ hu) (Ideal.mem_span_singleton'.mpr ⟨y,rfl⟩)
theorem power_nested(P:Ideal R)(F:R)(n:ℕ):
  P⊔Ideal.span {F^(n+1)}⊔Ideal.span {F}=P⊔Ideal.span {F}:=by
 rw[sup_assoc]
 congr 1
 apply sup_eq_right.mpr
 apply Ideal.span_le.mpr
 apply Set.singleton_subset_iff.mpr
 rw[pow_succ]
 exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self F)
theorem power_lower(hf:NZ P F)(hl:ProperList L)(hd:dim P≤L.length+1)(hn:0<n):
  (n:ℚ)*mixed (P⊔Ideal.span {F}) L≤ mixed (P⊔Ideal.span {F^n}) L:=by
 induction n,hn using Nat.le_induction with
 | base=>simp
 | succ n hn ih=>
  have hh:=symbol_split hl ((hf.pow (n+1)).cut_dim hd) F
  rw[power_colon hf,power_nested] at hh
  have he:mixed (P⊔Ideal.span {F}) L+mixed (P⊔Ideal.span {F^n}) L ≤
    mixed (P⊔Ideal.span {F^(n+1)}) L:=by
   unfold mixed
   exact_mod_cast hh
  push_cast
  linarith only[he,ih]
theorem power_compare(hf:NZ P F)(hl:ProperList L)(hd:dim P≤L.length+1)
  (hn:0<n)(h:F^n-H∈P)(hu:Good U)(hv:H∈U):
  (n:ℚ)*mixed (P⊔Ideal.span {F}) L≤ mixed P (U::L):=by
 have hq:NZ P H:=by
  intro x hx
  apply hf.pow n
  have hx':=P.mul_mem_right x h
  rw[sub_mul] at hx'
  simpa using P.add_mem hx' hx
 have hh:P⊔Ideal.span {F^n}=P⊔Ideal.span {H}:=by
  apply le_antisymm<;>apply sup_le le_sup_left<;>apply Ideal.span_le.mpr <;>
   apply Set.singleton_subset_iff.mpr
  · simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self H)
  simpa using Submodule.add_mem_sup (P.neg_mem h) (Ideal.mem_span_singleton_self (F^n))
 refine(power_lower hf hl hd hn).trans ?_
 rw[hh]
 exact hq.mixed_cut hl hd hu hv
end

/- AtlasGraphFloor71 -/
section
theorem solid_standard(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤area5 P d:=by
 have h:=degree_power_sub P (full_simplex 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,area5]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem solid_floor(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d≤area5 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=deg_positive hp (standard_good ..) (standard_ample _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (solid_standard hp hd)
def edgeCost(U:System)(P:Ideal R)(d:ℕ):=
 mixed P (U::List.replicate d stageBox)/88024^d
theorem edge_nn(hu:Good U)(hd:dim P=d+1):0≤edgeCost U P d:=
 div_nonneg (mixed_nonneg ((ProperList.replicate (padded_good ..) _).cons hu) (by simp[hd]))
  (by positivity)
theorem graph_minimum(hp:P.IsPrime)(hd:dim P=d+1)(hs:Nonconstant P 3)
  (he:pEquation∈P)(hm:P≤ stamp g w₀ z₀):
  p7000*(14448/88024:ℚ)^d≤edgeCost T P d:=by
 let F:=shiftCoord 3 (point g w₀ z₀)
 let H:=shiftCoord 4 (point g w₀ z₀)
 have hn:F∉P:=hs _
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤ stamp g w₀ z₀:=
  sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have h₂:=stamp_prime g w₀ z₀
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=d:=
  le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
 have h₅:=solid_floor (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx:F^p7000-H∈P:=by
  let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  unfold F H shiftCoord
  rw[sub_pow_char,←map_pow,←(show point g w₀ z₀ 4=point g w₀ z₀ 3^p7000 from seeds_eq g w₀ z₀),show ∀a b c:R,a-b-(c-b)=a-c by intros;ring]
  exact he
 have hh:H∈T:=by
  apply T.sub_mem
  · rw[T_varied];exact Submodule.subset_span (by simp)
  exact Submodule.one_le.mpr T_good.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
 have hv:=power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) d)
  (by simp[hd]) (show 0<p7000 by decide) hx T_good hh
 refine(mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg p7000)).trans ?_
 rw[area5,deg,h₄,←mul_div_assoc,edgeCost]
 exact div_le_div_of_nonneg_right hv (by positivity)
end

/- AtlasEdgeCost71 -/
section
theorem edge_low(hu:Good U)(hv:Good V)(h:stageBox=U*V^n)(hd:dim P=d+1):
  ((n:ℚ)/88024)*edgeCost V P d≤area5 P (d+1):=by
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) d
 have hv':n*mixed P (V::List.replicate d stageBox)≤deg P stageBox:=by
  rw[deg,hd,List.replicate_succ]
  conv_rhs=>arg 2;lhs;rw[h]
  rw[mixed_plus hl (by simp[hd]) hu hv]
  exact le_add_of_nonneg_left (mixed_nonneg (hl.cons hu) (by simp[hd]))
 rw[edgeCost,area5,pow_succ]
 convert div_le_div_of_nonneg_right hv' (show(0:ℚ)≤88024^d*88024 by positivity) using 1
 ring
theorem edge_t(hd:dim P=d+1):
  Settlement.B*edgeCost T P d≤area5 P (d+1):=by
 have hh:=edge_low (jet_good.mul (S_good.pow _)) T_good full_face hd
 push_cast at hh
 exact hh
theorem other_face : stageBox = «Y» * T^276800 * S^3120000 := by
 rw[full_face,mul_right_comm]
theorem edge_square(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3)(hu:Good U):
  mixed P [S,U,S]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hm:=generic_dimension slotsS hp (independent_slotsS hp hs)
 rw[hd,Fintype.card_fin] at hm
 have hj:dim (P.map (generic slotsS Ω))≤2:=by omega
 have h₁:=hu.change_system (Generic 1) (generic slotsS Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) U])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[mixed_perm (I:=P) ((repeat_pair hu S_good).cons S_good) hd.le ((List.Perm.swap S U []).cons S),
  mixed_slotsS hp hs (repeat_pair S_good hu) (by simp[hd]),List.map_cons,List.map_cons,
  List.map_nil,S_image,he]
end

/- AtlasEdgeTriple71 -/
section
theorem edge_expand(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3)
  (hu:Good U)(n:ℕ):
  mixed P [S,U*S^n,U*S^n]=mixed P [U,U,S] ∧
  3*n*mixed P [S,U*S^n,U*S^n]≤ mixed P [U*S^n,U*S^n,U*S^n]:=by
 have hh:=hu.mul (S_good.pow n)
 have h₁:mixed P [U,S,S]=0:=(mixed_perm ((repeat_pair S_good S_good).cons hu) hd.le
  (List.Perm.swap S U [S])).trans (edge_square hp hd hs hu)
 have h₃:=mixed_nonneg (I:=P) ((repeat_pair hu hu).cons hu) hd.le
 rw[mixed_plus (J:=P) (repeat_pair hh hh) hd.le hu S_good,
  full_seed (J:=P) S_good hu S_good hd,full_seed (J:=P) hu hu S_good hd,h₁,
  edge_square hp hd hs S_good,edge_square hp hd hs hu]
 constructor
 · ring
 linarith only[h₃]
theorem edge_three(hp:P.IsPrime)(hd:dim P=3)(hs:Nonconstant P 3):
  3*Settlement.A*edgeCost S P 2≤area5 P 3 ∧
  2*Settlement.B*degreeG P≤edgeCost S P 2:=by
 have hh:=edge_expand hp hd hs (jet_good.mul (T_good.pow 276800)) 3120000
 rw[←other_face] at hh
 have hh':=hh.1
 have he:=hh.2
 have hw : mixed P [«Y»*T^276800,«Y»*T^276800,S] = mixed P [S,«Y»*T^276800,«Y»*T^276800] :=
  mixed_perm ((repeat_pair (jet_good.mul (T_good.pow _)) S_good).cons
   (jet_good.mul (T_good.pow _))) hd.le
   (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
 rw[hw,full_seed S_good jet_good T_good hd] at hh'
 have h₁:=mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons jet_good) hd.le
 have h₂:=mixed_nonneg (I:=P) ((repeat_pair S_good T_good).cons T_good) hd.le
 rw[area5,deg,hd,edgeCost,degreeG,Settlement.A,Settlement.B]
 simp only[List.replicate_succ,List.replicate_zero]
 push_cast at hh' he
 constructor<;>linarith only[hh',he,h₁,h₂]
end
end Iris71.Certificate.Corridor.Section
end

set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R

open MvPolynomial (aeval)
open Iris71.Height
variable{v:K}

theorem stamp_le_of_coord(h:∀i,shiftCoord i (point g w₀ v)∈J):
  stamp g w₀ v≤J:=by
 have he:Ideal.Quotient.mkₐ Ω J =
   (Algebra.ofId Ω (R ⧸ J)).comp (aeval (R:=Ω) (point g w₀ v)):=by
  apply MvPolynomial.algHom_ext
  intro i
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X]
  exact Ideal.Quotient.eq.mpr (h i)
 intro F hF
 change aeval (R:=Ω) (point g w₀ v) F=0 at hF
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[←Ideal.Quotient.mkₐ_eq_mk Ω,he,AlgHom.comp_apply,hF,map_zero]

theorem two_coords(hp:P.IsPrime)(hd:dim P=2)
  (hz:P≤ stamp g w₀ v):
  ∃i≠(2:Fin 5),shiftCoord i (point g w₀ v)∉P:=by
 by_contra! h
 let F:=shiftCoord 2 (point g w₀ v)
 have hm:stamp g w₀ v≤P⊔Ideal.span {F}:=by
  apply stamp_le_of_coord
  intro i
  by_cases hi:i=2
  · subst i
    exact(le_sup_right:Ideal.span {F}≤P⊔Ideal.span {F})
     (Ideal.subset_span (Set.mem_singleton _))
  exact(le_sup_left:P≤P⊔Ideal.span {F}) (h i hi)
 have hu:P⊔Ideal.span {F}≤ stamp g w₀ v:=
  sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have hn:F∉P:=by
  intro ha
  have h₀:=dim_anti (hm.trans (sup_le le_rfl
   (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))))
  rw[stamp_dim] at h₀
  omega
 have h₂:=stamp_prime g w₀ v
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le hu
 have h₃:dim D₀+1=dim P:=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:=dim_anti (hm.trans h₀.le)
 rw[stamp_dim] at h₄
 omega

theorem strong_axis(i:Fin 5)(hi:i≠2)(y:Fin 5→Ω)(r:ℕ)(hr:r≤28896):
  shiftCoord i y^r∈stageBox:=by
 have hh:(varied Ω (MvPolynomial.X i:R))^r≤ stageBox:=by
  apply varied_le
  intro n hn
  rw[stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff,
   MvPolynomial.support_X_pow]
  intro m hm
  simp only[Finset.mem_coe,Finset.mem_singleton] at hm
  subst m
  let u:=Finsupp.single i n
  change u 0+u 1+u 2≤88024∧u 1+2*u 2≤28896∧_
  have h₀ (j:Fin 5):u j≤n:=by
   rw[show u=Finsupp.single i n from rfl,Finsupp.single_apply]
   split<;>omega
  have hz:u 2=0:=Finsupp.single_eq_of_ne hi.symm
  refine⟨by have:=h₀ 0;have:=h₀ 1;omega,by have:=h₀ 1;omega,?_⟩
  intro k
  fin_cases k
  · change u 3≤3120000;exact(h₀ _).trans (by omega)
  change u 4≤276800;exact(h₀ _).trans (by omega)
 refine hh (Submodule.pow_mem_pow _ ?_ r)
 refine Submodule.sub_mem _ (varied_var _) ?_
 exact Submodule.one_le.mpr (varied_good _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)

theorem marked_surface(hp:P.IsPrime)(hd:dim P=2)(hz:P≤ stamp g w₀ v):
  (28896*14448:ℚ)≤ mixed P (List.replicate 2 stageBox):=by
 obtain⟨i,hi,hn⟩:=two_coords hp hd hz
 let F:=shiftCoord i (point g w₀ v)
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤ stamp g w₀ v:=
  sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (shiftCoord_in _ _)))
 have h₂:=stamp_prime g w₀ v
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=1:=
  le_antisymm (hf.cut_dim hd.le) (le_trans (by omega) (dim_anti h₀.le))
 have h₅:=solid_floor (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx (r:ℕ) (hr:0<r) (hr':r≤28896):=
  power_compare hf (ProperList.replicate (show Good stageBox from padded_good ..) 1)
   (by simp[hd]) hr (show F^r-F^r∈P from by rw[sub_self];exact zero_mem _)
   (show Good stageBox from padded_good ..) (strong_axis i hi (point g w₀ v) r hr')
 have hv:=hx 28896 (by decide) le_rfl
 rw[area5,deg,h₄] at h₅
 norm_num[List.replicate_succ] at hv h₅ ⊢
 linarith only[hv,h₅]
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Atlas71.Last
/- AtlasSeedSingle71 -/
section
theorem single_s(hz:On g w₀ J Γ)(hv:¬ Nonconstant J 3):
  (Γ.card:ℚ)≤1:=by
 obtain⟨c,hc⟩:=not_forall_not.mp hv
 have he (z:K) (hx:z∈Γ):point g w₀ z 3=c:=by
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 exact Finset.card_le_one.mpr fun x hx y hy=>
  seed_injective g w₀ ((he x hx).trans (he y hy).symm)
theorem single_t(hz:On g w₀ J Γ)(hv:¬ Nonconstant J 4):
  (Γ.card:ℚ)≤1:=by
 let:CharP Ω p7000:=charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
 obtain⟨c,hc⟩:=not_forall_not.mp hv
 have he (z:K) (hx:z∈Γ):point g w₀ z 3^p7000=c:=by
  rw[←(show point g w₀ z 4=point g w₀ z 3^p7000 from seeds_eq g w₀ z)]
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 exact Finset.card_le_one.mpr fun x hx y hy=>seed_injective g w₀
  (frobenius_inj Ω p7000 ((he x hx).trans (he y hy).symm))
theorem seed_rise(hp:P.IsPrime)(hj:J.IsPrime)(hi:P≤J)
  (hd:seedIdeal P≠ ⊥)(hf:pEquation∉P)(hg:pEquation∈J):
  dim (seedIdeal J)=0:=by
 let f:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0^p7000-MvPolynomial.X 1
 have he (D₀:Ideal R):f∈seedIdeal D₀↔pEquation∈D₀:=by
  rw[seedIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,map_pow,MvPolynomial.rename_X,MvPolynomial.rename_X]
  rfl
 have hs:seedIdeal P<seedIdeal J:=
  lt_of_le_not_ge (Ideal.comap_mono hi) fun h=>hf ((he P).mp (h ((he J).mpr hg)))
 have ht:(seedIdeal P).IsPrime:=hp.comap _
 have hu:=dim_strict ht hs (show(seedIdeal J).IsPrime from hj.comap _).ne_top
 have hv:=dim_strict (show(⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
  (bot_lt_iff_ne_bot.mpr hd) ht.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at hv
 omega
theorem seed_constant(hj:J.IsPrime)(hd:dim (seedIdeal J)=0)
  (hm:J≤ stamp g w₀ z₀):¬ Nonconstant J 3:=by
 have ht:(seedIdeal J).IsPrime:=hj.comap _
 have hs:(seedIdeal (stamp g w₀ z₀)).IsPrime:=(stamp_prime ..).comap _
 have he:=prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by rw[hd];exact Nat.zero_le _)
 let f:MvPolynomial (Fin 2) Ω:=MvPolynomial.X 0-MvPolynomial.C (point g w₀ z₀ 3)
 have hv (D₀:Ideal R):f∈seedIdeal D₀↔shiftCoord 3 (point g w₀ z₀)∈D₀:=by
  rw[seedIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rfl
 exact fun h=>h _ ((hv J).mp (he.symm ▸ (hv _).mpr (shiftCoord_in _ _)))
end

/- AtlasSeedCount71 -/
section
theorem edge_charge(hp:P.IsPrime)(hd:dim P=d+1)(hi:seedIdeal P≠ ⊥)
  (hf:pEquation∉P)(hz:On g w₀ P Γ):
  (14448/88024:ℚ)^d*Γ.card≤p7000*edgeCost S P d+edgeCost T P d:=by
 obtain⟨D₀,hq⟩:=proper_cut hp hf hd
 have hh:=div_sum hq hp hd hf hz (fun z _=>pEquation_zero g w₀ z)
  (show(0:ℚ)≤14448^d by positivity) (price:=fun J=>mixed J (List.replicate d stageBox))
  (by
   intro J hJ δ hδ hv
   obtain⟨hj,hle,hf',hd'⟩:=hq.has J hJ
   have ho:(δ.card:ℚ)≤1:=by
    rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
    · simp
    exact single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
     (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hv z hz' _ h))
   have he:=area5_floor hj hd'
   rw[div_pow,area5,deg,hd'] at he
   exact(mul_le_of_le_one_right (by positivity) ho).trans
    ((div_le_div_iff_of_pos_right (by positivity)).mp he))
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) d
 have hk (n:ℕ) {D:List (Ideal R)}
   (q:Divisor P (MvPolynomial.X 3^n-MvPolynomial.X 4) d D):
   (D.map (fun J=>mixed J (List.replicate d stageBox))).sum ≤
   n*mixed P (S::List.replicate d stageBox)+mixed P (T::List.replicate d stageBox):=by
  have he:=q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
  rw[mixed_mul hl (by simp[hd]) (S_good.pow n) T_good,mixed_pow hl (by simp[hd]) S_good] at he
  exact he
 rw[edgeCost,edgeCost,div_pow,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
theorem surface_charge(hp:P.IsPrime)(hd:dim P=2+1)(hi:seedIdeal P≠ ⊥)
  (hf:pEquation∉P)(hz:On g w₀ P Γ):
  ((28896*14448:ℚ)/88024^2)*Γ.card≤p7000*edgeCost S P 2+edgeCost T P 2:=by
 obtain⟨D₀,hq⟩:=proper_cut hp hf hd
 have hh:=div_sum hq hp hd hf hz (fun z _=>pEquation_zero g w₀ z)
  (show(0:ℚ)≤28896*14448 by positivity) (price:=fun J=>mixed J (List.replicate 2 stageBox))
  (by
   intro J hJ δ hδ hv
   obtain⟨hj,hle,hf',hd'⟩:=hq.has J hJ
   rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
   · have he:=area5_floor hj hd'
     rw[div_pow,area5,deg,hd'] at he
     rw[Finset.card_empty,Nat.cast_zero,mul_zero]
     exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
   have ho:=single_s hv (seed_constant hj (seed_rise hp hj hle hi hf hf')
     (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hv z hz' _ h))
   have he:=marked_surface hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h=>hv z hz' _ h)
   exact(mul_le_of_le_one_right (show(0:ℚ)≤28896*14448 by positivity) ho).trans he)
 have hl:=ProperList.replicate (show Good stageBox from padded_good ..) 2
 have hk (n:ℕ) {D:List (Ideal R)}
   (q:Divisor P (MvPolynomial.X 3^n-MvPolynomial.X 4) 2 D):
   (D.map (fun J=>mixed J (List.replicate 2 stageBox))).sum ≤
   n*mixed P (S::List.replicate 2 stageBox)+mixed P (T::List.replicate 2 stageBox):=by
  have he:=q.globals _ _ hl (by simp) ((S_good.pow n).mul T_good) (graph_member n)
  rw[mixed_mul hl (by simp[hd]) (S_good.pow n) T_good,mixed_pow hl (by simp[hd]) S_good] at he
  exact he
 rw[edgeCost,edgeCost,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (hh.trans (hk p7000 hq)) (by positivity)
end
end
end Iris71.Certificate.Corridor.Section
end
