import ProximityPrize.SubmissionLower.AngularTier18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
/-! A label may change its transverse cutoff while keeping a common collision price. -/
noncomputable section
namespace Aster71.Swell.Slide19
open Gauge
variable{k l y ε e:ℕ}{μ τ ν σ c:ℚ}
def Price(μ τ k:ℚ):ℚ:=μ*auctionWidth μ τ k*(τ-k)
def Angle(k l e ε y:ℕ)(μ τ:ℚ):Prop:=
 ∀δ:ℕ, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
  (47215+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ ∧
  1107*σ≤y+(e:ℚ)*δ∧Price μ τ k≤Price ν σ k
private theorem width{s τ k:ℚ}(hs:1≤ s)(hτ:0<τ)(hk:0≤k)(hkτ:k≤τ):
  1520*s^2*((38*τ+40*k)*(τ-k))≤1521*((38*(s*τ)+40*k)*(s*τ-k)):=by
 have hp:0<s:=by linarith
 by_cases hh:20*k≤ s*τ
 · have h₁:=mul_nonneg (show 0≤2*k by positivity) (sub_nonneg.mpr hh)
   have h₂:=mul_nonneg (sq_nonneg s) (sq_nonneg (τ-40*k))
   linarith only[h₁,h₂]
 have h₁:=mul_nonneg (mul_nonneg (show 0≤2*k by positivity) (sub_nonneg.mpr hs))
  (show 0≤20*k*(s+1)-s*τ by nlinarith [mul_nonneg hk hp.le])
 have h₂:=mul_nonneg (show 0≤38*(s*τ)+40*k by positivity)
  (show 0≤ s*τ-k by nlinarith [mul_le_mul_of_nonneg_right hs hτ.le])
 linarith only[h₁,h₂]
private theorem transfer{s k:ℚ}(hτ:k<τ)(hk:0<k)(hs:1≤ s)
  (h₀:0<ν)(h₁:ν≤1/40)(h₂:μ≤1/40)
  (hx:μ*1521≤ν*1520*s^2):
  Price μ τ k≤Price ν (s*τ) k:=by
 have ht:=hk.trans hτ
 have ht':0≤(38*τ+40*k)*(τ-k):=mul_nonneg (by positivity) (sub_nonneg.mpr hτ.le)
 have hp:=mul_le_mul_of_nonneg_right hx ht'
 have hq:=mul_le_mul_of_nonneg_left (width hs ht hk.le hτ.le) h₀.le
 unfold Price auctionWidth
 rw[if_pos h₂,if_pos h₁]
 unfold discreteWidth
 linarith only[hp,hq]
private theorem clip{B z T:ℚ}
  (hb:0<B)(hu:B≤1)(hz:0≤z)(hc:c≤1)
  (hf:1≤2*B∨c≤4*B*(1-B))(hT:c≤T*B)(ht:0<T):
  c*(1+z)≤(1+B*z)*min (1+B*z) T:=by
 rcases le_total (1+B*z) T with hs | hs
 · rw[min_eq_left hs]
   rcases hf with h | h
   · have h₁:=mul_le_mul_of_nonneg_right hc (show 0≤1+z by positivity)
     have h₂:=mul_le_mul_of_nonneg_right h hz
     linarith only[h₁,h₂,sq_nonneg (B*z)]
   have h₁:=mul_le_mul_of_nonneg_right h (show 0≤1+z by positivity)
   linarith only[h₁,sq_nonneg (B*z+2*B-1)]
 rw[min_eq_right hs]
 have h₁:=mul_le_mul_of_nonneg_right hT (show 0≤1+z by positivity)
 linarith only[h₁,mul_le_mul_of_nonneg_right hu ht.le]
theorem plain(he:(ε:ℚ)*y≤47215*(e:ℚ))(hy:(y:ℚ)≤1107*l):
  Angle k l e ε y (1107/47215) (y/1107):=by
 intro δ
 refine⟨1107/47215,y/1107,by norm_num,le_rfl,by linarith,?_,?_,le_rfl⟩
 · linarith only[mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) δ)]
 linarith only[show 0≤(e:ℚ)*δ by positivity]
theorem rise{B:ℚ}(hB:0<B)(hb:B≤1)
  (hBv:B*((ε:ℚ)*y)=47215*(e:ℚ))(hτ:0<k)(hky:(k:ℚ)<(y:ℚ)/1107)
  (hyl:(y:ℚ)≤1107*l)(hc:0<c)(hc1:c≤1)
  (hf:1≤2*B∨c≤4*B*(1-B))(hT:c*y≤1107*l*B):
  Angle k l e ε y ((1107/47215)*(1520/1521*c)) (y/1107):=by
 intro δ
 let z:ℚ:=(ε:ℚ)*δ/47215
 let T:ℚ:=1107*(l:ℚ)/y
 let x:ℚ:=1+B*z
 let s:ℚ:=min x T
 let ν:ℚ:=(1107/47215)*x/((1+z)*s)
 have hk:(0:ℚ)<k:=by exact_mod_cast hτ
 have hy:(0:ℚ)<y:=by linarith
 have hz:0≤z:=by unfold z;positivity
 have ht:1≤T:=(le_div_iff₀ hy).mpr (by linarith)
 have hx:1≤x:=by unfold x;linarith [mul_nonneg hB.le hz]
 have hx':0<x:=by linarith
 have hxp:x≤1+z:=by unfold x;linarith [mul_le_mul_of_nonneg_right hb hz]
 have hs:1≤ s:=le_min hx ht
 have hs':0<s:=by linarith
 have hsc:s≤T:=min_le_right _ _
 have hν:0<ν:=by unfold ν;positivity
 have hν':ν≤1/40:=by
  apply(div_le_iff₀ (by positivity:0<(1+z)*s)).mpr
  linarith only[hxp,hx',mul_le_mul_of_nonneg_left hs (show 0≤1+z by positivity)]
 have hxv:x*y=y+(e:ℚ)*δ:=by
  unfold x z
  have hh:=congrArg (fun t:ℚ=>t*δ) hBv
  linarith only[hh]
 refine⟨ν,s*(y/1107),hν,?_,?_,?_,?_,?_⟩
 · simpa only[one_mul] using mul_le_mul_of_nonneg_right hs
    (show 0≤(y:ℚ)/1107 by positivity)
 · linarith only[(le_div_iff₀ hy).mp hsc]
 · rw[←hxv,show 47215+(ε:ℚ)*δ=47215*(1+z) by unfold z;ring]
   unfold ν
   apply le_of_eq
   have hp:0<1+z:=by positivity
   field_simp
  <;>ring
 · rw[←hxv]
   linarith only[mul_le_mul_of_nonneg_right (show s≤x from min_le_left _ _) hy.le]
 · refine transfer hky hk hs hν hν' (by linarith only[hc1]) ?_
   have hcT:c≤T*B:=by
    unfold T
    rw[div_mul_eq_mul_div]
    exact(le_div_iff₀ hy).mpr hT
   have hbnd:c*(1+z)≤x*s:=clip hB hb hz hc1 hf hcT (by linarith)
   unfold ν
   have hp:0<1+z:=by positivity
   field_simp
  <;>linarith only[hbnd,mul_le_mul_of_nonneg_right hbnd hs'.le]
theorem threshold{ν σ d:ℚ}{δ i j:ℕ}(hν:0<ν)(hσ:0<σ)
  (h₁:(47215+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ)
  (h₂:1107*σ≤y+(e:ℚ)*δ)(hd:d≤1107)
  (h:(j:ℚ)+ν*i<ν*σ):
  (47215+(ε:ℚ)*δ)*j+d*i≤y+(e:ℚ)*δ:=by
 apply le_of_mul_le_mul_right _ (mul_pos hν hσ)
 have h₂':d*σ≤y+(e:ℚ)*δ:=(mul_le_mul_of_nonneg_right hd hσ.le).trans h₂
 have hi:0≤ν*i:=by positivity
 have hv:0≤(y:ℚ)+(e:ℚ)*δ:=by positivity
 linarith only[mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℚ) j),
  mul_le_mul_of_nonneg_right h₂' hi,mul_le_mul_of_nonneg_right h.le hv]
end Aster71.Swell.Slide19
end
