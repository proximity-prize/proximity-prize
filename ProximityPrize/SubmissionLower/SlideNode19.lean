import ProximityPrize.SubmissionLower.AngularTier18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
/-! A label may change its transverse cutoff while keeping a common collision price. -/
noncomputable section
namespace aaa.aap.cfA
open Gauge
variable{k l y ε e:ℕ}{μ τ ν σ c:ℚ}
def bGG(μ τ k:ℚ):ℚ:=μ*bnX μ τ k*(τ-k)
def Angle(k l e ε y:ℕ)(μ τ:ℚ):Prop:=
 ∀δ:ℕ, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
  (47205+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ ∧
  1096*σ≤y+(e:ℚ)*δ∧bGG μ τ k≤bGG ν σ k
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
  bGG μ τ k≤bGG ν (s*τ) k:=by
 have ht:=hk.trans hτ
 have ht':0≤(38*τ+40*k)*(τ-k):=mul_nonneg (by positivity) (sub_nonneg.mpr hτ.le)
 have hp:=mul_le_mul_of_nonneg_right hx ht'
 have hq:=mul_le_mul_of_nonneg_left (width hs ht hk.le hτ.le) h₀.le
 unfold bGG bnX
 rw[if_pos h₂,if_pos h₁]
 unfold aaD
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
theorem plain(he:(ε:ℚ)*y≤47205*(e:ℚ))(hy:(y:ℚ)≤1096*l):
  Angle k l e ε y (1096/47205) (y/1096):=by
 intro δ
 refine⟨1096/47205,y/1096,by norm_num,le_rfl,by linarith,?_,?_,le_rfl⟩
 · linarith only[mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) δ)]
 linarith only[show 0≤(e:ℚ)*δ by positivity]
theorem arh{B:ℚ}(hB:0<B)(hb:B≤1)
  (hBv:B*((ε:ℚ)*y)=47205*(e:ℚ))(hτ:0<k)(hky:(k:ℚ)<(y:ℚ)/1096)
  (hyl:(y:ℚ)≤1096*l)(hc:0<c)(hc1:c≤1)
  (hf:1≤2*B∨c≤4*B*(1-B))(hT:c*y≤1096*l*B):
  Angle k l e ε y ((1096/47205)*(1520/1521*c)) (y/1096):=by
 intro δ
 let z:ℚ:=(ε:ℚ)*δ/47205
 let T:ℚ:=1096*(l:ℚ)/y
 let x:ℚ:=1+B*z
 let s:ℚ:=min x T
 let ν:ℚ:=(1096/47205)*x/((1+z)*s)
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
 refine⟨ν,s*(y/1096),hν,?_,?_,?_,?_,?_⟩
 · simpa only[one_mul] using mul_le_mul_of_nonneg_right hs
    (show 0≤(y:ℚ)/1096 by positivity)
 · linarith only[(le_div_iff₀ hy).mp hsc]
 · rw[←hxv,show 47205+(ε:ℚ)*δ=47205*(1+z) by unfold z;ring]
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
namespace bnV
def Angle(k l e ε y:ℕ)(μ τ:ℚ):Prop:=
 ∀δ:ℕ, ∃ν σ:ℚ,0<ν∧τ≤σ∧σ≤l ∧
  (47205+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ ∧
  1107*σ≤y+(e:ℚ)*δ∧bGG μ τ k≤bGG ν σ k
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
  bGG μ τ k≤bGG ν (s*τ) k:=by
 have ht:=hk.trans hτ
 have ht':0≤(38*τ+40*k)*(τ-k):=mul_nonneg (by positivity) (sub_nonneg.mpr hτ.le)
 have hp:=mul_le_mul_of_nonneg_right hx ht'
 have hq:=mul_le_mul_of_nonneg_left (width hs ht hk.le hτ.le) h₀.le
 unfold bGG bnX
 rw[if_pos h₂,if_pos h₁]
 unfold aaD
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
theorem plain(he:(ε:ℚ)*y≤47205*(e:ℚ))(hy:(y:ℚ)≤1107*l):
  Angle k l e ε y (1107/47205) (y/1107):=by
 intro δ
 refine⟨1107/47205,y/1107,by norm_num,le_rfl,by linarith,?_,?_,le_rfl⟩
 · linarith only[mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) δ)]
 linarith only[show 0≤(e:ℚ)*δ by positivity]
theorem arh{B:ℚ}(hB:0<B)(hb:B≤1)
  (hBv:B*((ε:ℚ)*y)=47205*(e:ℚ))(hτ:0<k)(hky:(k:ℚ)<(y:ℚ)/1107)
  (hyl:(y:ℚ)≤1107*l)(hc:0<c)(hc1:c≤1)
  (hf:1≤2*B∨c≤4*B*(1-B))(hT:c*y≤1107*l*B):
  Angle k l e ε y ((1107/47205)*(1520/1521*c)) (y/1107):=by
 intro δ
 let z:ℚ:=(ε:ℚ)*δ/47205
 let T:ℚ:=1107*(l:ℚ)/y
 let x:ℚ:=1+B*z
 let s:ℚ:=min x T
 let ν:ℚ:=(1107/47205)*x/((1+z)*s)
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
 · rw[←hxv,show 47205+(ε:ℚ)*δ=47205*(1+z) by unfold z;ring]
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
end bnV
theorem bnV.Angle.uHx(ht:0<τ)(ha:bnV.Angle k l e ε y μ τ):
  aaa.aap.cfA.Angle k l e ε y μ τ:=by
 intro δ
 obtain⟨ν,σ,h₁,h₂,h₃,h₄,h₅,h₆⟩:=ha δ
 exact⟨ν,σ,h₁,h₂,h₃,h₄,(show(1096:ℚ)*σ≤1107*σ by linarith only[ht,h₂]).trans h₅,h₆⟩
theorem threshold{ν σ d:ℚ}{δ i j:ℕ}(hν:0<ν)(hσ:0<σ)
  (h₁:(47205+(ε:ℚ)*δ)*(ν*σ)≤y+(e:ℚ)*δ)
  (h₂:1096*σ≤y+(e:ℚ)*δ)(hd:d≤1096)
  (h:(j:ℚ)+ν*i<ν*σ):
  (47205+(ε:ℚ)*δ)*j+d*i≤y+(e:ℚ)*δ:=by
 apply le_of_mul_le_mul_right _ (mul_pos hν hσ)
 have h₂':d*σ≤y+(e:ℚ)*δ:=(mul_le_mul_of_nonneg_right hd hσ.le).trans h₂
 have hi:0≤ν*i:=by positivity
 have hv:0≤(y:ℚ)+(e:ℚ)*δ:=by positivity
 linarith only[mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℚ) j),
  mul_le_mul_of_nonneg_right h₂' hi,mul_le_mul_of_nonneg_right h.le hv]
end aaa.aap.cfA
end
end
section
/-! Integer certificate of the common price. Gross billing and toll use Bill18 verbatim. -/
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace aaa.aap.cfA
set_option backward.isDefEq.respectTransparency false
open ai8
open aaf Gauge abk.Geometry
variable{row:ai8}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
private theorem bn1(ok:ai8.anJ b u row)(a w:ℕ):
  (ai8.aaL row b u a w:ℚ)=36*ai8.bn2 row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.bn4.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold ai8.aaL ai8.bn2
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
private theorem bn3(ok:ai8.anJ b u row)(a w:ℕ):
  ai8.bn2 row b u a w≤1000000*(ai8.aav row b u a w:ℚ):=by
 have he:=bn1 ok a w
 have hh:(ai8.aaL row b u a w:ℚ)≤36000000*(ai8.aav row b u a w:ℚ):=by
  exact_mod_cast (show ai8.aaL row b u a w≤36000000*ai8.aav row b u a w by unfold ai8.aav;omega)
 linarith only[he,hh]
private theorem aaB{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:ai8.aaA p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1096):=by
 simp only[ai8.aaA,decide_eq_true_eq] at h
 have he:1096*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
private theorem abe(ok:ai8.anJ b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (ai8.both row b u a w l) (ai8.aaE row b u l) k μ τ):
  aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*ai8.bn2 row b u a w≤1000000*(ai8.both row b u a w l:ℚ):=by
  unfold ai8.both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*ai8.bn2 row b u (b-1) (u-2)≤1000000*x*(ai8.aaE row b u l:ℚ):=by
  unfold ai8.aaE
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (ai8.aaE row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(ai8.both row b u a w l:ℚ)+1000000*(τ+1)*(ai8.aaE row b u l:ℚ))/(τ*τ) =
   1000000*(((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ+
  (ai8.both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def uHE(p m n k y A C:ℕ):Bool:=
 ai8.aaA p (1096*(m+n)) n (39*1096*m*47205*C) y (y-1096*k) ((38*y+40*1096*k)*A) y
private theorem nNy{A C:ℕ}(hk:0<k)(ha:1096*k<y)(hA:0<A)(hC:A≤C)
  (hc:uHE p m n k y A C=true):
  aal p m n k ((1096/47205)*((A:ℚ)/C)) (y/1096):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1096*k)*A by positivity) hy hc
 unfold Cut at h₀
 rw[Nat.cast_sub ha.le] at h₀
 push_cast at h₀
 have hpay:(1096:ℚ)*(m+n)/(y*(y/1096))=((m:ℚ)+n)/((y/1096)*(y/1096)):=by ring
 rw[hpay] at h₀
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1096:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have hA':(0:ℚ)<A:=by exact_mod_cast hA
 have hC':(A:ℚ)≤C:=by exact_mod_cast hC
 have hC₀:=hA'.trans_le hC'
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1096:ℚ)/47205*((A:ℚ)/C)≤1/40:=by
  linarith only[(div_le_one hC₀).mpr hC']
 have hR:(y:ℚ)/1096-k=(y-1096*k)/1096:=by ring
 unfold aal
 rw[Gauge.bnX,ite_eq_left hsmall,Gauge.aaD,hR]
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
 field_simp
<;>ring
def fraction(P Q y l:ℕ):ℕ×ℕ:=
 let x:=if Q≤2*P then (1,1) else (4*P*(Q-P),Q^2)
 if x.1*(y*Q)≤1096*l*P*x.2 then x else (1096*l*P,y*Q)
def budget(P Q y l A C:ℕ):Bool:=
 decide (0<A∧A≤C∧A*y*Q≤1096*l*P*C∧(Q≤2*P∨A*Q^2≤4*P*(Q-P)*C))
def bnZ(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 let m:=ai8.both row b u a w l
 let n:=ai8.aaE row b u l
 let P:=47205*e
 let Q:=row.aaN*y
 decide (0<k∧1096*k<y∧y≤1096*l) &&
  if Q≤P then uHE p m n k y 1 1 else
   let f:=fraction P Q y l
   budget P Q y l f.1 f.2 && uHE p m n k y (1520*f.1) (1521*f.2)
private theorem uHD{P Q A C ε:ℕ}(hp:P<Q)(hP:0<P)
  (he:P=47205*e)(hq:Q=ε*y)(hk:0<k)(hky:(k:ℚ)<(y:ℚ)/1096)
  (hyl:(y:ℚ)≤1096*l)(hb:budget P Q y l A C=true):
  Angle k l e ε y ((1096/47205)*(1520/1521*((A:ℚ)/C))) (y/1096):=by
 simp only[budget,decide_eq_true_eq] at hb
 obtain⟨ha,hc,hac,hf⟩:=hb
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hc':(A:ℚ)≤C:=by exact_mod_cast hc
 have hC:=ha'.trans_le hc'
 have hP':(0:ℚ)<P:=by exact_mod_cast hP
 have hp':(P:ℚ)<Q:=by exact_mod_cast hp
 have hQ:=hP'.trans hp'
 have hq':(Q:ℚ)=(ε:ℚ)*y:=by exact_mod_cast hq
 have he':(P:ℚ)=47205*(e:ℚ):=by exact_mod_cast he
 refine arh (B:=(P:ℚ)/Q) (by positivity) ((div_le_one hQ).mpr hp'.le)
  ?_ hk hky hyl (by positivity) ((div_le_one hC).mpr hc') ?_ ?_
 · rw[←hq',div_mul_cancel₀ _ hQ.ne',he']
 · rcases hf with hf | hf
   · left
     have h:(Q:ℚ)≤2*P:=by exact_mod_cast hf
     field_simp
    <;>linarith only[h]
   right
   have h:(A:ℚ)*Q^2≤4*P*(↑(Q-P):ℚ)*C:=by exact_mod_cast hf
   rw[Nat.cast_sub hp.le] at h
   field_simp
  <;>linarith only[h]
 have h:(A:ℚ)*y*Q≤1096*l*P*C:=by exact_mod_cast hac
 field_simp
<;>linarith only[h]
theorem bn0(h:bnZ row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:ai8.anJ b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.aaN y μ τ ∧
   aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[bnZ,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1096:=by
  have ha':(1096:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1096*l:=by exact_mod_cast hb
 split at h
 · rename_i hP
   have hP':(row.aaN:ℚ)*y≤47205*(e:ℚ):=by exact_mod_cast hP
   refine⟨1096/47205,y/1096,by norm_num,hk,hτ,by linarith,
    plain hP' hb',abe ok hl (by norm_num) hk hτ ?_⟩
   simpa only[Nat.cast_one,div_one,mul_one] using nNy hk ha (by decide) le_rfl h
 rename_i hP
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h
 let f:=fraction (47205*e) (row.aaN*y) y l
 have hB:budget (47205*e) (row.aaN*y) y l f.1 f.2=true:=h₀
 have h₃:=uHD (lt_of_not_ge hP) (by positivity) rfl rfl hk hτ hb' hB
 simp only[budget,decide_eq_true_eq] at hB
 have hA:=hB.1
 have hC:=hB.2.1
 have hC₀:=hA.trans_le hC
 have hμ:(0:ℚ)<(1096/47205)*(1520/1521*((f.1:ℚ)/f.2)):=by positivity
 refine⟨_,_,hμ,hk,hτ,by linarith,h₃,abe ok hl hμ hk hτ ?_⟩
 have hh:=nNy hk ha (show 0<1520*f.1 by positivity)
  (show 1520*f.1≤1521*f.2 by omega) h₁
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hh
 rwa[show(1520:ℚ)/1521*((f.1:ℚ)/f.2)=(1520*f.1)/(1521*f.2) by ring]
namespace bnV
private theorem bn1(ok:ai8.anJ b u row)(a w:ℕ):
  (ai8.aaL row b u a w:ℚ)=36*ai8.bn2 row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.bn4.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold ai8.aaL ai8.bn2
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold aae.mixed
 push_cast
 ring
private theorem bn3(ok:ai8.anJ b u row)(a w:ℕ):
  ai8.bn2 row b u a w≤1000000*(ai8.aav row b u a w:ℚ):=by
 have he:=bn1 ok a w
 have hh:(ai8.aaL row b u a w:ℚ)≤36000000*(ai8.aav row b u a w:ℚ):=by
  exact_mod_cast (show ai8.aaL row b u a w≤36000000*ai8.aav row b u a w by unfold ai8.aav;omega)
 linarith only[he,hh]
private theorem aaB{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:ai8.bnV.aaA p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1107):=by
 simp only[ai8.bnV.aaA,decide_eq_true_eq] at h
 have he:1107*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def aal(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.bnX μ τ k*(τ-k))<p
private theorem abe(ok:ai8.anJ b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:aal p (ai8.both row b u a w l) (ai8.aaE row b u l) k μ τ):
  aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.bnX μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.bnY μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*ai8.bn2 row b u a w≤1000000*(ai8.both row b u a w l:ℚ):=by
  unfold ai8.both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*ai8.bn2 row b u (b-1) (u-2)≤1000000*x*(ai8.aaE row b u l:ℚ):=by
  unfold ai8.aaE
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (bn3 ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (ai8.aaE row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(ai8.both row b u a w l:ℚ)+1000000*(τ+1)*(ai8.aaE row b u l:ℚ))/(τ*τ) =
   1000000*(((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((ai8.both row b u a w l:ℚ)+ai8.aaE row b u l)/(τ*τ)+(ai8.aaE row b u l:ℚ)/τ+
  (ai8.both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def uHE(p m n k y A C:ℕ):Bool:=
 ai8.bnV.aaA p (1107*(m+n)) n (39*1107*m*47205*C) y (y-1107*k) ((38*y+40*1107*k)*A) y
private theorem nNy{A C:ℕ}(hk:0<k)(ha:1107*k<y)(hA:0<A)(hC:A≤C)
  (hc:uHE p m n k y A C=true):
  aal p m n k ((1107/47205)*((A:ℚ)/C)) (y/1107):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=aaB hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1107*k)*A by positivity) hy hc
 unfold Cut at h₀
 rw[Nat.cast_sub ha.le] at h₀
 push_cast at h₀
 have hpay:(1107:ℚ)*(m+n)/(y*(y/1107))=((m:ℚ)+n)/((y/1107)*(y/1107)):=by ring
 rw[hpay] at h₀
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1107:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have hA':(0:ℚ)<A:=by exact_mod_cast hA
 have hC':(A:ℚ)≤C:=by exact_mod_cast hC
 have hC₀:=hA'.trans_le hC'
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1107:ℚ)/47205*((A:ℚ)/C)≤1/40:=by
  linarith only[(div_le_one hC₀).mpr hC']
 have hR:(y:ℚ)/1107-k=(y-1107*k)/1107:=by ring
 unfold aal
 rw[Gauge.bnX,ite_eq_left hsmall,Gauge.aaD,hR]
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
 field_simp
<;>ring
def fraction(P Q y l:ℕ):ℕ×ℕ:=
 let x:=if Q≤2*P then (1,1) else (4*P*(Q-P),Q^2)
 if x.1*(y*Q)≤1107*l*P*x.2 then x else (1107*l*P,y*Q)
def budget(P Q y l A C:ℕ):Bool:=
 decide (0<A∧A≤C∧A*y*Q≤1107*l*P*C∧(Q≤2*P∨A*Q^2≤4*P*(Q-P)*C))
def cfE(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 let m:=ai8.both row b u a w l
 let n:=ai8.aaE row b u l
 let P:=47205*e
 let Q:=row.aaN*y
 decide (0<k∧1107*k<y∧y≤1107*l) &&
  if Q≤P then uHE p m n k y 1 1 else
   let f:=fraction P Q y l
   budget P Q y l f.1 f.2 && uHE p m n k y (1520*f.1) (1521*f.2)
private theorem uHD{P Q A C ε:ℕ}(hp:P<Q)(hP:0<P)
  (he:P=47205*e)(hq:Q=ε*y)(hk:0<k)(hky:(k:ℚ)<(y:ℚ)/1107)
  (hyl:(y:ℚ)≤1107*l)(hb:budget P Q y l A C=true):
  Angle k l e ε y ((1107/47205)*(1520/1521*((A:ℚ)/C))) (y/1107):=by
 simp only[budget,decide_eq_true_eq] at hb
 obtain⟨ha,hc,hac,hf⟩:=hb
 have ha':(0:ℚ)<A:=by exact_mod_cast ha
 have hc':(A:ℚ)≤C:=by exact_mod_cast hc
 have hC:=ha'.trans_le hc'
 have hP':(0:ℚ)<P:=by exact_mod_cast hP
 have hp':(P:ℚ)<Q:=by exact_mod_cast hp
 have hQ:=hP'.trans hp'
 have hq':(Q:ℚ)=(ε:ℚ)*y:=by exact_mod_cast hq
 have he':(P:ℚ)=47205*(e:ℚ):=by exact_mod_cast he
 refine arh (B:=(P:ℚ)/Q) (by positivity) ((div_le_one hQ).mpr hp'.le)
  ?_ hk hky hyl (by positivity) ((div_le_one hC).mpr hc') ?_ ?_
 · rw[←hq',div_mul_cancel₀ _ hQ.ne',he']
 · rcases hf with hf | hf
   · left
     have h:(Q:ℚ)≤2*P:=by exact_mod_cast hf
     field_simp
    <;>linarith only[h]
   right
   have h:(A:ℚ)*Q^2≤4*P*(↑(Q-P):ℚ)*C:=by exact_mod_cast hf
   rw[Nat.cast_sub hp.le] at h
   field_simp
  <;>linarith only[h]
 have h:(A:ℚ)*y*Q≤1107*l*P*C:=by exact_mod_cast hac
 field_simp
<;>linarith only[h]
theorem dSa(h:cfE row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:ai8.anJ b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.aaN y μ τ ∧
   aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[cfE,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hk,ha,hb⟩,h⟩:=h
 have hτ:(k:ℚ)<y/1107:=by
  have ha':(1107:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 have hb':(y:ℚ)≤1107*l:=by exact_mod_cast hb
 split at h
 · rename_i hP
   have hP':(row.aaN:ℚ)*y≤47205*(e:ℚ):=by exact_mod_cast hP
   refine⟨1107/47205,y/1107,by norm_num,hk,hτ,by linarith,
    plain hP' hb',abe ok hl (by norm_num) hk hτ ?_⟩
   simpa only[Nat.cast_one,div_one,mul_one] using nNy hk ha (by decide) le_rfl h
 rename_i hP
 obtain⟨h₀,h₁⟩:=Bool.and_eq_true_iff.mp h
 let f:=fraction (47205*e) (row.aaN*y) y l
 have hB:budget (47205*e) (row.aaN*y) y l f.1 f.2=true:=h₀
 have h₃:=uHD (lt_of_not_ge hP) (by positivity) rfl rfl hk hτ hb' hB
 simp only[budget,decide_eq_true_eq] at hB
 have hA:=hB.1
 have hC:=hB.2.1
 have hC₀:=hA.trans_le hC
 have hμ:(0:ℚ)<(1107/47205)*(1520/1521*((f.1:ℚ)/f.2)):=by positivity
 refine⟨_,_,hμ,hk,hτ,by linarith,h₃,abe ok hl hμ hk hτ ?_⟩
 have hh:=nNy hk ha (show 0<1520*f.1 by positivity)
  (show 1520*f.1≤1521*f.2 by omega) h₁
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hh
 rwa[show(1520:ℚ)/1521*((f.1:ℚ)/f.2)=(1520*f.1)/(1521*f.2) by ring]
end bnV
def cfE(row:ai8)(b u a w l e p k y:ℕ):Bool:=
 bnZ row b u a w l e p k y || bnV.cfE row b u a w l e p k y
theorem dSa(h:cfE row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:ai8.anJ b u row):
  ∃μ τ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧Angle k l e row.aaN y μ τ ∧
   aaf.bnW l k μ τ (ai8.bn2 row b u a w) (ai8.bn2 row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 rw[cfE,Bool.or_eq_true] at h
 rcases h with h₁|h₂
 · exact bn0 h₁ he hl ok
 obtain⟨μ,τ,hm,hk,hk',ht,hangle,ad3⟩:=bnV.dSa h₂ he hl ok
 have hpos:(0:ℚ)<k:=by exact_mod_cast hk
 exact⟨μ,τ,hm,hk,hk',ht,bnV.Angle.uHx (hpos.trans hk') hangle,ad3⟩
theorem aju(h:cfE row b u a w l e p k y=true):0<k:=by
 rw[cfE,Bool.or_eq_true] at h
 rcases h with h|h
 · simp only[bnZ,Bool.and_eq_true,decide_eq_true_eq] at h
   exact h.1.1
 simp only[bnV.cfE,Bool.and_eq_true,decide_eq_true_eq] at h
 exact h.1.1
end aaa.aap.cfA
end
end
