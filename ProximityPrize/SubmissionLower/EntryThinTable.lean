import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.EntryMinorTable
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}

theorem thin_cube_error(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:194000*Y₀*τ*M≤ε^2*f):
  2*(194000/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(194000/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(194000*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring


end Aster71.Layers
end
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l:ℕ}{f τ Y₀ ε κ:ℚ}

structure ThinTested(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 chart:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 price:0<f
 scene:B.Scene H T y e (f/(l:ℚ)^2) (194000/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ

structure ThinMargin(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 window:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  194000*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f

namespace ThinTested
variable(h:ThinTested B H b u l T y e f κ)
include h

theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.mem_frame.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.scene.proper (v:=fun x=>e x-1) (partial_out h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
 rw[renormalize h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.sum_extra e T,h.singular]

theorem total_min:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.price
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]

theorem error(hm:ThinMargin B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(194000/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  thin_cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
   (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end ThinTested
end Aster71.Layers
end
end

/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}

namespace ThinTested
variable(h:ThinTested B H b u l S y e f κ)
include h

theorem bound[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈thick (y x) (v x)):
  6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
   cube (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←cap_eq h.model.room.toStandard] at hV
 have he:=h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
  (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,renormalize h.scale] at he
 exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (hp:Prior D T y a w r t z)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j z i ≤
   cube (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end ThinTested
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}

theorem ThinTested.budget(h:ThinTested B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.price
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}

namespace Supply
variable(h:Supply T y a w N P σ)
include h

theorem thin_layer[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  finrank E (h.spaces j) ≤
   roomAt a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (depthBound a r z L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.room.first,one_weight] at h₁
  rw[hd.model.room.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem thin_account[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  σ≤occupancy a w b u r t z N +
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.thin_layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r z L) hn
 unfold meanBill occupancy
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply
end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s:ℚ}{l:ℕ}

def ThinvRate(_:ℕ):=123
def ThinsRate(_ _:ℕ):=296

def ThincostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ThinvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def ThincostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ThinvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure ThinGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (ThinsRate b u) (ThinvRate u)
 enlarged:120≤l
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ThinvRate u
 low:3≤u
 high:b≤292

namespace ThinGauge
variable(h:ThinGauge B b u l s)
include h

theorem volume_eq:strength B l b u=ThincostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume ThincostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=ThincostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed ThincostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end ThinGauge

theorem Thingauge{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hv:33*(ThinvRate u:ℚ)≤ s)(hs:5920≤ s)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ThinGauge B b u l s:=by
 have h₁:33*(l*ThinvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*ThinvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:5920*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 5920*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<ThinvRate u:=by unfold ThinvRate;omega
 have hp:0<l*ThinvRate u:=by positivity
 have hm:120*l*ThinvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*ThinvRate u)=120*l*ThinvRate u:=by ring
 have hd:6*(20*l*ThinvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*ThinsRate b u≤6*j:=by
  unfold ThinsRate
  omega
 have h₀:=standard (show 0<20*l*ThinvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold ThinsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)

include hs hb he


theorem ThincostH_blend(u:ℕ):
  ThincostH b u s=p₀*ThincostH l u s₁+q₀*ThincostH v u s₂:=by
 unfold ThincostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(ThinvRate u:ℚ)^3*hs.symm

theorem ThincostM_blend(u a w:ℕ):
  ThincostM b u s a w=p₀*ThincostM l u s₁ a w+q₀*ThincostM v u s₂ a w:=by
 unfold ThincostM
 rw[hb,he]
 linear_combination 20*(ThinvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Thinself_blend(u:ℕ):
  ThincostM b u s b u=p₀*ThincostM l u s₁ l u+q₀*ThincostM v u s₂ v u:=by
 unfold ThincostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(ThinvRate u:ℚ)^2*hs.symm

theorem Thincenter_blend(u a w r t z:ℕ)(ε:ℚ):
  ThincostM b u s (a+3) (w+3)+ε+z*ThincostM b u s r t =
   p₀*(ThincostM l u s₁ (a+3) (w+3)+ε+z*ThincostM l u s₁ r t)+
   q₀*(ThincostM v u s₂ (a+3) (w+3)+ε+z*ThincostM v u s₂ r t):=by
 rw[ThincostM_blend hs hb he,ThincostM_blend hs hb he]
 linear_combination ε*hs.symm

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}

variable{L₀:ℕ}

structure ThinGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ThinvRate u:ℚ)≤ s
 second:5920≤ s
 pos:0<ThincostH b u s
 cap:ThincostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ThinvRate u
 margin:194000*ThincostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (ThincostH b u s) (ThincostM b u s b u) (ThincostM b u s r t)
  (ThincostM b u s (a+3) (w+3)+ε+z*ThincostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace ThinGate

theorem blend(h₁:ThinGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:ThinGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  ThinGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=ThincostH_blend hs hb he u
 have hk:=Thinself_blend hs hb he u
 have hm:=ThincostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (ThincostM_blend hs hb he ..) (Thincenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:ThinGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ThinGauge B b u l s:=by
 exact Thingauge hu hb h.first h.second hl hl' he

theorem fit(hg:ThinGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  ThinMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end ThinGate

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l v:ℕ}

theorem thin_bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤292):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤292∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩


def ThinLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧ThinGauge B b u l s∧ThinGate a w b u r t z n m L₀ s f κ ε τ σ
theorem ThinLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:ThinGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:ThinGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  ThinLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=thin_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=ThinGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}

variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]

theorem ThinGate.deny{L₀:ℕ}(h:ThinGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ThinGauge B b u l s)
  (ht:ThinTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.thin_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem ThinLicensed.deny(h:ThinLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ThinGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (194000/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ThinTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
section
variable{E J:Type} [Field E]
 {H D:MvPolynomial (Fin 4) E}
 {B:Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w q r t:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}{e:J→ℕ}
 {l:ℕ}{f ε κ:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
/-- Only the degree data are needed to bound the box obtained after extraction.
    The dimensions discarded by extraction are accounted for separately. -/
theorem envelope_double(hV:V≤flat.frame E a w)
  (hp:TypeCap D r t)(h:TypeCap H b u)(j i:ℕ):
  Envelope (residual D H V j 0 i) a w ((j-0)*r+i*b) ((j-0)*t+i*u):=by
 have hd:=pow_ne_zero (j-0) hp.prime.ne_zero
 have hh:=pow_ne_zero i h.prime.ne_zero
 refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hh,pow_degree hp.prime.ne_zero,
    pow_degree h.prime.ne_zero,h.degree,hp.degree]
 change _≤weightedTotalDegree Fin.val (D^(j-0)*H^i)
 rw[weight_mul _ hd hh,←idx,←idx,idx_pow hp.prime.ne_zero,idx_pow h.prime.ne_zero,
  h.index,hp.index]

namespace Stage
variable(h:Stage T y a w j V)(hp:TypeCap D r t)(hH:TypeCap H b u)
include h hp hH

theorem rank_inner{L:ℕ}(hl:0<L)(hb:L≤b):
  finrank E (extract (D^j) V)≤roomAt a w b u r t 0 j +
   ∑i∈range (min j (depthBound a r 0 L)),partAt H D V j 0 i:=by
 let R:=depthBound a r 0 L
 have he (s:ℕ):(∑i∈range s,partAt H D V j 0 i) +
   finrank E (residual D H V j 0 s)=finrank E (extract (D^j) V):=by
  have hx:=extract_sum (extract_le (pow_ne_zero j hp.prime.ne_zero) h.cap)
   hH.prime.ne_zero (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0)
   (fun F _=>one_dvd F) s
  rw[show residual D H V j 0 s=extract (1*H^s) (extract (D^j) V) by
   rw[residual,Nat.sub_zero,extract_mul,one_mul]]
  simpa only[partAt,residual,Nat.sub_zero,one_mul,extract_mul] using hx
 by_cases hj:j≤R
 · rw[min_eq_left hj,←he j,add_comm]
   exact Nat.add_le_add_right (envelope_double h.cap hp hH j j).rank _
 have hs:a+0*r<R*(L+r):=by
  rw[show R=(a+0*r)/(L+r)+1 from rfl]
  exact(Nat.div_lt_iff_lt_mul (show 0<L+r by omega)).mp (by omega)
 have hj':R≤j:=by omega
 have h₁:=Nat.mul_le_mul_right r (show R≤j-0+0 by omega)
 rw[Nat.add_mul] at h₁
 rw[Nat.mul_add] at hs
 have h₂:=Nat.mul_le_mul_left R hb
 have hbad:¬ ((j-0)*r+R*b≤a∧(j-0)*t+R*u≤w):=by omega
 have hzero:=(envelope_double h.cap hp hH j R).rank
 rw[debit,if_neg hbad] at hzero
 rw[min_eq_right hj',←he R,add_comm]
 exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _

/-- Split the filtration first by powers of D, then by powers of H inside D^j. -/
theorem rank_double{L M:ℕ}(h₁:0<L)(h₂:L≤b)(h₃:0<M)(h₄:M≤r):
  finrank E V≤roomAt a w b u r t 0 j +
   (∑i∈range (min j (depthBound a r 0 L)),partAt H D V j 0 i) +
   ∑i∈range (min j (depthBound a 0 0 M)),partAt D 1 V j 0 i:=by
 let R:=depthBound a 0 0 M
 by_cases hj:j≤R
 · have he:(∑i∈range j,partAt D 1 V j 0 i) +
     finrank E (extract (D^j) V)=finrank E V:=by
    rw[show extract (D^j) V=extract (1*D^j) V by rw[one_mul]]
    simpa only[partAt,residual,one_pow,one_mul] using
     extract_sum h.cap hp.prime.ne_zero
      (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0) (fun F _=>one_dvd F) j
   rw[min_eq_left hj,←he,add_comm]
   exact Nat.add_le_add_right (h.rank_inner hp hH h₁ h₂) _
 have hs:a<R*M:=by
  rw[show R=a/M+1 by simp[R,depthBound]]
  exact(Nat.div_lt_iff_lt_mul h₃).mp (by omega)
 have hbad:¬ ((j-0)*0+j*r≤a∧(j-0)*0+j*t≤w):=by
  have hh:=Nat.mul_le_mul (show R≤j by omega) h₄
  omega
 have hx:=h.rank_trim (Prior.none T y a w 0) hp h₃ h₄
 rw[roomAt,debit,if_neg hbad] at hx
 exact hx.trans (Nat.add_le_add_right (Nat.zero_le _) _)

end Stage


namespace CoupledTested
variable(h:CoupledTested B H b u l S y e f κ)
include h

theorem residual_double[Infinite E](hm:CoupledMargin B b u l a w S.card f κ ε)
  (hp:TypeCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε+(0:ℕ)*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_double hV.cap hp hH j i
 by_cases h₀:residual D H V j 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end CoupledTested

namespace ThinTested
variable(h:ThinTested B H b u l S y e f κ)
include h

theorem residual_double[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (hp:TypeCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε+(0:ℕ)*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_double hV.cap hp hH j i
 by_cases h₀:residual D H V j 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end ThinTested

end
section
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {B:Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w q r t:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}{e:J→ℕ}
 {l:ℕ}{f ε κ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
def ZipPart(H D:MvPolynomial (Fin 4) E)(V:Submodule E (MvPolynomial (Fin 4) E))(i:ℕ):=
 Box.imageDim (Ideal.span {H}) (extract ((D*H)^i) V)

private def held(V:Submodule E (MvPolynomial (Fin 4) E))(F:MvPolynomial (Fin 4) E):=
 V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap

private theorem held_le(F:MvPolynomial (Fin 4) E):held V F≤V:=inf_le_left

private theorem mem_held{Q:MvPolynomial (Fin 4) E}:
  Q∈held V F↔Q∈V∧F∣Q:=by
 rw[held,Submodule.mem_inf,LinearMap.mem_ker]
 change Q∈V∧Ideal.Quotient.mk _ Q=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

private theorem zip_image[FiniteDimensional E V](hc:IsRelPrime D H):
  Box.imageDim (Ideal.span {D*H}) V ≤
  Box.imageDim (Ideal.span {H}) V+Box.imageDim (Ideal.span {D}) V:=by
 have hr (F:MvPolynomial (Fin 4) E):
   Box.imageDim (Ideal.span {F}) V+finrank E (held V F)=finrank E V:=
  filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap V
 have hi:held V D⊓held V H=held V (D*H):=by
  ext Q
  rw[Submodule.mem_inf,mem_held,mem_held,mem_held]
  exact⟨fun h=>⟨h.1.1,hc.mul_dvd h.1.2 h.2.2⟩,fun h=>
   ⟨⟨h.1,(dvd_mul_right ..).trans h.2⟩,⟨h.1,(dvd_mul_left ..).trans h.2⟩⟩⟩
 have _:=Submodule.finiteDimensional_of_le (held_le (V:=V) D)
 have _:=Submodule.finiteDimensional_of_le (held_le (V:=V) H)
 have hu:=Submodule.finrank_mono (sup_le (held_le (V:=V) D) (held_le (V:=V) H))
 have hs:=Submodule.finrank_sup_add_finrank_inf_eq (held V D) (held V H)
 rw[hi] at hs
 have h₁:=hr D
 have h₂:=hr H
 have h₃:=hr (D*H)
 omega

theorem Stage.rank_zip(h:Stage T y a w j V)
  (hp:TypeCap D r t)(hH:TypeCap H b u)(hcop:IsRelPrime D H)
  {L:ℕ}(h₁:0<L)(h₂:L≤b+r):
  finrank E V≤debit a w (j*(b+r)) (j*(u+t)) +
   (∑i∈range (min j (depthBound a 0 0 L)),ZipPart H D V i) +
   ∑i∈range (min j (depthBound a 0 0 L)),ZipPart D H V i:=by
 let R:=depthBound a 0 0 L
 let M:=min j R
 have hdh:=mul_ne_zero hp.prime.ne_zero hH.prime.ne_zero
 have he:(∑i∈range M,Box.imageDim (Ideal.span {D*H}) (extract ((D*H)^i) V)) +
   finrank E (extract ((D*H)^M) V)=finrank E V:=by
  rw[show extract ((D*H)^M) V=extract (1*(D*H)^M) V by rw[one_mul]]
  simpa only[one_mul] using extract_sum h.cap hdh
   (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0) (fun F _=>one_dvd F) M
 have hr:finrank E (extract ((D*H)^M) V)≤debit a w (j*(b+r)) (j*(u+t)):=by
  have hh:=(envelope_double h.cap hp hH M M).rank
  rw[residual,Nat.sub_zero,←mul_pow,add_comm (M*r),add_comm (M*t),←Nat.mul_add,
   ←Nat.mul_add] at hh
  by_cases hj:j≤R
  · simpa only[M,min_eq_left hj] using hh
  have hs:a<R*L:=by
   rw[show R=a/L+1 by simp[R,depthBound]]
   exact(Nat.div_lt_iff_lt_mul h₁).mp (by omega)
  have hbad:¬ (M*(b+r)≤a∧M*(u+t)≤w):=by
   rw[show M=R from min_eq_right (by omega)]
   exact fun hx=>hs.not_ge ((Nat.mul_le_mul_left R h₂).trans hx.1)
  rw[debit,if_neg hbad] at hh
  exact hh.trans (Nat.zero_le _)
 rw[←he,add_comm,add_assoc,←sum_add_distrib]
 refine Nat.add_le_add hr (sum_le_sum fun i _=> ?_)
 have _:=Submodule.finiteDimensional_of_le (extract_le (pow_ne_zero i hdh) h.cap)
 rw[ZipPart,ZipPart,mul_comm H D]
 exact zip_image hcop

theorem Stage.zip_contact(h:Stage T y a w j V)(hS:S⊆T)
  (hd:∀x∈S,eval (y x) D≠0)(he:∀x∈S,Exact (y x) H (e x))
  (hF:F∈residual D H V i 0 i) (x)(hx:x∈S):
  F∈thick (y x) (j-i*e x):=by
 have hr:=((Exact.absent (hd x hx)).pow i).mul ((he _ hx).pow i)
 rw[mul_zero,zero_add] at hr
 rw[residual,Nat.sub_zero] at hF
 exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))


namespace CoupledTested
variable(h:CoupledTested B H b u l S y e f κ)
include h

theorem residual_zip[Infinite E](hm:CoupledMargin B b u l a w S.card f κ ε)
  (hp:TypeCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*ZipPart H D V i ≤
   cube (charge B l b u (a+3) (w+3)+ε -
    i*(charge B l b u b u+charge B l b u r t) -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_double hV.cap hp hH i i
 rw[ZipPart,show extract ((D*H)^i) V=residual D H V i 0 i by
  rw[residual,Nat.sub_zero,mul_pow]]
 by_cases h₀:residual D H V i 0 i= ⊥
 · rw[h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.zip_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have ht:=charge_balance h.model.room l ha hw
 rw[Nat.cast_zero,zero_mul,add_zero] at ht
 rw[mul_add]
 linarith only[ht]

end CoupledTested

namespace ThinTested
variable(h:ThinTested B H b u l S y e f κ)
include h

theorem residual_zip[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (hp:TypeCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*ZipPart H D V i ≤
   cube (charge B l b u (a+3) (w+3)+ε -
    i*(charge B l b u b u+charge B l b u r t) -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_double hV.cap hp hH i i
 rw[ZipPart,show extract ((D*H)^i) V=residual D H V i 0 i by
  rw[residual,Nat.sub_zero,mul_pow]]
 by_cases h₀:residual D H V i 0 i= ⊥
 · rw[h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.zip_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have ht:=charge_balance h.model.room l ha hw
 rw[Nat.cast_zero,zero_mul,add_zero] at ht
 rw[mul_add]
 linarith only[ht]

end ThinTested

end
end Aster71.Layers
end
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{J:Type}{S O:Finset J}{e e':J→ℕ}{i j l₀ γ:ℕ}{f κ κ':ℚ}
variable{E:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {B B':Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {a w b u r t l l':ℕ}{T S':Finset J}{y:J→Fin 4→E}{ε:ℚ}
namespace ThinTested




end ThinTested
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
theorem thinMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  194000*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:194000*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:194000*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]

def thinSlopes:ℕ→ List SlopeBand
 | 2=>[⟨120,0,146787053575,146787053575⟩,
   ⟨195,53,145064006497,1362683941562⟩,
   ⟨293,32,142812558315,877979311562⟩,
   ⟨449,21,139228620393,621681802212⟩,
   ⟨736,13,132635093575,431296587082⟩,
   ⟨1208,8,121791383964,305583072276⟩,
   ⟨1985,4,103940616237,195836460393⟩,
   ⟨2085,3,101643220133,170565103250⟩]
 | 3=>[⟨154,0,148062159360,148062159360⟩,
   ⟨270,41,145369127463,1097216607983⟩,
   ⟨443,23,141352795411,675316016191⟩,
   ⟨735,14,134573784087,459594874997⟩,
   ⟨1239,8,122873024814,308599362477⟩,
   ⟨2032,4,104462901593,197326070425⟩,
   ⟨2089,3,103139601437,172786978061⟩]
 | 4=>[⟨188,0,149331639705,149331639705⟩,
   ⟨352,33,145484589471,919586160900⟩,
   ⟨623,17,139127573536,537907170939⟩,
   ⟨1117,9,127539507588,338658117978⟩,
   ⟨1830,5,110814222120,228102339004⟩,
   ⟨2093,3,104644867172,175017737302⟩]
 | 5=>[⟨222,0,150595494610,150595494610⟩,
   ⟨434,28,145571210247,809155937520⟩,
   ⟨791,14,137110504974,468902868611⟩,
   ⟨1421,7,122179848610,288076030429⟩,
   ⟨2097,4,106159017338,200956835520⟩]
 | _=>[]

def thinTop(_:ℕ):=292

def Thinhv(b u s:ℕ):=
 let v:=ThinvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Thinmv(b u s a w:ℕ):=
 let v:=ThinvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Thinhv_eq(hs:33*ThinvRate u≤ s)(b:ℕ):(Thinhv b u s:ℚ)=ThincostH b u s:=by
 have he:220*u*ThinvRate u≤120*b*ThinvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*ThinvRate u),Nat.zero_le (b*ThinvRate u)]
 unfold Thinhv ThincostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Thinmv_eq(hs:33*ThinvRate u≤ s)(b a w:ℕ):
  (Thinmv b u s a w:ℚ)=ThincostM b u s a w:=by
 have he:220*u*w*ThinvRate u≤20*ThinvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*ThinvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*ThinvRate u)]
 unfold Thinmv ThincostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def thinValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (thinSlopes j)=true)
instance:Decidable (thinValidI A h k c z d f κ n l j):=by unfold thinValidI;infer_instance
theorem thinValidI.sound(Thinhv:thinValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Thinhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def thinGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Thinmv b u s b u
 let c:=Thinmv b u s r t
 let y:=Thinmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ThinvRate u≤ s∧5920≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ThinvRate u ∧
  194000*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  thinValidI (occI 144500 63000 b u r t z) (Thinhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (thinGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold thinGateI;dsimp only;infer_instance

theorem thinGateI.sound(hg:thinGateI b u r t z n m L₀ s f κ ε p q j):
  ThinGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Thinhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Thinmv_eq hs]
   exact_mod_cast hk
 · rw[←Thinmv_eq hs]
   exact thinMargin hg'.2.2.2.1 hq he
 rw[←Thinhv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,←Thinmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Thinhv b u s) (Thinmv b u s b u) (Thinmv b u s r t)
   (↑(Thinmv b u s 144503 63003+ε+z*Thinmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=thinValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def thinWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Thinmv D.lo u D.left D.lo u) (Thinmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ThinvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  thinGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  thinGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (thinWindowI D u r t z n f):=by
 unfold thinWindowI;dsimp only;infer_instance

theorem thinWindowI.sound(h:thinWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Thinhv:b≤D.hi):
  ThinLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact ThinLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Thinhv


def thinAllowance(u:ℕ):=2069*u*1000000000000

def thinScan:ℕ→ List Window→Bool
 | i,[]=>decide (102< i)
 | i,D::Ds=>decide (D.lo=(i+2)/3∧thinTop i≤D.hi∧coupledLight D.lo i 0 0 0 ∧
   thinWindowI D i 0 0 0 (thinAllowance i) 6160000000) && thinScan (i+1) Ds

def ThinPrice(b u:ℕ):=
 (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
 ThinLicensed 144500 63000 b u 0 0 0 (thinAllowance u) 6160000000 midLongSum

theorem thinScan.sound{L:List Window}(hs:thinScan i L=true)(hl:i≤u)
  (hu:95≤u)(hu':u≤102)(hb:b≤thinTop u)(hx:u≤3*b):ThinPrice b u:=by
 induction L generalizing i with
 | nil=>rw[thinScan,decide_eq_true_eq] at hs;omega
 | cons d ds ih=>
  rw[thinScan,Bool.and_eq_true,decide_eq_true_eq] at hs
  rcases eq_or_lt_of_le hl with rfl|hlt
  · obtain⟨h₁,h₂,h₃,h₄⟩:=hs.1
    exact⟨h₃.sound (by omega),h₄.sound (by omega) (by omega) (by omega)⟩
  exact ih hs.2 hlt

def thinRows:List Window:=[
 ⟨32,292,5920,5920,322016146367,1,2⟩,
 ⟨32,292,5920,5920,324977283463,1,3⟩,
 ⟨33,292,5920,5920,327940461233,1,4⟩,
 ⟨33,292,5920,5920,330905704387,1,5⟩,
 ⟨33,292,5920,5920,333873036719,1,1⟩,
 ⟨34,292,5920,5920,336842481145,1,1⟩,
 ⟨34,292,5920,5920,339814059743,1,1⟩,
 ⟨34,292,5920,5920,342787793784,1,1⟩]

set_option maxHeartbeats 48000000 in
theorem thinReady:thinScan 95 thinRows=true:=by decide+kernel

theorem thinTable(hu:95≤u)(hu':u≤102)(hb:b≤thinTop u)(hx:u≤3*b):
  ThinPrice b u:=
 thinScan.sound thinReady hu hu hu' hb hx

end Aster71.Tests
end
end
