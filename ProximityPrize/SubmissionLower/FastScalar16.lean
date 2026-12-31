import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import ProximityPrize.SubmissionLower.FastScalar15
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
def extract (F:MvPolynomial Coord E) (V:Submodule E (MvPolynomial Coord E)):=
  V.comap (LinearMap.mul E _ F)
theorem q88:G∈extract F V↔F*G∈V:=Iff.rfl
theorem q983 (F G:MvPolynomial Coord E) (V:Submodule E (MvPolynomial Coord E)) :
    extract G (extract F V)=extract (F*G) V:=by
  ext H
  rw [q88,q88,q88,mul_assoc]
theorem q982 (hF:F≠0) (hV:V≤flat.frame E a w) :
    extract F V≤flat.frame E a w:=
  fun _ h=> q470 (hV (q88.mp h)) hF
theorem q480 (hF:F≠0) (hV: ∀ p∈V,F∣p) :
    finrank E (extract F V)=finrank E V:=by
  have hh:(extract F V).map (LinearMap.mul E _ F)=V:=by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    intro hp
    obtain ⟨q,rfl⟩:=hV _ hp
    exact ⟨q,hp,rfl⟩
  have he:=(Submodule.equivMapOfInjective (LinearMap.mul E _ F)
    (fun _ _ he=> mul_left_cancel₀ hF he) (extract F V)).finrank_eq
  rwa [hh] at he
theorem q984 [FiniteDimensional E V] (hH:H≠0) :
    Box.imageDim (Ideal.span {H}) V+finrank E (extract H V)=finrank E V:=by
  have hh:V ⊓ LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
      (extract H V).map (LinearMap.mul E _ H):=by
    ext p
    rw [Submodule.mem_inf,LinearMap.mem_ker]
    change p∈V∧Ideal.Quotient.mk _ p=0↔_
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨hp,q,rfl⟩
      exact ⟨q,hp,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,q,rfl⟩
  have hs:=q151 (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
  rw [hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
    (fun _ _ he=> mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
  exact hs
theorem q481 (hV:V≤flat.frame E a w) (hH:H≠0) (hF:F≠0)
    (hdiv: ∀ p∈V,F∣p) (j:ℕ) :
    (∑ i∈range j,Box.imageDim (Ideal.span {H}) (extract (F*H^i) V)) +
      finrank E (extract (F*H^j) V)=finrank E V:=by
  induction j with
  | zero=> rw [range_zero,sum_empty,zero_add,pow_zero,mul_one,q480 hF hdiv]
  | succ j ih =>
    have _:=Submodule.finiteDimensional_of_le
      (q982 (mul_ne_zero hF (pow_ne_zero j hH)) hV)
    rw [sum_range_succ,add_assoc,pow_succ,←mul_assoc,←q983 (F*H^j) H,q984 hH]
    exact ih
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
def debit (a w c d:ℕ):=
  if c≤a∧d≤w then flat.count (a-c) (w-d) else 0
theorem idx_pow (h:F≠0) (n:ℕ):idx (F^n)=n*idx F:=by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,idx,weight_mul _ (pow_ne_zero _ h) h]
    exact congrArg (·+idx F) ih
structure Envelope (V:Submodule E (MvPolynomial Coord E))
    (a w c d:ℕ):Prop where
  frame:V≤flat.frame E (a-c) (w-d)
  fit:V≠⊥→c≤a∧d≤w
namespace Envelope
theorem rank (h:Envelope V a w r t):finrank E V≤debit a w r t:=by
  unfold debit
  split
  · exact (Submodule.finrank_mono h.frame).trans_eq (flat.q112 _ _ _)
  rename_i he
  have hh:V= ⊥:=Classical.byContradiction (fun hn=> he (h.fit hn))
  rw [hh,finrank_bot]
theorem q968 (hV:V≤flat.frame E a w) (hF:F≠0)
    (hr:r≤F.totalDegree) (ht:t≤ idx F) :
    Envelope (extract F V) a w r t:=by
  have h₀ {G:MvPolynomial Coord E} (hg:G∈extract F V) (hG:G≠0) :
      r≤a∧t≤w∧G∈flat.frame E (a-r) (w-t):=by
    have hh:=q5.mp (hV (q88.mp hg))
    rw [totalDegree_mul_of_isDomain hF hG,idx,weight_mul _ hF hG] at hh
    rw [q5]
    unfold idx at *
    omega
  refine ⟨fun G hg=> ?_,fun hn=> ?_⟩
  · by_cases hG:G=0
    · rw [hG];exact Submodule.zero_mem _
    exact (h₀ hg hG).2.2
  by_contra h
  apply hn
  apply eq_bot_iff.mpr
  intro G hg
  apply (Submodule.mem_bot _).mpr
  by_contra hG
  exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩
end Envelope
def residual (D H:MvPolynomial Coord E) (V:Submodule E (MvPolynomial Coord E))
    (j z i:ℕ):=extract (D^(j-z)*H^i) V
theorem envelope (hV:V≤flat.frame E a w)
    (hp:Prior D T y a w r t z) (h:TypeCap H b u) (j i:ℕ) :
    Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u):=by
  have hd:=pow_ne_zero (j-z) hp.ne
  have hh:=pow_ne_zero i h.prime.ne_zero
  refine Envelope.q968 hV (mul_ne_zero hd hh) ?_ ?_
  · rw [totalDegree_mul_of_isDomain hd hh,pow_degree hp.ne,pow_degree h.prime.ne_zero,h.degree]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
  change _≤weightedTotalDegree Fin.val (D^(j-z)*H^i)
  rw [weight_mul _ hd hh,←idx,←idx,idx_pow hp.ne,idx_pow h.prime.ne_zero,h.index]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
structure Stage (T:Finset J) (y:J→Coord→E) (a w j:ℕ)
    (V:Submodule E (MvPolynomial Coord E)):Prop where
  cap:V≤flat.frame E a w
  contact: ∀ F∈V,∀ x∈T,F∈thick (y x) j
def roomAt (a w b u r t z j:ℕ):=debit a w ((j-z)*r+j*b) ((j-z)*t+j*u)
def partAt (H D:MvPolynomial Coord E) (V:Submodule E (MvPolynomial Coord E))
    (j z i:ℕ):=Box.imageDim (Ideal.span {H}) (residual D H V j z i)
def depthBound (a r z L:ℕ):=(a+z*r)/(L+r)+1
namespace Stage
variable (h:Stage T y a w j V) (hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)
include h
theorem small (h₀:j> a) (ht:T.Nonempty):V= ⊥:=by
  apply eq_bot_iff.mpr
  intro F hF
  apply (Submodule.mem_bot _).mpr
  by_contra hn
  obtain ⟨x,hx⟩:=ht
  obtain ⟨n,he⟩:=Exact.of_ne (y x) hn
  exact h₀.not_ge (((he.order.mp (h.contact _ hF _ hx)).trans he.upper).trans
    (q5.mp (h.cap hF)).1)
include hp hH
theorem rank :
    finrank E V≤roomAt a w b u r t z j+ ∑ i∈range j,partAt H D V j z i:=by
  have he:=q481 h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
    (fun F hF=> hp.divides (h.cap hF) (h.contact F hF)) j
  rw [←he,add_comm]
  exact Nat.add_le_add_right (envelope h.cap hp hH j j).rank _
theorem forced (hc:IsRelPrime D H) (hf: ∀ p∈V,H^j∣p) :
    finrank E V≤roomAt a w b u r t z j:=by
  have he: ∀ p∈V,D^(j-z)*H^j∣p:=
    fun p hp'=> hc.pow.mul_dvd (hp.divides (h.cap hp') (h.contact p hp')) (hf p hp')
  rw [←q480 (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
    (pow_ne_zero j hH.prime.ne_zero)) he]
  exact (envelope h.cap hp hH j j).rank
omit hH hp in
theorem q969 (hS:S⊆T)
    (hd: ∀ x∈S,eval (y x) D≠0)
    (he: ∀ x∈S,Exact (y x) H (e x))
    (hF:F∈residual D H V j z i) (x) (hx:x∈S) :
    F∈thick (y x) (j-i*e x):=by
  have hr:=((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
  rw [mul_zero,zero_add] at hr
  exact hr.divide (h.contact _ (q88.mp hF) _ (hS hx))
end Stage
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {l:ℕ}
def strength (B:Box Coord) (l b u:ℕ):ℚ:=
  720*volume B.a B.b b u / (l:ℚ)^3
def charge (B:Box Coord) (l b u a w:ℕ):ℚ:=
  720*mixed B.a B.b b u a w / (l:ℚ)^2
theorem q154 (B:Box Coord) (l b u a w r t:ℕ) :
    charge B l b u (a+r) (w+t)=charge B l b u a w+charge B l b u r t:=by
  unfold charge mixed
  push_cast
  ring
theorem q115 (B:Box Coord) (l b u i a w:ℕ) :
    charge B l b u (i*a) (i*w)=i*charge B l b u a w:=by
  unfold charge mixed
  push_cast
  ring
theorem q87 (hB:Room B) (l b u a w:ℕ):0≤charge B l b u a w:=by
  have hh:(B.b:ℚ)≤B.a:=by exact_mod_cast hB.flat.le
  unfold charge mixed
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by norm_num)
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg _ (by positivity)
  have h₁:=mul_le_mul_of_nonneg_left hh (show 0≤(u:ℚ)*w by positivity)
  linarith only [h₁,(show 0≤(u:ℚ)*w*B.b by positivity),
    (show 0≤(u:ℚ)*a*B.b by positivity),(show 0≤(w:ℚ)*b*B.b by positivity)]
theorem q977 (hB:Room B) (l b u:ℕ) (ha:a≤r) (hw:w≤t) :
    charge B l b u a w≤charge B l b u r t:=by
  have he:=q154 B l b u a w (r-a) (t-w)
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
  exact (le_add_of_nonneg_right (q87 hB _ _ _ _ _)).trans_eq he.symm
theorem q975 (hB:Room B) (l:ℕ)
    (ha:(j-z)*r+i*b≤a) (hw:(j-z)*t+i*u≤w) :
    charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
      charge B l b u (a+3) (w+3)+z*charge B l b u r t -
      i*charge B l b u b u - j*charge B l b u r t:=by
  have hh:=q154 B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
    (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
  rw [←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
    q154 B l b u ((j-z)*r),q115,q115] at hh
  have hz:(j:ℚ)≤((j-z:ℕ):ℚ)+z:=by exact_mod_cast (show j≤j-z+z by omega)
  linarith only [hh,mul_le_mul_of_nonneg_right hz (q87 hB l b u r t)]
theorem renormalize (hl:0< l) (B:Box Coord) (b u a w:ℕ) (f:ℚ) :
    2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2)=(f/720)*charge B l b u a w:=by
  unfold charge
  ring
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {s:ℚ} {l:ℕ}
def vRate (u:ℕ):=2*u-5
def sRate (b u:ℕ):=max (33*vRate u/20) (2*(b-1))
def originRate (b u:ℕ):=max (33*vRate u) (40*(b-1))
def costH (b u:ℕ) (s:ℚ):ℚ:=
  let v:ℚ:=vRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2
def costM (b u:ℕ) (s:ℚ) (a w:ℕ):ℚ:=
  let v:ℚ:=vRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure Gauge (B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
  speed:Speeds B l (sRate b u) (vRate u)
  scale:l≤49584
  multiple:3∣l
  hor:(B.a:ℚ)*20=l*s
  vert:B.b=l*vRate u
  low:3≤u
  high:b≤251
namespace Gauge
variable (h:Gauge B b u l s)
include h
theorem band (hH:TypeCap H b u) (hi:3∈H.vars) :
    Band B H b u (sRate b u) (vRate u) l:=
  ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
    by have:=h.low;unfold vRate;omega⟩
theorem volume_eq:strength B l b u=costH b u s:=by
  have hl:0< (l:ℚ):=Nat.cast_pos.mpr h.speed.pos
  have he:(B.a:ℚ)=l*s/20:=by linarith only [h.hor]
  unfold strength Census.volume costH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring
theorem q42 (a w:ℕ):charge B l b u a w=costM b u s a w:=by
  have hl:0< (l:ℚ):=Nat.cast_pos.mpr h.speed.pos
  have he:(B.a:ℚ)=l*s/20:=by linarith only [h.hor]
  unfold charge mixed costM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring
end Gauge
theorem gauge {j:ℕ} (hu:3≤u) (hb:b≤251)
    (hv:33*(vRate u:ℚ)≤s) (hs:40*((b-1:ℕ):ℚ)≤s)
    (hl:1≤l) (hl':l≤251) (he:l*s=j) :
    ∃ B:Box Coord,∃ l,Gauge B b u l s:=by
  have h₁:33*(l*vRate u)≤j:=by
    have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*vRate u)≤(j:ℚ) by linarith only [hh,he])
  have h₂:40*(l*(b-1))≤j:=by
    have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only [hh,he])
  have hv':0< vRate u:=by unfold vRate;omega
  have hp:0< l*vRate u:=by positivity
  have hm:120*l*vRate u< 6*j:=by rw [mul_assoc];omega
  have hn:6*(20*l*vRate u)=120*l*vRate u:=by ring
  have hd:6*(20*l*vRate u)≤6*j:=hn.le.trans hm.le
  have hq:120*l*sRate b u≤6*j:=by
    unfold sRate
    rw [mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
    refine max_le ?_ ?_
    · have h₃:20*(33*vRate u/20)≤33*vRate u:=by omega
      have h₄:=Nat.mul_le_mul_left l h₃
      rw [show 120*l*(33*vRate u/20)=6*(l*(20*(33*vRate u/20))) by ring]
      rw [show l*(33*vRate u)=33*(l*vRate u) by ring] at h₄
      omega
    rw [show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
    omega
  have h₀:=standard (show 0< 20*l*vRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,120*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold sRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}
def cube (x:ℚ):=(max 0 x)^3
theorem q212 (x:ℚ):0≤cube x:=pow_nonneg (le_max_left ..) _
theorem q211 {x y:ℚ} (h:x≤y):cube x≤cube y:=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem q981 (hc:0≤C) (x:ℚ):cube (C*x)=C^3*cube x:=by
  unfold cube
  rw [←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]
theorem q979 (hl:0< l) (hf:0< f)
    (hh:27*(h/6)^2*g*(2*(f/l^2))^3≤(max 0 ((f/720)*M+(f/720)*ε-S₀))^3) :
    6*720*(720*h/l^3)^2*g≤cube (M+ε-(720/f)*S₀):=by
  apply le_of_mul_le_mul_left _ (show 0< (f/720)^3 by positivity)
  rw [←q981 (by positivity)]
  rw [show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp <;> ring]
  apply le_trans _ hh
  exact le_of_eq (by field_simp <;> ring)
theorem q980 (hl:0< l) (hf:0< f)
    (hτ:0≤τ) (hy:0≤Y₀)
    (hs:S₀≤(f/720)*M)
    (hε:117532*Y₀*τ*M≤ε^2*f) :
    2*(117532/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
  calc
    _≤2*(117532/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _=f/720^2*(117532*Y₀*τ*M):=by field_simp <;> ring
    _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
    _=_:=by ring
theorem q976 {l:ℕ} (hl:0< l)
    (hy:charge B l b u a w≤Y₀) :
    mixed B.a B.b b u a w / 2≤Y₀*(l:ℚ)^2/(2*720):=by
  unfold charge at hy
  have hh:=(div_le_iff₀ (by positivity:0< (l:ℚ)^2)).mp hy
  linarith only [hh]
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {l:ℕ} {f τ Y₀ ε κ:ℚ}
structure Tested (B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
    (T:Finset J) (y:J→Coord→E) (e:J→ℕ) (f κ:ℚ):Prop where
  model:Model B H b u
  chart:Accessible (Ideal.span {H})
  sep:pderiv 3 H≠0
  scale:0< l
  price:0< f
  scene:B.Scene H T y e (f/(l:ℚ)^2) (117532/(l:ℚ))
  orders: ∀ x∈T,Exact (y x) H (e x)
  positive: ∀ x∈T,0< e x
  top:charge B l b u b u≤κ
structure Margin (B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
  pos:0< ε
  window: ∃ τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
    117532*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace Tested
variable (h:Tested B H b u l T y e f κ)
include h
theorem singular:((∑ x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
  have hf:=B.mem_frame.mp h.model.frame
  have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
    ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
  have hh:=h.scene.proper (v:=fun x=> e x-1) (partial_out h.sep) hf' (h.model.cost b u)
    (fun x hx=> Ideal.mem_sup_right (Box.q460 3 (h.scene.orders x hx)))
  rw [renormalize h.scale] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))
theorem total:((∑ x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
  linarith only [Box.q461 e T,h.singular]
theorem q971:((∑ x∈T,e x:ℕ):ℚ)≤(f/720) *
    min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
  have hf:=h.price
  have one:f/720*(720/f)=1:=by field_simp
  have hi (n:ℕ):6*n≤(n-1)*n+12:=by
    by_cases he:n≤3
    · interval_cases n <;> decide
    have hn:(n-1)*n+n=n*n:=by
      rw [← Nat.succ_mul,show Nat.succ (n-1)=n by omega]
    nlinarith
  have hn:=Finset.sum_le_sum (s:=T) (fun x _=> hi (e x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
  have hr:6*((∑ x∈T,e x:ℕ):ℚ) ≤
      ((∑ x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
  rw [mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
  refine le_min ?_ ?_
  · rw [mul_add,←mul_assoc,one,one_mul]
    linarith only [h.total]
  rw [mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
  linarith only [hr,h.singular]
theorem error (hm:Margin B b u l a w T.card f κ ε) :
    ∃ L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
      2*(117532/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x∈T,e x:ℕ):ℚ) ≤
      ((f/720)*ε)^2:=by
  obtain ⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
  exact ⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
    q980 (Nat.cast_pos.mpr h.scale) h.price hτ
      (q87 h.model.room _ _ _ _ _) h.q971 hε⟩
end Tested
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {l a₀ w₀:ℕ} {f τ Y₀ ε κ:ℚ} {v:J→ℕ}
namespace Tested
variable (h:Tested B H b u l S y e f κ)
include h
theorem bound [Infinite E] (hm:Margin B b u l a w S.card f κ ε)
    (ha:a₀≤a) (hw:w₀≤w) (hV:V≤flat.frame E a₀ w₀)
    (hv: ∀ F∈V,∀ x∈S,F∈thick (y x) (v x)) :
    6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
      cube (charge B l b u (a₀+3) (w₀+3)+ε -
        (720/f)*((∑ x∈S,v x*e x:ℕ):ℚ)):=by
  obtain ⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
  have ha':=Nat.add_le_add_right ha 3
  have hw':=Nat.add_le_add_right hw 3
  rw [←cap_eq h.model.room.toStandard] at hV
  have he:=h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
    (q976 h.scale (q977 h.model.room _ _ _ ha' hw'))
    hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
    (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
    (v:=v) (fun F hF x hx=> Ideal.mem_sup_right (hv F hF x hx))
  rw [h.model.leading,renormalize h.scale] at he
  exact q979 (Nat.cast_pos.mpr h.scale) h.price he
theorem q477 [Infinite E] (hm:Margin B b u l a w S.card f κ ε)
    (hp:Prior D T y a w r t z) (hV:Stage T y a w j V)
    (hS:S⊆T) (hd: ∀ x∈S,eval (y x) D≠0) (i:ℕ) :
    6*720*(strength B l b u)^2*partAt H D V j z i ≤
      cube (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
        i*charge B l b u b u - j*charge B l b u r t -
        (720/f)*((∑ x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
  have hH:TypeCap H b u:=by
    have h₁:=h.model.degree
    have h₂:=h.model.index
    rw [h.model.room.first,q62] at h₁
    rw [h.model.room.second] at h₂
    exact ⟨h.model.prime,h₁,h₂⟩
  have hh:=envelope hV.cap hp hH j i
  by_cases h₀:residual D H V j z i= ⊥
  · rw [partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
    exact q212 _
  have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
    (v:=fun x=> j-i*e x) (fun F hF x hx=> hV.q969 hS hd h.orders hF _ hx)
  refine h₁.trans (q211 (sub_le_sub ?_ le_rfl))
  obtain ⟨ha,hw⟩:=hh.fit h₀
  linarith only [q975 h.model.room l ha hw]
end Tested
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {p x₀ x₁ x₂ c d g h s:ℚ}
theorem q492 (hp:0≤p) (x:ℚ) :
    3*p^2*x - 2*p^3≤cube x:=by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide:3≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh:0≤(x-p)^2*(x+2*p):=by positivity
  linarith only [hh]
theorem q478 (x:ℚ) :
    3*(max 0 x)^2*x - 2*(max 0 x)^3=cube x:=by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring
theorem jensen (h:J→ℚ) (T:Finset J) (x:ℚ) (he: ∑ z∈T,h z=T.card*x) :
    T.card*cube x≤∑ z∈T,cube (h z):=by
  have hh:=sum_le_sum (s:=T) (fun z _=> q492 (le_max_left 0 x) (h z))
  rw [sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
  rw [←q478]
  exact (le_of_eq (by ring)).trans hh
def scaled (h x:ℚ):=cube x / (6*720*h^2)
theorem q490 (h x:ℚ):0≤scaled h x:=
  div_nonneg (q212 _) (by positivity)
theorem q489 (hp:0≤p) (hh:0< h) (x:ℚ) :
    3*p^2*x - 2*p^3*h≤(6*720)*scaled h x:=by
  have he:=q492 (mul_nonneg hp hh.le) x
  unfold scaled
  field_simp
  linarith only [he]
theorem q989 (hh:0< h) (x:ℚ) :
    3*(max 0 x/h)^2*x - 2*(max 0 x/h)^3*h=(6*720)*scaled h x:=by
  unfold scaled
  rw [←q478]
  field_simp
theorem q488 (hc:0≤c) (hd:0≤d)
    (hh:0< h) (hg:0< g) (hs:0< s)
    (he:h=c*g+d*s) (hx:x₀=c*x₁+d*x₂) :
    scaled h x₀≤c*scaled g x₁+d*scaled s x₂:=by
  let p:=max 0 x₀ / h
  have hp:0≤p:=div_nonneg (le_max_left ..) hh.le
  have h₁:=mul_le_mul_of_nonneg_left (q489 hp hg x₁) hc
  have h₂:=mul_le_mul_of_nonneg_left (q489 hp hs x₂) hd
  have h₀:3*p^2*x₀ - 2*p^3*h=6*720*scaled h x₀:=q989 hh x₀
  have ht:3*p^2*x₀-2*p^3*h=3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s):=by
    rw [←he,←hx]
  linarith only [ht,h₀,h₁,h₂]
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {g h d k c p Z₀:ℚ} {l:ℕ} {f κ ε:ℚ}
def debt (j i e:ℕ):ℚ:=(↑((j-i*e)*e:ℕ):ℚ)
def cell (h k c Z₀ d:ℚ) (e i j:ℕ):=
  scaled h (Z₀-i*k-j*c-d*debt j i e)
theorem q972 (h k c Z₀ d:ℚ) (e i j:ℕ):0≤cell h k c Z₀ d e i j:=
  q490 _ _
theorem average (hh:0< h)
    (hg:6*720*h^2*g≤cube (Z₀-i*k-j*c-p*((∑ x∈S,(j-i*e x)*e x:ℕ):ℚ))) :
    S.card*g≤∑ x∈S,cell h k c Z₀ (p*S.card) (e x) i j:=by
  have he: ∑ x∈S,(Z₀-i*k-j*c-(p*S.card)*debt j i (e x)) =
      S.card*(Z₀-i*k-j*c-p*((∑ x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    simp only [debt,←Nat.cast_sum]
    ring
  have hj:=jensen _ _ _ he
  have h₀:=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
  unfold cell scaled
  rw [←sum_div,le_div_iff₀ (by positivity)]
  linarith only [h₀,hj]
def center (B:Box Coord) (l b u a w r t z:ℕ) (ε:ℚ):=
  charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t
def density (f:ℚ) (n:ℕ):=(720/f)*n
theorem Tested.q970 [Infinite E]
    (h:Tested B H b u l S y e f κ)
    (hm:Margin B b u l a w S.card f κ ε)
    (hp:Prior D T y a w r t z) (hV:Stage T y a w j V)
    (hS:S⊆T) (hd: ∀ x∈S,eval (y x) D≠0)
    (h₀:0< strength B l b u) (i:ℕ) :
    (S.card:ℚ)*partAt H D V j z i ≤
      ∑ x∈S,cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (e x) i j:=
  average h₀ (h.q477 hm hp hV hS hd i)
theorem Tested.budget (h:Tested B H b u l S y e f κ) :
    density f S.card*(∑ x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
  have he:(∑ x∈S,((e x:ℚ)-1)*e x)=((∑ x∈S,(e x-1)*e x:ℕ):ℚ):=by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx=> ?_
    rw [Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
  rw [he,density]
  have hf:=h.price
  refine (mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
  exact le_of_eq (by field_simp)
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {N:ℕ} {h k c Z₀ d:ℚ}
theorem q485 (F:ℕ→ℚ) (hi:i≤N) :
    (∑ j∈range N,if i< j+1 then F (j+1) else 0) =
      ∑ x∈range (N-i),F (i+x+1):=by
  conv_lhs=> rw [←Nat.add_sub_of_le hi,sum_range_add]
  rw [sum_eq_zero,zero_add]
  · exact sum_congr rfl fun x _=> if_pos (by omega)
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)
theorem triangle (F:ℕ→ℕ→ℚ) (hF: ∀ i j,0≤F i j) (N:ℕ) :
    (∑ j∈range N,∑ i∈range (j+1),F i (j+1)) ≤
      ∑ i∈range N,∑ x∈range N,F i (i+x+1):=by
  have hh (j) (hj:j∈range N) :
      (∑ i∈range (j+1),F i (j+1)) =
      ∑ i∈range N,if i< j+1 then F i (j+1) else 0:=by
    rw [←sum_filter]
    have he:(range N).filter (fun i=> i< j+1)=range (j+1):=by
      ext i
      simp only [mem_filter,mem_range]
      rw [mem_range] at hj
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i hi=> ?_
  rw [q485 _ (le_of_lt (mem_range.mp hi))]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun x _ _=> hF _ _)
def row (h k c Z₀ d:ℚ) (N e i:ℕ):=
  ∑ x∈range N,cell h k c Z₀ d e i (i+x+1)
def occupancy (a w b u r t z N:ℕ):=
  ∑ j∈range N,roomAt a w b u r t z (j+1)
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
def fourth (y:ℚ):=(max 0 y)^4
def tail (y q:ℚ):=fourth y/(4*q)
theorem q482 (y:ℚ):0≤fourth y:=by
  unfold fourth
  positivity
theorem q986 (y:ℚ):fourth y≤y^4:=by
  unfold fourth
  rcases le_total 0 y with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,zero_pow (by decide:4≠0)]
  positivity
theorem q987 (h:y≤z):fourth y≤fourth z:=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _
theorem q494 (y:ℚ) (hq:0< q):0≤tail y q:=
  div_nonneg (q482 _) (by positivity)
theorem tail_mono (h:y≤z) (hq:0< q):tail y q≤tail z q:=
  div_le_div_of_nonneg_right (q987 h) (by positivity)
theorem midpoint (y:ℚ) (hq:0< q) :
    cube y≤tail (y+q/2) q - tail (y-q/2) q:=by
  rcases le_total y 0 with hy|hy
  · exact le_trans (by rw [cube,max_eq_left hy,zero_pow (by decide:3≠0)])
      (sub_nonneg.mpr (tail_mono (by linarith) hq))
  unfold tail
  rw [cube,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
  have hs:fourth (y+q/2)=(y+q/2)^4:=by
    rw [fourth,max_eq_right (by positivity)]
  rw [hs]
  linarith only [q986 (y-q/2),(show 0≤q^3*y by positivity)]
theorem q486 (y:ℚ) (hq:0< q) :
    cube y≤tail (y+q) q - tail y q:=by
  have hh:=(q211 (show y≤y+q/2 by linarith)).trans (midpoint _ hq)
  rwa [add_sub_cancel_right,add_assoc,add_halves] at hh
theorem telescope {F P:ℕ→ℚ} (hp: ∀ n,0≤P n)
    (h: ∀ n,F n≤P n-P (n+1)) (N:ℕ) :
    ∑ n∈range N,F n≤P 0:=by
  refine (sum_le_sum (s:=range N) (fun n _=> h n)).trans ?_
  rw [sum_range_sub']
  exact sub_le_self _ (hp _)
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
def excess (y c p:ℚ) (m x:ℕ):=
  cube (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))
def centered (y q:ℚ) (m x:ℕ):=
  (↑(m-x:ℕ):ℚ)*cube y+tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q
theorem q973 (hc:0≤c) (hq:0< c+p) (y:ℚ) (m x:ℕ) :
    excess y c p m x≤centered y (c+p) m x - centered y (c+p) m (x+1):=by
  rcases lt_or_ge x m with hx|hx
  · unfold excess centered
    rw [Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1≤m from hx),
      Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    have hh:=q211 (sub_le_self y (show 0≤c*((x:ℚ)+1) by positivity))
    linarith only [hh]
  unfold excess centered
  rw [Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m≤x+1 by omega),Nat.cast_zero,
    zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
  let z:=y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
  have h₁:y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1)≤z:=by
    unfold z
    rw [Nat.cast_sub hx]
    linarith only [mul_nonneg hc (Nat.cast_nonneg m:(0:ℚ)≤_)]
  have ht:=(q211 h₁).trans (midpoint z hq)
  convert ht using 1
  unfold z
  congr 2 <;> ring
theorem q974 (hc:0≤c) (hq:0< c+p) (y:ℚ) (m N:ℕ) :
    (∑ x∈range N,excess y c p m x)≤m*cube y+tail (y-(c+p)/2) (c+p):=by
  have hh:=telescope (P:=centered y (c+p) m)
    (fun n=> add_nonneg (mul_nonneg (Nat.cast_nonneg _) (q212 _)) (q494 _ hq))
    (q973 hc hq _ _) N
  simpa [centered,div_eq_mul_inv] using hh
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
def splitTail (y c q:ℚ) (m x:ℕ):=
  tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q
theorem q990 (hc:0< c) (hq:0< q) (y:ℚ) (m x:ℕ) :
    0≤splitTail y c q m x:=by
  have he:(((min x m):ℕ):ℚ)≤m:=Nat.cast_le.mpr (min_le_right _ _)
  exact add_nonneg (sub_nonneg.mpr (tail_mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (q494 _ hq)
theorem q991 (hc:0< c) (hq:0< c+p) (y:ℚ) (m x:ℕ) :
    excess y c p m x≤splitTail y c (c+p) m x - splitTail y c (c+p) m (x+1):=by
  rcases lt_or_ge x m with hx|hx
  · unfold excess splitTail
    have hx':x+1≤m:=hx
    rw [min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
      Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
    have hh:=q486 (y-c*((x:ℚ)+1)) hc
    rw [show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
    linarith only [hh]
  unfold excess splitTail
  rw [min_eq_right hx,min_eq_right (show m≤x+1 by omega),sub_self,zero_add,zero_add,
    show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
  have hh:=q486 (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
  exact hh.trans_eq (by congr 2 <;> ring)
theorem q992 (hc:0< c) (hq:0< c+p) (y:ℚ) (m N:ℕ) :
    (∑ x∈range N,excess y c p m x) ≤
      fourth y/(4*c)-p*fourth (y-c*m)/(4*c*(c+p)):=by
  have hh:=telescope (q990 hc hq y m) (q991 hc hq _ _) N
  apply hh.trans_eq
  simp only [splitTail,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
  field_simp
  ring
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
theorem row_eq (he:1≤e) (h k c z d:ℚ) (N i:ℕ) :
    row h k c z d N e i =
      (∑ x∈range N,excess (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2):=by
  rw [row,sum_div]
  refine sum_congr rfl fun x _=> ?_
  unfold cell scaled debt excess
  rw [show i+x+1-i*e=x+1-i*(e-1) by
    have h₀:i*e=i*(e-1)+i:=by rw [←mul_add_one,Nat.sub_add_cancel he]
    omega]
  push_cast
  congr 2
  ring
theorem q487 (he:1≤e) (hc:0≤c) (hd:0< d) (h k z:ℚ) (N i:ℕ) :
    row h k c z d N e i ≤
      ((e:ℚ)-1)*i*cube (z-i*(k+c))/(6*720*h^2) +
      fourth (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)):=by
  have he':(1:ℚ)≤e:=by exact_mod_cast he
  have hq:0< c+e*d:=by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (q974 hc hq _ _ _) (by positivity)).trans ?_
  have h₁:=mul_le_mul_of_nonneg_right he' hd.le
  have h₂:=tail_mono
    (show z-i*(k+c)-(c+e*d)/2≤z-(c+d)/2-i*(k+c) by linarith only [h₁]) hq
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
  by_cases hh:h=0
  · simp [hh]
  field_simp
  ring
theorem row_split (he:1≤e) (hc:0< c) (hd:0< d)
    (hh:0< h) (k z:ℚ) (N i:ℕ) :
    row h k c z d N e i ≤
      fourth (z-i*(k+c))/(24*720*h^2*c) -
      (e*d)*fourth (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)):=by
  have hq:0< c+e*d:=by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (q992 hc hq _ _ _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
    show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
  field_simp
  ring
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
def powers (z k:ℚ) (N m:ℕ):= ∑ i∈range N,(max 0 (z-i*k))^m
def gross (h z k:ℚ) (N:ℕ):=powers z k N 4/(24*720*h^2)
def premium (h z k:ℚ) (N:ℕ):=
  (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)
def basic (h z k q:ℚ) (N:ℕ):=gross h (z-q/2) k N / q
theorem q315 (h z k:ℚ) (N:ℕ):0≤gross h z k N:=
  div_nonneg (sum_nonneg fun _ _=> q482 _) (by positivity)
theorem moment (hk:0< k) (z:ℚ) (N:ℕ) :
    ∑ i∈range N,(i:ℚ)*cube (z-i*k) =
      (z*powers z k N 3-powers z k N 4)/k:=by
  unfold powers
  rw [eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _=> ?_
  unfold cube
  rcases le_total 0 (z-i*k) with h|h
  · rw [max_eq_right h];ring
  rw [max_eq_left h];ring
theorem q484 (hk:0< k) (z h:ℚ) (N:ℕ):0≤premium h z k N:=by
  have he:=(eq_div_iff hk.ne').mp (moment hk z N)
  rw [premium,←he]
  exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (q212 _))) hk.le) (by positivity)
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
theorem q993 {A B q E:ℚ} (ht:0≤t) (hb:0≤B)
    (he:0≤E) (hq:0< q)
    (h:A^2*q≤4*B*t*E):A≤E*t+B/q:=by
  have h₁:=mul_le_mul_of_nonneg_right h hq.le
  have h₂:(A*q)^2≤(E*t*q+B)^2:=by
    linarith only [h₁,sq_nonneg (E*t*q-B)]
  have h₄:A*q≤E*t*q+B:=by
    by_cases hA:A*q< 0
    · exact hA.le.trans (by positivity)
    exact (sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
  rw [←sub_le_iff_le_add',le_div_iff₀ hq]
  linarith only [h₄]
theorem q479 {A B E:ℚ}
    (hc:0≤c) (hd:0< d) (he:1≤E) (ht:0≤t) (hb:0≤B)
    (h:A≤t∨A^2*(c+d)≤4*B*t*d) :
    (E-1)*A+B*(c+d)/(c+E*d)≤B+(E-1)*E*t:=by
  have hq:0< c+E*d:=by positivity
  have h₀:A≤E*t+(B*d)/(c+E*d):=by
    rcases h with h|h
    · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
    apply q993 ht (by positivity) (by positivity) hq
    have h₁:=mul_le_mul_of_nonneg_left h (show 0≤E by positivity)
    have h₂:=mul_le_mul_of_nonneg_left (show c+E*d≤E*(c+d) by
      linarith only [mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
    linarith only [h₁,h₂]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
  field_simp
  ring
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
theorem q493 (hp:0≤p) (x:ℚ) :
    4*p^3*x - 3*p^4≤fourth x:=by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide:4≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh:0≤(x-p)^2*(x^2+2*p*x+3*p^2):=by positivity
  linarith only [hh]
theorem q978 (x:ℚ) :
    4*(max 0 x)^3*x - 3*(max 0 x)^4=fourth x:=by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring
theorem q985 (hp:1≤p) (hq:p≤q) (x:ℚ) :
    (p-1)*(fourth (x-c) - fourth (x-q*c)) ≤
      (q-1)*(fourth (x-c) - fourth (x-p*c)):=by
  have hh:=mul_le_mul_of_nonneg_left
    (q493 (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
  have hg:=mul_le_mul_of_nonneg_left
    (q493 (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
  have he:=congrArg (fun t:ℚ=> (q-1)*t) (q978 (x-p*c))
  linarith only [hh,hg,he]
theorem q988 (hp:1≤p) (hq:p≤q) (h z k c:ℚ) (N:ℕ) :
    (p-1)*(gross h z (k+c) N - gross h z (k+q*c) N) ≤
      (q-1)*(gross h z (k+c) N - gross h z (k+p*c) N):=by
  unfold gross powers
  rw [←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun j _=> ?_
  have ht:=q985 (c:=(j:ℚ)*c) hp hq (z-j*k)
  rw [show z-j*k-j*c=z-j*(k+c) by ring,
      show z-j*k-q*(j*c)=z-j*(k+q*c) by ring,
      show z-j*k-p*(j*c)=z-j*(k+p*c) by ring] at ht
  exact ht
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
theorem q483 (hc:0< c) (hd:0< d) (hp:1< p) (hq:p≤q) (ht:0≤t)
    (h₀:d*(gross h z (k+c) N-gross h z (k+p*c) N)≤t*c*(c+d)*p*(p-1)) :
    d*(gross h z (k+c) N/(c+d)-q*gross h z (k+q*c) N/(c+q*d))≤t*c*q*(q-1):=by
  have hq':1≤q:=hp.le.trans hq
  have ha:=q315 h z (k+q*c) N
  have hb:gross h z (k+q*c) N/(c+d)≤q*gross h z (k+q*c) N/(c+q*d):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
  rw [←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  have h₁:=mul_le_mul_of_nonneg_left (q988 hp.le hq h z k c N) hd.le
  have h₂:=mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
  have h₃:=mul_le_mul_of_nonneg_left hq
    (show 0≤t*c*(c+d)*(q-1)*(p-1) by
      have:=sub_nonneg.mpr hq'
      have:=sub_nonneg.mpr hp.le
      positivity)
  linarith only [h₁,h₂,h₃]
theorem q491 {A B:ℚ} (hc:0< c) (hd:0< d) (hq:1≤q)
    (h₀:d*(A/(c+d)-q*B/(c+q*d))≤t*c*q*(q-1)) :
    A/c-q*d*B/(c*(c+q*d))≤A/(c+d)+(q-1)*q*t:=by
  have hp:0< c+q*d:=by positivity
  have hg:0< c+d:=by positivity
  have he:A/c-q*d*B/(c*(c+q*d))=A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c:=by
    field_simp
    ring
  rw [he]
  exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only [h₀]))
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
variable {A κ σ:ℚ}
def meanDebt {J:Type} (S:Finset J) (w:J→ℕ) (i j:ℕ):=
  (∑ x∈S,debt j i (w x))/(S.card:ℚ)
def meanCell {J:Type} (h k c z d:ℚ) (S:Finset J) (w:J→ℕ) (i j:ℕ):=
  scaled h (z-i*k-j*c-d*meanDebt S w i j)
def meanBill {J:Type} (h k c z d:ℚ) (N:ℕ) (S:Finset J) (w:J→ℕ):=
  ∑ i∈range N,∑ j∈range 144500,meanCell h k c z d S w i (i+j+1)
def Valid (h k c z d:ℚ) (N m:ℕ) (A κ σ:ℚ):Prop:=
  ∀ {J:Type} (S:Finset J) (w:J→ℕ),S.Nonempty →
    (∀ x∈S,1≤w x∧w x≤m) →
    d*(∑ x∈S,((w x:ℚ)-1)*w x)≤S.card*κ →
    A+meanBill h k c z d N S w< σ
variable {h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂:ℚ}
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {P:ℕ→MvPolynomial Coord E→Prop} {N l:ℕ} {f κ ε σ:ℚ}
structure Supply (T:Finset J) (y:J→Coord→E) (a w N:ℕ)
    (P:ℕ→MvPolynomial Coord E→Prop) (σ:ℚ) where
  spaces:ℕ→Submodule E (MvPolynomial Coord E)
  proper: ∀ j< N,Stage T y a w (j+1) (spaces j)
  rows: ∀ j< N,spaces j≤Submodule.span E {F | P (j+1) F}
  lower:σ≤((∑ j∈range N,finrank E (spaces j):ℕ):ℚ)
namespace Supply
variable (h:Supply T y a w N P σ)
include h
end Supply
end Aster71.Layers
end
end
end
end
section
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e:ℕ} {h k c d p q y r s z a b t:ℚ}
open Census
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {v l:ℕ} {p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable (hp:0≤p₀) (hq:0≤q₀) (hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v) (he:s=p₀*s₁+q₀*s₂)
include hs in
theorem blend_const (a:ℚ):a=p₀*a+q₀*a:=by rw [←add_mul,hs,one_mul]
include hs hb he
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ} {l v:ℕ}
variable {L₀:ℕ}
structure Gate (a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
  first:33*(vRate u:ℚ)≤s
  second:40*(b:ℚ)≤s+40
  pos:0< costH b u s
  cap:costM b u s b u≤κ
  horizontal:((a+3:ℕ):ℚ)*20≤τ*s
  vertical:((w+3:ℕ):ℚ)≤τ*vRate u
  margin:117532*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
  valid:Valid (costH b u s) (costM b u s b u) (costM b u s r t)
    (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size:a≤144500
namespace Gate
variable (h:Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h
end Gate
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {s κ ε τ f σ:ℚ} {l v:ℕ}
def Licensed (a w b u r t z n:ℕ) (f σ:ℚ):Prop:=
  ∃ (B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
    b≤m∧0< L₀∧L₀≤b∧0< ε∧0≤τ∧Gauge B b u l s∧Gate a w b u r t z n m L₀ s f κ ε τ σ
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {s κ ε τ f σ:ℚ} {l:ℕ} {P:ℕ→MvPolynomial Coord E→Prop}
  [Infinite E]
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E]
  {R:MvPolynomial Coord (Polynomial k)} {p:ℕ}
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E J:Type} [Field E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {V:Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z:ℕ}
  {T S:Finset J} {y:J→Coord→E} {e:J→ℕ}
  {A C:ℚ}
variable {k:Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ:ℚ}
def brief (k:Type) [Field k] [Algebra (Polynomial k) E] (T:Finset J)
    (y:J→Coord→E) (a j:ℕ) (F:MvPolynomial Coord E):=
  F.totalDegree≤a∧WeightCap Fin.val 3284 F∧ShortEq k F∧∀ x∈T,F∈thick (y x) j
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D:Ideal (MvPolynomial Coord E)} {G:Graph E} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable {b₀ u₀:ℕ} {w₀:K→ℕ} {a₀:ℚ}
  [CharP E 2130706433]
def projectedCost (b u:ℚ) (s v:ℕ):=
  (planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
end Census
end Aster71
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
  {f:Family} {T S:Finset K} {y:K→Coord→E} {e:K→ℕ}
  {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def longSum:ℚ:=40072934503933109390020988/46253
def shortSum:ℚ:=15152102265927410076/46253
structure Setup (f:Family) (y:K→Coord→E) where
  basis:f.Basis
  rate:Rate
  rates:rate.Valid basis.d
  ι:K →+*E
  base:E
  d:Derivation ℤ E E
  jets:JetData f ι base d y f.labels 3 2130706433
  supply:Supply f.labels y 144500 63000 144500 (fun _ _=> True) longSum
structure Concrete (k:Type) [Field k] [Algebra (Polynomial k) E]
    (f:Family) (y:K→Coord→E) extends Setup f y where
  base_eq:base=algebraMap (Polynomial k) E Polynomial.X
  properties:PhysicalBase k d ι 2130706433
  supply':Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum
structure Incidence (f:Family) (y:K→Coord→E)
    (H:MvPolynomial Coord E) (b u:ℕ) (S:Finset K):Prop extends TypeCap H b u where
  inside:S⊆f.labels
  nonempty:S.Nonempty
  vanishes: ∀ z∈S,eval (y z) H=0
structure Full (f:Family) (y:K→Coord→E)
    (H:MvPolynomial Coord E) (b u:ℕ) (S:Finset K):Prop
    extends Incidence f y H b u S where
  active:3∈H.vars
  small:b≤251
namespace Full
variable (h:Full f y H b u T)
include h
end Full
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
  {f:Family} {T S:Finset K} {y:K→Coord→E} {e:K→ℕ}
  {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def slice (b u a w:ℕ):ℚ:=
  (117532^2/720)*costM b u (originRate b u) a w
def discard (b u:ℕ):ℚ:=slice b u b u
namespace Full
variable (h:Full f y H b u T)
include h
end Full
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
  {f:Family} {T S:Finset K} {y:K→Coord→E} {e:K→ℕ}
  {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def Plain (b u r t z n:ℕ):=
  Licensed 144500 63000 b u r t z n (117532^2) longSum
def tierFee (u:ℕ):ℕ:=
  if 15≤u∧u≤98 then max (Trace.price (vRate u)) 6102549800 else 7695000000
def Afford (b u r t z n:ℕ):=
  Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ)< shortSum ∧
      Licensed 144500 63000 b u r t z n (if b≤229 then tierFee u else 7695000000) longSum)
namespace Full
variable (h:Full f y H b u T)
include h
end Full
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D:MvPolynomial Coord E}
  {F G P Q:MvPolynomial Coord L} {x:Coord→E}
  {a:Coord →₀ ℕ} {b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
end Aster71.Factors
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D:MvPolynomial Coord E}
  {F G P Q:MvPolynomial Coord L} {x:Coord→E}
  {a:Coord →₀ ℕ} {b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Koala73.Protocol Layers
variable {f:Family} {y:K→Coord→E} {T:Finset K}
  {ι:K →+*E} {w:E} {d:Derivation ℤ E E}
def extended (L:Type) [Field L] [Algebra E L] (y:K→Coord→E):=
  fun z=> extPoint L (y z)
variable (L) in
theorem extend_jets (h:JetData f ι w d y T 3 n) :
    ∃ D:Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
      (algebraMap E L w) D (extended L y) T 3 n:=by
  have:=Algebra.FormallyEtale.of_isSeparable E L
  obtain ⟨D,hD⟩:=Koala73.Polar.prolong L d
  let j:=algebraMap E L
  refine ⟨D,fun c=> ?_,?_,fun i hi=> ?_,fun a=> ?_,h.inside,?_,fun z hz=> ?_,
    fun z hz i hi=> ?_⟩
  · rw [RingHom.comp_apply,hD,h.constant,map_zero]
  · rw [hD,h.unit,map_one]
  · simpa only [map_add,map_natCast,map_one] using
      ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
  · simpa only [nodeAt,RingHom.comp_apply,map_sub] using
      ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
  · intro x hx z hz he
    exact h.values hx hz (j.injective he)
  · change algebraMap E L (y z 0)=_
    rw [h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
      Polynomial.map_map]
  change D (algebraMap E L (y z i))=algebraMap E L (y z _)
  rw [hD,h.aligned z hz i hi]
end Aster71.Factors
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {H D:MvPolynomial Coord E}
  {F G P Q:MvPolynomial Coord L} {x:Coord→E}
  {a:Coord →₀ ℕ} {b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Koala73.Protocol Layers Module
variable {f:Family} {y:K→Coord→E} {T:Finset K}
  {V:Submodule E (MvPolynomial Coord E)} {j w:ℕ}
end Aster71.Factors
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L]
  {H D:MvPolynomial Coord E}
  {F G P Q:MvPolynomial Coord L} {x:Coord→E}
  {a:Coord →₀ ℕ} {b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Extension Layers Koala73.Protocol
variable {c:L} {ℓ:L →ₗ[E] E}
  {I:Ideal (MvPolynomial Coord E)} {r t z w j:ℕ}
  {y:K→Coord→E} {T:Finset K}
end Aster71.Factors
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {E L:Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D:MvPolynomial Coord E}
  {F G P Q:MvPolynomial Coord L} {x:Coord→E}
  {a:Coord →₀ ℕ} {b u n m:ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L
open Layers Koala73.Protocol
variable [Infinite E] [Infinite L] [IsSepClosed L] [CharP L 2130706433] [CharP E 2130706433]
  {f:Family} {y:K→Coord→E} {T:Finset K}
end Aster71.Factors
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
  {f:Family} {T S:Finset K} {y:K→Coord→E} {e:K→ℕ}
  {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
structure Trial where
  c:ℕ
  r:ℕ
  t:ℕ
  z:ℕ
  limits:List ℕ
deriving DecidableEq
namespace Trial
variable {W:Trial}
def price (W:Trial) (u:ℕ):=W.c*u*1000000000000
def limit (W:Trial) (u:ℕ):=W.limits[u-3]?.getD 0
def width (W:Trial):=251-W.r
def Conditions (W:Trial) (b u:ℕ):=
  3≤u∧u≤3*b∧b+W.r≤251∧u+W.t≤109
structure Checked (W:Trial):Prop where
  rate:0< W.c
  project: ∀ u:ℕ,0< u→u+W.t≤109 →
    2*u-1< 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))< W.price u
  localPrice: ∀ b u,W.Conditions b u→W.limit u< b →
    Afford b u W.r W.t W.z (W.price u)
  foreign: ∀ b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109 →
    discard b u< W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
end Trial
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D:MvPolynomial Coord E} {x:Coord→E}
  {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
  {f:Family} {T S:Finset K} {y:K→Coord→E} {e:K→ℕ}
  {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace Trial.Checked
variable {W:Trial}
  {L:Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
end Trial.Checked
end Aster71.Layers
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
  {R S H F G Q:MvPolynomial Coord (Polynomial k)}
  {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem base_inj:Function.Injective toE:=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne (h:H≠0):toE H≠0:=(map_ne_zero_iff _ base_inj).mpr h
theorem base_support (H:MvPolynomial Coord (Polynomial k)) :
    (toE H).support=H.support:=support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree (H:MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree=H.totalDegree:=by rw [totalDegree,totalDegree,base_support]
def index (H:MvPolynomial Coord (Polynomial k)):=weightedTotalDegree Fin.val H
theorem base_index (H:MvPolynomial Coord (Polynomial k)) :
    idx (toE H)=index H:=by
  unfold idx index weightedTotalDegree
  rw [base_support]
end Aster71.Raw
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
  {R S H F G Q:MvPolynomial Coord (Polynomial k)}
  {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def flip:MvPolynomial Coord (Polynomial k) →+*Polynomial (MvPolynomial Coord k):=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i=> Polynomial.C (MvPolynomial.X i))
theorem flip_C (p:Polynomial k) :
    flip (MvPolynomial.C p)=Polynomial.map MvPolynomial.C p:=
  eval₂Hom_C ..
theorem flip_X (i:Coord) :
    flip (MvPolynomial.X i:MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i):=
  by rw [flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff (F:MvPolynomial Coord (Polynomial k)) (n:ℕ) (a:Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a=(F.coeff a).coeff n:=by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]
def wide:MvPolynomial Coord (Polynomial k) →+*MvPolynomial (Option Coord) k:=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip
theorem wide_coeff (F:MvPolynomial Coord (Polynomial k)) (n:ℕ) (a:Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n)=(F.coeff a).coeff n:=by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a=_
  rw [AlgEquiv.apply_symm_apply]
theorem wide_ne (h:F≠0):wide F≠0:=by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp
def weight (d:ℕ) (i:Option Coord):=i.elim 1 (fun _=> d)
theorem weight_eq (d n:ℕ) (a:Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n)=n+d*a.degree:=by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _=> Nat.mul_comm ..))
end Aster71.Raw
end
end
end
end
