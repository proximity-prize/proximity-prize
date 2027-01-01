import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.EntryPocket
set_option autoImplicit false
section
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {f h M g l τ X₀ S₀ Y₀ ε κ : ℚ}

theorem coupled_cube_error (hl : 0 < l) (hf : 0 < f)
    (hτ : 0 ≤ τ) (hy : 0 ≤ Y₀)
    (hs : S₀ ≤ (f/720)*M)
    (hε : 354069*Y₀*τ*M ≤ ε^2*f) :
    2*(354069/l*(τ/l))*(Y₀*l^2/(2*720))*S₀ ≤ ((f/720)*ε)^2 := by
  calc
    _ ≤ 2*(354069/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = f/720^2 * (354069*Y₀*τ*M) := by field_simp <;> ring
    _ ≤ f/720^2 * (ε^2*f) := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by ring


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
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l : ℕ} {f τ Y₀ ε κ : ℚ}

structure CoupledTested (B : Box Coord) (H : MvPolynomial Coord E) (b u l : ℕ)
    (T : Finset J) (y : J → Coord → E) (e : J → ℕ) (f κ : ℚ) : Prop where
  model : Model B H b u
  chart : Accessible (Ideal.span {H})
  sep : pderiv 3 H ≠ 0
  scale : 0 < l
  price : 0 < f
  scene : B.Scene H T y e (f/(l:ℚ)^2) (354069/(l:ℚ))
  orders : ∀ x ∈ T,Exact (y x) H (e x)
  positive : ∀ x ∈ T,0 < e x
  top : charge B l b u b u ≤ κ

structure CoupledMargin (B : Box Coord) (b u l a w : ℕ) (N : ℕ) (f κ ε : ℚ) : Prop where
  pos : 0 < ε
  window : ∃ τ : ℚ,0 ≤ τ ∧ ((a+3:ℕ):ℚ) ≤ (τ/l)*B.a ∧ ((w+3:ℕ):ℚ) ≤ (τ/l)*B.b ∧
    354069*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6) ≤ ε^2*f

namespace CoupledTested
variable (h : CoupledTested B H b u l T y e f κ)
include h

theorem singular : ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ) ≤ (f/720)*κ := by
  have hf := B.mem_frame.mp h.model.frame
  have hf' : pderiv 3 H ∈ B.frame E b u := B.mem_frame.mpr
    ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
  have hh := h.scene.proper (v:=fun x => e x-1) (partial_out h.sep) hf' (h.model.cost b u)
    (fun x hx => Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
  rw [renormalize h.scale] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ T.card+(f/720)*κ/2 := by
  linarith only [Box.sum_extra e T,h.singular]

theorem total_min : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ (f/720) *
    min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6) := by
  have hf := h.price
  have one : f/720*(720/f) = 1 := by field_simp
  have hi (n : ℕ) : 6*n ≤ (n-1)*n + 12 := by
    by_cases he : n ≤ 3
    · interval_cases n <;> decide
    have hn : (n-1)*n+n = n*n := by
      rw [← Nat.succ_mul,show Nat.succ (n-1) = n by omega]
    nlinarith
  have hn := Finset.sum_le_sum (s:=T) (fun x _ => hi (e x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
  have hr : 6*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ)+T.card*12 := by exact_mod_cast hn
  rw [mul_min_of_nonneg _ _ (show 0 ≤ f/720 by positivity)]
  refine le_min ?_ ?_
  · rw [mul_add,←mul_assoc,one,one_mul]
    linarith only [h.total]
  rw [mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
  linarith only [hr,h.singular]

theorem error (hm : CoupledMargin B b u l a w T.card f κ ε) :
    ∃ L : ℚ, 0 ≤ L ∧ ((a+3:ℕ):ℚ) ≤ L*B.a ∧ ((w+3:ℕ):ℚ) ≤ L*B.b ∧
      2*(354069/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((f/720)*ε)^2 := by
  obtain ⟨τ,hτ,h₁,h₂,hε⟩ := hm.window
  exact ⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
    coupled_cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
      (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end CoupledTested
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
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}

namespace CoupledTested
variable (h : CoupledTested B H b u l S y e f κ)
include h

theorem bound [Infinite E] (hm : CoupledMargin B b u l a w S.card f κ ε)
    (ha : a₀ ≤ a) (hw : w₀ ≤ w) (hV : V ≤ flat.frame E a₀ w₀)
    (hv : ∀ F ∈ V,∀ x ∈ S,F ∈ thick (y x) (v x)) :
    6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
      cube (charge B l b u (a₀+3) (w₀+3)+ε -
        (720/f)*((∑ x ∈ S,v x*e x:ℕ):ℚ)) := by
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := h.error hm
  have ha' := Nat.add_le_add_right ha 3
  have hw' := Nat.add_le_add_right hw 3
  rw [←cap_eq h.model.room.toStandard] at hV
  have he := h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
    (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
    hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
    (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
    (v:=v) (fun F hF x hx => Ideal.mem_sup_right (hv F hF x hx))
  rw [h.model.leading,renormalize h.scale] at he
  exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound [Infinite E] (hm : CoupledMargin B b u l a w S.card f κ ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0) (i : ℕ) :
    6*720*(strength B l b u)^2*partAt H D V j z i ≤
      cube (charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t -
        i*charge B l b u b u - j*charge B l b u r t -
        (720/f)*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
  have hH : TypeCap H b u := by
    have h₁ := h.model.degree
    have h₂ := h.model.index
    rw [h.model.room.first,one_weight] at h₁
    rw [h.model.room.second] at h₂
    exact ⟨h.model.prime,h₁,h₂⟩
  have hh := envelope hV.cap hp hH j i
  by_cases h₀ : residual D H V j z i = ⊥
  · rw [partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
    exact cube_pos _
  have h₁ := h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
    (v:=fun x => j-i*e x) (fun F hF x hx => hV.residual_contact hS hd h.orders hF _ hx)
  refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
  obtain ⟨ha,hw⟩ := hh.fit h₀
  linarith only [charge_balance h.model.room l ha hw]

end CoupledTested
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {g h d k c p Z₀ : ℚ} {l : ℕ} {f κ ε : ℚ}

theorem CoupledTested.budget (h : CoupledTested B H b u l S y e f κ) :
    density f S.card * (∑ x ∈ S,((e x:ℚ)-1)*e x) ≤ S.card*κ := by
  have he : (∑ x ∈ S,((e x:ℚ)-1)*e x) = ((∑ x ∈ S,(e x-1)*e x:ℕ):ℚ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
  rw [he,density]
  have hf := h.price
  refine (mul_le_mul_of_nonneg_left h.singular (by positivity : 0 ≤ (720/f)*(S.card:ℚ))).trans ?_
  exact le_of_eq (by field_simp)

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {P : ℕ → MvPolynomial Coord E → Prop} {N l : ℕ} {f κ ε σ : ℚ}

namespace Supply
variable (h : Supply T y a w N P σ)
include h

theorem coupled_layer [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b)
    (hd : CoupledTested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : CoupledMargin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) (hj : j < N) :
    finrank E (h.spaces j) ≤
      roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (min (j+1) (depthBound a r z L)),
        meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) S e i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS₀)
  have hdens : density f S.card * meanDebt S e i (j+1) =
      (720/f)*((∑ x ∈ S,((j+1)-i*e x)*e x:ℕ):ℚ) := by
    unfold density meanDebt debt
    rw [←Nat.cast_sum]
    field_simp
  unfold meanCell scaled center
  rw [hdens,le_div_iff₀ (by positivity),mul_comm]
  exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem coupled_account [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b) (hn : N ≤ 144500)
    (hd : CoupledTested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : CoupledMargin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) :
    σ ≤ occupancy a w b u r t z N +
      meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.coupled_layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
  rw [sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
  have h₁ := triangle_trim
    (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
      (center B l b u a w r t z ε) (density f S.card) S e)
    (fun i j => scaled_pos ..) N (depthBound a r z L) hn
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
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def CoupledvRate (_ : ℕ) := 126
def CoupledsRate (_ _ : ℕ) := 291

def CoupledcostH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := CoupledvRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def CoupledcostM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := CoupledvRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure CoupledGauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (CoupledsRate b u) (CoupledvRate u)
  scale : l ≤ 49584
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*CoupledvRate u
  low : 3 ≤ u
  high : b ≤ 303

namespace CoupledGauge
variable (h : CoupledGauge B b u l s)
include h

theorem volume_eq : strength B l b u = CoupledcostH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume CoupledcostH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = CoupledcostM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed CoupledcostM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end CoupledGauge

theorem Coupledgauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 303)
    (hv : 33*(CoupledvRate u:ℚ) ≤ s) (hs : 5820 ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 303) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, CoupledGauge B b u l s := by
  have h₁ : 33*(l*CoupledvRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*CoupledvRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 5820*l ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 5820*(l:ℚ) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < CoupledvRate u := by unfold CoupledvRate;omega
  have hp : 0 < l*CoupledvRate u := by positivity
  have hm : 120*l*CoupledvRate u < 6*j := by rw [mul_assoc];omega
  have hn : 6*(20*l*CoupledvRate u) = 120*l*CoupledvRate u := by ring
  have hd : 6*(20*l*CoupledvRate u) ≤ 6*j := hn.le.trans hm.le
  have hq : 120*l*CoupledsRate b u ≤ 6*j := by
    unfold CoupledsRate
    omega
  have h₀ := standard (show 0 < 20*l*CoupledvRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,120*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold CoupledsRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((6*j:ℕ):ℚ)*20 = ((120*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]
variable {v : ℕ} {p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

include hs hb he


theorem CoupledcostH_blend (u : ℕ) :
    CoupledcostH b u s = p₀*CoupledcostH l u s₁+q₀*CoupledcostH v u s₂ := by
  unfold CoupledcostH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(CoupledvRate u:ℚ)^3*hs.symm

theorem CoupledcostM_blend (u a w : ℕ) :
    CoupledcostM b u s a w = p₀*CoupledcostM l u s₁ a w+q₀*CoupledcostM v u s₂ a w := by
  unfold CoupledcostM
  rw [hb,he]
  linear_combination 20*(CoupledvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Coupledself_blend (u : ℕ) :
    CoupledcostM b u s b u = p₀*CoupledcostM l u s₁ l u+q₀*CoupledcostM v u s₂ v u := by
  unfold CoupledcostM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(CoupledvRate u:ℚ)^2*hs.symm

theorem Coupledcenter_blend (u a w r t z : ℕ) (ε : ℚ) :
    CoupledcostM b u s (a+3) (w+3) + ε + z*CoupledcostM b u s r t =
      p₀*(CoupledcostM l u s₁ (a+3) (w+3) + ε + z*CoupledcostM l u s₁ r t)+
      q₀*(CoupledcostM v u s₂ (a+3) (w+3) + ε + z*CoupledcostM v u s₂ r t) := by
  rw [CoupledcostM_blend hs hb he,CoupledcostM_blend hs hb he]
  linear_combination ε*hs.symm

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure CoupledGate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(CoupledvRate u:ℚ) ≤ s
  second : 5820 ≤ s
  pos : 0 < CoupledcostH b u s
  cap : CoupledcostM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*CoupledvRate u
  margin : 354069*CoupledcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (CoupledcostH b u s) (CoupledcostM b u s b u) (CoupledcostM b u s r t)
    (CoupledcostM b u s (a+3) (w+3) + ε + z*CoupledcostM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace CoupledGate

theorem blend (h₁ : CoupledGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : CoupledGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    CoupledGate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := CoupledcostH_blend hs hb he u
  have hk := Coupledself_blend hs hb he u
  have hm := CoupledcostM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (CoupledcostM_blend hs hb he ..) (Coupledcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [he];ring
  rw [hm];ring

variable (h : CoupledGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 303)
    (hl : 1 ≤ l) (hl' : l ≤ 303) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, CoupledGauge B b u l s := by
  exact Coupledgauge hu hb h.first h.second hl hl' he

theorem fit (hg : CoupledGauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    CoupledMargin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end CoupledGate

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

theorem coupled_bracket {s₁ s₂ : ℕ} (hl : l ≤ b) (hv : b ≤ v) (hc : v ≤ 303) :
    ∃ (p q : ℚ) (i j : ℕ),0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ (b:ℚ)=p*l+q*v ∧
      1 ≤ i ∧ i ≤ 303 ∧ i*(p*s₁+q*s₂) = (j:ℚ) := by
  rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
  · have h₀ : (0:ℚ) < (v:ℚ)-l := sub_pos.mpr (by exact_mod_cast ht)
    have h₁ : (l:ℚ) ≤ b := by exact_mod_cast hl
    have h₂ : (b:ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
      div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
      ?_,?_,by omega,by omega,?_⟩
    · field_simp
      ring
    · field_simp
      ring
    rw [Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
      Nat.cast_sub hl]
    field_simp
  have he : b=l := by omega
  exact ⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp [he],
    by decide,by decide,by simp⟩


def CoupledLicensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ CoupledGauge B b u l s ∧ CoupledGate a w b u r t z n m L₀ s f κ ε τ σ
theorem CoupledLicensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : CoupledGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : CoupledGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 303) (hl : l ≤ b) (hv : b ≤ v) :
    CoupledLicensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := coupled_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := CoupledGate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end Aster71.Layers
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem CoupledGate.deny {L₀ : ℕ} (h : CoupledGate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : CoupledGauge B b u l s)
    (ht : CoupledTested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem CoupledLicensed.deny (h : CoupledLicensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ} {s : ℚ}, CoupledGauge B b u l s →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (354069/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : CoupledTested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc hg e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Layers
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset
variable{J:Type}{S:Finset J}{w:J→ℕ}
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
set_option maxHeartbeats 3000000
/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem kink_sum(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
  (ha:0≤a)(M N:ℕ)
  (hl:∀j,F j≤cube (y-(j+1:ℕ)*d))
  (hr:∀j,F (M+j)≤cube (y-M*d-(j+1:ℕ)*((1+a)*d))):
  ∑j∈range N,F j≤tail y d-a/(1+a)*tail (y-M*d) d:=by
 have hq:0<(1+a)*d:=by positivity
 have head (j:ℕ):
   F j≤tail (y-j*d) d-tail (y-(j+1:ℕ)*d) d:=by
  have hs:=right_end (y-(j+1:ℕ)*d) hd
  rw[show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
  exact(hl j).trans hs
 have ht:=sum_le_sum (s:=range M) (fun j _=>head j)
 rw[sum_range_sub' (fun j:ℕ=>tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
 have last (j:ℕ):
   F (M+j)≤tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
    tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d):=by
  have hs:=right_end (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
  rw[show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
  exact(hr j).trans hs
 have hlast:=telescope (F:=fun j=>F (M+j))
  (P:=fun j=>tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _=>tail_pos _ hq) last N
 rw[Nat.cast_zero,zero_mul,sub_zero] at hlast
 have hm:range N⊆range (M+N):=range_mono (by omega)
 refine(sum_le_sum_of_subset_of_nonneg hm (fun j _ _=>hf j)).trans ?_
 rw[sum_range_add]
 refine(add_le_add ht hlast).trans_eq ?_
 unfold tail
 field_simp
<;>ring
def meanExtra(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)
theorem mean_bounds(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤ meanExtra S w∧6*d*meanExtra S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold meanExtra
 constructor
 · apply div_nonneg _ hn.le
   exact sum_nonneg (fun x hx=>sub_nonneg.mpr (by exact_mod_cast (hw x hx).1))
 have he (e:ℕ):6*((e:ℚ)-1)≤6+((e:ℚ)-1)*e:=by
  by_cases hl:e≤3
  · interval_cases e<;>norm_num
  have hu:(4:ℚ)≤e:=by exact_mod_cast (show 4≤e by omega)
  nlinarith
 have hi:=sum_le_sum (s:=S) fun x _=>he (w x)
 rw[←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hi
 rw[←mul_div_assoc,div_le_iff₀ hn]
 linarith only[mul_le_mul_of_nonneg_left hi hd.le,hb]
theorem mean_first(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*meanExtra S w≤ meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J) (hx:x∈S):(j:ℚ)-i*((w x:ℚ)-1)≤debt (i+j) i (w x):=by
  have hz:i+j≤(i+j-i*w x)*w x+i*w x:=by
   have hi:=Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
   rw[Nat.mul_one] at hi
   omega
  have hz':(i:ℚ)+j≤debt (i+j) i (w x)+i*w x:=by unfold debt;exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) hp
 rw[sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt meanExtra
 field_simp
 linarith only[he]
theorem mean_second(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+meanExtra S w)*d*j-i*κ≤d*meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J):(j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x)≤debt (i+j) i (w x):=by
  have hz:=Nat.mul_le_mul_right (w x) (show i+j≤(i+j-i*w x)+i*w x by omega)
  have hz':((i:ℚ)+j)*w x≤debt (i+j) i (w x)+i*w x*w x:=by
   unfold debt
   rw[Nat.add_mul (i+j-i*w x)] at hz
   exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) fun x _=>hp x
 rw[sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt meanExtra
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]
end
section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}
set_option maxHeartbeats 3000000
theorem np6I(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*meanExtra S w≤k+c)(ha':a≤ meanExtra S w)
  (ht:a=0∨U+κ≤k+c+M*a*d)(hv:U+M*(d+c)≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
   tail (z-i*U) (d+c)-a*d/(d+c+a*d)*tail (z-i*W) (d+c):=by
 have hq:0<d+c:=by positivity
 have hx:0≤a*d/(d+c):=by positivity
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)≤z-i*U-(j+1:ℕ)*(d+c):=by
  rw[Nat.add_assoc]
  have hh:=mul_le_mul_of_nonneg_left (mean_first hs hw i (j+1)) hd.le
  push_cast at hh ⊢
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),hh]
 have h₁ (j:ℕ):
   cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
    cube (z-i*U-(M*i:ℕ)*(d+c)-(j+1:ℕ)*((1+a*d/(d+c))*(d+c))):=by
  apply cube_mono
  rw[show(1+a*d/(d+c))*(d+c)=d+c+a*d by field_simp]
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=mean_second hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  push_cast at h' h₂ ⊢
  linarith only[h',h₂,h₃]
 refine(kink_sum _ (fun _=>cube_pos _) (z-i*U) hq hx (M*i) R
  (fun j=>cube_mono (h₀ j)) h₁).trans ?_
 have e:a*d/(d+c)/(1+a*d/(d+c))=a*d/(d+c+a*d):=by
  have pos:0<1+a*d/(d+c):=by positivity
  field_simp
 <;>ring
 rw[e]
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hq) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]
theorem np6G(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*meanExtra S w≤k+c)(ha':a≤ meanExtra S w)
  (ht:a=0∨U+κ≤k+c+M*a*d)(hv:U+M*(d+c)≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  meanBill h k c z d N S w≤(gross h z U N-a*d/(d+c+a*d)*gross h z W N)/(d+c):=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>np6I hs hw hd hc ha hb hu ha' ht hv z i 144500)
 unfold meanBill meanCell scaled
 simp only[←sum_div]
 refine(div_le_div_of_nonneg_right hh (by positivity:(0:ℚ)≤6*720*h^2)).trans_eq ?_
 unfold tail fourth
 rw[sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
 generalize d+c=q
 ring
end
end Aster71.Layers
end
-- PrimeWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Tests
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Layers Finset
set_option maxHeartbeats 4000000
structure ShiftBand18 where
 hi:ℕ
 cut:ℕ
 before:ℕ
 far:ℕ
variable{h k c z d f κ n m A L p:ℕ}{B:ShiftBand18}{σ:ℚ}
def ShiftBand18.test(B:ShiftBand18)(L A h k c z d f κ n p:ℕ):=
 0<B.before∧0<B.far ∧
 B.before*f*1000+d*B.hi≤(k+c)*f*1000 ∧
 (p=0∨(B.before+κ)*f*1000≤(k+c)*f*1000+B.cut*p*d) ∧
 B.before*f+B.cut*(d+c*f)≤B.far*f ∧
 A*normI h*(d+c*f)*(1000*(d+c*f)+p*d)+(1000*(d+c*f)+p*d)*powerI z B.before n 4*f <
  L*normI h*(d+c*f)*(1000*(d+c*f)+p*d)+p*d*powerI z B.far n 4*f
instance shiftDecision18:Decidable (B.test L A h k c z d f κ n p):=by
 unfold ShiftBand18.test
 infer_instance
theorem ShiftBand18.sound(ht:B.test L A h k c z d f κ n p)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤ meanExtra S w)(hr:meanExtra S w≤(B.hi:ℚ)/1000):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*meanExtra S w≤k+c:=by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
  have hi:(B.before:ℚ)*f*1000+d*B.hi≤((k:ℚ)+c)*f*1000:=by exact_mod_cast h₁
  field_simp
  linarith only[hi]
 have h₂':(p:ℚ)/1000=0∨(B.before:ℚ)+κ≤(k:ℚ)+c+B.cut*((p:ℚ)/1000)*((d:ℚ)/f):=by
  rcases h₂ with eq|ineq
  · left;simp[eq]
  right
  have hi:((B.before:ℚ)+κ)*f*1000≤((k:ℚ)+c)*f*1000+B.cut*(p:ℚ)*d:=by exact_mod_cast ineq
  field_simp
  linarith only[hi]
 have h₃':(B.before:ℚ)+B.cut*((d:ℚ)/f+c)≤B.far:=by
  have hi:(B.before:ℚ)*f+B.cut*((d:ℚ)+c*f)≤B.far*(f:ℚ):=by exact_mod_cast h₃
  field_simp
  linarith only[hi]
 have he:=np6G hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
  hb h₁' hl h₂' h₃' z n h
 refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
 rw[gross_score hu,gross_score hv]
 have h₄':(A:ℚ)*normI h*(d+c*f)*(1000*(d+c*f)+p*d)+(1000*((d:ℚ)+c*f)+p*d)*powerI z B.before n 4*f <
   (L:ℚ)*normI h*(d+c*f)*(1000*(d+c*f)+p*d)+(p:ℚ)*d*powerI z B.far n 4*f:=by exact_mod_cast h₄
 have hn:(0:ℚ)<normI h:=by unfold normI;positivity
 have hdq:((d:ℚ)/f+c)=(d+c*f)/f:=by field_simp
 rw[hdq]
 have hq:0<(d:ℚ)+c*f:=by positivity
 have ha:0<1000*((d:ℚ)+c*f)+p*d:=by positivity
 have heq:(p:ℚ)/1000*((d:ℚ)/f)/(((d:ℚ)+c*f)/f+(p:ℚ)/1000*(d/f)) =
   p*d/(1000*((d:ℚ)+c*f)+p*d):=by
  field_simp
 <;>ring
 rw[heq]
 field_simp
 linarith only[h₄']
def na5D(L A h k c z d f κ n:ℕ):ℕ→ List ShiftBand18→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k c z d f κ n p) && na5D L A h k c z d f κ n B.hi bs
theorem na5D.sound{bs:List ShiftBand18}(ht:na5D L A h k c z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤ meanExtra S w)(hp:p=0∨(p:ℚ)/1000< meanExtra S w):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[na5D,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(mean_bounds hs hw (by positivity) hb).2
  have hf':(0:ℚ)<f:=by positivity
  field_simp at hr
  rcases hp with hp|hp
  · subst p
    rw[Nat.cast_zero,mul_zero] at hi
    exact False.elim ((not_le.mpr (by positivity)) hi)
  have hw':=mul_lt_mul_of_pos_left hp (show(0:ℚ)<d by positivity)
  linarith only[hr,hi,hw']
 | cons B bs ih=>
  simp only[na5D,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
  · exact ShiftBand18.sound ht.1 hh hd hf hs hw hb hl he
  exact ih ht.2 he.le (Or.inr he)
theorem na5D.valid{bs:List ShiftBand18}
  (ht:na5D L A h k c z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(mean_bounds hs hw (by positivity) hb).1
 exact lt_trans (na5D.sound ht hh hd hf hs hw hb (by simpa using hl) (Or.inl rfl)) hσ
end Aster71.Tests
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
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
variable{s:ℚ}{l:ℕ}
variable{ν L₀:ℕ}{κ ε τ f σ:ℚ}
def naE2(ν b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ν
 ((6*b-11*u)*20*v+18*u*s)*v^2
def nad6(ν b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ν
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure Measure18(ν:ℕ) (B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 pos:0<l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ν
namespace Measure18
variable(h:Measure18 ν B b u l s)
include h
theorem volume_eq:strength B l b u=naE2 ν b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume naE2
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=nad6 ν b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed nad6
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end Measure18
structure RateGate18(ν a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ν:ℚ)≤ s
 second:0<ν
 pos:0<naE2 ν b u s
 cap:nad6 ν b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ν
 margin:354069*nad6 ν b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (naE2 ν b u s) (nad6 ν b u s b u) (nad6 ν b u s r t)
  (nad6 ν b u s (a+3) (w+3)+ε+z*nad6 ν b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace RateGate18
variable(h:RateGate18 ν a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem fit(hg:Measure18 ν B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin
end RateGate18
variable{P:ℕ→MvPolynomial Coord E→ Prop} [Infinite E]
theorem RateGate18.deny{L₀:ℕ}(h:RateGate18 ν a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:Measure18 ν B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List ShiftBand18}
def netH18(v b u s:ℕ):=
 (120*b*v+18*u*s-220*u*v)*v^2
def netM18(v b u s a w:ℕ):=
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem naX1(hs:33*v≤ s)(b:ℕ):(netH18 v b u s:ℚ)=naE2 v b u s:=by
 have he:220*u*v≤120*b*v+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*v),Nat.zero_le (b*v)]
 unfold netH18 naE2
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem nag6(hs:33*v≤ s)(b a w:ℕ):
  (netM18 v b u s a w:ℚ)=nad6 v b u s a w:=by
 have he:220*u*w*v≤20*v*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*v*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*v)]
 unfold netM18 nad6
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def na5V(a w b u z:ℕ):=min z (min (a/b) (w/u))
def nae3(a w b u r t z:ℕ):=occI a w b u r t (na5V a w b u z)
theorem nal6(hb:0<b)(hu:0<u)(a w r t z:ℕ):
  nae3 a w b u r t z= occupancy a w b u r t z a:=by
 have ha:na5V a w b u z*b≤a:=
  (Nat.le_div_iff_mul_le hb).mp (le_trans (min_le_right _ _) (min_le_left _ _))
 have hw:na5V a w b u z*u≤w:=
  (Nat.le_div_iff_mul_le hu).mp (le_trans (min_le_right _ _) (min_le_right _ _))
 rw[nae3,occI_eq hb hu ha hw,occupancy,occupancy]
 apply sum_congr rfl
 intro i _
 by_cases hc:(i+1)*b≤a∧(i+1)*u≤w
 · have h₁:=(Nat.le_div_iff_mul_le hb).mpr hc.1
   have h₂:=(Nat.le_div_iff_mul_le hu).mpr hc.2
   have he:i+1-na5V a w b u z=i+1-z:=by unfold na5V;omega
   rw[roomAt,roomAt,he]
 have hzero (j:ℕ):roomAt a w b u r t j (i+1)=0:=by
  unfold roomAt debit
  rw[if_neg (by omega)]
 rw[hzero,hzero]
def nag5:=652593292134934952252
theorem na5z:(nag5:ℚ)<Contact.Entry.longSum:=by norm_num[nag5,Contact.Entry.longSum]
def nbv5(A a κ d f:ℕ):=(nag5-A-a-2)*d/(κ*f)
theorem nw7Z(hd:0<d)(hf:0<f)(ha:A+a+2≤nag5)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*nbv5 A a κ d f/((d:ℚ)/f)<Contact.Entry.longSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:nbv5 A a κ d f*(κ*f)≤(nag5-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(nbv5 A a κ d f:ℚ)*(κ*f)≤((nag5-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*nbv5 A a κ d f/((d:ℚ)/f)≤((nag5-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((nag5-A-a-2:ℕ):ℚ)=(nag5:ℚ):=by
  exact_mod_cast (show A+a+2+(nag5-A-a-2)=nag5 by omega)
 linarith only[ha',hx.2,ht',na5z]
def nbb9(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤nag5∧premiumOK b (premI h z g n) (nbv5 A b κ d f) q d
instance:Decidable (nbb9 A h k c z d f κ n):=by
 unfold nbb9;dsimp only;infer_instance
theorem nbb9.sound(hg:nbb9 A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ Contact.Entry.longSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (nw7Z hd hf ha hb κ)
def nbc0(A h k c z d f κ n l:ℕ)(bs:List ShiftBand18):=
 0<h∧0<k∧0<d∧0<f ∧
  (if bs.isEmpty then nbb9 A h k c z d f κ n
   else na5D nag5 A h k c z d f κ n 0 bs=true)
instance:Decidable (nbc0 A h k c z d f κ n l bs):=by unfold nbc0;infer_instance
theorem nbc0.sound(hv:nbc0 A h k c z d f κ n l bs):
  Valid h k c z ((d:ℚ)/f) n l A κ Contact.Entry.longSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact nbb9.sound h₅ h₁ h₂ h₃ h₄ l
  exact na5D.valid h₅ h₁ h₃ h₄ na5z l
theorem nob5{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:354069*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  354069*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:354069*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:354069*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
def receipt18(v b u r t z n m L₀ s f κ ε p q:ℕ)(bs:List ShiftBand18):=
 let k:=netM18 v b u s b u
 let c:=netM18 v b u s r t
 let y:=netM18 v b u s 144503 63003
 0<b∧0<u∧0<ε∧0<f ∧
  33*v≤ s∧0<v∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*v ∧
  354069*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  nbc0 (nae3 144500 63000 b u r t z) (netH18 v b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m bs
instance:Decidable (receipt18 v b u r t z n m L₀ s f κ ε p q bs):=by
 unfold receipt18;dsimp only;infer_instance
theorem receipt18.sound(hg:receipt18 v b u r t z n m L₀ s f κ ε p q bs):
  RateGate18 v 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) Contact.Entry.longSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←naX1 hs]
   exact_mod_cast hg'.1
 · rw[←nag6 hs]
   exact_mod_cast hk
 · rw[←nag6 hs]
   exact nob5 hg'.2.2.2.1 hq he
 rw[←naX1 hs,←nag6 hs,←nag6 hs,←nag6 hs,density_eq,
  ←nal6 hb hu]
 have hh':Valid (netH18 v b u s) (netM18 v b u s b u) (netM18 v b u s r t)
   (↑(netM18 v b u s 144503 63003+ε+z*netM18 v b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (nae3 144500 63000 b u r t z) κ Contact.Entry.longSum:=nbc0.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end Aster71.Tests
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Mix.Profile
open Aster71.Tests Aster71.Layers
/-- The long chart uses the speed s without its denominator factor of twenty. -/
def nb5h(s v f ε:ℕ):Prop:=
 receipt18 v 335 145 0 0 0 264940000000000000 335 335 (20*s) f
  (netM18 v 335 145 (20*s) 335 145) ε
  (max (144503*20*v) (63003*(20*s))) (20*s*v) []
instance (s v f ε:ℕ):Decidable (nb5h s v f ε):=by
 unfold nb5h
 infer_instance
def paid19(s v f:ℕ):Prop:= ∃ε,nb5h s v f ε
theorem paid19.sound{s v f:ℕ}(h:paid19 s v f):
  ∃κ ε τ:ℚ,0<ε∧0≤τ ∧
  RateGate18 v 144500 63000 335 145 0 0 0 264940000000000000 335 335
   (↑(20*s:ℕ)) f κ ε τ Entry.longSum:=by
 obtain⟨ε,hε⟩:=h
 unfold nb5h at hε
 refine⟨_,_,_,Nat.cast_pos.mpr hε.2.2.1, ?_,hε.sound⟩
 positivity
theorem paid19.fields{s v f:ℕ}(h:paid19 s v f):
  33*v≤20*s∧0<v∧0<f:=by
 obtain⟨ε,_,_,_,hf,hs,hv,_⟩:=h
 exact⟨hs,hv,hf⟩
end Aster71.Contact.Mix.Profile
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Mix.Profile
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Layers Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{s v f l:ℕ}{B:Box Coord}
theorem paid19.measure(h:paid19 s v f):
  ∃B:Box Coord,Measure18 v B 335 145 120 (↑(20*s:ℕ)) ∧
   Speeds B 120 s v∧B.a=120*s∧B.b=120*v:=by
 obtain⟨hs,hv,_⟩:=h.fields
 have hp:0<20*v:=by omega
 have hd:6*(20*v)≤120*s:=by omega
 have h₀:=standard hp hd
 refine⟨scalarBox _ _ hp hd,⟨⟨h₀,?_,dvd_mul_right ..⟩,by decide,?_,?_⟩,
  ⟨h₀.first,h₀.second,by decide,by omega,hv,le_rfl,?_⟩,rfl,?_⟩
 · change 6*(20*v)<120*s
   omega
 · change ((120*s:ℕ):ℚ)*20=120*↑(20*s:ℕ)
   push_cast
   ring
 · change 6*(20*v)=120*v
   omega
 · change 120*v≤6*(20*v)
   omega
 · change 6*(20*v)=120*v
   omega
variable{E J:Type} [Field E][Infinite E]{H:MvPolynomial Coord E}
 {P:ℕ→MvPolynomial Coord E→ Prop}{T T₀:Finset J}{y:J→ Coord→E}
/-- A direct count at the full price, without previously removed factors. -/
theorem paid19.count(h:paid19 s v f)
  (supply:Supply T₀ y 144500 63000 144500 P Entry.longSum)
  (hH:TypeCap H 335 145)(hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hS:T⊆T₀)(hX:∀x∈T,eval (y x) H=0)
  (hg:Measure18 v B 335 145 l (↑(20*s:ℕ)))
  (hc:∀S⊆T,S.card=264940000000000000→ ∀e:J→ℕ,
    (∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
     B.Scene H S y e ((f:ℚ)/(l:ℚ)^2) (354069/(l:ℚ))):
  T.card<264940000000000000:=by
 by_contra! hn
 obtain⟨S,hs,hsn⟩:=exists_subset_card_eq hn
 have hS':S.Nonempty:=card_pos.mp (hsn.symm ▸ (by decide:0<264940000000000000))
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x (hs hx))
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have hf:0<(f:ℚ):=Nat.cast_pos.mpr h.fields.2.2
 obtain⟨κ,ε,τ,hε,hτ,hr⟩:=h.sound
 have ht:CoupledTested B H 335 145 l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.pos,hf,
   hc S hs hsn e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans hr.cap⟩
 exact hr.deny supply (Prior.none ..) hε hτ le_rfl (by decide) le_rfl hg ht
  (hs.trans hS) hsn hS' (fun _ _=>by simp)
end Aster71.Contact.Mix.Profile
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Mix.Profile
theorem nEw1:paid19 272 117 5821000000:=
 ⟨628629114560,by decide+kernel⟩
theorem nEy0:paid19 366 185 2370000000:=
 ⟨1960000050161,by decide+kernel⟩
end Aster71.Contact.Mix.Profile
end
end
end
section
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
variable{J:Type}{S T:Finset J}{e g:J→ℕ}{n i j:ℕ}{D f κ:ℚ}
/-- The proportion of a label assigned to a factor is its local order
divided by the order of the product at that label. -/
def nai0(S:Finset J)(e g:J→ℕ):ℚ:=
 ∑x∈S,(e x:ℚ)/g x
theorem nai0.slice(he:∀x∈T,e x≤g x)(hn:n≤nai0 T e g):
  ∃S⊆T,n≤nai0 S e g∧nai0 S e g≤(n+1:ℕ):=by
 induction T using Finset.induction_on with
 | empty=>exact⟨∅,Subset.rfl,hn,by simp[nai0]<;>positivity⟩
 | @insert x T hx ih=>
  by_cases h:n≤nai0 T e g
  · obtain⟨S,hS,h₁,h₂⟩:=ih (fun z hz=>he z (mem_insert_of_mem hz)) h
    exact⟨S,hS.trans (subset_insert _ _),h₁,h₂⟩
  refine⟨_,Subset.rfl,hn,?_⟩
  have hx':(e x:ℚ)/g x≤1:=by
   by_cases hz:g x=0
   · simp[hz]
   exact(div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
    (by rw[one_mul];exact Nat.cast_le.mpr (he x (mem_insert_self _ _)))
  unfold nai0 at *
  rw[sum_insert hx,Nat.cast_add,Nat.cast_one]
  linarith only[hx',h]
abbrev nb6l(J:Type):=Σ _:J,ℕ
/-- Clearing denominators gives an ordinary finite multiset to which
the uniform, finite-sample bound applies without any limiting argument. -/
structure Replica19(S:Finset J) (e g:J→ℕ) (D:ℚ)
  (P:Finset (nb6l J)):Prop where
 pos:0<D
 mem:∀x∈P,x.1∈S
 ord:∀x∈S,0<g x
 scaled:∀p:J→ℚ,(∑x∈P,p x.1) =
  D * ∑x∈S,((e x:ℚ)/g x)*p x
theorem ncV2(hg:∀x∈S,0<g x):∃D P,Replica19 S e g D P:=by
 let D:= ∏x∈S,g x
 let c (x:J):=e x*(D/g x)
 refine⟨D,S.sigma (fun x=>range (c x)),Nat.cast_pos.mpr (prod_pos hg),
  fun x hx=>(mem_sigma.mp hx).1,hg,?_⟩
 intro p
 rw[sum_sigma,mul_sum]
 apply sum_congr rfl
 intro x hx
 have hp:(0:ℚ)<g x:=Nat.cast_pos.mpr (hg x hx)
 have hm:(g x:ℚ)*((D/g x:ℕ):ℚ)=D:=
  by exact_mod_cast (Nat.mul_div_cancel' (dvd_prod_of_mem g hx))
 change (∑_∈range (c x),p x)=_
 rw[sum_const,card_range,nsmul_eq_mul]
 dsimp[c]
 rw[Nat.cast_mul,←hm]
 field_simp
<;>ring
namespace Replica19
variable{P:Finset (nb6l J)}(h:Replica19 S e g D P)
include h
theorem size:(P.card:ℚ)=D*nai0 S e g:=by
 simpa[nai0] using h.scaled (fun _=>1)
theorem nonempty(hn:0<nai0 S e g):P.Nonempty:=
 Finset.card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp (h.size.symm ▸ mul_pos h.pos hn))
theorem orders(q:J→ℕ):
  ((∑x∈P,q x.1*g x.1:ℕ):ℚ)=D*((∑x∈S,q x*e x:ℕ):ℚ):=by
 rw[Nat.cast_sum,Nat.cast_sum]
 refine(h.scaled (fun x=>((q x*g x:ℕ):ℚ))).trans ?_
 congr 1
 apply sum_congr rfl
 intro x hx
 have hh:(0:ℚ)<g x:=Nat.cast_pos.mpr (h.ord x hx)
 push_cast
 field_simp
theorem total:((∑x∈P,g x.1:ℕ):ℚ)=D*((∑x∈S,e x:ℕ):ℚ):=by
 simpa using h.orders (fun _=>1)
theorem sumBound:
  2*((∑x∈S,e x:ℕ):ℚ)≤2*nai0 S e g+((∑x∈S,(g x-1)*e x:ℕ):ℚ) ∧
  6*((∑x∈S,e x:ℕ):ℚ)≤12*nai0 S e g+((∑x∈S,(g x-1)*e x:ℕ):ℚ):=by
 have hi (k:ℕ):6*k≤(k-1)*k+12:=by
  by_cases he:k≤3
  · interval_cases k<;>decide
  have hn:(k-1)*k+k=k*k:=by
   rw[←Nat.succ_mul,show Nat.succ (k-1)=k by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=P) (fun x _=>hi (g x.1))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈P,g x.1:ℕ):ℚ) ≤
   ((∑x∈P,(g x.1-1)*g x.1:ℕ):ℚ)+P.card*12:=by exact_mod_cast hn
 have ht:=Box.sum_extra (fun x:nb6l J=>g x.1) P
 rw[h.size,h.total,h.orders (fun x=>g x-1)] at hr ht
 constructor<;>apply le_of_mul_le_mul_left _ h.pos
 · linarith only[ht]
 · linarith only[hr]
theorem budget(hf:0<f)(hn:n≤nai0 S e g)(hk:0≤κ)
  (hs:((∑x∈S,(g x-1)*e x:ℕ):ℚ)≤(f/720)*κ):
  density f n*(∑x∈P,((g x.1:ℚ)-1)*g x.1)≤P.card*κ:=by
 have he:(∑x∈P,((g x.1:ℚ)-1)*g x.1) =
   ((∑x∈P,(g x.1-1)*g x.1:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.ord x.1 (h.mem x hx)),Nat.cast_one]
 rw[he,h.orders (fun x=>g x-1),h.size,density]
 calc
  _≤720/f*n*(D*(f/720*κ)):=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hs h.pos.le) (by positivity)
  _=D*n*κ:=by field_simp
  _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn h.pos.le) hk
theorem cost(hf:0<f)(hn:n≤nai0 S e g)
  (hS:0<nai0 S e g)(i j:ℕ):
  density f n*meanDebt P (fun x=>g x.1) i j ≤
   (720/f)*((∑x∈S,(j-i*g x)*e x:ℕ):ℚ):=by
 have hp:=h.pos
 unfold density meanDebt debt
 rw[←Nat.cast_sum,h.orders (fun x=>j-i*g x),h.size]
 rw[←mul_div_assoc,div_le_iff₀ (mul_pos hp hS)]
 refine(mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hn (by positivity:(0:ℚ)≤720/f))
  (by positivity)).trans ?_
 exact le_of_eq (by ring)
end Replica19
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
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
variable{f M g l τ X₀ S₀ Y₀ ε κ:ℚ}
theorem nos8{R:ℚ}(hr:0<R)(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:R*Y₀*τ*M≤ε^2*f):
  2*(R/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(R/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(R*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring
variable{ℓ a₀ w₀:ℕ}{R:ℚ}{k v:J→ℕ}
structure JointTested19(B:Box Coord) (H F:MvPolynomial Coord E) (b u ℓ:ℕ)
  (S:Finset J)(y:J→ Coord→E)(e k:J→ℕ)(f R:ℚ):Prop where
 model:Model B H b u
 chart:Accessible (Ideal.span {H})
 sep:pderiv 3 F∉Ideal.span {H}
 scale:0<ℓ
 price:0<f
 rate:0<R
 scene:B.Scene H S y e (f/(ℓ:ℚ)^2) (R/(ℓ:ℚ))
 orders:∀x∈S,Exact (y x) F (k x)
 positive:∀x∈S,0<k x
structure JointMargin19(B:Box Coord) (b u ℓ a w:ℕ) (N:ℕ) (f R κ ε:ℚ):Prop where
 pos:0<ε
 window:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/ℓ)*B.a∧((w+3:ℕ):ℚ)≤(τ/ℓ)*B.b ∧
  R*charge B ℓ b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace JointTested19
variable(h:JointTested19 B H F b u ℓ S y e k f R)
include h
theorem singular:((∑x∈S,(k x-1)*e x:ℕ):ℚ) ≤
  (f/720)*charge B ℓ b u F.totalDegree (idx F):=by
 have hf:F∈B.frame E F.totalDegree (idx F):=by
  rw[cap_eq h.model.room.toStandard]
  exact flat_mem.mpr ⟨le_rfl,le_rfl⟩
 obtain⟨h₁,h₂⟩:=B.mem_frame.mp hf
 have hf':pderiv 3 F∈B.frame E F.totalDegree (idx F):=B.mem_frame.mpr
  ⟨(h₁.pd 3).mono (Nat.sub_le ..),(h₂.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.scene.proper (v:=fun x=>k x-1) h.sep hf' (h.model.cost _ _)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (h.orders x hx).contact))
 rwa[renormalize h.scale] at hh
theorem total_min(hn:nai0 S e k≤n):
  ((∑x∈S,e x:ℕ):ℚ)≤(f/720) *
   min ((720/f)*n+charge B ℓ b u F.totalDegree (idx F)/2)
    (2*((720/f)*n)+charge B ℓ b u F.totalDegree (idx F)/6):=by
 have hf:=h.price
 have one:f/720*(720/f)=1:=by field_simp
 obtain⟨D,P,hP⟩:=ncV2 (e:=e) h.positive
 obtain⟨ht,hr⟩:=hP.sumBound
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[ht,h.singular,hn]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular,hn]
theorem error(hm:JointMargin19 B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:nai0 S e k≤n):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(R/ℓ*L)*(charge B ℓ b u (a+3) (w+3)*(ℓ:ℚ)^2/(2*720))*((∑x∈S,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.window
 exact⟨τ/ℓ,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  nos8 h.rate (Nat.cast_pos.mpr h.scale) h.price hτ
   (charge_nonneg h.model.room _ _ _ _ _) (h.total_min hn) hε⟩
theorem bound[Infinite E](hm:JointMargin19 B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:nai0 S e k≤n)(ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈thick (y x) (v x)):
  6*720*(strength B ℓ b u)^2*Box.imageDim (Ideal.span {H}) V ≤
   cube (charge B ℓ b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm hn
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
theorem residual_bound[Infinite E]
  (hm:JointMargin19 B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:nai0 S e k≤n)(hF:F≠0)(hV:Stage T y a w j V)
  (hS:S⊆T)(i:ℕ):
  6*720*(strength B ℓ b u)^2*Box.imageDim (Ideal.span {H}) (extract (F^i) V) ≤
   cube (charge B ℓ b u (a+3) (w+3)+ε-i*charge B ℓ b u F.totalDegree (idx F) -
    (720/f)*((∑x∈S,(j-i*k x)*e x:ℕ):ℚ)):=by
 have hh:=Envelope.of_extraction hV.cap (pow_ne_zero i hF)
  (pow_degree hF i).ge (idx_pow hF i).ge
 by_cases h₀:extract (F^i) V= ⊥
 · rw[h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm hn (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*k x) (fun G hG x hx=>
   ((h.orders x hx).pow i).divide (hV.contact _ (mem_extract.mp hG) _ (hS hx)))
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have eq:=charge_add B ℓ b u (i*F.totalDegree) (i*idx F)
  (a-i*F.totalDegree+3) (w-i*idx F+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,charge_mul] at eq
 linarith only[eq]
end JointTested19
end Aster71.Layers
end
end
section
/- The extraction and residual-envelope bounds are the ones in Arc019,
   originating in espitau's Proximity Prize submission #1015,
   a12a547da9757db47b87bd1545a094bec36fa519. Here we first project
   simultaneously on the pairwise relatively prime factors. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E]{F G H:Poly E}{I:Finset (Poly E)}
  {a w j:ℕ}{V:Submodule E (Poly E)}
private def inside(V:Submodule E (Poly E))(F:Poly E):=
 V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
private theorem inside_iff:G∈inside V F↔G∈V∧F∣G:=by
 rw[inside,Submodule.mem_inf,LinearMap.mem_ker]
 change G∈V∧Ideal.Quotient.mk _ G=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
private theorem inside_le(V:Submodule E (Poly E))(F:Poly E):inside V F≤V:=
 inf_le_left
private theorem inside_rank[FiniteDimensional E V](F:Poly E):
  Box.imageDim (Ideal.span {F}) V+finrank E (inside V F)=finrank E V:=
 filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap V
theorem nl2W[FiniteDimensional E V](h:IsRelPrime F G):
  Box.imageDim (Ideal.span {F*G}) V ≤
   Box.imageDim (Ideal.span {F}) V+Box.imageDim (Ideal.span {G}) V:=by
 letI:=Submodule.finiteDimensional_of_le (inside_le V F)
 letI:=Submodule.finiteDimensional_of_le (inside_le V G)
 letI:=Submodule.finiteDimensional_of_le (inside_le V (F*G))
 have hsup:=Submodule.finrank_mono (sup_le (inside_le V F) (inside_le V G))
 have hinf:inside V F⊓inside V G≤ inside V (F*G):=by
  intro y hX
  exact inside_iff.mpr ⟨(inside_iff.mp hX.1).1,
   h.mul_dvd (inside_iff.mp hX.1).2 (inside_iff.mp hX.2).2⟩
 have hi:=Submodule.finrank_mono hinf
 have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (inside V F) (inside V G)
 have hF:=inside_rank (V:=V) F
 have hG:=inside_rank (V:=V) G
 have hFG:=inside_rank (V:=V) (F*G)
 omega
theorem nc6A[FiniteDimensional E V](h:(↑I:Set (Poly E)).Pairwise IsRelPrime):
  Box.imageDim (Ideal.span {∏H∈I,H}) V ≤
   ∑H∈I,Box.imageDim (Ideal.span {H}) V:=by
 induction I using Finset.induction_on with
 | empty=>
  rw[prod_empty,sum_empty]
  have he:=extract_step (V:=V) (show(1:Poly E)≠0 from one_ne_zero)
  rw[extract_one] at he
  omega
 | @insert H S hx ih=>
  have hp:IsRelPrime H (∏G∈S,G):=by
   refine IsRelPrime.prod_right ?_
   intro G hG
   exact h (mem_insert_self ..) (mem_insert_of_mem hG) (by rintro rfl;exact hx hG)
  rw[prod_insert hx,sum_insert hx]
  exact(nl2W hp).trans (Nat.add_le_add_left (ih (h.mono (by
   intro G hG;exact mem_insert_of_mem hG))) _)
/-- The main factor and each individual summand are measured at the
    same extracted space. Truncation is by the degree of the product. -/
theorem nl2X(h₁:∀H∈I,H≠0)(h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)
  (hV:V≤flat.frame E a w):
  let F:= ∏H∈I,H
  let B:=F.totalDegree
  let U:=idx F
  finrank E V≤debit a w (j*B) (j*U) +
   ∑H∈I, ∑i∈range (min j (a/B+1)),
    Box.imageDim (Ideal.span {H}) (extract (F^i) V):=by
 let F:= ∏H∈I,H
 let B:=F.totalDegree
 let k:=min j (a/B+1)
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have total:=extract_sum hV hF (show(1:Poly E)≠0 from one_ne_zero)
  (fun _ _=>one_dvd _) k
 have clean (i:ℕ):(1:Poly E)*F^i=F^i:=one_mul _
 rw[clean k] at total
 simp only[clean] at total
 have rest:finrank E (extract (F^k) V)≤debit a w (j*B) (j*idx F):=by
  have env:Envelope (extract (F^k) V) a w (k*B) (k*idx F):=
   Envelope.of_extraction hV (pow_ne_zero k hF)
    (pow_degree hF k).ge (idx_pow hF k).ge
  by_cases hj:j≤a/B+1
  · have hk:k=j:=min_eq_left hj
    rw[←hk]
    exact env.rank
  have hk:k=a/B+1:=min_eq_right (by omega)
  have hb':0<B:=hb
  have hg:a<k*B:=(Nat.div_lt_iff_lt_mul hb').mp (by rw[hk];exact Nat.lt_succ_self _)
  have hr:=env.rank
  rw[debit,if_neg (fun h=>hg.not_ge h.1)] at hr
  exact hr.trans (Nat.zero_le _)
 dsimp only
 rw[←total,add_comm,sum_comm]
 refine Nat.add_le_add rest (sum_le_sum ?_)
 intro i _
 letI:=Submodule.finiteDimensional_of_le (extract_le (pow_ne_zero i hF) hV)
 exact nc6A h₂
private theorem fixed_sep_pair(hp:Prime H)(hd:pderiv 3 H≠0)
  (h:IsRelPrime H F):pderiv 3 (F*H)∉Ideal.span {H}:=by
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 intro he
 have hx:F*pderiv 3 H∈Ideal.span {H}:=by
  have hh:=(Ideal.span {H}).sub_mem he
   (Ideal.mul_mem_right (pderiv 3 F) _ (Ideal.mem_span_singleton_self H))
  rwa[add_sub_cancel_right] at hh
 have hmem:=Ideal.mem_span_singleton.mp hx
 rcases hp.dvd_or_dvd hmem with he' | he'
 · exact hp.not_unit (h.isUnit_of_dvd he')
 exact partial_out hd (Ideal.mem_span_singleton.mpr he')
theorem na2A(h₁:∀H∈I,Prime H)
  (h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (h₃:∀H∈I,pderiv 3 H≠0)(hH:H∈I):
  pderiv 3 (∏G∈I,G)∉Ideal.span {H}:=by
 let F:= ∏G∈I.erase H,G
 have hr:IsRelPrime H F:=by
  refine IsRelPrime.prod_right (s:=fun G:Poly E=>G) (t:=I.erase H) ?_
  intro G hG
  exact h₂ hH (mem_erase.mp hG).2 (mem_erase.mp hG).1.symm
 have hm:F*H= ∏G∈I,G:=prod_erase_mul I (fun G=>G) hH
 rw[←hm]
 exact fixed_sep_pair (h₁ _ hH) (h₃ _ hH) hr
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 50000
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
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
/-- All terms in the rank filtration contributed by one prime. -/
def naz7(F H:MvPolynomial Coord E)
  (s:ℕ→ Submodule E (MvPolynomial Coord E))(a N:ℕ):ℚ:=
 ∑j∈range N, ∑i∈range (min (j+1) (a/F.totalDegree+1)),
  (Box.imageDim (Ideal.span {H}) (extract (F^i) (s j)):ℚ)
theorem Supply.nbM6(h:Supply T y a w N P σ)
  (h₁:∀H∈I,H≠0)
  (h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree):
  let F:= ∏H∈I,H
  σ≤occupancy a w F.totalDegree (idx F) 0 0 0 N +
   ∑H∈I,naz7 F H h.spaces a N:=by
 dsimp only
 refine h.lower.trans ?_
 unfold occupancy naz7
 rw[sum_comm (s:=I),Nat.cast_sum,Nat.cast_sum,←sum_add_distrib]
 apply sum_le_sum
 intro j hj
 have hr:=nl2X (j:=j+1) h₁ h₂ hb (h.proper j (mem_range.mp hj)).cap
 dsimp only at hr
 have hc:=(Nat.cast_le (α:=ℚ)).mpr hr
 simpa only[roomAt,mul_zero,zero_add,Nat.cast_add,Nat.cast_sum] using hc
theorem JointTested19.payment[Infinite E](h:JointTested19 B H F b u ℓ S y e k f R)
  (hs:Supply T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hF:F≠0)(hm:JointMargin19 B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤nai0 S e k)(hhi:nai0 S e k≤(n+1:ℕ))
  (hc:∀x∈S,k x≤ m)(hh:0<strength B ℓ b u)
  (hv:Valid (strength B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   0 (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/F.totalDegree+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  naz7 F H hs.spaces a N<μ:=by
 obtain⟨D,Q,hQ⟩:=ncV2 (e:=e) h.positive
 have h₀:0<nai0 S e k:=lt_of_lt_of_le (Nat.cast_pos.mpr hpos) hlo
 have h₁:=hv Q (fun x=>k x.1) (hQ.nonempty h₀)
  (fun x hx=>⟨h.positive _ (hQ.mem x hx),hc _ (hQ.mem x hx)⟩)
  (hQ.budget h.price hlo (charge_nonneg h.model.room _ _ _ _ _) h.singular)
 rw[zero_add] at h₁
 refine lt_of_le_of_lt ?_ h₁
 unfold meanBill
 refine le_trans ?_ (triangle_trim
  (meanCell (strength B ℓ b u) (charge B ℓ b u F.totalDegree (idx F)) 0
   (charge B ℓ b u (a+3) (w+3)+ε) (density f n) Q (fun x=>k x.1))
  (fun _ _=>scaled_pos ..) N (a/F.totalDegree+1) hn)
 unfold naz7
 refine sum_le_sum fun j hj=>sum_le_sum fun i _=> ?_
 unfold meanCell scaled
 rw[mul_zero,sub_zero,le_div_iff₀ (by positivity),mul_comm]
 refine(h.residual_bound hm hhi hF (hs.proper _ (mem_range.mp hj)) hS i).trans ?_
 exact cube_mono (sub_le_sub le_rfl (hQ.cost h.price hlo h₀ i (j+1)))
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List ShiftBand18}
variable{R μ β ι:ℕ}
def na8J(μ a k d f:ℕ):=(μ-a-2)*d/(k*f)
theorem nc9J(hd:0<d)(hf:0<f)(ha:a+2≤μ)
  (hx:Step a x)(k:ℕ):
  (↑(0:ℕ):ℚ)+x+k*na8J μ a k d f/((d:ℚ)/f)<μ:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:na8J μ a k d f*(k*f)≤(μ-a-2)*d:=Nat.div_mul_le_self ..
 have he:(na8J μ a k d f:ℚ)*(k*f)≤((μ-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(k:ℚ)*na8J μ a k d f/((d:ℚ)/f)≤((μ-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(a:ℚ)+2+((μ-a-2:ℕ):ℚ)=(μ:ℚ):=by
  exact_mod_cast (show a+2+(μ-a-2)=μ by omega)
 rw[Nat.cast_zero]
 linarith only[ha',hx.2,ht']
def nbs8(μ h k z d f n:ℕ):=
 let b:=centerI h z k f d n
 b+2≤μ∧premiumOK b (premI h z k n) (na8J μ b k d f) d d
instance:Decidable (nbs8 μ h k z d f n):=by
 unfold nbs8;dsimp only;infer_instance
theorem nbs8.sound(hg:nbs8 μ h k z d f n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k 0 z ((d:ℚ)/f) n m 0 k μ:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh hk hf hd z n
 have ht:=hp.sound hf (premI_ok hh hk z n)
  (premium_pos (by positivity) z h n) hb
 have hr:0<(d:ℚ)/f:=by positivity
 have ht':=centered_bound (c:=0) (k:=(k:ℚ)) (z:=z) (N:=n)
  le_rfl hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg (na8J μ (centerI h z k f d n) k d f))
  (by simpa only[add_zero,zero_add] using ht) m
 rw[add_zero,zero_add] at ht'
 have hs:=nc9J hd hf ha hb k
 rw[Nat.cast_zero] at hs
 intro J
 exact ht'.valid hr hs
theorem na2G{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:R*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  (R:ℚ)*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:(R:ℚ)*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:(R:ℚ)*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
/-- Arithmetic certificate for a single factor (b,u) under a product of
total bidegree (β,ι). The threshold n counts effective, possibly fractional
labels. A slice with mass in [n,n+1] is retained for the geometric bound. -/
def na92(b u β ι n s v f R μ ε:ℕ):=
 let k:=netM18 v b u s β ι
 let y:=netM18 v b u s 144503 63003
 let h:=netH18 v b u s
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 0<n∧0<v∧33*v≤ s∧0<f∧0<R∧0<ε∧0<h∧0<k ∧
  R*y*p*min (6*(720*(n+1))+3*k*f) (12*(720*(n+1))+k*f)≤ε^2*f*(q*6*f) ∧
  nbs8 μ h k (y+ε) (720*n) f (144500/β+1)
instance:Decidable (na92 b u β ι n s v f R μ ε):=by
 unfold na92;dsimp only;infer_instance
theorem na92.sound{B:Box (Fin 4)}(h:na92 b u β ι n s v f R μ ε)
  (hg:Measure18 v B b u l s):
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<strength B l b u ∧
  JointMargin19 B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  Valid (strength B l b u) (charge B l b u β ι)
   0 (charge B l b u (144500+3) (63000+3)+ε) (density f n)
   (144500/β+1) β 0 (charge B l b u β ι) μ:=by
 obtain⟨hn,hv,hs,hf,hr,he,hh,hk,hm,hc⟩:=h
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤p*s:=by
  dsimp[q,p]
  exact(show 144503*20*(s*v)=144503*20*v*s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤p*v:=by
  rw[show 63003*q=63003*s*v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(p:ℚ)/q:=by positivity
 refine⟨hn,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←naX1 hs]
   exact Nat.cast_pos.mpr hh
 · refine⟨Nat.cast_pos.mpr he,(p:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((p:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   exact na2G hf hq hm
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,←naX1 hs,←nag6 hs,
  ←nag6 hs,density_eq]
 have h₀:Valid (netH18 v b u s) (netM18 v b u s β ι) 0
   (↑(netM18 v b u s 144503 63003+ε:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (144500/β+1) β 0 (netM18 v b u s β ι) μ:=
  hc.sound hh hk (Nat.mul_pos (by decide) hn) hf β
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀
end Aster71.Tests
end
end
section
/- Split unit mass among factors in proportion to their exact orders.
   Uses the exact-order calculus of Arc018, based on espitau's Proximity
   Prize submission #1015, a12a547da9757db47b87bd1545a094bec36fa519. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 310000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]{I:Finset (Poly E)}{T:Finset J}
  {y:J→ Coord→E}{e:Poly E→J→ℕ}
theorem nc6z{x:Coord→E}{u:Poly E→ℕ}
  (h:∀H∈I,Exact x H (u H)):
  Exact x (∏H∈I,H) (∑H∈I,u H):=by
 induction I using Finset.induction_on with
 | empty=>
  obtain⟨n,hn⟩:=Exact.of_ne x (show(1:Poly E)≠0 from one_ne_zero)
  have he:=hn.upper
  rw[totalDegree_one] at he
  rw[prod_empty,sum_empty,←Nat.eq_zero_of_le_zero he]
  exact hn
 | @insert H I hn ih=>
  rw[prod_insert hn,sum_insert hn]
  exact(h H (mem_insert_self ..)).mul (ih (fun G hG=>h G (mem_insert_of_mem hG)))
theorem nl2Y(hp:∀x∈T,0 < ∑H∈I,e H x):
  (∑H∈I, ∑x∈T.filter (fun x=>0<e H x),
   (e H x:ℚ)/(∑G∈I,e G x:ℕ))=(T.card:ℚ):=by
 let f:=fun H x=>(e H x:ℚ)/(∑G∈I,e G x:ℕ)
 have hs (H):(∑x∈T.filter (fun x=>0<e H x),f H x)= ∑x∈T,f H x:=by
  refine sum_subset (filter_subset _ _) ?_
  intro x hx hn
  have h0:=Nat.eq_zero_of_not_pos (fun hv=>hn (mem_filter.mpr ⟨hx,hv⟩))
  simp only[f,h0,Nat.cast_zero,zero_div]
 change (∑H∈I, ∑x∈T.filter (fun x=>0<e H x),f H x)=_
 simp_rw [hs]
 rw[sum_comm]
 calc
  _= ∑_x∈T,(1:ℚ):=by
   refine sum_congr rfl ?_
   intro x hx
   have h₀:(↑(∑H∈I,e H x:ℕ):ℚ)≠0:=Nat.cast_ne_zero.mpr (hp x hx).ne'
   unfold f
   rw[←sum_div,←Nat.cast_sum,div_self h₀]
  _=(T.card:ℚ):=by simp
theorem ncd7
  (h:∀H∈I, ∀x∈T,Exact (y x) H (e H x))
  (ha:∀x∈T,eval (y x) (∏H∈I,H)=0):
  let g:=fun x=> ∑H∈I,e H x
  let S:=fun H=>T.filter (fun x=>0<e H x)
  (∀x∈T,Exact (y x) (∏H∈I,H) (g x)∧0<g x∧g x≤(∏H∈I,H).totalDegree) ∧
  (∀H∈I, ∀x∈T,e H x≤g x) ∧
  (∑H∈I, ∑x∈S H,(e H x:ℚ)/(g x:ℚ))=(T.card:ℚ):=by
 have he (x) (hx:x∈T):=nc6z (I:=I) (u:=fun H=>e H x)
  (fun H hH=>h H hH x hx)
 have hp (x) (hx:x∈T):=(he x hx).vanishes.mp (ha x hx)
 exact⟨fun x hx=>⟨he x hx,hp x hx,(he x hx).upper⟩,
  fun H hH x _=>single_le_sum (f:=fun G=>e G x) (fun _ _=>Nat.zero_le _) hH,
  nl2Y hp⟩
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F:Poly E}{I:Finset (Poly E)}
 {β ι n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}
/-- The graph estimate for one prime, at the rates and axes of its choice.
Only labels where this prime vanishes are passed to the graph estimate. -/
def na1a(H:Poly E)(T:Finset J)(y:J→ Coord→E)(s v f R:ℕ):Prop:=
 ∃(ℓ:ℕ) (B:Box Coord),Measure18 v B H.totalDegree (idx H) ℓ s ∧
  ∀S⊆T,(∀x∈S,eval (y x) H=0) →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e ((f:ℚ)/(ℓ:ℚ)^2) ((R:ℚ)/(ℓ:ℚ))
def nbH9(H:Poly E)(T:Finset J)(y:J→ Coord→E)
  (β ι:ℕ)(m:ℚ)(μ:ℕ):Prop:=
 ∃n s v f R ε:ℕ,(n:ℚ)≤ m ∧
  na92 H.totalDegree (idx H) β ι n s v f R μ ε∧na1a H T y s v f R
theorem nai0.le_card(hk:∀x∈S,0<k x)(he:∀x∈S,e x≤k x):
  nai0 S e k≤S.card:=by
 unfold nai0
 calc
  _≤ ∑_x∈S,(1:ℚ):=sum_le_sum fun x hx=>
   (div_le_iff₀ (Nat.cast_pos.mpr (hk x hx))).mpr
    (by rw[one_mul];exact Nat.cast_le.mpr (he x hx))
  _=_:=by simp
theorem nbH9.project[Infinite E](h:nbH9 H T y F.totalDegree (idx F)
  (nai0 S e k) μ)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H hs.spaces 144500 144500<μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hi,ℓ,B,hg,hc⟩:=h
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=hi.sound hg
 obtain⟨U,hU,hlo,hhi⟩:=nai0.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (nai0.le_card (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.vanishes.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.contact)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:JointTested19 B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact ht.payment hs le_rfl ((hU.trans hS).trans hT) hF hm hpos hlo hhi
  (fun x hx=>(hk x (hU hx)).2.2) hh hv
def fits19(I:Finset (Poly E))(T:Finset J)(y:J→ Coord→E)
  (m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℕ,
  nae3 144500 63000 F.totalDegree (idx F) 0 0 0 + ∑H∈I,μ H≤nag5 ∧
  ∀H∈I,nbH9 H T y F.totalDegree (idx F) (m H) (μ H)
def hits19(T:Finset J)(y:J→ Coord→E)(H:Poly E):Finset J:=
 T.filter fun x=>eval (y x) H=0
theorem Supply.nl1Y[Infinite E]
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(h₁:∀H∈I,Prime H)(h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (hd:∀H∈I,pderiv 3 H≠0)(ha:∀H∈I,Accessible (Ideal.span {H}))
  (hb:0<(∏H∈I,H).totalDegree)(hu:0< idx (∏H∈I,H))
  (hv:∀x∈T,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,(∀H∈I,0≤ m H∧m H≤(hits19 T y H).card) →
   (∑H∈I,m H)=(T.card:ℚ)→fits19 I T y m):False:=by
 let F:= ∏H∈I,H
 have nz:∀H∈I,H≠0:=fun H hH=>(h₁ H hH).ne_zero
 have hn:F≠0:=prod_ne_zero_iff.mpr nz
 have hex (H:Poly E) (x:J):∃n,H∈I→Exact (y x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.of_ne (y x) (nz H hi)
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose e he using hex
 let k:=fun x=> ∑H∈I,e H x
 let S:=fun H=>T.filter fun x=>0<e H x
 let m:=fun H=>nai0 (S H) (e H) k
 obtain⟨hk,hle,hsum⟩:=ncd7 (e:=e) (fun H hH x _=>he H x hH) hv
 have sub (H:Poly E):S H⊆T:=filter_subset _ _
 have bounds (H) (hH:H∈I):0≤ m H∧m H≤(hits19 T y H).card:=by
  have eq:hits19 T y H=S H:=by
   exact filter_congr fun x _=>(he H x hH).vanishes
  rw[eq]
  exact⟨sum_nonneg (fun _ _=>by positivity),
   nai0.le_card (fun x hx=>(hk x (sub H hx)).2.1)
    (fun x hx=>hle H hH x (sub H hx))⟩
 obtain⟨μ,hpay,hc⟩:=pay m bounds hsum
 have hr:=hs.nbM6 nz h₂ hb
 have each (H) (hH:H∈I):naz7 F H hs.spaces 144500 144500≤μ H:=
  ((hc H hH).project hs hT (sub H) hn (h₁ H hH) (na2A h₁ h₂ hd hH) (ha H hH)
   (fun x hx=>hk x (sub H hx))
   (fun x hx=>⟨he H x hH,(mem_filter.mp hx).2,hle H hH x (sub H hx)⟩)).le
 rw[nal6 hb hu] at hpay
 have hq:=(Nat.cast_le (α:=ℚ)).mpr hpay
 rw[Nat.cast_add,Nat.cast_sum] at hq
 exact na5z.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum each)).trans hq))
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 50000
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
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
theorem ncG9(hV:V≤flat.frame E a w)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)(j:ℕ):
  let F:= ∏H∈I,H
  finrank E V≤finrank E (extract (F^j) V) +
   ∑H∈I, ∑i∈range (min j (a/F.totalDegree+1)),
    Box.imageDim (Ideal.span {H}) (extract (F^i) V):=by
 let F:= ∏H∈I,H
 let q:=min j (a/F.totalDegree+1)
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have he:=extract_sum hV hF (one_ne_zero (α:=MvPolynomial Coord E)) (fun _ _=>one_dvd _) q
 have clean (i:ℕ):(1:MvPolynomial Coord E)*F^i=F^i:=one_mul _
 rw[clean q] at he
 simp only[clean] at he
 have hr:finrank E (extract (F^q) V)≤finrank E (extract (F^j) V):=by
  by_cases hj:j≤a/F.totalDegree+1
  · rw[show q=j from min_eq_left hj]
  have ho:a<q*F.totalDegree:=(Nat.div_lt_iff_lt_mul hb).mp
   (by change a/F.totalDegree<q;rw[show q=a/F.totalDegree+1 from min_eq_right (by omega)];omega)
  have hk:=(Envelope.of_extraction hV (pow_ne_zero q hF)
   (pow_degree hF q).ge (idx_pow hF q).ge).rank
  rw[debit,if_neg (fun h=>ho.not_ge h.1)] at hk
  exact hk.trans (Nat.zero_le _)
 dsimp only
 rw[←he,add_comm,sum_comm]
 refine Nat.add_le_add hr (sum_le_sum ?_)
 intro i _
 letI:=Submodule.finiteDimensional_of_le (extract_le (pow_ne_zero i hF) hV)
 exact nc6A h₂
theorem nbD2(hV:V≤flat.frame E a w)
  (hD:D≠0)(hF:F≠0)(j i:ℕ):
  Envelope (extract (F^i) (extract (D^j) V)) a w
   (j*D.totalDegree+i*F.totalDegree) (j*idx D+i*idx F):=by
 rw[extract_mul]
 have hd:=pow_ne_zero j hD
 have hf:=pow_ne_zero i hF
 refine Envelope.of_extraction hV (mul_ne_zero hd hf) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hf,pow_degree hD,pow_degree hF]
 change _≤weightedTotalDegree Fin.val (D^j*F^i)
 rw[weight_mul _ hd hf,←idx,←idx,idx_pow hD,idx_pow hF]
theorem Supply.neY4(h:Supply T y a w N P σ)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)
  (g₁:∀H∈L,H≠0)(g₂:(↑L:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (gr:0<(∏H∈L,H).totalDegree):
  let F:= ∏H∈I,H
  let D:= ∏H∈L,H
  σ≤occupancy a w F.totalDegree (idx F) D.totalDegree (idx D) 0 N +
   (∑H∈I,naz7 F H (fun j=>extract (D^(j+1)) (h.spaces j)) a N) +
   ∑H∈L,naz7 D H h.spaces a N:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr g₁
 dsimp only
 refine h.lower.trans ?_
 unfold occupancy naz7
 rw[sum_comm (s:=I),sum_comm (s:=L),Nat.cast_sum,Nat.cast_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_le_sum
 intro j hj
 have hcap:=(h.proper j (mem_range.mp hj)).cap
 have left:=ncG9 hcap g₁ g₂ gr (j+1)
 have right:=ncG9 (extract_le (pow_ne_zero (j+1) hD) hcap) h₁ h₂ hb (j+1)
 have rest:=(nbD2 hcap hD hF (j+1) (j+1)).rank
 dsimp only at left right
 have hq:=(Nat.cast_le (α:=ℚ)).mpr
  (left.trans (Nat.add_le_add_right (right.trans (Nat.add_le_add_right rest _)) _))
 simpa only[roomAt,Nat.sub_zero,Nat.cast_add,Nat.cast_sum] using hq
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 50000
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
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
theorem JointTested19.shift[Infinite E](h:JointTested19 B H F b u ℓ S y e k f R)
  (hm:JointMargin19 B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:nai0 S e k≤n)(hF:F≠0)(hV:Stage T y a w j V)
  (hS:S⊆T)(hD:D≠0)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B ℓ b u)^2*Box.imageDim (Ideal.span {H})
   (extract (F^i) (extract (D^j) V)) ≤
   cube (charge B ℓ b u (a+3) (w+3)+ε-i*charge B ℓ b u F.totalDegree (idx F) -
    j*charge B ℓ b u D.totalDegree (idx D) -
    (720/f)*((∑x∈S,(j-i*k x)*e x:ℕ):ℚ)):=by
 have hh:=nbD2 hV.cap hD hF j i
 by_cases h₀:extract (F^i) (extract (D^j) V)= ⊥
 · rw[h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have hv (G) (hG:G∈extract (F^i) (extract (D^j) V)) (x) (hx:x∈S):
   G∈thick (y x) (j-i*k x):=by
  have ht:=((Exact.absent (hd x hx)).pow j).divide
   (hV.contact _ (mem_extract.mp (mem_extract.mp hG)) _ (hS hx))
  rw[mul_zero,Nat.sub_zero] at ht
  exact((h.orders x hx).pow i).divide ht
 have hr:=h.bound hm hn (Nat.sub_le ..) (Nat.sub_le ..) hh.frame (v:=fun x=>j-i*k x) hv
 refine hr.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have eq:=charge_add B ℓ b u (j*D.totalDegree+i*F.totalDegree) (j*idx D+i*idx F)
  (a-(j*D.totalDegree+i*F.totalDegree)+3) (w-(j*idx D+i*idx F)+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
  charge_add B ℓ b u (j*D.totalDegree),charge_mul,charge_mul] at eq
 linarith only[eq]
theorem JointTested19.prepayment[Infinite E](h:JointTested19 B H F b u ℓ S y e k f R)
  (hs:Supply T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hD:D≠0)(hd:∀x∈S,eval (y x) D≠0)
  (hF:F≠0)(hm:JointMargin19 B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤nai0 S e k)(hhi:nai0 S e k≤(n+1:ℕ))
  (hp:0<F.totalDegree)(hc:∀x∈S,k x≤ m)(hh:0<strength B ℓ b u)
  (hv:Valid (strength B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   (charge B ℓ b u D.totalDegree (idx D)) (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/(D.totalDegree+F.totalDegree)+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  naz7 F H (fun j=>extract (D^(j+1)) (hs.spaces j)) a N<μ:=by
 obtain⟨den,Q,hQ⟩:=ncV2 (e:=e) h.positive
 have h₀:0<nai0 S e k:=lt_of_lt_of_le (Nat.cast_pos.mpr hpos) hlo
 have h₁:=hv Q (fun x=>k x.1) (hQ.nonempty h₀)
  (fun x hx=>⟨h.positive _ (hQ.mem x hx),hc _ (hQ.mem x hx)⟩)
  (hQ.budget h.price hlo (charge_nonneg h.model.room _ _ _ _ _) h.singular)
 rw[zero_add] at h₁
 refine lt_of_le_of_lt ?_ h₁
 unfold meanBill
 refine le_trans ?_ (triangle_trim
  (meanCell (strength B ℓ b u) (charge B ℓ b u F.totalDegree (idx F)) (charge B ℓ b u D.totalDegree (idx D))
   (charge B ℓ b u (a+3) (w+3)+ε) (density f n) Q (fun x=>k x.1))
  (fun _ _=>scaled_pos ..) N (a/(D.totalDegree+F.totalDegree)+1) hn)
 unfold naz7
 refine sum_le_sum fun j hj=> ?_
 let r:=a/(D.totalDegree+F.totalDegree)+1
 have he:min (j+1) r≤ min (j+1) (a/F.totalDegree+1):=
  min_le_min_left _ (Nat.add_le_add_right
   (Nat.div_le_div_left (Nat.le_add_left _ _) hp) _)
 have hsub:range (min (j+1) r)⊆range (min (j+1) (a/F.totalDegree+1)):=
  range_mono he
 let g (i:ℕ):ℚ:=Box.imageDim (Ideal.span {H})
  (extract (F^i) (extract (D^(j+1)) (hs.spaces j)))
 have hz (i) (hi:i∈range (min (j+1) (a/F.totalDegree+1)))
   (hi':i∉range (min (j+1) r)):g i=0:=by
  have h₁:=mem_range.mp hi
  have h₂:¬ i< min (j+1) r:=fun h=>hi' (mem_range.mpr h)
  have hx:a/(D.totalDegree+F.totalDegree)< i:=by unfold r at h₂;omega
  have hy:=(Nat.div_lt_iff_lt_mul (by omega:0<D.totalDegree+F.totalDegree)).mp hx
  rw[Nat.mul_add] at hy
  have hb:extract (F^i) (extract (D^(j+1)) (hs.spaces j))= ⊥ := by
   by_contra hn'
   have hf:=((nbD2 (hs.proper j (mem_range.mp hj)).cap hD hF (j+1) i).fit hn').1
   have hw:=Nat.mul_le_mul_right D.totalDegree (show i≤j+1 by omega)
   omega
  unfold g
  rw[hb,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero]
 rw[←sum_subset hsub hz]
 unfold g
 refine sum_le_sum fun i _=> ?_
 unfold meanCell scaled
 rw[le_div_iff₀ (by positivity),mul_comm]
 refine(h.shift hm hhi hF (hs.proper _ (mem_range.mp hj)) hS hD hd i).trans ?_
 exact cube_mono (sub_le_sub le_rfl (hQ.cost h.price hlo h₀ i (j+1)))
end Aster71.Layers
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List ShiftBand18}
variable{R μ β ι:ℕ}
def nbr2(μ h k c z d f n:ℕ):=
 let b:=centerI h z (k+c) f (c*f+d) n
 b+2≤μ∧premiumOK b (premI h z (k+c) n) (na8J μ b k d f) (c*f+d) d
instance:Decidable (nbr2 μ h k c z d f n):=by
 unfold nbr2;dsimp only;infer_instance
theorem nbr2.sound(hg:nbr2 μ h k c z d f n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m 0 k μ:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 have hs:=nc9J hd hf ha hb k
 rw[Nat.cast_zero] at hs
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr hs
def nbr3(b u β ι r t n s v f R μ ε:ℕ):=
 let k:=netM18 v b u s β ι
 let y:=netM18 v b u s 144503 63003
 let h:=netH18 v b u s
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 0<n∧0<v∧33*v≤ s∧0<f∧0<R∧0<ε∧0<h∧0<k ∧
  R*y*p*min (6*(720*(n+1))+3*k*f) (12*(720*(n+1))+k*f)≤ε^2*f*(q*6*f) ∧
  nbr2 μ h k (netM18 v b u s r t) (y+ε) (720*n) f (144500/(r+β)+1)
instance:Decidable (nbr3 b u β ι r t n s v f R μ ε):=by
 unfold nbr3;dsimp only;infer_instance
theorem nbr3.sound{B:Box (Fin 4)}(h:nbr3 b u β ι r t n s v f R μ ε)
  (hg:Measure18 v B b u l s):
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<strength B l b u ∧
  JointMargin19 B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  Valid (strength B l b u) (charge B l b u β ι)
   (charge B l b u r t) (charge B l b u (144500+3) (63000+3)+ε) (density f n)
   (144500/(r+β)+1) β 0 (charge B l b u β ι) μ:=by
 obtain⟨hn,hv,hs,hf,hr,he,hh,hk,hm,hc⟩:=h
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤p*s:=by
  dsimp[q,p]
  exact(show 144503*20*(s*v)=144503*20*v*s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤p*v:=by
  rw[show 63003*q=63003*s*v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(p:ℚ)/q:=by positivity
 refine⟨hn,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←naX1 hs]
   exact Nat.cast_pos.mpr hh
 · refine⟨Nat.cast_pos.mpr he,(p:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((p:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   exact na2G hf hq hm
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,←naX1 hs,←nag6 hs,←nag6 hs,
  ←nag6 hs,density_eq]
 have h₀:Valid (netH18 v b u s) (netM18 v b u s β ι) (netM18 v b u s r t)
   (↑(netM18 v b u s 144503 63003+ε:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (144500/(r+β)+1) β 0 (netM18 v b u s β ι) μ:=
  hc.sound hh hk (Nat.mul_pos (by decide) hn) hf β
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}
def ncZ1(H:Poly E)(T:Finset J)(y:J→ Coord→E)
  (β ι r t:ℕ)(m:ℚ)(μ:ℕ):Prop:=
 ∃n s v f R ε:ℕ,(n:ℚ)≤ m ∧
  nbr3 H.totalDegree (idx H) β ι r t n s v f R μ ε∧na1a H T y s v f R
theorem ncZ1.project[Infinite E](h:ncZ1 H T y F.totalDegree (idx F) D.totalDegree (idx D)
  (nai0 S e k) μ)
  (hs:Supply T₀ y 144500 63000 144500 P Contact.Entry.longSum)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  naz7 F H (fun j=>extract (D^(j+1)) (hs.spaces j)) 144500 144500<μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hi,ℓ,B,hg,hc⟩:=h
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=hi.sound hg
 obtain⟨U,hU,hlo,hhi⟩:=nai0.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (nai0.le_card (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.vanishes.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.contact)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:JointTested19 B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact ht.prepayment hs le_rfl ((hU.trans hS).trans hT) hD (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv
/-- The effective number of labels assigned to any group of factors
cannot exceed the number of labels where their product vanishes. -/
structure Shared19(I:Finset (Poly E)) (T:Finset J) (y:J→ Coord→E)
  (m:Poly E→ℚ):Prop where
 bounds:∀H∈I,0≤ m H∧m H≤(hits19 T y H).card
 total:(∑H∈I,m H)=(T.card:ℚ)
 part:∀L⊆I,(∑H∈L,m H)≤(hits19 T y (∏H∈L,H)).card
theorem shared19.part{z:Poly E→J→ℕ}
  (he:∀H∈I,∀x∈T,Exact (y x) H (z H x))
  (hk:∀x∈T,0 < ∑H∈I,z H x)(hL:L⊆I):
  (∑H∈L,nai0 (T.filter fun x=>0<z H x) (z H) (fun x=> ∑G∈I,z G x))
   ≤ (hits19 T y (∏H∈L,H)).card:=by
 let k x:= ∑H∈I,z H x
 have hz (H):nai0 (T.filter fun x=>0<z H x) (z H) k =
   ∑x∈T,(z H x:ℚ)/k x:=by
  refine sum_subset (filter_subset _ _) fun x hx hn=> ?_
  have hw:=Nat.eq_zero_of_not_pos (fun hp=>hn (mem_filter.mpr ⟨hx,hp⟩))
  simp only[hw,Nat.cast_zero,zero_div]
 change (∑H∈L,nai0 (T.filter fun x=>0<z H x) (z H) k)≤_
 simp_rw [hz]
 rw[sum_comm]
 have heq:((hits19 T y (∏H∈L,H)).card:ℚ) =
   ∑x∈T,if eval (y x) (∏H∈L,H)=0 then (1:ℚ) else 0:=by
  rw[←sum_filter]
  simp[hits19]
 rw[heq]
 apply sum_le_sum
 intro x hx
 rw[←sum_div,←Nat.cast_sum]
 have hv:=nc6z (I:=L) (u:=fun H=>z H x)
  (fun H hH=>he H (hL hH) x hx)
 split
 · rw[div_le_iff₀ (Nat.cast_pos.mpr (hk x hx)),one_mul]
   exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg hL (fun _ _ _=>Nat.zero_le _))
 · rename_i hh
   have h₀:=Nat.eq_zero_of_not_pos (fun hp=>hh (hv.vanishes.mpr hp))
   rw[h₀,Nat.cast_zero,zero_div]
structure ActiveSet19(I:Finset (Poly E)):Prop where
 prime:∀H∈I,Prime H
 pair:(↑I:Set (Poly E)).Pairwise IsRelPrime
 motion:∀H∈I,pderiv 3 H≠0
 chart:∀H∈I,Accessible (Ideal.span {H})
 degree:0<(∏H∈I,H).totalDegree
 index:0< idx (∏H∈I,H)
theorem ActiveSet19.orders(h:ActiveSet19 I)
  (hv:∀x∈T,eval (y x) (∏H∈I,H)=0):
  ∃(k:J→ℕ) (e:Poly E→J→ℕ) (S:Poly E→Finset J),
   Shared19 I T y (fun H=>nai0 (S H) (e H) k) ∧
   (∀x∈T,Exact (y x) (∏H∈I,H) (k x)∧0<k x∧k x≤(∏H∈I,H).totalDegree) ∧
   (∀H∈I,S H⊆T∧ ∀x∈S H,Exact (y x) H (e H x)∧0<e H x∧e H x≤k x):=by
 have hex (H:Poly E) (x:J):∃n,H∈I→Exact (y x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.of_ne (y x) (h.prime H hi).ne_zero
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose e he using hex
 let k:=fun x=> ∑H∈I,e H x
 let S:=fun H=>T.filter fun x=>0<e H x
 let m:=fun H=>nai0 (S H) (e H) k
 obtain⟨hk,hle,hsum⟩:=ncd7 (e:=e) (fun H hH x _=>he H x hH) hv
 have sub (H:Poly E):S H⊆T:=filter_subset _ _
 have bounds (H) (hH:H∈I):0≤ m H∧m H≤(hits19 T y H).card:=by
  have eq:hits19 T y H=S H:=by
   exact filter_congr fun x _=>(he H x hH).vanishes
  rw[eq]
  exact⟨sum_nonneg (fun _ _=>by positivity),
   nai0.le_card (fun x hx=>(hk x (sub H hx)).2.1)
    (fun x hx=>hle H hH x (sub H hx))⟩
 refine⟨k,e,S,⟨bounds,hsum,?_⟩,hk,?_⟩
 · intro L hL
   exact shared19.part (fun H hH x _=>he H x hH)
    (fun x hx=>(hk x hx).2.1) hL
 · exact fun H hH=>⟨sub H,fun x hx=>
    ⟨he H x hH,(mem_filter.mp hx).2,hle H hH x (sub H hx)⟩⟩
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
/-- First remove the factors L to the full order j. Then use the order
filtration of the product of I on what remains. The order j contribution
of L is priced at its own ranks and credited to every subsequent cell. -/
def nEy7(L I:Finset (Poly E))(T:Finset J)(y:J→ Coord→E)
  (p m:Poly E→ℚ):Prop:=
 let D:= ∏H∈L,H
 let F:= ∏H∈I,H
 ∃μ ν:Poly E→ℕ,
  nae3 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0 +
    (∑H∈I,ν H) + ∑H∈L,μ H≤nag5 ∧
  (∀H∈L,nbH9 H T y D.totalDegree (idx D) (p H) (μ H)) ∧
  (∀H∈I,ncZ1 H T y F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
end Aster71.Layers
end
end
end
