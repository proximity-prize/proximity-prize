import ProximityPrize.SubmissionLower.Arc021
import ProximityPrize.SubmissionLower.EntrySolid
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
    (hε : 117879*Y₀*τ*M ≤ ε^2*f) :
    2*(117879/l*(τ/l))*(Y₀*l^2/(2*720))*S₀ ≤ ((f/720)*ε)^2 := by
  calc
    _ ≤ 2*(117879/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = f/720^2 * (117879*Y₀*τ*M) := by field_simp <;> ring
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
  scene : B.Scene H T y e (f/(l:ℚ)^2) (117879/(l:ℚ))
  orders : ∀ x ∈ T,Exact (y x) H (e x)
  positive : ∀ x ∈ T,0 < e x
  top : charge B l b u b u ≤ κ
structure CoupledMargin (B : Box Coord) (b u l a w : ℕ) (N : ℕ) (f κ ε : ℚ) : Prop where
  pos : 0 < ε
  window : ∃ τ : ℚ,0 ≤ τ ∧ ((a+3:ℕ):ℚ) ≤ (τ/l)*B.a ∧ ((w+3:ℕ):ℚ) ≤ (τ/l)*B.b ∧
    117879*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6) ≤ ε^2*f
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
      2*(117879/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x ∈ T,e x:ℕ):ℚ) ≤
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
  margin : 117879*CoupledcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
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
        B.Scene H S y e (f/(l:ℚ)^2) (117879/(l:ℚ))) : False := by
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
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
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
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure SmallGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(vRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<costH b u s
 cap:costM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*vRate u
 margin:117879*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (costH b u s) (costM b u s b u) (costM b u s r t)
  (costM b u s (a+3) (w+3)+ε+z*costM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace SmallGate
variable(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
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
end SmallGate
end Aster71.Layers
end
end
/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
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
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def SmallLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧Gauge B b u l s∧SmallGate a w b u r t z n m L₀ s f κ ε τ σ
end Aster71.Layers
end
end
/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided coupled_layer bound. -/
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
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem SmallGate.deny{L₀:ℕ}(h:SmallGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:Gauge B b u l s)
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
theorem SmallLicensed.deny(h:SmallLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},Band B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117879/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end Aster71.Layers
end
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
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
def MidPlain(b u r t z n:ℕ):=
 SmallLicensed 144500 63000 b u r t z n (117879^2) midLongSum
def MidAfford(b u r t z n:ℕ):=
 MidPlain b u r t z n ∨
  ((occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
   SmallLicensed 144500 63000 b u r t z n 7745500000 midLongSum)
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_plain(g:MidSetup f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:MidPlain b u r t z n):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.mid_scene g.rates Dp hj ho hw (by positivity)
  (hb.mid_ordinary g.rates Dp hj)
theorem mid_afford(g:MidConcrete k f y)(hp:Prior D f.labels y 144500 63000 r t z)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:MidAfford b u r t z n):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.mid_plain g.toMidSetup hp hd ha h₀ he
 have hc:(0:ℚ)<7745500000:=by norm_num
 have hx:=g.supply'.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine SmallLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
  hc (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.mid_scene g.rates Dp hj ho hw hc.le ?_
 exact hb.mid_solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end Aster71.Layers
end
end
section
/- AsterMandatory71 -/
set_option autoImplicit false
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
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
/-- Use all first-order points, including the points where the chosen
coordinate derivative vanishes but some other derivative does not. -/
def na0s(H:MvPolynomial Coord E)(T:Finset J)(y:J→ Coord→E):=
 T.filter fun x=>H∉thick (y x) 2
theorem nB08(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hd:pderiv 3 H≠0):
  (T.card:ℚ)-A*mixed B.a B.b b u b u/2≤(na0s H T y).card:=by
 let v:J→ℕ:=fun x=>if H∈thick (y x) 2 then 1 else 0
 have ho (x) (hx:x∈T):H∈thick (y x) (v x+1):=by
  unfold v
  split
  · assumption
  exact hh.orders x hx
 have hw:0 < ∑x∈T,(v x+1):=hh.weight.trans_le
  (sum_le_sum fun x _=>Nat.le_add_left 1 (v x))
 have sc:B.Scene H T y (fun x=>v x+1) A C:=
  ⟨hh.prime,hh.standard,ho,hw,hh.fixed,hh.mobile,hh.fixed_nonneg,hh.mobile_nonneg⟩
 have hf:=B.mem_frame.mp hm.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.mem_frame.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have h₀:=sc.proper (v:=v) (partial_out hd) hf' (hm.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.diff_thick 3 (ho x hx)))
 have he:(∑x∈T,v x*(v x+1))=(T.filter fun x=>H∈thick (y x) 2).card*2:=by
  calc
   _= ∑x∈T,if H∈thick (y x) 2 then 2 else 0:=by
    refine sum_congr rfl (fun x _=> ?_)
    unfold v
    split<;>decide
   _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
 rw[he,Nat.cast_mul,Nat.cast_ofNat] at h₀
 have hx:=card_filter_add_card_filter_not (s:=T) (fun x=>H∈thick (y x) 2)
 change _+(na0s H T y).card=_ at hx
 rw[←hx,Nat.cast_add]
 linarith only[h₀]
theorem nB07(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(na0s H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈na0s H T y,F∈thick (y x) j)(hz:z<j):
  H∣F:=by
 by_contra hn
 let v:=fun x=>if H∉thick (y x) 2 then j else 0
 have hc (x) (hx:x∈T):F∈Ideal.span {H}⊔thick (y x) (v x):=by
  apply Ideal.mem_sup_right
  unfold v
  split
  · rename_i he
    exact ho _ (mem_filter.mpr ⟨hx,he⟩)
  exact in_thick.mpr (fun _ h=>by omega)
 have h₀:=hh.proper (fun h=>hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
 have he:(∑x∈T,v x*1:ℕ)=j*(na0s H T y).card:=by
  simp only[v,mul_one,←sum_filter,sum_const,smul_eq_mul]
  exact mul_comm _ _
 rw[he,Nat.cast_mul] at h₀
 have hi:((z:ℚ)+1)*(na0s H T y).card≤j*(na0s H T y).card:=by
  exact_mod_cast Nat.mul_le_mul_right _ hz
 linarith only[hl,h₀,hi]
theorem nB09(hm:Model B H b u)(hh:B.Scene H T y (fun _=>1) A C)
  (hl:A*mixed B.a B.b b u a w<((z:ℚ)+1)*(na0s H T y).card)
  (hf:F∈B.frame E a w)
  (ho:∀x∈na0s H T y,F∈thick (y x) j):
  H^(j-z)∣F:=by
 induction j generalizing F with
 | zero=>simp
 | succ j ih=>
  by_cases hz:z<j+1
  · obtain⟨G,rfl⟩:=nB07 hm hh hl hf ho hz
    rw[show j+1-z=j-z+1 by omega,pow_succ']
    apply mul_dvd_mul_left
    apply ih (factor_small hf hm.prime.ne_zero)
    intro x hx
    obtain⟨hx₀,hx₁⟩:=mem_filter.mp hx
    have he:=hh.orders x hx₀
    obtain⟨n,hen⟩:=Exact.of_ne (y x) hm.prime.ne_zero
    have hlo:1≤n:=hen.order.mp he
    have hhi:¬2≤n:=fun h=>hx₁ (hen.order.mpr h)
    have eqn:n=1:=by omega
    subst n
    exact hen.divide (ho x hx)
  rw[Nat.sub_eq_zero_of_le (by omega:j+1≤z),pow_zero]
  exact one_dvd _
theorem Prior.nrj4(hm:Model B H b u)(hh:B.Scene H S y (fun _=>1) A C)
  (hd:pderiv 3 H≠0)(hs:S⊆T)
  (hl:A*mixed B.a B.b b u a w <
   ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u/2)):
  Prior H T y a w b u z:=by
 have hb:=hm.degree
 have hu:=hm.index
 rw[hm.room.first,one_weight] at hb
 rw[hm.room.second] at hu
 refine⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho=> ?_⟩
 rw[←cap_eq hm.room.toStandard] at hF
 exact nB09 hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
  (nB08 hm hh hd) (by positivity))) hF (fun x hx=>ho x (hs (mem_filter.mp hx).1))
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
end Full
/-- Store the chosen scale and both rate bounds at all hits of a factor. -/
structure Priced18(H:MvPolynomial Coord E) (T:Finset K) (y:K→ Coord→E)
  (b u:ℕ)(s A:ℚ) where
 box:Box Coord
 scale:ℕ
 gauge:Gauge box b u scale s
 scene:box.Scene H T y (fun _=>1) (A/(scale:ℚ)^2) (117879/(scale:ℚ))
def bill18(b u:ℕ)(s A:ℚ)(a w:ℕ):=(A/720)*costM b u s a w
theorem Gauge.ne74(h:Gauge B b u l s)(A:ℚ)(a w:ℕ):
  (A/(l:ℚ)^2)*mixed B.a B.b b u a w=bill18 b u s A a w:=by
 rw[bill18,←h.mixed_eq,←renormalize h.speed.pos]
 ring
namespace Full
variable(h:Full f y H b u T)
include h
theorem nv5O(c:Priced18 H T y b u s A)
  (hh:bill18 b u s A a w<((z:ℚ)+1)*((T.card:ℚ)-bill18 b u s A b u/2)):
  Prior H f.labels y a w b u z:=by
 apply Prior.nrj4 (h.model c.gauge.toRoom) c.scene h.derivative h.inside
 rw[c.gauge.ne74,c.gauge.ne74]
 exact hh
theorem nu1U(g:MidSetup f y):
  Nonempty (Priced18 H T y b u (originRate b u) (117879^2)):=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 exact⟨⟨B,l,hg,h.mid_unit g hg⟩⟩
theorem nB1o(g:MidConcrete k f y)
  (hR:PolyBox k m H)(hm:m≤1100000000)
  (haux:∃F,F∉Ideal.span {H}∧F.totalDegree≤7652∧ShortEq k F ∧
   ∀z∈T,eval (y z) F=0):
  Nonempty (Priced18 H T y b u (originRate b u) 7745500000):=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 have hb:=hg.band h.toTypeCap h.active
 have hj:=g.jets_at h.inside
 have ha:=hb.mid_solid g.rates g.properties hj hR hm haux
 refine⟨⟨B,l,hg,hb.mid_scene g.rates (by decide) hj ?_ ?_ (by norm_num) ha⟩⟩
 · intro z hz
   rw[thick_one,aeval_eq_eval]
   exact h.vanishes z hz
 simpa using card_pos.mpr h.nonempty
end Full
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
set_option maxHeartbeats 3000000
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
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
theorem nqD0(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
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
theorem nqC8(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*meanExtra S w≤k+c)(ha':a≤ meanExtra S w)
  (ht:a=0∨U+κ≤k+c+M*a*d)(hv:U+M*(d+c)≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  meanBill h k c z d N S w≤(gross h z U N-a*d/(d+c+a*d)*gross h z W N)/(d+c):=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>nqD0 hs hw hd hc ha hb hu ha' ht hv z i 144500)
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
 have he:=nqC8 hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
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
def naY1(L A h k c z d f κ n:ℕ):ℕ→ List ShiftBand18→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k c z d f κ n p) && naY1 L A h k c z d f κ n B.hi bs
theorem naY1.sound{bs:List ShiftBand18}(ht:naY1 L A h k c z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤ meanExtra S w)(hp:p=0∨(p:ℚ)/1000< meanExtra S w):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[naY1,decide_eq_true_eq] at ht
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
  simp only[naY1,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
  · exact ShiftBand18.sound ht.1 hh hd hf hs hw hb hl he
  exact ih ht.2 he.le (Or.inr he)
theorem naY1.valid{bs:List ShiftBand18}
  (ht:naY1 L A h k c z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(mean_bounds hs hw (by positivity) hb).1
 exact lt_trans (naY1.sound ht hh hd hf hs hw hb (by simpa using hl) (Or.inl rfl)) hσ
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
def na3s(ν b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ν
 ((6*b-11*u)*20*v+18*u*s)*v^2
def naV4(ν b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ν
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure Measure18(ν:ℕ) (B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 pos:0<l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ν
namespace Measure18
variable(h:Measure18 ν B b u l s)
include h
theorem volume_eq:strength B l b u=na3s ν b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume na3s
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=naV4 ν b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed naV4
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end Measure18
structure RateGate18(ν a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ν:ℚ)≤ s
 second:0<ν
 pos:0<na3s ν b u s
 cap:naV4 ν b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ν
 margin:117879*naV4 ν b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (na3s ν b u s) (naV4 ν b u s b u) (naV4 ν b u s r t)
  (naV4 ν b u s (a+3) (w+3)+ε+z*naV4 ν b u s r t) (density f n)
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
theorem net1(hs:33*v≤ s)(b:ℕ):(netH18 v b u s:ℚ)=na3s v b u s:=by
 have he:220*u*v≤120*b*v+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*v),Nat.zero_le (b*v)]
 unfold netH18 na3s
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem na3i(hs:33*v≤ s)(b a w:ℕ):
  (netM18 v b u s a w:ℚ)=naV4 v b u s a w:=by
 have he:220*u*w*v≤20*v*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*v*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*v)]
 unfold netM18 naV4
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def na4E(a w b u z:ℕ):=min z (min (a/b) (w/u))
def na2g(a w b u r t z:ℕ):=occI a w b u r t (na4E a w b u z)
theorem na3j(hb:0<b)(hu:0<u)(a w r t z:ℕ):
  na2g a w b u r t z= occupancy a w b u r t z a:=by
 have ha:na4E a w b u z*b≤a:=
  (Nat.le_div_iff_mul_le hb).mp (le_trans (min_le_right _ _) (min_le_left _ _))
 have hw:na4E a w b u z*u≤w:=
  (Nat.le_div_iff_mul_le hu).mp (le_trans (min_le_right _ _) (min_le_right _ _))
 rw[na2g,occI_eq hb hu ha hw,occupancy,occupancy]
 apply sum_congr rfl
 intro i _
 by_cases hc:(i+1)*b≤a∧(i+1)*u≤w
 · have h₁:=(Nat.le_div_iff_mul_le hb).mpr hc.1
   have h₂:=(Nat.le_div_iff_mul_le hu).mpr hc.2
   have he:i+1-na4E a w b u z=i+1-z:=by unfold na4E;clear * - h₁ h₂; omega
   rw[roomAt,roomAt,he]
 have hzero (j:ℕ):roomAt a w b u r t j (i+1)=0:=by
  unfold roomAt debit
  rw[if_neg (by omega)]
 rw[hzero,hzero]
def naL8:=716482995543736773604
theorem nc6L:(naL8:ℚ)<Contact.Entry.longSum:=by norm_num[naL8,Contact.Entry.longSum]
def na6A(A a κ d f:ℕ):=(naL8-A-a-2)*d/(κ*f)
theorem nxi9(hd:0<d)(hf:0<f)(ha:A+a+2≤naL8)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*na6A A a κ d f/((d:ℚ)/f)<Contact.Entry.longSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:na6A A a κ d f*(κ*f)≤(naL8-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(na6A A a κ d f:ℚ)*(κ*f)≤((naL8-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*na6A A a κ d f/((d:ℚ)/f)≤((naL8-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((naL8-A-a-2:ℕ):ℚ)=(naL8:ℚ):=by
  exact_mod_cast (show A+a+2+(naL8-A-a-2)=naL8 by omega)
 linarith only[ha',hx.2,ht',nc6L]
def na3x(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤naL8∧premiumOK b (premI h z g n) (na6A A b κ d f) q d
instance:Decidable (na3x A h k c z d f κ n):=by
 unfold na3x;dsimp only;infer_instance
theorem na3x.sound(hg:na3x A h k c z d f κ n)(hh:0<h)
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
  (Nat.cast_nonneg _) ht m).valid hr (nxi9 hd hf ha hb κ)
def na3y(A h k c z d f κ n l:ℕ)(bs:List ShiftBand18):=
 0<h∧0<k∧0<d∧0<f ∧
  (if bs.isEmpty then na3x A h k c z d f κ n
   else naY1 naL8 A h k c z d f κ n 0 bs=true)
instance:Decidable (na3y A h k c z d f κ n l bs):=by unfold na3y;infer_instance
theorem na3y.sound(hv:na3y A h k c z d f κ n l bs):
  Valid h k c z ((d:ℚ)/f) n l A κ Contact.Entry.longSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact na3x.sound h₅ h₁ h₂ h₃ h₄ l
  exact naY1.valid h₅ h₁ h₃ h₄ nc6L l
theorem npf4{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:117879*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117879*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117879*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117879*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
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
  117879*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  na3y (na2g 144500 63000 b u r t z) (netH18 v b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m bs
instance:Decidable (receipt18 v b u r t z n m L₀ s f κ ε p q bs):=by
 unfold receipt18;dsimp only;infer_instance
theorem receipt18.sound(hg:receipt18 v b u r t z n m L₀ s f κ ε p q bs):
  RateGate18 v 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) Contact.Entry.longSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←net1 hs]
   exact_mod_cast hg'.1
 · rw[←na3i hs]
   exact_mod_cast hk
 · rw[←na3i hs]
   exact npf4 hg'.2.2.2.1 hq he
 rw[←net1 hs,←na3i hs,←na3i hs,←na3i hs,density_eq,
  ←na3j hb hu]
 have hh':Valid (netH18 v b u s) (netM18 v b u s b u) (netM18 v b u s r t)
   (↑(netM18 v b u s 144503 63003+ε+z*netM18 v b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (na2g 144500 63000 b u r t z) κ Contact.Entry.longSum:=na3y.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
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
namespace Aster71.Tests
open Layers Raw Census Finset
variable{b u v n r t z s f κ ε p q:ℕ}{bs:List ShiftBand18}
theorem receipt18.origin(hu:3≤u)(hb:b≤251)(hw:40*b≤ s+40)
  (ht:receipt18 (vRate u) b u r t z n b b s f κ ε p q bs):
  SmallLicensed 144500 63000 b u r t z n f midLongSum:=by
 have H:=ht.sound
 have g:SmallGate 144500 63000 b u r t z n b b s f κ ε ((p:ℚ)/q) midLongSum:=
  ⟨H.first,by exact_mod_cast hw,H.pos,H.cap,H.horizontal,H.vertical,H.margin,H.valid,H.size⟩
 have he:0<(ε:ℚ):=Nat.cast_pos.mpr ht.2.2.1
 obtain⟨B,l,hg⟩:=g.gauge_for (l:=1) (j:=s) hu hb (by decide) (by decide) (by simp)
 exact⟨B,l,b,b,s,κ,ε,((p:ℚ)/q),le_rfl,ht.1,le_rfl,he,by positivity,hg,g⟩
end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol Tests
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E]
 {H D:MvPolynomial Coord E}{B:Box Coord}
 {b u n s r t z l v f κ ε p q:ℕ}{bs:List ShiftBand18}
 {fam:Family}{T:Finset K}{y:K→ Coord→E}
/-- The price is charged only on a set of the proposed size, outside the previous divisors. -/
theorem njA5(g:MidSetup fam y)
  (hp:Prior D fam.labels y 144500 63000 r t z)
  (hD:∀x∈T,eval (y x) D≠0)
  (hH:TypeCap H b u)(hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hS:T⊆fam.labels)(hX:∀x∈T,eval (y x) H=0)
  (hn:0<n)
  (hr:receipt18 v b u r t z n b b s f κ ε p q bs)
  (hg:Measure18 v B b u l s)
  (hc:∀S⊆T,S.card=n→ ∀e:K→ℕ,
    (∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
     B.Scene H S y e ((f:ℚ)/(l:ℚ)^2) (117879/(l:ℚ))):
  T.card<n:=by
 by_contra! h
 obtain⟨S,hs,hsn⟩:=exists_subset_card_eq h
 have hS':S.Nonempty:=card_pos.mp (hsn.symm ▸ hn)
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x (hs hx))
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have hf:0<(f:ℚ):=Nat.cast_pos.mpr hr.2.2.2.1
 have hε:0<(ε:ℚ):=Nat.cast_pos.mpr hr.2.2.1
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.pos,hf,
   hc S hs hsn e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans hr.sound.cap⟩
 exact hr.sound.deny g.supply hp hε (by positivity) le_rfl hr.1 le_rfl hg ht
  (hs.trans hS) hsn hS' (fun x hx=>hD x (hs hx))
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
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticLocal
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}
/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure Driver(E:Type) [Field E] where
 den:Poly E
 top:Derivation ℤ E E→ Poly E
variable{R:Driver E}{F G:Poly E}{a w i j e o t h h' g g' k k':ℕ}
abbrev shift3(d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep(R:Driver E):=R.den
abbrev num(d:Derivation ℤ E E) (R:Driver E):=R.top d
abbrev last(R:Driver E):=pderiv 3 (sep R)
def field(d:Derivation ℤ E E)(R:Driver E)(j:J):=
 sep R*after 3 j-if j=3 then num d R else 0
abbrev vel(d:Derivation ℤ E E) (R:Driver E):=dr d (sep R) (field d R)
def mover(d:Derivation ℤ E E)(R:Driver E):Motion E J where
 D:=sep R*sep R
 R:=vel d R (sep R)+vel d R (sep R)
 v:=fun j=>sep R*field d R j
 value:=0
abbrev deriv(d:Derivation ℤ E E) (R:Driver E):=(mover d R).differential d
def implicitDriver(P:Poly E):Driver E:=⟨pderiv 3 P,fun d=>shift3 d P⟩
theorem implicit_mover(d:Derivation ℤ E E)(P:Poly E):
  mover d (implicitDriver P)=scalarMotion d P:=by
 have he:field d (implicitDriver P)=Implicit.W d (after 3) P 3:=by
  funext i
  by_cases h:i=3<;>simp[field,implicitDriver,Implicit.W,h,num,sep,shift3]
 simp only[mover,vel,he,scalarMotion,Implicit.motion,Implicit.delta]
 rfl
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece(d:Derivation ℤ E E) (R:Driver E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:WeightCap (fun _=>1) o P)
   (ht:WeightCap Fin.val t P):Piece d R a w 0 0 o t P
 | unitD:Piece d R a w 1 0 0 0 (sep R)
 | slotW:Piece d R a w 1 2 1 4 (num d R)
 | slotV:Piece d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:Piece d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w e h g k Q):Piece d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w i j o t Q):Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:Piece d R a w e h g k P)
   (hh:h≤ i)(hg:g≤o)(hk:k≤t):Piece d R a w e i o t P
namespace Piece
theorem fit(hp:Piece d R a w e h g k F)(he:e=i)(hh:h≤h')(hg:g≤g')
  (hk:k≤k'):Piece d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add(hp:Piece d R a w e h g k F)(hq:Piece d R a w e h g k G):
  Piece d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem scal(hp:Piece d R a w e h g k F)(c:E):
  Piece d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Poly E}
  (hf:∀i∈s,Piece d R a w e h g k (f i)):
  Piece d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:Piece d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end Piece
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data(R:Driver E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 sep_bounds:WeightCap (fun _=>1) a (sep R)∧WeightCap Fin.val (w-1) (sep R)
 num_bounds:∀d,WeightCap (fun _=>1) (a+1) (num d R)∧WeightCap Fin.val (w+3) (num d R)
theorem from_law{P:Poly E}{b u s v:ℕ}(hr:Law P 3 b u)(hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v)(hs:76≤ s)(hv:v=62∨v=76∨v=84∨95≤v):
  Data (implicitDriver P) (s/2) ((v+1)/2):=by
 have ho:WeightCap (fun _=>1) (s/2+1) P:=
  WeightCap.of_total (hr.ordinary.trans (by clear * - hb hv; omega))
 have hi:WeightCap Fin.val ((v+1)/2+2) P:=hr.index.mono (by clear * - hu hv; omega)
 refine⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d=> ?_⟩
 · change (v+1)/2+2-3≤(v+1)/2-1
   omega
 exact⟨dr_cap (n:=s/2+1) (c:=0) d _ _ WeightCap.one (after_one 3) ho,
  dr_cap (n:=(v+1)/2+2) (c:=1) d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hi⟩
theorem scaled(d:Derivation ℤ E E)(R:Driver E)(F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv Motion.differential vel
 rw[dr_apply,dr_apply d (sep R) (field d R) F]
 simp only[mover,mul_assoc,mul_add,mul_sum]
theorem split_vel(d:Derivation ℤ E E)(R:Driver E)(F:Poly E):
  vel d R F=sep R*shift3 d F-num d R*pderiv 3 F:=by
 rw[vel,shift3,dr_apply,dr_apply d 1 (after 3) F,one_mul,mul_add,mul_sum]
 simp only[field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
namespace Data
variable(z:Data R a w)
include z
theorem shift{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 o (t+1) (shift3 d F):=
 .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
  (dr_cap d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) ht)
theorem base_vel{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base (dr_cap d _ _ z.sep_bounds.1 ?_ ho)
  (dr_cap d _ _ (z.sep_bounds.2.mono (Nat.sub_le w 1)) ?_ ht)
 · intro i
   unfold field
   apply WeightCap.sub
   · exact(z.sep_bounds.1.mul (after_one 3 i)).mono (by omega)
   split
   · exact(z.num_bounds d).1.mono (by omega)
   · exact WeightCap.zero
 · intro i
   unfold field
   apply WeightCap.sub
   · have:=z.hw
     exact(z.sep_bounds.2.mul (after_index 3 i)).mono (by omega)
   split
   · subst i
     exact(z.num_bounds d).2.mono (by change w+3≤3+w;omega)
   · exact WeightCap.zero
theorem last_bounds:WeightCap (fun _=>1) (a-1) (last R) ∧
  WeightCap Fin.val (w-4) (last R):=
 ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem num_last(d:Derivation ℤ E E):
  Piece d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.num_bounds d).1.pd 3).mono (by omega))
  (((z.num_bounds d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate(d:Derivation ℤ E E):
  Piece d R a w 1 1 a w (vel d R (sep R)):=by
 rw[split_vel,mul_comm (num d R)]
 refine Piece.sub ?_ Piece.slotV
 have hw:=z.hw
 exact(Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
  Dp (by omega) (by omega)
theorem riseW(d:Derivation ℤ E E):
  Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[scaled,split_vel,mul_sub]
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 exact((Piece.unitD.mul (Piece.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono Dp (by omega) (by omega))
theorem riseV(d:Derivation ℤ E E):
  Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:Piece d R a w 0 0 (a-1) (w-4) (last R):= .base z.last_bounds.1 z.last_bounds.2
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 have h₁:=Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
 have h₂:=hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
 have h₃:=Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*shift3 d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[scaled,Derivation.leibniz,split_vel d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace Piece
theorem rise(hp:Piece d R a w e h g k F)(z:Data R a w):
  Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[scaled]
  exact(Piece.unitD.mul (z.base_vel ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[scaled]
  exact(Piece.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.riseW d
 | slotV=>exact z.riseV d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem iterated(hp:Piece d R a w e h g k F)(z:Data R a w)(i:ℕ):
  Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.rise z
end Piece
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section(d:Derivation ℤ E E) (R:Driver E) (a w e n:ℕ) (F:Poly E):=
 Piece d R a w e n (n*a) (n*w) F
namespace Section
theorem mul(hp:Section d R a w e h F)(hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact Piece.mul hp hq
theorem pow(hp:Section d R a w e h F)(n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact Piece.base WeightCap.one WeightCap.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod{ι:Type}{s:Finset ι}{f:ι→ Poly E}{p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact Piece.base WeightCap.one WeightCap.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate(hp:Section d R a w e h F)(z:Data R a w)(i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.iterated z i
end Section
namespace Data
variable(z:Data R a w)
include z
theorem denom(d:Derivation ℤ E E):
  Section d R a w 1 1 (mover d R).D:=by
 have hd:Piece d R a w 0 0 a (w-1) (sep R):= .base z.sep_bounds.1 z.sep_bounds.2
 change Piece d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(Piece.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow(d:Derivation ℤ E E)(i:ℕ):
  Section d R a w i (i+1) ((mover d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[Motion.flow]
  change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:Piece d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (WeightCap.var _) (WeightCap.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (mover d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[Motion.flow,Motion.step]
  have h₀:=ih.rise z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply Piece.scal
  refine Piece.sub ?_ (h₁.scal _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem defect_coeff{σ:Type}(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E){n i:ℕ}(hi:i<n):
  (Aster71.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[Aster71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect(d:Derivation ℤ E E)(P Q:Polynomial E){n i:ℕ}(hi:i<n):
  Section d R a w i (i+1)
   ((Aster71.defect (mover d R).D ((mover d R).flow d) n P Q).coeff i):=by
 rw[defect_coeff _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((mover d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.scal _
 refine Piece.sub ?_ (Piece.sum (fun j hj=> ?_))
 · have hb:=hd i (P.coeff i)
   simp only[Nat.succ_mul]
   exact hb.mono (by omega) (by omega) (by omega)
 · have he:j.1+j.2=i:=mem_antidiagonal.mp hj
   have hh:=Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
   rw[←Nat.add_assoc,he] at hh
   exact hh
end Data
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]{V W:Polynomial (Poly E)}
 {n r x y:ℕ}
def Entry(d:Derivation ℤ E E)(R:Driver E)(a w i j:ℕ)(F:Poly E):=
 F≠0→j≤ i∧Section d R a w (i-j) (i-j+1) F
theorem det{M:Matrix I I (Poly E)}(u v:I→ℕ)
  (hp:∀i j,Entry d R a w (u i) (v j) (M i j))
  (hu:(∑i,u i)=r + ∑i,v i):
  Section d R a w r (r+Fintype.card I) M.det:=by
 rw[Matrix.det_apply']
 refine Piece.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine Piece.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact Piece.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)=r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 have hv:(∑i,(u (π i)-v i))=r:=by omega
 have hm:=Section.prod (p:=fun i=>u (π i)-v i) (q:=fun i=>u (π i)-v i+1)
  (s:=univ) (f:=fun i=>M (π i) i) (fun i _=>(hc i).2)
 rw[sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
 exact hm
theorem price_shift(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))(hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hi:i<n)(j:Col x y):
  Entry d R a w i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact price_shift hV hi
 | inr j=>exact price_shift hW hi
theorem square_bound(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hy:y≤x)(hn:2*x≤n):
  Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det:=by
 have hcard:Fintype.card (Col (x+y) (x-y))=2*x:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=det (M:=square V W (x+y) (x-y)) (fun i=>(finSumFinEquiv i).val)
  index (fun i j=>row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
  (r:=x*x-y*y) (by
   rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact(square_identity hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable{f:Family}{basis:f.MidBasis}{ι:K →+* E}{u:E}{q:MidRate}
theorem Data.check(z:Data R a w)(d:Derivation ℤ E E)(basis:f.MidBasis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((mover d R).mid_check d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.bounds
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold MidRate.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold Motion.mid_check Family.MidBasis.sourceL Family.MidBasis.sourceR
 exact square_bound (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.persist(z:Data R a w)(d:Derivation ℤ E E)(basis:f.MidBasis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n)(i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((mover d R).mid_check d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end Aster71.Pole
end
/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R:Driver E}{F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span(d:Derivation ℤ E E) (R:Driver E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F)
   (he:i+r+j=e)(hh:2*r+j≤h)(hg:o+r+j*a≤g)(hk:t+4*r+j*w≤k):
   Span d R a w e h g k (sep R^i*num d R^r*(last R*num d R)^j*F)
 | sub {F G:Poly E} (hf:Span d R a w e h g k F) (hg:Span d R a w e h g k G):
   Span d R a w e h g k (F-G)
namespace Span
theorem mono(hf:Span d R a w e h g k F)(hh:h≤ i)(hg:g≤j)(hk:k≤t):
  Span d R a w e i j t F:=by
 induction hf with
 | term _ _ _ _ _ _ ho ht he hx hy hz=>
  exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
 | sub _ _ ih iq=>exact ih.sub iq
theorem mul_term(hf:Span d R a w e h g k F){p q s u v b c:ℕ}
  (ho:WeightCap (fun _=>1) o G)(ht:WeightCap Fin.val t G)
  (he:p+q+s=u)(hh:2*q+s≤v)(hg:o+q+s*a≤b)(hk:t+4*q+s*w≤c):
  Span d R a w (e+u) (h+v) (g+b) (k+c)
   (F*(sep R^p*num d R^q*(last R*num d R)^s*G)):=by
 induction hf with
 | term i r j o' t' H ho' ht' he' hh' hg' hk'=>
  have hz:Span d R a w (e+u) (h+v) (g+b) (k+c)
    (sep R^(i+p)*num d R^(r+q)*(last R*num d R)^(j+s)*(H*G)):=
   .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
    (by rw[add_mul];omega) (by rw[add_mul];omega)
  rw[pow_add,pow_add,pow_add] at hz
  convert hz using 1
  ring
 | sub _ _ ih iq=>rw[sub_mul];exact ih.sub iq
theorem mul(hf:Span d R a w e h g k F)(hg:Span d R a w i j o t G):
  Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G):=by
 induction hg with
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.mul_term ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem Piece.normal(hf:Piece d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable{σ τ:Type}{B:Embedding E σ τ}{P Q:MvPolynomial σ E}
theorem lifts_mono(hp:B.lifts P i)(he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem lifts_mul(hp:B.lifts P i)(hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem lifts_sub(hp:B.lifts P i)(hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable(B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots(l:ℕ):=(B.Exps 253×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc(E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W(E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V(R:Driver E):=inc E (last R)*W E
def flat(B:Box J):B.Exps 253:=⟨0,by simp[Box.mem,inside]⟩
def origin(B:Box J)(i:J):B.Exps 253:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def tile(l:ℕ)(R:Driver E):Slots B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def chart{l:ℕ}(hl:0<l)(R:Driver E):Embedding E Y (Slots B l) where
 tile:=aeval (tile B l R)
 slot
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[tile,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem split_box{x:J →₀ ℕ}(hx:B.mem (n+m) x):
  ∃u v,x=u+v∧B.mem n u∧B.mem m v:=by
 induction m generalizing x with
 | zero=>exact⟨x,0,by simp,hx,by simp[Box.mem,inside]⟩
 | succ m ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=B.split hx
  obtain⟨u',v',rfl,hu',hv'⟩:=ih hu
  refine⟨u',v'+v,by rw[add_assoc],hu',?_⟩
  unfold Box.mem inside at hv' ⊢
  rw[map_add,map_add,Nat.mul_succ,Nat.mul_succ]
  exact⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩
variable{l:ℕ}
theorem chart_mono(hl:0<l){x:J →₀ ℕ}(hx:B.mem (253*n) x)
  (hr:r≤250*l*n)(c:E):
  (chart B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=split_box B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:Slots B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(chart B hl R).tile (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold chart
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem chart_base(hl:0<l)(hs:WeightCap B.S (B.a*(253*n)) F)
  (ht:WeightCap B.T (B.b*(253*n)) F)(hr:r≤250*l*n):
  (chart B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem chart_high(hl:0<l)(hj:j≤500*l*n):
  (chart B hl R).lifts (V R^j) n:=by
 induction n generalizing j with
 | zero=>
  rw[show j=0 by omega,pow_zero]
  exact⟨1,by simp,map_one _⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hj
  let k:=min j (500*l)
  have hk:k≤j:=min_le_left _ _
  have hk':k≤500*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih (show j-k≤500*l*n by unfold k;omega)
  let I:Slots B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(chart B hl R).tile (MvPolynomial.X I)=V R^k:=by
   unfold chart
   rw[aeval_X]
   rfl
  rw[map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]
theorem pack(hl:0<l)(hj:2*r+j≤n*(500*l)):
  ∃u v,u+v≤n+1∧r≤250*l*u∧j≤500*l*v∧n*(500*l)-j≤500*l*u:=by
 let k:=j/(500*l)
 have h:0<500*l:=by omega
 have hk:500*l*k≤j:=Nat.mul_div_le _ _
 have hk':j<500*l*(k+1):=Nat.lt_mul_div_succ _ h
 have hkn:k≤n:=by
  apply Nat.le_of_mul_le_mul_left _ h
  rw[mul_comm _ n]
  omega
 have hh:500*l*(n-k)+500*l*k=n*(500*l):=by
  rw[←mul_add,Nat.sub_add_cancel hkn,mul_comm]
 have hu:2*(250*l*(n-k))=500*l*(n-k):=by ring
 exact⟨n-k,k+1,by omega,by omega,by omega,by omega⟩
theorem fits_limit{x:ℕ}(ha:500*l*a≤253*x)
  (hg:g+j*a≤n*(500*l)*a)(hu:n*(500*l)-j≤500*l*o):
  g≤x*(253*o):=by
 have h:n*(500*l)≤500*l*o+j:=by omega
 have ht:=Nat.mul_le_mul_right a h
 rw[add_mul,mul_right_comm (500*l) o a] at ht
 have hz:=Nat.mul_le_mul_right o ha
 rw[mul_comm 253 x,mul_assoc x] at hz
 omega
/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift{s v:ℕ}(hs:Speeds B l s v)
  (ha:500*l*a≤253*B.a)(hw:500*l*w≤253*B.b)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,hwidth⟩:=pack hs.pos hv
  have hz:WeightCap B.S (B.a*(253*p)) G:=by
   rw[hs.first]
   exact ho.mono (fits_limit ha (by omega) hwidth)
  have hy:WeightCap B.T (B.b*(253*p)) G:=by
   rw[hs.second]
   exact ht.mono (fits_limit hw (by omega) hwidth)
  refine⟨(inc E G*W E^r)*V R^j,lifts_mono
   (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,lifts_sub hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem scaled_lift{s v:ℕ}(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine section_lift B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤253*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤253*v by clear * - hv; omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end Aster71.Pole
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{F D A:Poly E}{f:Ext E}
 {P:Ideal (Poly E)}{Q:Ideal (Ext E)}{x:J→E}{n k:ℕ}
theorem degree_induct{σ:Type}(T:ℕ→MvPolynomial σ E→ Prop)
  (c:∀n a,T n (C a))(add:∀n p q,T n p→T n q→T n (p+q))
  (step:∀n p i,T n p→T (n+1) (p*MvPolynomial.X i))
  {p:MvPolynomial σ E}(hp:p.totalDegree≤n):T n p:=by
 have mono (m:σ →₀ ℕ) (a:E) (h:m.degree≤n):T n (monomial m a):=by
  clear hp
  induction n generalizing m with
  | zero=>
   have hm:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
   rw[hm,monomial_zero']
   exact c _ _
  | succ n ih=>
   by_cases hm:m=0
   · rw[hm,monomial_zero'];exact c _ _
   obtain⟨i,hi⟩:∃i,m i≠0:=by
    by_contra! h'
    exact hm (by ext i;exact h' i)
   let u:=m-Finsupp.single i 1
   have he:m=u+Finsupp.single i 1:=by
    ext j
    by_cases hj:i=j
    · subst j
      simp[u];omega
    simp[u,Finsupp.single_apply,hj]
   rw[he,map_add,Finsupp.degree_single] at h
   rw[he,monomial_add_single,pow_one]
   exact step n _ _ (ih u (by omega))
 have hs (s:Finset (σ →₀ ℕ)) (hh:s⊆p.support):
   T n (∑m∈s,monomial m (p.coeff m)):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];simpa using c n 0
  | @insert m s hm ih=>
   rw[sum_insert hm]
   exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
    (ih fun _ hx=>hh (mem_insert_of_mem hx))
 exact(as_sum p).symm ▸ hs p.support le_rfl
def base(Q:Ideal (Ext E)):Ideal (Poly E):=Ideal.comap (inc E) Q
def inclusion(Q:Ideal (Ext E)):Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q:=
 Ideal.quotientMapₐ _ (inc E) le_rfl
theorem inclusion_inj(Q:Ideal (Ext E)):Function.Injective (inclusion Q):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk Q (inc E a)=Ideal.Quotient.mk Q (inc E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
def eqn(D A:Poly E):=inc E D*W E-inc E A
def liftPoint(D A:Poly E)(x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem inc_eval(y:Y→E)(F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem inc_thick{y:Y→E}(hf:F∈thick (y ∘ some) n):
  inc E F∈thick y n:=by
 have h:Ideal.map (inc E) (thick (y ∘ some) 1)≤thick y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈thick y 1
  rw[thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
  exact thick_one.mp hG
 have he:Ideal.map (inc E) (thick (y ∘ some) n)≤thick y n:=by
  rw[thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem graph_exists(hp:P.IsPrime)(hs:D∉P)(A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=prime_map hp
 let v:Y→K:=fun i=>Option.elim i (φ A/φ D) (fun j=>φ (MvPolynomial.X j))
 let ψ:Ext E →+* K:=eval₂Hom (φ.comp MvPolynomial.C) v
 have he:ψ.comp (inc E).toRingHom=φ:=by
  ext
  · simp[ψ,inc]
  · simp[ψ,inc,v,eval₂Hom_X']
 have hf (p:Poly E):ψ (inc E p)=φ p:=DFunLike.congr_fun he p
 refine⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
 · ext p
   change ψ (inc E p)=0↔φ p=0
   rw[hf]
 change ψ (eqn D A)=0
 have hd:φ D≠0:=hs
 have hw:ψ (W E)=φ A/φ D:=by simp[ψ,v,W,eval₂Hom_X']
 rw[eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]
theorem graph_clear(D A:Poly E)(hd:D.totalDegree+1≤k)(ha:A.totalDegree≤k)
  (hf:f.totalDegree≤n):
  ∃g:Poly E,g.totalDegree≤n*k ∧
   inc E D^n*f-inc E g∈Ideal.span {eqn D A}:=by
 let I:=Ideal.span {eqn D A}
 let φ:=Ideal.Quotient.mk I
 have he:φ (inc E D)*φ (W E)=φ (inc E A):=by
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have ht:∃g:Poly E,g.totalDegree≤n*k ∧
   φ (inc E D)^n*φ f=φ (inc E g):=by
  refine degree_induct (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
   φ (inc E D)^m*φ p=φ (inc E g)) ?_ ?_ ?_ hf
  · intro m c
    refine⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
    · rw[totalDegree_C,add_zero]
      exact(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
    · rw[map_mul (inc E),map_pow (inc E),show inc E (C c)=C c from (inc E).commutes _,
       map_mul φ,map_pow]
  · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
    exact⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
     by rw[map_add,mul_add,hp,hq,map_add,map_add]⟩
  · rintro m p i ⟨g,hg,hp⟩
    rw[Nat.succ_mul]
    cases i with
    | none=>
     refine⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
    | some i=>
     refine⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
      (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
     · rw[totalDegree_X];exact hd
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
     simp only[inc,rename_X,map_mul]
 obtain⟨g,hg,heq⟩:=ht
 refine⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
 rw[map_mul,map_pow]
 exact heq
theorem graph_dimension(hp:Q.IsPrime)(he:eqn D A∈Q)(hd:D∉base Q):
  dim (base Q)=dim Q:=by
 refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
 let c:=D.totalDegree+1+A.totalDegree
 letI:=hp
 let δ:=Ideal.Quotient.mk Q (inc E D)
 have hδ:δ≠0:=fun h=>hd (show inc E D∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
 have hh (n:ℕ):affineHilbertFunction Q n≤affineHilbertFunction (base Q) (n*c):=by
  let U:=quotientDegreeLE Q n
  let T:=quotientDegreeLE (base Q) (n*c)
  let μ:=LinearMap.mulLeft E (δ^n)
  have hi:Function.Injective μ:=fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hδ) h
  have hs:U.map μ≤T.map (inclusion Q).toLinearMap:=by
   rintro _ ⟨z,hz,rfl⟩
   obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hz
   obtain⟨g,hg,h⟩:=graph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
   refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
   change Ideal.Quotient.mk Q (inc E g)=δ^n*Ideal.Quotient.mk Q p
   unfold δ
   rw[←map_pow,←map_mul]
   exact(Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
  change finrank E U≤finrank E T
  rw[(Submodule.equivMapOfInjective μ hi U).finrank_eq,
   (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
  exact Submodule.finrank_mono hs
 let M:=(affineHilbertPolynomial (base Q)).comp (Polynomial.X*Polynomial.C (c:ℚ))
 have ht:Tendsto (fun n:ℕ=>n*c) atTop atTop:=by
  exact tendsto_atTop_mono (f:=fun n:ℕ=>n)
   (fun n=>Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
 have hb:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial Q).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial Q,
   ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
  unfold M
  rw[hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
   ←Nat.cast_mul,hl]
  exact_mod_cast hh n
 have hn:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
 apply hn.trans
 unfold M
 rw[Polynomial.natDegree_comp]
 have hb':(Polynomial.X*Polynomial.C (c:ℚ)).natDegree≤1:=
  (Polynomial.natDegree_mul_le ..).trans (by simp)
 simpa[dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'
section Jets
variable{σ:Type}{U:Ideal (MvPolynomial σ E)}{y:σ→E}
  {H G:MvPolynomial σ E}
theorem inverse_jet(h:eval y H≠0)(n:ℕ):
  ∃F,1-H*F∈thick y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈thick y 1:=by
  rw[thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[thick_eq_pow] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem cancel_jet(hh:eval y H≠0)(hu:thick y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=inverse_jet hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end Jets
def sectionAt(F:Poly E):Embedding E J Y where
 tile:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 slot:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem sectionAt_inc(F G:Poly E):(sectionAt F).tile (inc E G)=G:=by
 have he:(sectionAt F).tile.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[sectionAt,inc]
 exact DFunLike.congr_fun he G
theorem approximate(hd:eval x D≠0)(A:Poly E)(n:ℕ):
  ∃F:Poly E,(sectionAt F).image x=liftPoint D A x∧D*F-A∈thick x (n+1):=by
 obtain⟨g,hg⟩:=inverse_jet hd n
 have he:D*(g*A)-A∈thick x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈thick x 1:=by
  rw[thick_eq_pow] at he
  have hl:=Ideal.pow_le_pow_right (I:=thick x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(sectionAt (g*A)).value x i
 | none=>
  change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none))=eval x A/eval x D
  rw[sectionAt,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem local_size(he:eqn D A∈Q)(hd:eval x D≠0)(n:ℕ):
  localSize Q (liftPoint D A x) n=localSize (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=approximate hd A n
 let B:=sectionAt g
 let U:=base Q⊔thick x (n+1)
 let y:=liftPoint D A x
 let L:=Q⊔thick y (n+1)
 have hEq:B.tile (eqn D A)∈thick x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.tile (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (thick x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.tile (inc E f)=f:=sectionAt_inc g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact cancel_jet (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show thick x (n+1)≤U from le_sup_right) h''
  · change thick y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (inc_thick (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine cancel_jet (y:=y) (H:=inc E D) (by rw[inc_eval];exact hd)
    (show thick y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.tile p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.tile)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
      MvPolynomial.X i from B.unit i]
     simp[inc]
    | none=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply]
     change Ideal.Quotient.mk L (inc E (aeval
      (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
      Ideal.Quotient.mk L (W E)
     rw[aeval_X]
     exact Ideal.Quotient.eq.mpr hw
   exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
  have ht:=L.sub_mem (hi (B.tile p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.local_eq (base Q) x n]
 unfold localSize
 rw[B.pull_local]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end Aster71.Pole
end
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable{E U:Type} [Field E][CommRing U][Algebra E U]
def times(x:U)(V:Submodule E U):=V.map (LinearMap.mul E U x)
instance times_finite {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem times_rank[IsDomain U]{x:U}(hx:x≠0)(V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem residual_rank[IsDomain U]{D x:U}(hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V][FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V)(h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[times_rank (mul_ne_zero hx hD)] at hr
 rw[times_rank hx V] at he
 omega
end Subspace
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t:ℕ}{B:Box J}
abbrev up(Q:Ideal (Ext E)) (F:Poly E):=Ideal.Quotient.mk Q (inc E F)
abbrev pole(Q:Ideal (Ext E)):=Ideal.Quotient.mk Q (W E)
def level(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=
 (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap
def H(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=finrank E (level B l Q n)
instance level_finite:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem level_iff:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.mem_view.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem H_eq:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem H_chart(hl:0<l)(B:Box J)(Q:Ideal (Ext E))(n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.chart E).pull (base Q)) n:=by
 rw[H_eq,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.size_chart]
theorem level_mono(hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.view_mono
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem H_mono(B:Box J)(l:ℕ)(Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (level_mono h)
theorem level_mul(hl:0<l)(hx:x∈level B l Q i)(hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=level_iff.mp hx
 obtain⟨q,hq,rfl⟩:=level_iff.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
  by simp only[up,map_mul]⟩
theorem level_one(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 level_iff.mpr ⟨_,B.one_frame E _ _,by simp[up]⟩
theorem level_pow(hl:0<l)(hx:x∈level B l Q i)(n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact level_mul hl ih hx
theorem level_of_cap(hs:Speeds B l s v)(ho:WeightCap (fun _=>1) a F)
  (ht:WeightCap Fin.val w F)(ha:500*a≤n*s)(hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
 · rw[hs.first]
   apply ho.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*a):=by ring
    _≤l*(n*s):=Nat.mul_le_mul_left _ ha
    _=l*s*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 · rw[hs.second]
   apply ht.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*w):=by ring
    _≤l*(n*v):=Nat.mul_le_mul_left _ hw
    _=l*v*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
/-- D and A can use the wider allowance 280. S always fits in 253. -/
structure Room(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (D A S:Poly E):Prop where
 pos:0<l
 nonzero:up Q D≠0
 graph:pole Q*up Q D=up Q A
 den:up Q D∈level B l Q 280
 num:up Q A∈level B l Q 280
 lastSlot:up Q S∈level B l Q 253
theorem room(hs:Speeds B l s v)(hs':76≤ s)(hv:v=62∨v=76∨v=84∨95≤v)
  (hz:Data R (s/2) ((v+1)/2))(hd:sep R∉base Q)(he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
 · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
 · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def need(m k:ℕ):=2*k-m
def width(m k:ℕ):=253*(m-need m k)
def factor(Q:Ideal (Ext E))(S:Poly E)(m k:ℕ):=pole Q^k*up Q S^need m k
def layer(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+z))
def rows(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>layer B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔layer B l Q S m z (k+1)
instance layer_finite:FiniteDimensional E (layer B l Q S m z k):=by unfold layer;infer_instance
instance rows_finite:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem inside_rows(h:i≤k):layer B l Q S m z i≤rows B l Q S m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,rows]
 | succ k ih=>
  rw[rows]
  rcases eq_or_lt_of_le h with he|he
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m:ℕ):
  (Ext E ⧸ Q)→ Prop
 | single (r j:ℕ) (x:Ext E ⧸ Q) (hr:2*r+j≤ m)
   (hx:x∈level B l Q (253*(m-j))):
   Cover B l Q S m (pole Q^r*(up Q S*pole Q)^j*x)
 | add {x y:Ext E ⧸ Q} (hx:Cover B l Q S m x) (hy:Cover B l Q S m y):
   Cover B l Q S m (x+y)
namespace Cover
theorem mul_single(hl:0<l)(hx:Cover B l Q S m x)(hr:2*r+j≤n)
  (hy:y∈level B l Q (253*(n-j))):
  Cover B l Q S (m+n) (x*(pole Q^r*(up Q S*pole Q)^j*y)):=by
 induction hx with
 | single p q u hp hu=>
  have hz:=single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
   (by omega) (level_mono (by clear * - hr hp; omega) (level_mul hl hu hy))
  rw[pow_add,pow_add] at hz
  convert hz using 1
  ring
 | add _ _ ih iq=>rw[add_mul];exact ih.add iq
theorem mul(hl:0<l)(hx:Cover B l Q S m x)(hy:Cover B l Q S n y):
  Cover B l Q S (m+n) (x*y):=by
 induction hy with
 | single r j u hr hu=>exact mul_single hl hx hr hu
 | add _ _ ih iq=>rw[mul_add];exact ih.add iq
theorem collect(hl:0<l)(hS:up Q S∈level B l Q 253)(hx:Cover B l Q S m x)(z:ℕ):
  x∈rows B l Q S m z m:=by
 induction hx with
 | single r j u hr hu=>
  let k:=r+j
  have hk:k≤ m:=by unfold k;omega
  have hj:need m k≤j:=by unfold need k;omega
  let p:=j-need m k
  have hj':need m k+p=j:=by unfold p;omega
  have hv:=level_mul hl (level_pow hl (show up Q S∈level B l Q 253 from by
   exact hS) p) hu
  have hw:p*253+253*(m-j)≤width m k+z:=by unfold width;clear * - hr hk hj hj'; omega
  apply inside_rows hk
  refine⟨_,level_mono hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^need m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem slot(hl:0<l)(i:Slots B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))):=by
 have he:(chart B hl R).tile (MvPolynomial.X i)=tile B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (253*(500*l-j.val)))
  simpa[tile,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*253) (B.b*253):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (253*(500*l-0)):=by
   apply level_iff.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[tile,up,pole,mul_comm] using h
theorem polynomial(hl:0<l){p:MvPolynomial (Slots B l) E}(hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)):=by
 refine degree_induct (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (253*(k*(500*l)-0)):=by
    exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
     (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(chart B hl R).tile (C c)=C c from (chart B hl R).tile.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (slot hl i)
end Cover
def graph_view(hl:0<l)(R:Driver E)(Q:Ideal (Ext E))(n:ℕ):=
 (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap
instance graph_finite {hl:0<l}:
  FiniteDimensional E (graph_view (B:=B) hl R Q n):=by unfold graph_view;infer_instance
def graphH(B:Box J)(hl:0<l)(R:Driver E)(Q:Ideal (Ext E))(n:ℕ):=
 affineHilbertFunction ((chart B hl R).pull Q) n
theorem graphH_rank(hl:0<l)(R:Driver E)(Q:Ideal (Ext E))(n:ℕ):
  graphH B hl R Q n=finrank E (graph_view (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
  ((chart B hl R).factor_bij Q).1 _).finrank_eq
theorem graphH_lower(hl:0<l)(B:Box J)(R:Driver E)(Q:Ideal (Ext E))(n:ℕ):
  affineHilbertFunction ((B.chart E).pull (base Q)) (253*n)≤graphH B hl R Q n:=by
 rw[←B.size_chart,graphH_rank]
 have hle:(B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
   (inclusion Q).toLinearMap≤graph_view (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.mem_view.mp hx
  obtain⟨hp₁,hp₂⟩:=B.mem_frame.mp hp
  obtain⟨g,hg,he⟩:=chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((chart B hl R).tile g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
end Aster71.Pole
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
section Estimates
open Polynomial
variable{P:Polynomial ℚ}
theorem eval_quad(h:P.natDegree≤2)(x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem eval_line(h:P.natDegree≤1)(x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem coeff_quad_le(h:P.natDegree≤2){a b c:ℚ}
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤a*(n:ℚ)^2+b*n+c):
  P.coeff 2≤a:=by
 let M:=Polynomial.monomial 2 a+Polynomial.monomial 1 b+Polynomial.C c
 have hm:M.natDegree≤2:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact(Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans Dp))
 have hh:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤M.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem coeff_line_ge(h:P.natDegree≤1){a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem ramp_sum(n:ℕ):
  (∑i∈range n,((n:ℚ)-i-1))=n*(n-1:ℚ)/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_succ]
  have hh: ∑i∈range n,((n:ℚ)+1-i-1) =
    ∑i∈range n,(((n:ℚ)-i-1)+1):=by
   exact sum_congr rfl fun i _=>by ring
  rw[hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
  ring
theorem area(n:ℕ):
  (∑i∈range (n+n),(width (n+n) (i+1):ℚ))≤253*3*((n+n:ℕ):ℚ)^2/4:=by
 rw[sum_range_add]
 have hf:(∑i∈range n,(width (n+n) (i+1):ℚ))=n*(253*(n+n:ℚ)):=by
  have hh (i:ℕ) (hi:i∈range n):width (n+n) (i+1)=253*(n+n):=by
   have:=mem_range.mp hi
   unfold width need
   omega
  rw[sum_congr rfl (fun i hi=>Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl
 have ht:(∑i∈range n,(width (n+n) (n+i+1):ℚ)) =
   506*(∑i∈range n,((n:ℚ)-i-1)):=by
  rw[mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have he:=mem_range.mp hi
  have hh:width (n+n) (n+i+1)=506*(n-(i+1)):=by unfold width need;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,ramp_sum]
 push_cast
 linarith [Nat.cast_nonneg (α:=ℚ) n]
/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference(K:ℕ){f:ℕ→ℕ}(hm:Monotone f)(hp:P.natDegree≤2)
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)=(f n:ℚ)):
  ∃d:ℚ, ∀n:ℕ,(f (n+K):ℚ)≤(f n:ℚ)+2*P.coeff 2*(K:ℚ)*n+d:=by
 obtain⟨k,hk⟩:=eventually_atTop.1 he
 let D:=fun n:ℕ=>(f (n+K):ℚ)-f n-2*P.coeff 2*(K:ℚ)*n
 let u:=P.coeff 2*(K:ℚ)^2+P.coeff 1*(K:ℚ)
 refine⟨max u (∑i∈range k, |D i|),fun n=> ?_⟩
 by_cases h:n<k
 · have hh: |D n| ≤ ∑i∈range k, |D i| :=
    single_le_sum (f:=fun i=> |D i|) (fun _ _=>abs_nonneg _) (mem_range.mpr h)
   have hx:=(le_abs_self (D n)).trans (hh.trans (le_max_right u _))
   unfold D at hx ⊢
   linarith only[hx]
 have h₁:=hk n (by omega)
 have h₂:=hk (n+K) (by omega)
 rw[←h₁,←h₂,eval_quad hp,eval_quad hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
end Aster71.Pole
end
end UnitQuinticLocal
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticRoom
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
/-- The extra equation only has to bound the cost of decreasing the
power of the pole. A coefficient can vanish on the entire surface. -/
def Relation(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(c:ℕ):Prop:=
 ∃q:ℕ,0<q∧q≤8∧ ∃x∈level B l Q c,x≠0 ∧
  ∃f:ℕ→(Ext E ⧸ Q),(∀i<q,f i∈level B l Q c) ∧
   pole Q^q*x= ∑i∈range q,pole Q^i*f i
theorem simple_relation(hx:x∈level B l Q c)(hy:y∈level B l Q c)
  (hx':x≠0)(he:pole Q*x=y):Relation B l Q c:=by
 refine⟨1,by decide,by decide,x,hx,hx',fun _=>y,fun _ _=>hy,?_⟩
 simp[he]
theorem Room.basic(h:Room B l Q D A S):Relation B l Q 280:=
 simple_relation h.den h.num h.nonzero h.graph
theorem Room.step(h:Room B l Q D A S)(hk:k+1≤ m)(hi:i≤k)
  (hx:x∈level B l Q (width m (k+1)+z))(hy:y∈level B l Q c):
  pole Q^i*y*(up Q S^need m (k+1)*x)∈rows B l Q S m (c+z) k:=by
 let j:=need m (k+1)-need m i
 have hsum:need m i+j=need m (k+1):=by unfold j need;clear * - hi; omega
 have hn:j*253+(c+(width m (k+1)+z))≤width m i+(c+z):=by
  unfold width j need
  clear * - hk hi; omega
 have hm:=level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos hy hx)
 apply inside_rows hi
 refine⟨_,level_mono hn hm,?_⟩
 change factor Q S m i*_=_
 rw[factor,←hsum,pow_add]
 ring
theorem Room.reduction(h:Room B l Q D A S)(hk:k+1≤ m)(h₀:8≤k+1)
  (hx:x∈level B l Q (width m (k+1)+z))(hq:0<q)(hq':q≤8)
  {f:ℕ→Ext E ⧸ Q}(hf:∀i<q,f i∈level B l Q c)
  (he:pole Q^q*y= ∑i∈range q,pole Q^i*f i):
  factor Q S m (k+1)*(y*x)∈rows B l Q S m (c+z) k:=by
 have hr:factor Q S m (k+1)*(y*x) =
   pole Q^(k+1-q)*(pole Q^q*y)*(up Q S^need m (k+1)*x):=by
  rw[←mul_assoc (pole Q^(k+1-q)),←pow_add,Nat.sub_add_cancel (by omega:q≤k+1),factor]
  ring
 rw[hr,he,mul_sum,sum_mul]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[←mul_assoc (pole Q^(k+1-q)),←pow_add]
 rw[mem_range] at hi
 exact h.step hk (by omega) hx (hf i hi)
theorem Room.clear(h:Room B l Q D A S)(hk:k≤7)(hm:k≤ m)
  (hx:x∈rows B l Q S m z k):
  up Q D^8*x∈level B l Q (253*m+2240+z):=by
 have clear (i:ℕ) (hi:i≤8) (hi':i≤ m) (y) (hy:y∈layer B l Q S m z i):
   up Q D^8*y∈level B l Q (253*m+2240+z):=by
  obtain⟨v,hv,rfl⟩:=hy
  change up Q D^8*(factor Q S m i*v)∈_
  have ht:=level_mul h.pos (level_pow h.pos h.den (8-i)) <|
   level_mul h.pos (level_pow h.pos h.num i) <|
    level_mul h.pos (level_pow h.pos h.lastSlot (need m i)) hv
  have hu:up Q D^8*(factor Q S m i*v) =
    up Q D^(8-i)*(up Q A^i*(up Q S^(need m i)*v)):=by
   conv_lhs=>lhs;rw[show 8=8-i+i by omega,pow_add]
   rw[←h.graph,mul_pow,factor]
   ring
  rw[hu]
  exact level_mono (by unfold width need;clear * - hi hi'; omega) ht
 induction k generalizing x with
 | zero=>
  rw[rows] at hx
  exact clear 0 (by decide) hm x hx
 | succ k ih=>
  rw[rows] at hx
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
  rw[mul_add]
  exact Submodule.add_mem _ (ih (by omega) (by omega) hu) (clear _ (by omega) hm _ hv)
theorem Room.bound[Q.IsPrime](h:Room B l Q D A S)(hr:Relation B l Q c)
  (hk:k≤ m)(z:ℕ):
  finrank E (rows B l Q S m (c+z) k) +
    ∑i∈range k,H B l Q (width m (i+1)+z) ≤
   H B l Q (253*m+2240+(c+z)) + ∑i∈range k,H B l Q (width m (i+1)+(c+z)):=by
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h₀:k≤7
  · have hle:times (up Q D^8) (rows B l Q S m (c+z) k) ≤
      level B l Q (253*m+2240+(c+z)):=by
     rintro _ ⟨x,hx,rfl⟩
     exact h.clear h₀ hk hx
    have hh:=Submodule.finrank_mono hle
    rw[times_rank (pow_ne_zero 8 h.nonzero)] at hh
    exact Nat.add_le_add hh (sum_le_sum fun i _=>H_mono B l Q (by omega))
  obtain _|k:=k
  · omega
  obtain⟨q,hq,hq',x,hx,hx',f,hf,he⟩:=hr
  have step:=residual_rank (M:=rows B l Q S m (c+z) k)
   (V:=level B l Q (width m (k+1)+(c+z)))
   (P:=level B l Q (width m (k+1)+z)) hx'
   (fun _ hy=>level_mono (by omega) (level_mul h.pos hx hy))
   (fun _ hy=>h.reduction hk (by omega) hy hq hq' hf he)
  have hb:=ih k (by omega) (by omega)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[layer,H] at *
  clear * - step hb; omega
theorem Room.raw[Q.IsPrime](h:Room B l Q D A (last R))(hr:Relation B l Q c)(n z:ℕ):
  graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*z) ≤
   H B l Q (253*(n*(500*l))+2240+c*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*(z+1)):=by
 have hle:graph_view (B:=B) h.pos R Q n ≤
   rows B l Q (last R) (n*(500*l)) (c+c*z) (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) _
 rw[graphH_rank,show c*(z+1)=c+c*z by ring]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound hr le_rfl _)
theorem Room.telescope[Q.IsPrime](h:Room B l Q D A (last R))
  (hr:Relation B l Q c)(n z:ℕ):
  z*graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (253*(n*(500*l))+2240+c*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+c*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (H_mono B l Q
   (show 253*(n*(500*l))+2240+c*z≤253*(n*(500*l))+2240+c*(z+1) by rw[Nat.mul_succ];omega))
  have hs:=h.raw hr n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end Aster71.Pole
end
end UnitQuinticRoom
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticVolume
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
theorem H_diff(r:ℕ)(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+r*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.chart E) (base Q) 2*(100*(r:ℚ)+1)/(500*l:ℚ))*t+d:=by
 let P:=(B.chart E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←H_chart hl,←H_chart hl]
  exact H_mono B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.chart E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference (100*r+1) hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=H_mono B l Q
  (show t+r*(100*(500*l))≤(n+(100*r+1))*(500*l) by
   calc
    _≤(n+1)*(500*l)+r*(100*(500*l)):=Nat.add_le_add_right h₂.le _
    _=_:=by ring)
 have hv:=H_mono B l Q h₁
 rw[H_chart hl] at hu hv
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*(100*(r:ℚ)+1) by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*(100*(r:ℚ)+1)) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 have h':=h n
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h'
 exact(Nat.cast_le.mpr hu).trans (h'.trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem fraction_bound(r:ℕ){N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+(100*(r:ℚ)+5):ℚ)^2+b*(253*n+(100*(r:ℚ)+5):ℚ)+u) +
   (2*c*(100*(r:ℚ)+1)/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤((64013+380*(r:ℚ))*c)*(n:ℚ)^2 +
    (2*c*253*(100*(r:ℚ)+5)+b*253+d/100)*(n:ℚ) +
    (c*(100*(r:ℚ)+5)^2+b*(100*(r:ℚ)+5)+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*(100*(r:ℚ)+1)/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*(100*(r:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*(100*(r:ℚ)+1)*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity,show 0≤c*r*(n:ℚ)^2*N by positivity]
theorem Room.estimate[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(graphH B h.pos R Q n:ℚ) ≤
   ((64013+380*(r:ℚ))*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.chart E).pull (base Q))
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have hp:p.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=H_diff r h.pos hd B
 refine⟨2*c*253*(100*(r:ℚ)+5)+p.coeff 1*253+d/100,
  c*(100*(r:ℚ)+5)^2+p.coeff 1*(100*(r:ℚ)+5)+p.coeff 0,?_⟩
 obtain⟨r',hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.chart E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r'] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine fraction_bound r (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope hrel n T
 have hv:(H B l Q (253*m+2240+r*T):ℚ) ≤
   c*(253*n+(100*(r:ℚ)+5):ℚ)^2+p.coeff 1*(253*n+(100*(r:ℚ)+5):ℚ)+p.coeff 0:=by
  have hle:253*m+2240+r*T≤(253*n+(100*r+5))*(500*l):=by
   rw[show(253*n+(100*r+5))*(500*l)=253*m+5*(500*l)+r*T by unfold m T N;ring]
   omega
  refine(Nat.cast_le.mpr (H_mono B l Q hle)).trans ?_
  rw[H_chart h.pos,←hr _ (show r'≤253*n+(100*r+5) by omega),eval_quad hp]
  push_cast
  exact le_rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*(100*(r:ℚ)+1)/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*graphH B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+2240+r*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ):=by
  exact_mod_cast ht
 have hv':=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum,hv']
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (chart B h.pos R) Q 2≤(64013+380*(r:ℚ))*coeff (B.chart E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.estimate hrel hd
 let I:=(chart B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((chart B h.pos R).dimension Q).trans_le hq.le
 apply coeff_quad_le hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:Driver E)
  (hd:dim (base Q)=1)(hq:dim Q=1):
  251*coeff (B.chart E) (base Q) 1≤coeff (chart B hl R) Q 1:=by
 let I:=(chart B hl R).pull Q
 let P:=(B.chart E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((chart B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.chart E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤253)
  (coeff_nonneg (B:=B.chart E) hd.le)) ?_
 apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (253*n) (by omega)
 rw[eval_line hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (253*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (graphH_lower hl B R Q n)
 change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end Aster71.Pole
end
end UnitQuinticVolume
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceFootprint
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable{E:Type} [Field E]{I:Ideal (MvPolynomial J E)}
 {S:Set Indices}{n c q m:ℕ}{u:Indices}
 {i j:J}
def sample(i j:J)(a:J→Fin c)(x y:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else if b=j then y else (a b).val)
theorem at_slot(i j:J)(a:J→Fin c)(x y:ℕ)(b:J):
  sample i j a x y b=if b=i then x else if b=j then y else (a b).val:=rfl
def tags(S:Set Indices)(n c:ℕ):=
 (univ:Finset (J×J×(J→Fin c))).filter fun p=>
  p.1<p.2.1∧(p.2.2 p.1).val=0∧(p.2.2 p.2.1).val=0 ∧
   sample p.1 p.2.1 p.2.2 n n∈S
theorem tag{p:J×J×(J→Fin c)}:
  p∈tags S n c↔p.1<p.2.1∧(p.2.2 p.1).val=0∧(p.2.2 p.2.1).val=0 ∧
   sample p.1 p.2.1 p.2.2 n n∈S:=by simp only[tags,mem_filter,mem_univ,true_and]
def row(p: ↥(tags S n c))(x y:ℕ):Indices:=
 sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y)
theorem large(p: ↥(tags S n c))(x y:ℕ)(b:J):
  c≤row p x y b↔b=p.val.1∨b=p.val.2.1:=by
 rw[row,at_slot]
 split_ifs<;>omega
theorem unique(p p': ↥(tags S n c)){x y x' y':ℕ}(he:row p x y=row p' x' y'):
  p=p'∧x=x'∧y=y':=by
 have hh (b:J):b=p.val.1∨b=p.val.2.1↔b=p'.val.1∨b=p'.val.2.1:=by
  rw[←large p x y,←large p' x' y',he]
 obtain⟨hl,ha,hb,_⟩:=tag.mp p.property
 obtain⟨hl',ha',hb',_⟩:=tag.mp p'.property
 have h₀:=hh p.val.1
 have h₁:=hh p'.val.1
 have h₂:=hh p.val.2.1
 have h₃:=hh p'.val.2.1
 have ei:p.val.1=p'.val.1:=by clear * - hl hl' h₁ h₂ h₃; omega
 have ej:p.val.2.1=p'.val.2.1:=by omega
 have ht (b):=DFunLike.congr_fun he b
 simp only[row,at_slot,ei,ej] at ht
 rw[ei] at ha
 rw[ej] at hb
 refine⟨Subtype.ext (Prod.ext ei (Prod.ext ej ?_)),?_,?_⟩
 · funext b
   specialize ht b
   apply Fin.ext
   by_cases h:b=p'.val.1
   · exact h.symm ▸ (ha.trans ha'.symm)
   by_cases h':b=p'.val.2.1
   · exact h'.symm ▸ (hb.trans hb'.symm)
   simpa[h,h'] using ht
 · simpa using ht p'.val.1
 · simpa[ne_of_gt hl'] using ht p'.val.2.1
theorem degree_bound(p: ↥(tags S n c))(x y:ℕ):
  (row p x y).degree≤4*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 calc
  _≤ ∑b:J,((if b=p.val.1 then x else 0)+(if b=p.val.2.1 then y else 0)+c):=by
   refine sum_le_sum fun b _=> ?_
   rw[row,at_slot]
   split_ifs<;>omega
  _=_:=by simp[sum_add_distrib];ring
theorem many(hs:IsLowerSet S)(hn:4*c+2*q≤n):
  (tags S n c).card*(q+1)^2≤{e:Indices | e∈S∧e.degree≤n}.ncard:=by
 let f:(↥(tags S n c)×Fin (q+1)×Fin (q+1))→Indices:=fun v=>
  row v.1 v.2.1.val v.2.2.val
 have hf:Function.Injective f:=by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  obtain⟨hp,hx,hy⟩:=unique p p' (x:=x.val) (x':=x'.val) (y:=y.val) (y':=y'.val) h
  exact Prod.ext hp (Prod.ext (Fin.ext hx) (Fin.ext hy))
 have hsub:Set.range f⊆{e:Indices | e∈S∧e.degree≤n}:=by
  rintro _ ⟨⟨p,x,y⟩,rfl⟩
  refine⟨hs ?_ (tag.mp p.property).2.2.2,(degree_bound p x.val y.val).trans (by omega)⟩
  intro b
  change row p x.val y.val b≤_
  rw[row,at_slot,at_slot]
  split_ifs<;>omega
 have hfin:{e:Indices | e∈S∧e.degree≤n}.Finite:=
  (Finsupp.finite_of_degree_le n).subset (fun _ h=>h.2)
 have hc:=Set.ncard_le_ncard hsub hfin
 rw[Set.ncard_range_of_injective hf] at hc
 simpa only[Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
  pow_two] using hc
theorem third_small(hs:IsLowerSet S)(hc:0<c)(hb:(tags S n c).card<c)
  (hu:u∈S)(hij:i<j)(hi:n≤u i)(hj:n≤u j)
  (k:J)(hk:k≠i)(hk':k≠j):u k<c:=by
 by_contra! h
 let a:=fun x:Fin c=>fun b:J=>if b=k then x else ⟨0,hc⟩
 have hmem (x:Fin c):(i,j,a x)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a,Ne.symm hk],by simp[a,Ne.symm hk'],hs ?_ hu⟩
  intro b
  change sample i j (a x) n n b≤_
  rw[at_slot]
  by_cases hx:b=k
  · subst b;simp[hk,hk',a];omega
  simp only[a,if_neg hx]
  split_ifs<;>first | exact Nat.zero_le _ | subst b;assumption
 let f:Fin c→ ↥(tags S n c):=fun x=>⟨_,hmem x⟩
 have hinj:Function.Injective f:=by
  intro x y he
  simpa[f,a] using congrArg (fun z: ↥(tags S n c)=>z.val.2.2 k) he
 have hh:=Fintype.card_le_of_injective _ hinj
 rw[Fintype.card_fin,Fintype.card_coe] at hh
 omega
end Aster71.Trace.Footprint
end
end UnitSurfaceFootprint
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceSquare
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable{E:Type} [Field E]{I:Ideal (MvPolynomial J E)}
 {S:Set Indices}{n c q m:ℕ}{u:Indices}
 {i j:J}
theorem two(hs:IsLowerSet S)(hc:0<c)(hb:(tags S n c).card<c)
  (hu:u∈S)(hij:i<j)(hi:n≤u i)(hj:n≤u j):
  ∃p: ↥(tags S n c),sample p.val.1 p.val.2.1 p.val.2.2 (u i) (u j)=u:=by
 let a (b:J):Fin c:=⟨if b=i∨b=j then 0 else u b,by
  split
  · exact hc
  · exact third_small hs hc hb hu hij hi hj b (by tauto) (by tauto)⟩
 have he:(i,j,a)∈tags S n c:=by
  refine tag.mpr ⟨hij,by simp[a],by simp[a],hs ?_ hu⟩
  intro b
  change sample i j a n n b≤u b
  rw[at_slot]
  by_cases h:b=i
  · subst b;simpa using hi
  by_cases h':b=j
  · subst b;simpa[h] using hj
  simp[a,h,h']
 refine⟨⟨_,he⟩,?_⟩
 change sample i j a (u i) (u j)=u
 ext b
 rw[at_slot]
 by_cases h:b=i
 · subst b;simp
 by_cases h':b=j
 · subst b;simp[h]
 simp[a,h,h']
def one(i:J)(a:J→Fin n)(x:ℕ):Indices:=
 Finsupp.equivFunOnFinite.symm (fun b=>if b=i then x else (a b).val)
theorem one_index(hn:0<n)(h:¬∃i j:J,i<j∧n≤u i∧n≤u j):
  ∃(i:J) (a:J→Fin n),one i a (u i)=u:=by
 have pick:∃i:J, ∀b:J,b≠i→u b<n:=by
  by_cases hh:∃i,n≤u i
  · obtain⟨i,hi⟩:=hh
    refine⟨i,fun b hb=> ?_⟩
    by_contra! h'
    rcases lt_or_gt_of_ne hb with h₁|h₁
    · exact h ⟨b,i,h₁,h',hi⟩
    exact h ⟨i,b,h₁,hi,h'⟩
  exact⟨0,fun b _=>lt_of_not_ge (fun hb=>hh ⟨b,hb⟩)⟩
 obtain⟨i,hi⟩:=pick
 let a (b:J):Fin n:=⟨if b=i then 0 else u b,by split;exact hn;exact hi b ‹_›⟩
 refine⟨i,a,?_⟩
 ext b
 change (if b=i then u i else (a b).val)=u b
 by_cases h':b=i
 · subst b;simp
 simp[a,h']
theorem range_bound{A:Type} [Fintype A](f:A→Indices):
  (Set.range f).ncard≤Fintype.card A:=by
 rw[←Set.image_univ]
 exact(Set.ncard_image_le).trans (by rw[Set.ncard_univ,Nat.card_eq_fintype_card])
theorem upper(hs:IsLowerSet S)(hc:0<c)(hn:0<n)
  (hb:(tags S n c).card<c)(m:ℕ):
  {e:Indices | e∈S∧e.degree≤ m}.ncard ≤
  (tags S n c).card*(m+1)^2+(4*n^4)*(m+1):=by
 let f:(↥(tags S n c)×Fin (m+1)×Fin (m+1))→Indices:=fun v=>
  sample v.1.val.1 v.1.val.2.1 v.1.val.2.2 v.2.1.val v.2.2.val
 let g:(J×(J→Fin n))×Fin (m+1)→Indices:=fun v=>
  one v.1.1 v.1.2 v.2.val
 have sub:{e:Indices | e∈S∧e.degree≤ m}⊆Set.range f ∪ Set.range g:=by
  intro e he
  let x (b:J):Fin (m+1):=⟨e b,Nat.lt_succ_of_le ((Finsupp.le_degree b e).trans he.2)⟩
  by_cases h:∃i j:J,i<j∧n≤e i∧n≤e j
  · obtain⟨i,j,hij,hi,hj⟩:=h
    obtain⟨p,hp⟩:=two hs hc hb he.1 hij hi hj
    exact Or.inl ⟨(p,x i,x j),hp⟩
  obtain⟨i,a,ha⟩:=one_index hn h
  exact Or.inr ⟨((i,a),x i),ha⟩
 refine(Set.ncard_le_ncard sub ((Set.finite_range f).union (Set.finite_range g))).trans ?_
 refine(Set.ncard_union_le _ _).trans ((Nat.add_le_add (range_bound f) (range_bound g)).trans ?_)
 simp[Fintype.card_fun,pow_two]
theorem floor(hd:dim I=2)(hc:0<c)(hn:0<n)
  (ha:2*((c:ℚ)-1)<affineDegree I):
  c≤(tags (MonomialOrder.degLex.standardExponents I) n c).card:=by
 let S:=MonomialOrder.degLex.standardExponents I
 let a:=(tags S n c).card
 by_contra! hb
 have hd':(affineHilbertPolynomial I).natDegree=2:=hd
 have hu:(affineHilbertPolynomial I).coeff 2≤a:=by
  apply Pole.coeff_quad_le hd'.le (b:=2*a+(4:ℚ)*n^4) (c:=a+(4:ℚ)*n^4)
  filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
  rw[hm,affineHilbertFunction_eq_standard_count]
  have h:=upper (MonomialOrder.degLex.isLowerSet_standardExponents I) hc hn hb m
  refine(Nat.cast_le.mpr h).trans (le_of_eq ?_)
  dsimp only[a,S]
  push_cast
  ring
 have hv:(a:ℚ)+1≤c:=by exact_mod_cast (show a+1≤c from hb)
 rw[affineDegree,Polynomial.leadingCoeff,hd'] at ha
 norm_num[Nat.factorial] at ha
 linarith
/-- For a tuple below a fixed upper bound one can prescribe any smaller total. -/
theorem nju1(a:J→Fin c)(s:Finset J)(t:ℕ)
  (ht:t≤ ∑i∈s,(a i).val):
  ∃b:J→Fin c,(∀i,(b i).val≤(a i).val)∧(∑i∈s,(b i).val)=t:=by
 induction s using Finset.induction_on generalizing t with
 | empty=>
  simp only[sum_empty] at ht
  exact⟨a,fun _=>le_rfl,by rw[sum_empty];omega⟩
 | @insert i s hi ih=>
  rw[sum_insert hi] at ht
  obtain⟨b,hb,he⟩:=ih (t-(a i).val) (by omega)
  let m:Fin c:=⟨min t (a i).val,lt_of_le_of_lt (min_le_right ..) (a i).isLt⟩
  refine⟨Function.update b i m,?_,?_⟩
  · intro j
    by_cases h:j=i
    · subst j
      rw[Function.update_self]
      exact min_le_right ..
    rw[Function.update_of_ne h]
    exact hb j
  have hsum:(∑j∈s,(Function.update b i m j).val)= ∑j∈s,(b j).val:=by
   apply sum_congr rfl
   intro j hj
   rw[Function.update_of_ne (show j≠i by intro e;exact hi (e ▸ hj))]
  rw[sum_insert hi,Function.update_self,hsum,he]
  change min t (a i).val+(t-(a i).val)=t
  omega
def na0U(S:Set Indices)(n c:ℕ):=
 (tags S n c).filter fun p=>(∑i:J,(p.2.2 i).val)<c
/-- Downward closure supplies c different tags of total transverse degree below c. -/
theorem npA3(hs:IsLowerSet S)(hfloor:c≤(tags S n c).card):
  c≤(na0U S n c).card:=by
 by_cases h:∀p∈tags S n c,(∑i:J,(p.2.2 i).val)<c
 · simpa only[na0U,filter_true_of_mem h] using hfloor
 push Not at h
 obtain⟨p,hp,hl⟩:=h
 obtain⟨hij,h₁,h₂,hmem⟩:=tag.mp hp
 let score:=fun p:J×J×(J→Fin c)=> ∑i:J,(p.2.2 i).val
 have hsub:range c⊆(na0U S n c).image score:=by
  intro t ht
  have ht':=mem_range.mp ht
  obtain⟨b,hb,hbt⟩:=nju1 p.2.2 univ t (ht'.le.trans hl)
  refine mem_image.mpr ⟨⟨p.1,p.2.1,b⟩,mem_filter.mpr ⟨?_,hbt.le.trans_lt ht'⟩,hbt⟩
  · refine tag.mpr ⟨hij,?_,?_,hs ?_ hmem⟩
    · exact Nat.eq_zero_of_le_zero ((hb p.1).trans h₁.le)
    · exact Nat.eq_zero_of_le_zero ((hb p.2.1).trans h₂.le)
    intro i
    change sample p.1 p.2.1 b n n i≤ sample p.1 p.2.1 p.2.2 n n i
    rw[at_slot,at_slot]
    split_ifs<;>first | exact le_rfl | exact hb i
 simpa only[card_range] using (card_le_card hsub).trans card_image_le
abbrev naU1(p: ↥(na0U S n c)): ↥(tags S n c):=
 ⟨p.val,(mem_filter.mp p.property).1⟩
theorem npA4(p: ↥(na0U S n c))(x y:ℕ):
  (row (naU1 p) x y).degree≤3*c+x+y:=by
 rw[Finsupp.degree_eq_sum]
 have h:=(mem_filter.mp p.property).2
 calc
  _≤ ∑b:J,((if b=p.val.1 then c+x else 0)+(if b=p.val.2.1 then c+y else 0)+(p.val.2.2 b).val):=by
   refine sum_le_sum fun b _=> ?_
   change sample p.val.1 p.val.2.1 p.val.2.2 (c+x) (c+y) b≤_
   rw[at_slot]
   split_ifs<;>omega
  _≤_:=by
   simp only[sum_add_distrib]
   simp
   omega
/-- Fold the square into two labelled copies of the triangle. Retaining
the label makes this an injection even along the boundary. -/
theorem triangle(hs:IsLowerSet S)(hn:3*c+q≤n):
  (na0U S n c).card*(q+1)^2≤2*{e:Indices | e∈S∧e.degree≤n}.ncard:=by
 let f:(↥(na0U S n c)×Fin (q+1)×Fin (q+1))→Bool×Indices:=fun v=>
  if v.2.1.val+v.2.2.val≤q then (true,row (naU1 v.1) v.2.1.val v.2.2.val)
  else (false,row (naU1 v.1) (q-v.2.1.val) (q-v.2.2.val))
 have hf:Function.Injective f:=by
  rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
  simp only[f] at h
  split_ifs at h<;>simp only[Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
   true_and,false_and] at h
  · obtain⟨hp,hx,hy⟩:=unique (naU1 p) (naU1 p') h
    exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext hx) (Fin.ext hy))
  obtain⟨hp,hx,hy⟩:=unique (naU1 p) (naU1 p') h
  exact Prod.ext (Subtype.ext (congrArg (fun z: ↥(tags S n c)=>z.val) hp)) (Prod.ext (Fin.ext (show x.val=x'.val by omega)) (Fin.ext (show y.val=y'.val by omega)))
 have good (p: ↥(na0U S n c)) (x y:ℕ) (h:x+y≤q):
   row (naU1 p) x y∈S∧(row (naU1 p) x y).degree≤n:=by
  refine⟨hs ?_ (tag.mp (naU1 p).property).2.2.2,(npA4 p x y).trans (by omega)⟩
  intro b
  change row (naU1 p) x y b≤_
  rw[row,at_slot,at_slot]
  split_ifs<;>omega
 have hsub:Set.range f⊆(Set.univ:Set Bool) ×ˢ {e:Indices | e∈S∧e.degree≤n}:=by
  rintro _ ⟨⟨p,x,y⟩,rfl⟩
  simp only[f]
  split
  · exact⟨Set.mem_univ _,good _ _ _ (by omega)⟩
  exact⟨Set.mem_univ _,good _ _ _ (by omega)⟩
 have hfin:{e:Indices | e∈S∧e.degree≤n}.Finite:=
  (Finsupp.finite_of_degree_le n).subset (fun _ h=>h.2)
 have hc:=Set.ncard_le_ncard hsub (Set.finite_univ.prod hfin)
 rw[Set.ncard_range_of_injective hf,Set.ncard_prod,Set.ncard_univ] at hc
 simpa only[Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_prod,
  Fintype.card_fin,Fintype.card_coe,pow_two] using hc
theorem lower(hd:dim I=2)(hc:0<c)(hn:3*c+q≤n)
  (ha:2*((c:ℚ)-1)<affineDegree I):
  c*(q+1)^2≤2*affineHilbertFunction I n:=by
 rw[affineHilbertFunction_eq_standard_count]
 exact(Nat.mul_le_mul_right _ (npA3 (MonomialOrder.degLex.isLowerSet_standardExponents I) (floor hd hc (by omega:0<n) ha))).trans
  (triangle (MonomialOrder.degLex.isLowerSet_standardExponents I) hn)
end Aster71.Trace.Footprint
end
end UnitSurfaceSquare
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitSurfaceTight
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem shrink_four{n:ℕ}(h:I≤P)
  (hc:affineHilbertFunction P n<affineHilbertFunction I n):
  ∃g:MvPolynomial (Fin 4) E,g∈P∧g∉I∧g.totalDegree≤n:=by
 let f:=((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
  (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x=>by
   obtain⟨p,hp,hpx⟩:=mem_quotientDegreeLE.mp x.property
   rw[LinearMap.domRestrict_apply,←hpx]
   exact mk_mem_quotientDegreeLE hp)
 have hn:¬ Function.Injective f:=
  fun hi=>(not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hn⟩:=hn
 obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
 exact fun hm=>hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem square_window{a b:ℚ}(ha:0<a)(ha':a≤163620)
  (hb:40000≤b)(hv:62≤v)
  (ht:(b≤83000*a∧76≤v)∨(a≤148500∧b≤76600*a)):
  ∃n c q k j:ℕ,3*n≤k*(min 76 v)∧k+j≤37500∧0<c∧3*c+q≤n ∧
   2*((c:ℚ)-1)<a∧(n:ℚ)*a<j*b∧2*((n:ℚ)*b+1)<c*((q:ℚ)+1)^2:=by
 let m:= ⌈a/2⌉₊
 have hm:a/2≤(m:ℚ):=Nat.le_ceil _
 have hx:2*((m:ℚ)-1)<a:=by
  have:=Nat.ceil_lt_add_one (by positivity:0≤a/2)
  change (m:ℚ)<_ at this
  linarith
 have hu:0< m:=Nat.ceil_pos.mpr (by positivity)
 have hl:m≤81810:=Nat.ceil_le.mpr (by push_cast;linarith)
 by_cases hhi:1000*a≤b
 · rcases ht with ⟨hh,hv'⟩|⟨hh,hb'⟩
   · refine⟨744000,m,498000,36000,1300,by omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith
     push_cast;linarith
   · refine⟨744000,m,498000,36000,1300,by omega,by decide,hu,by omega,hx,?_,?_⟩
     · push_cast;linarith
     push_cast;linarith
 let t:=min 10000 ⌊1475*b/a⌋₊
 have ht:t≤10000:=min_le_left _ _
 have hta:(t:ℚ)*a≤1475*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:360≤(t:ℚ):=by
  have hh:(360:ℚ)≤1475*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:360≤10000) (Nat.le_floor hh))
 have hm':b+1<2*(t:ℚ)*m∧b+1<2*(t:ℚ)*t:=by
  have hh₀:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 10000 ⌊1475*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=10000:=by rw[show t=10000 from min_eq_left hh];norm_num
    rw[he] at hh₀ ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1475*b/a))
  rw[show ⌊1475*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 have ht':360≤t:=by exact_mod_cast hlo
 refine⟨18*t,min m t,12*t,10800,26700,by omega,by decide,by omega,by omega,?_,?_,?_⟩
 · have hh:(↑(min m t):ℚ)≤ m:=Nat.cast_le.mpr (min_le_left m t)
   linarith
 · push_cast;linarith
 have hc:b+1<2*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 have h₁:=mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)
 have h₂:(0:ℚ)≤(min m t:ℕ):=Nat.cast_nonneg _
 have h₃:(0:ℚ)≤(t:ℚ)*(min m t:ℕ):=by positivity
 have h₄:(0:ℚ)≤(t:ℚ)^2*(min m t:ℕ):=by positivity
 linarith only[hlo,h₁,h₂,h₃,h₄]
theorem square_tangent[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)
  (ha:affineDegree I≤163620)
  (hz:40000≤affineDegree P)(hx:(affineDegree P≤83000*affineDegree I∧76≤v) ∨
   (affineDegree I≤148500∧affineDegree P≤76600*affineDegree I))
  (hs:76≤ s)(hv:62≤v)(hf:37500≤r):Tangent D P:=by
 obtain⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩:=
  square_window (affineDegree_pos hi.ne_top) ha hz hv hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1<(affineHilbertFunction I n:ℚ):=by
  have hh:(c:ℚ)*((q:ℚ)+1)^2≤2*(affineHilbertFunction I n:ℚ):=by
   exact_mod_cast Footprint.lower hd hc' hn' hm
  linarith only[hspace,hh]
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 obtain⟨L,hg,hg',hdg⟩:=shrink_four hip (Nat.cast_lt.mp (hsmall.trans_lt hlarge))
 have hcost:Tariff B s v L k:=by
  have hk:3*n≤k*s:=hn.trans (Nat.mul_le_mul_left k (by omega))
  have hk':3*n≤k*v:=hn.trans (Nat.mul_le_mul_left k (by omega))
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  exact(weight_ordinary (k:=3) (fun i:Fin 4=>show i.val≤3 by omega) L).mono (by omega)
 have hh:Still D P j₁ L:=h.still hcost (t:=1) (by decide) (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
  (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end UnitSurfaceTight
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F:Type} [Field E] [Field F] {d:Derivation ℤ E E} {δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F} {M N:Motion E Coord}
 {T:Finset K} {f:Family} {ι:K →+* E} {u:E}
 {j:K→ Coord→E} {B:Box Coord}
 {s v l n y:ℕ} {a:ℚ} {P Q:Ideal (MvPolynomial Coord E)}
open Polynomial in
theorem Orbit.mid_check_iff (h:Orbit φ M d δ) (g:Orbit φ N d δ) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.MidBasis) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hn:2*y≤n):
  φ (M.mid_check d b ι u n y)=0↔φ (N.mid_check d b ι u n y)=0:=by
 have hh (L₁:Motion E Coord) (hz:Orbit φ L₁ d δ):
   Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
    ((translate ι u b.P).map (baseMap φ) -
     (translate ι u b.Q).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n)
    ((translate ι u b.R).map (baseMap φ) -
     (translate ι u b.S).map (baseMap φ)*unwind φ L₁.D (L₁.flow d) n) n:=
  ⟨hz.denom,defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
   defect_eval (fun _=>rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
 have he:y+b.d+(y-b.d)≤n:=by omega
 unfold Motion.mid_check
 rw[(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]
theorem Parallel.coupled_check (h:Parallel d P M N) (hp:Q.IsPrime) (hle:P≤Q)
  (hm:M.D∉Q) (hn:N.D∉Q) (ht:Tangent (M.differential d) Q)
  (hM:M.differential d M.D-M.D*M.R∈P) (hN:Normal d N) (hv:M.value=N.value)
  (hc:∀i,i+1<n→(i+1:E)≠0) (b:f.MidBasis) (ι:K →+* E) (u:E)
  (hy:b.d≤y) (hlen:2*y≤n):
  M.mid_check d b ι u n y∈Q↔N.mid_check d b ι u n y∈Q:=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point Q hp
 have hm':φ M.D≠0:=hm
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh ht hm' (by
  have he:=RingHom.mem_ker.mp (hle hM)
  rwa[map_sub,map_mul,sub_eq_zero] at he)
 have he (A:MvPolynomial Coord E):φ (N.differential d A)=φ N.D*δ (φ A):=by
  have h₀:=RingHom.mem_ker.mp (hle (h A))
  rw[map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
  exact mul_left_cancel₀ hm' h₀.symm
 have hn':φ N.D≠0:=hn
 have hg:Orbit φ N d δ:=by
  refine⟨he,hn',mul_left_cancel₀ hn' ?_⟩
  rw[←he,show N.differential d N.D=N.D*N.R from hN,map_mul]
 exact hδ.mid_check_iff hg hv hc b ι u hy hlen
end Aster71
end
section CoupledOrbitRank
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable [Algebra k F] [Infinite E]
theorem MidReconstruction.coupled_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s) (hw:∀j,j≠0→1≤W j) (hs:0<s)
  (hR:R∈RingHom.ker φ) (hR':ShortEq k R)
  (hcut:Trace.Cut k (RingHom.ker φ) ((scalarMotion d R).differential d)
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 apply hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
 intro p hp'
 rw[RingHom.mem_ker] at hp' ⊢
 rw[hor.coeff,hp',map_zero,mul_zero]
end Aster71
end
end CoupledOrbitRank
section UnitQuinticTangent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem graph_tangent_small [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:Controlled B D T j s v) (hz:affineDegree P≤40000)
  (hs:76≤ s) (hv:62≤v) (hf:37500≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.excess
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
   exact_mod_cast hl
  exact load_unit h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
   have hd:=h.impose hc hf' (k:=5500) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.graph_long [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 37500)
  {i:Coord} (hjet:JetData f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.surface≤75417)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤588) (hl:l≤22000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤163620) (extra:v₀<76→s≤548∧affineDegree G≤148500) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤303)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18850)) (M.mid_check d b ι u n r.x)):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 change b.d≤18850 at hb
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 change r.wt b.d<r.surface*(r.x-18850) at hc'
 generalize hδ:(18850:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:540*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75417*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.graph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
 let budget:ℕ:=if 76≤v₀ then 83000 else 76600
 by_cases hmid:affineDegree D≤budget*affineDegree G
 · exact h.square_tangent hc hp hd hle ht hgd
    (le_of_not_ge hz) (by
     unfold budget at hmid
     split at hmid
     · exact Or.inl ⟨by simpa using hmid,by omega⟩
     exact Or.inr ⟨(extra (by omega)).2,by simpa using hmid⟩) hs hv (by decide)
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤540*t*budget:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  by_cases h:76≤v₀
  · rw[show budget=83000 by simp[budget,h]]
    exact(total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by clear * - ht' hlen; omega))
  rw[show budget=76600 by simp[budget,h]]
  exact(total_of_cap hh).trans ((Nat.mul_le_mul hw (extra (by omega)).1).trans (by omega))
 calc
  _≤((540*t*budget:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=((540*t:ℕ):ℚ)*(budget*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem Trace.graph_closed (h:Trace B₀ D T j₀ l s v₀ 37500)
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hsp:(scalarMotion d R).Small B₀.T 259)
  (htan:Tangent ((scalarMotion d R).differential d) D)
  (hsing:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.speeds.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point D h.prime
 have hD:φ (scalarMotion d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh htan hD (by rw[Aster71.scalar_rate,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.sites z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.excess (load_unit h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤37500 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.fresh hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase hjet rfl hreg hs h.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 1 (4*L):=by
  refine g.coupled_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<259) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq (by decide) he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.excess
 refine cap_mono hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.chart E) (RingHom.ker φ) 1:=by
  apply Box.grow_coeff hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
theorem Trace.graph_absurd [CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀) (hι:ι=(lifted E).comp κ₀) (hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.surface≤75417) (hl:l≤22000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:76≤ s) (hv:62≤v₀) (hs':s≤588)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤163620) (extra:v₀<76→s≤548∧affineDegree G≤148500)
  {M:Motion E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (scalarMotion d R))
  (hsp:(scalarMotion d R).Small B₀.T 259)
  (hreg:∀z∈T,(scalarMotion d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤303)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:ShortEq k R) (hUk:ShortEq k U) (hVk:ShortEq k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((scalarMotion d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500)
  (hnc:M.mid_check d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:Still (M.differential d) D (540*(r.x-18850))
   (M.mid_check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=incident D T j₀
 have hY:U₁⊆T:=incident_sub
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.excess
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (load_unit hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.sites y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(scalarMotion d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.graph_long hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd extra hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.bounds
 have hcD:=(hcros.coupled_check h.prime hle hmD hsD hc' (by rw[show M.differential d M.D=M.D*M.R from hM,sub_self];exact G.zero_mem) (Aster71.scalar_rate d R)
  (show M.value=(scalarMotion d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.graph_closed hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=prime_second hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end Aster71
end
/- Tangency at the lower surface threshold for the derivative graph. A
   degree-210 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem Heavy.graph_scalar_tangent [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hc:Controlled B D T j s v)
  (hp:10000<p) (hr:20000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤303)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤540∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.impose hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤210
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤210:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤303:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤540:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem Heavy.graph_implies_tangent [CharP E p] [Infinite E]
  (h:Heavy B P T j s v l c m) (hs:Speeds B l s v) (hp:10000<p)
  (hr:20000≤ m)
  {M:Motion E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤303)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤303)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤540 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.graph_scalar_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
  (hQ.ordinary.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩
end Aster71
end
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 20000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCut of JetData.graph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
theorem PolyBox.graph_short (h:PolyBox k w₀ R)
  (hw:w₀≤1100000000) (ht:R.totalDegree≤303):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤303:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1212,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (303*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.graph_short (h:Derived d R S) (hd:NaturalDeriv k d)
  (hR:PolyBox k w₀ R) (hw:w₀≤1100000000) (ht:R.totalDegree≤303):
  ShortEq k S:=(h.polyBox hd hR).graph_short hw (h.total ht)
end Aster71
end
section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:MidRate} {basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure GraphStable (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:MidRate) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) 20000
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 259
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem GraphStable.reconstruct (h:GraphStable P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤22000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[Aster71.scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:(2:ℚ)≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have:=hr.bounds.2.2.2.1
  exact_mod_cast (show 2*l≤r.c+1 by omega)
 have h₂:(1:ℚ)/2≤(20000:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity)]
  have h₃:(l:ℚ)≤22000:=by exact_mod_cast ht
  linarith
 have hm:=h.heavy.moving (show(1:ℚ)≤_ from le_trans (by norm_num:(1:ℚ)≤2*(1/2))
  (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end GraphGuardProof
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord} {f:Family} {b:f.MidBasis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:MidRate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem graph_scale_price (c r l q v:ℕ) (L C₀:ℚ)
  (hc:95000≤c) (hr:20000≤r) (hl:0<l)
  (hs:l=3*q) (hv:0<v) (hp:0<L) (he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(20000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*20000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem GraphStable.closed (h:GraphStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:62≤v₀) (hl:l≤22000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:20000≤20000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*(259:ℚ)*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<259) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(62:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply graph_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem graph_separate [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (he:Speeds B l s v) (hs:76≤ s) (hmax:s≤588) (hv:62≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hsv:v≤ s) (hb:188≤ s) (hb':b≤303) (hw:w≤132) (hwv:62≤v)
  (mode:(2*(b-1)≤ s∧2*(w-3)+1≤v)∨(444≤ s∧199≤v))
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤540) (hfw:WeightCap Fin.val 235 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,Tariff B s v L 161 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((scalarMotion d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=exact_elim hq hu hF
 have pd:=Projection.base_dim hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':WeightCap Fin.val w Q:=hl.index
 have h₁:=order_cap hq'
 have h₂:=order_cap hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤235 at h₂
 have hfull:Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤78 by omega)
    clear * - hs hmax hsv hb hb' hw mode h₁ this; omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤78 by omega)
    clear * - hs hmax hv hsv hb hw mode h₁ this; omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=eliminate hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=total_of_cap H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤161*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end
end UnitQuinticTangent
end
