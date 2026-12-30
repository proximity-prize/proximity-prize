import ProximityPrize.SubmissionLower.FarePoint7112
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def field : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def V : ℚ := 92151602049024/682029720077824
def gap : ℚ := 17/10000
def v : ℚ := 25063/1000000
def c : ℚ := 89/10*v
def rev (p : Tariff) (E : ℚ) := rat 200 p.hi * 4*A*V*E^2/(gap*field)
def forward (E : ℚ) := gap*scale/(4*B*V*field*E^2)
def rect (a : ℚ) := 89/10*11/1158*a
def off (a : ℚ) := c*(v+1/1158)*a
def unitFee (a u : ℚ) := max (rect a/u) (c+off a/u)
def tax (u n n' H : ℚ) := 35*n' + n + 710000000*gap*u*H
def bill (a u n n' H : ℚ) := unitFee a u*field*n + tax u n n' H

def Ready (p : Tariff) (E : ℚ) : Prop :=
  0 < E ∧ 0 < p.rect ∧ 0 < p.goal ∧
  rect (rev p E) * 100000000 ≤ p.rect ∧ c * 100000 ≤ p.slope ∧
  off (rev p E) * 100000000 ≤ p.rel ∧ p.goal ≤ 1000000*forward E ∧ rev p E ≤ 1 ∧
  rat 200 p.hi * (4*B*V*E^2) ≤ 8/1000 * field * gap
instance (p : Tariff) (E : ℚ) : Decidable (Ready p E) := by unfold Ready; infer_instance

theorem field_pos : 0 < field := by norm_num [field]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem test : Rect.Test 11 3 v := by constructor <;> norm_num [v]
theorem c_pos : 0 < c := by norm_num [c,v]
theorem nonneg (p : Tariff) (E : ℚ) : 0 ≤ rev p E := by
  unfold rev rat A V gap field
  positivity
theorem baseFee (a u : ℚ) (ha : 0 ≤ a) (hu : 0 < u) : c ≤ unitFee a u :=
  le_trans (le_add_of_nonneg_right (div_nonneg
    (show 0 ≤ off a by unfold off c v; positivity) hu.le)) (le_max_right ..)

variable {p : Tariff} {E a u n n' H N r y : ℚ}
theorem fee_step (ha : 0 ≤ a) (hy : 0 < y) (hu : y ≤ u) : unitFee a u ≤ unitFee a y := by
  apply max_le_max
  · exact div_le_div_of_nonneg_left (by unfold rect;positivity) hy hu
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold off c v;positivity) hy hu)

theorem limitAt (h : Ready p E) (hy : 0 < y) :
    y^2*p.goal / max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100) * unitFee (rev p E) y
      ≤ y * forward E := by
  obtain ⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩ := h
  have hp' : 0 < (p.rect:ℚ) := by exact_mod_cast hp
  let d := max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)
  have hd : 0 < d := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hx : 1000000*y*unitFee (rev p E) y ≤ d := by
    unfold unitFee
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 1000000*y)]
    apply max_le_max
    · field_simp
      linarith only [h₁]
    rw [mul_add,show (1000000*y)*(off (rev p E)/y) = 1000000*off (rev p E) by field_simp]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hb := c_pos.trans_le (baseFee _ _ (nonneg p E) hy)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]

theorem payLine (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n) :
    p.limit r * (unitFee (rev p E) u*field*n/scale) ≤ u*gap*n/(4*B*V*E^2) := by
  have hy : 0 < r+gap := by unfold gap;positivity
  have he := h.1
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    have hm : 0 ≤ max (p.rect/100:ℚ) (10*p.slope*(r+gap)+p.rel/100) :=
      le_trans (by positivity) (le_max_left _ _)
    exact div_nonneg (by positivity) hm
  have hs : p.limit r * unitFee (rev p E) u ≤ u*forward E := by
    apply le_trans (mul_le_mul_of_nonneg_left (fee_step (nonneg p E) hy hu) hz)
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    exact (limitAt h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
  have hb : 0 < 4*B*V*E^2 := by unfold B V;positivity
  calc
    _ = p.limit r * unitFee (rev p E) u * (field*n/scale) := by ring
    _ ≤ u*forward E * (field*n/scale) := mul_le_mul_of_nonneg_right hs
      (div_nonneg (mul_nonneg field_pos.le hn) scale_pos.le)
    _ = _ := by
      unfold forward
      have := field_pos
      have := scale_pos
      have hB : 0 < B := by norm_num [B]
      have hV : 0 < V := by norm_num [V]
      field_simp
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
set_option maxHeartbeats 3200000
set_option maxRecDepth 31000
structure Caps (a u n n' H : ℚ) : Prop where
  pos : 0 ≤ a
  low : a ≤ 1
  time : 171/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ a*field

variable {a u n n' H N m j δ : ℚ}

theorem Caps.live (h : Caps a u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.loss (h : Caps a u n n' H) : (51531/5)*H ≤ 710000000*gap*u*H := by
  apply mul_le_mul_of_nonneg_right _ h.height
  unfold gap
  linarith only [h.time]
theorem Caps.main (h : Caps a u n n' H) : 0 ≤ unitFee a u*field*n :=
  mul_nonneg (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le) h.degree.le
theorem Caps.value (h : Caps a u n n' H) : (51531/5)*H ≤ bill a u n n' H := by
  unfold bill tax
  linarith only [h.main,h.loss,h.reverse,h.degree]
theorem Caps.seed (h : Caps a u n n' H) : field*3*n/1158+n' ≤ bill a u n n' H := by
  have hf : 3/1158 ≤ unitFee a u := le_trans (by norm_num [c,v]) (baseFee _ _ h.pos h.live)
  have hg := mul_le_mul_of_nonneg_right hf (mul_nonneg field_pos.le h.degree.le)
  unfold bill tax
  linarith only [hg,h.reverse,h.degree,h.loss,h.height]

theorem Caps.small (h : Caps a u n n' H) (he : field*n ≤ n') : n ≤ 1158 := by
  have hr := (mul_le_mul_of_nonneg_left he h.live.le).trans
    (h.cap.trans (mul_le_mul_of_nonneg_right h.low field_pos.le))
  have hx := mul_le_mul_of_nonneg_right h.time (mul_nonneg field_pos.le h.degree.le)
  unfold field at hr hx
  linarith only [hr,hx]

theorem Caps.rectangle (h : Caps a u n n' H) :
    89/10*(11*n*n'/1158+1158*H) ≤ bill a u n n' H := by
  have h₀ : 89/10*11*n'/1158 ≤ unitFee a u * field := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
    rw [div_mul_eq_mul_div _ u field]
    apply (le_div_iff₀ h.live).mpr
    unfold rect
    linarith only [h.cap,mul_nonneg h.pos field_pos.le]
  unfold bill tax
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1158 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    j*δ ≤ (v+1/1158)*v*n*n' + v*(1158/11)*n' + (5/2)*v*(1158/11)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ m := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : m*j+m ≤ (v+1/1158)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1158/11 := by linarith only [hn.vertical]
  have h₄ : m*j+m+j ≤ (5/2)*v*n := by
    have hx := hn.horizontal
    have hu := hn.area
    unfold v at hu ⊢
    linarith only [hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
  have h₅ := mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
    (mul_nonneg (by positivity) h.degree.le)
  have h₆ := mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
  have h₇ := mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
    (mul_nonneg (by positivity) h.degree.le)
  apply le_of_mul_le_mul_right _ h.degree
  linarith only [mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
    mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]

theorem Caps.relation (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1158 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    89/10*j*(field*m+δ)+j ≤ bill a u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area field_pos.le
  have h₂ : off a/u*field ≥ c*(v+1/1158)*n' := by
    rw [ge_iff_le,div_mul_eq_mul_div]
    apply (le_div_iff₀ h.live).mpr
    have hx : 0 ≤ c*(v+1/1158) := by norm_num [c,v]
    unfold off
    linarith only [mul_le_mul_of_nonneg_left h.cap hx]
  have h₃ : j ≤ n := by
    have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ j by linarith only [hj])
    have h₅ := mul_le_mul_of_nonneg_right test.small.le h.degree.le
    linarith only [h₄,h₅,hn.area,h.degree]
  have h₄ := mul_le_mul_of_nonneg_right
    (show c + off a/u ≤ unitFee a u from le_max_right ..) (mul_nonneg field_pos.le h.degree.le)
  have h₅ := mul_le_mul_of_nonneg_right h₂ h.degree.le
  unfold c at h₄ h₅
  unfold v at h₀ h₁ h₄ h₅
  unfold bill tax
  linarith only [h₀,h₁,h₃,h₄,h₅,h.loss,h.height,h.reverse]

theorem Caps.lift (h : Caps a u n n' H) {n₁ : ℚ} (hp : 0 < n₁) (hle : n₁ ≤ n) :
    Caps a u n₁ n' H ∧ bill a u n₁ n' H ≤ bill a u n n' H := by
  refine ⟨{h with degree:=hp},?_⟩
  have ht := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le)
  unfold bill tax
  linarith only [ht,hle]
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual (val)
variable {p : Tariff} {E u n n' H N r : ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

theorem Ready.financed (h : Ready p E) (hu : 171/20000 ≤ u)
    (hn : 0 < n) (hr : 0 ≤ n') (hh : 0 ≤ H)
    (hq : u*gap*(n/(4*B*V*E^2)) ≤ rat 200 p.hi)
    (hq' : u*gap*(n'/(4*A*V*E^2)) ≤ rat 200 p.hi) :
    n < field ∧ Caps (rev p E) u n n' H := by
  obtain ⟨he,_,_,_,_,_,_,ha,hf⟩ := h
  have bg : 0 < 4*B*V*E^2 := by unfold B V; positivity
  have ag : 0 < 4*A*V*E^2 := by unfold A V; positivity
  rw [← mul_div_assoc,div_le_iff₀ bg] at hq
  rw [← mul_div_assoc,div_le_iff₀ ag] at hq'
  refine ⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
  · have hl := hq.trans hf
    unfold gap at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hu hn.le,field_pos]
  have hg : 0 < gap := by norm_num [gap]
  unfold rev
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg field_pos)]
  linarith only [mul_le_mul_of_nonneg_right hq' field_pos.le]

theorem Ready.adjust (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n)
    (hb : N ≤ bill (rev p E) u n n' H) :
    p.limit r * ((N-tax u n n' H)/scale) ≤ u*gap*(n/(4*B*V*E^2)) := by
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  rw [← mul_div_assoc (u*gap) n]
  apply le_trans _ (payLine h hr hu hn)
  apply mul_le_mul_of_nonneg_left _ hz
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) scale_pos.le
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
set_option maxHeartbeats 2500000
namespace Iris71.Certificate.Corridor.Auction.Lines
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1158 → N ≤ (51531/5)*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1158 → N ≤ (51531/5)*H
  span : let A := breadth 11 (finrank k E) 1158
    support k α β A 1158 = ⊤ → N ≤ 89/10*(A*n'+1158*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ field*horizontal F+n' ∨ n' = field*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 11 v 1158 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u a : ℚ}
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps a u (finrank k E) n' H) : N ≤ bill a u (finrank k E) n' H := by
  rcases test.alternative (by decide : (0:ℕ) < 1158) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply le_trans _ hc.rectangle
    have hh := h.span h₀
    have hl : (breadth 11 (finrank k E) 1158 : ℚ) ≤ 11*finrank k E/1158 := by
      unfold breadth
      push_cast
      exact Nat.floor_le (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hl hc.reverse]
  rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
  · rcases h.seed F hp hf hz with he|he
    · apply le_trans _ hc.seed
      push_cast at ha
      linarith only [he,mul_le_mul_of_nonneg_left ha field_pos.le]
    · apply le_trans _ hc.value
      exact h.small (by exact_mod_cast hc.small he.ge)
  rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
  · apply le_trans _ hc.value
    apply h.value F hp hf hz hj
    have hh : (F.natDegree : ℚ) ≤ 1158 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end Iris71.Certificate.Corridor.Auction.Lines
end
namespace Iris71.Certificate.Corridor.Auction
def Fitted (p : QuotePanel) (i : Bin) (b : Scheme) (E : ℚ) : Prop :=
  p.sheet.law.hi = i.hi ∧ p.sheet.rate = b ∧ p.stop = i.stop ∧ p.well = true ∧
  Licensed p.sheet.book ∧ p.indexed = true ∧ Lines.Ready p.sheet.law E ∧ Verified p

end Iris71.Certificate.Corridor.Auction
