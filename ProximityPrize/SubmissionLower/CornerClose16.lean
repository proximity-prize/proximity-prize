import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.CornerFence16
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.CornerBooks1
import ProximityPrize.SubmissionLower.CornerBooks3
import ProximityPrize.SubmissionLower.PeakLegacy7114
import ProximityPrize.SubmissionLower.CornerWindow16
import ProximityPrize.SubmissionLower.RevisedClosing
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
/- The interpolation threshold adds two to both side lengths. Use one
   unit of this slack in the vertical direction. The actual support still
   has height 1158, while the breadth and narrow alternative use 1159. -/
section
noncomputable section
open Polynomial Finset Module
open scoped Polynomial.Bivariate
namespace Iris71.Rect
variable {c s v : ℚ} {n J : ℕ}
variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
variable {α β : E}
theorem Test.shorter (h : Test c s v) (hJ : 0 < J)
    (hgen : Algebra.adjoin k ({α,β} : Set E) = ⊤) :
    support k α β (breadth c (finrank k E) J) (J-1) = ⊤ ∨
    ∃ F : k[X][Y], Prime F ∧ aevalAeval α β F = 0 ∧
      ((F.natDegree = 0 ∧ (horizontal F : ℚ)*J ≤ s*finrank k E) ∨
        (0 < F.natDegree ∧ Narrow c v J (finrank k E) (horizontal F) F.natDegree ∧
        finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
          horizontal F*F.natDegree+horizontal F+F.natDegree)) := by
  let n := finrank k E
  let A := breadth c n J
  have hn : 0 < (n : ℚ) := Nat.cast_pos.mpr finrank_pos
  have hj : 0 < (J : ℚ) := Nat.cast_pos.mpr hJ
  obtain ⟨d,w,hd,hw,hd',hw',hsize⟩ := h.box hJ n
  obtain ⟨F,hp,hgrid,hf⟩ := prime_grid α β hsize
  have ha : (horizontal F : ℚ)*J ≤ s*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.1) hj.le).trans hd'
  rcases Nat.eq_zero_or_pos F.natDegree with hz|hz
  · exact .inr ⟨F,hp,hf,.inl ⟨hz,ha⟩⟩
  have hv : (F.natDegree : ℚ)*s ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgrid.2)
      (show 0 ≤ s by linarith only [h.width])).trans hw'
  by_cases hcut : n+2*horizontal F*F.natDegree <
      (A+2)*F.natDegree+(J-1+2)*horizontal F
  · exact .inl (interpolation hp hf hz (by have := hgrid.2; omega)
      ((hgrid.1.trans hd).trans (Nat.le_succ _)) hgen hcut)
  have h₀ : (A+2 : ℚ)*F.natDegree+((↑(J-1 : ℕ):ℚ)+2)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by exact_mod_cast le_of_not_gt hcut
  rw [Nat.cast_sub hJ,Nat.cast_one] at h₀
  have h₁ : (A+2 : ℚ)*F.natDegree+(J : ℚ)*horizontal F ≤
      n+2*(horizontal F : ℚ)*F.natDegree := by
    linarith only [h₀,Nat.cast_nonneg (α := ℚ) (horizontal F)]
  have hh := h.thin hn hj (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hv (h.cap hJ n) h₁
  have h₂ : 2*(horizontal F : ℚ)*F.natDegree < n := by
    linarith only [hh.area,mul_lt_mul_of_pos_right h.small hn]
  exact .inr ⟨F,hp,hf,.inr ⟨hz,hh,evalGrid_rank hp hz hf hgen (by exact_mod_cast h₂)⟩⟩
end Iris71.Rect
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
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
def rect (a : ℚ) := 89/10*11/1159*a
def off (a : ℚ) := c*(v+1/1159)*a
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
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
theorem Caps.seed (h : Caps a u n n' H) : field*3*n/1159+n' ≤ bill a u n n' H := by
  have hf : 3/1159 ≤ unitFee a u := le_trans (by norm_num [c,v]) (baseFee _ _ h.pos h.live)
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
    89/10*(11*n*n'/1159+1158*H) ≤ bill a u n n' H := by
  have h₀ : 89/10*11*n'/1159 ≤ unitFee a u * field := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
    rw [div_mul_eq_mul_div _ u field]
    apply (le_div_iff₀ h.live).mpr
    unfold rect
    linarith only [h.cap,mul_nonneg h.pos field_pos.le]
  unfold bill tax
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1159 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    j*δ ≤ (v+1/1159)*v*n*n' + v*(1159/11)*n' + (5/2)*v*(1159/11)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ m := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : m*j+m ≤ (v+1/1159)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1159/11 := by linarith only [hn.vertical]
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
    (hn : Rect.Narrow 11 v 1159 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    89/10*j*(field*m+δ)+j ≤ bill a u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area field_pos.le
  have h₂ : off a/u*field ≥ c*(v+1/1159)*n' := by
    rw [ge_iff_le,div_mul_eq_mul_div]
    apply (le_div_iff₀ h.live).mpr
    have hx : 0 ≤ c*(v+1/1159) := by norm_num [c,v]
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.CornerLines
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
end Iris71.Certificate.Corridor.Auction.CornerLines
end
noncomputable section
set_option maxHeartbeats 2500000
namespace Iris71.Certificate.Corridor.Auction.CornerLines
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1158 → N ≤ (51531/5)*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1159 → N ≤ (51531/5)*H
  span : let A := breadth 11 (finrank k E) 1159
    support k α β A 1158 = ⊤ → N ≤ 89/10*(A*n'+1158*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ field*horizontal F+n' ∨ n' = field*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 11 v 1159 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u a : ℚ}
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps a u (finrank k E) n' H) : N ≤ bill a u (finrank k E) n' H := by
  rcases test.shorter (by decide : (0:ℕ) < 1159) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply le_trans _ hc.rectangle
    have hh := h.span h₀
    have hl : (breadth 11 (finrank k E) 1159 : ℚ) ≤ 11*finrank k E/1159 := by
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
    have hh : (F.natDegree : ℚ) ≤ 1159 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end Iris71.Certificate.Corridor.Auction.CornerLines
end
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked72.rect_priceCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 11 (finrank (Generic 1) F) 1159) 1158 = ⊤) :
    let b := Rect.breadth 11 (finrank (Generic 1) F) 1159
    (Γ.card : ℚ) ≤ 89/10 * (b*lineR J+1158*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Certificate.Corridor.Auction.CornerLines.test.cap (J:=1159) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1158 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span1158 e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price72 h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {a u : ℚ}
theorem Marked72.receiptCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Certificate.Corridor.Auction.CornerLines.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_priceCorner hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    change (Γ.card:ℚ) ≤ Census.p*horizontal P+lineR J
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked72.boundCorner (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hc : Certificate.Corridor.Auction.CornerLines.Caps a u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.CornerLines.bill a u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    obtain ⟨hsmall,hbill⟩ := hc.lift (Nat.cast_pos.mpr finrank_pos) hm
    exact ((h.receiptCorner hf hx hy hg hd hr).bound hsmall).trans hbill
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1158 := by
      rw [← hf.degree]
      exact hc.small hd
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
theorem Marked72.censusCorner (h : Marked72 J G w Γ) {a u : ℚ}
    (hc : Certificate.Corridor.Auction.CornerLines.Caps a u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.CornerLines.bill a u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.boundCorner hf hc (h.relation hf)
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {E : ℚ}
variable {M G C f : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ r : ℚ}
namespace CornerLines
def due (P : Projection) (E τ : ℚ) (J : Ideal R) :=
  P.payment E (value 170000) τ J 0
def charge (J : Ideal R) (τ : ℚ) := tax (τ+gap) (lineN J) (lineR J) (lineH J)
def adjusted (J : Ideal R) (τ : ℚ) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem value_eq : value 170000 = gap := by norm_num [value,rat,gap]
theorem regular (hr : Ready p.sheet.law E) (hp : Packet72 g w t h)
    (lo : 1004 ≤ h) (hi : h ≤ 5505) (hg : Γ ⊆ t)
    (hl : Line J) (hon : On g w J Γ) (ht : value 900000 ≤ τ+value 215000)
    (hf : due firstProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hb : due secondProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hr₀ : 0 < r) (hr₁ : r ≤ τ) :
    p.sheet.law.limit r * adjusted J τ Γ ≤ due firstProjection E τ J := by
  have hu : 171/20000 ≤ τ+gap := by
    norm_num [value,rat] at ht
    unfold gap
    linarith only [ht]
  have hn : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hl.prime hl.size hl.seed)
  have hn' : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hl.size.le
  unfold due at hf hb ⊢
  rw [value_eq] at hf hb ⊢
  change (τ+gap)*gap*(lineN J/(4*B*V*E^2)) ≤ _ at hf
  change (τ+gap)*gap*(lineR J/(4*A*V*E^2)) ≤ _ at hb
  change _ ≤ (τ+gap)*gap*(lineN J/(4*B*V*E^2))
  obtain ⟨hs,hc⟩ := hr.financed hu hn hn' (lineH_nn hl.size.le) hf hb
  have small : lineN J < p7000 := by norm_num [p7000,field] at hs ⊢; exact hs
  have hmarked : Marked72 J g w Γ := ⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
    small,hon,t,h,hp,lo,hi,hg⟩
  have hbill := hmarked.censusCorner hc
  unfold adjusted charge
  rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (lineN J) (lineR J) (lineH J))/scale) 0 with hz|hz
  · rw [max_eq_left hz,mul_zero]
    have hh : 0 < τ+gap := hc.live
    have he := hr.1
    have hg' : 0 < gap := by norm_num [gap]
    have hd : 0 < 4*B*V*E^2 := by unfold B V; positivity
    positivity
  rw [max_eq_right hz]
  exact hr.adjust hr₀ (add_le_add_left hr₁ _) hn.le hbill

def LinePaid (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5)) (C : ℕ)
    (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop :=
  ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 0 →
    ∀ Γ ⊆ t, On g w J Γ → value 900000 ≤ c.hours J + value 215000 →
    ∀ r, 0 < r → r ≤ c.hours J →
    p.sheet.law.limit r * adjusted J (c.hours J) Γ ≤ due firstProjection E (c.hours J) J

theorem pricedList {ls : List Bin} (hp : Packet72 g w t h) (lo : 1004 ≤ h) (hi : h ≤ 5505)
    (s : Selection N G C E L f ls i j) (hh : p.sheet.law.hi = i.hi) (hr : Ready p.sheet.law E) :
    LinePaid g w t N C i j E p := by
  intro c J hj hd Γ hg hon ht r hr₀ hr₁
  have hc := c.valid J hj
  rw [hd] at hc
  have hl : Line J := (hc.resolve_right (by simp)).2
  have bound (P : Projection) (hq : c.due P E < rat 200 i.hi) :
      due P E (c.hours J) J ≤ rat 200 p.sheet.law.hi := by
    rw [hh]
    unfold due
    apply le_trans _ hq.le
    unfold Children.due
    have hnn (a) (ha : a ∈ c.nodes) :=
      P.pay_nn hr.1 (show 0 ≤ value 170000 by norm_num [value,rat]) (c.nonneg a ha) (c.valid a ha)
    have hy := single_le_sum hnn hj
    rw [hd] at hy
    exact hy
  obtain ⟨hf,hb⟩ := max_lt_iff.mp (c.bothList s)
  exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁
end CornerLines
end Iris71.Certificate.Corridor.Auction
end
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical

open Iris71.Census Iris71.Link Iris71.Dual
def venueCorner (i : Bin) : Concert :=
  if i.lo = 0 then cellC0 else
  if i.lo = 2200 then cellC1 else
  if i.lo = 3800 then cellC2 else
  if i.lo = 4600 then cellC3 else
  if i.lo = 5050 then cellC4 else
  if i.lo = 5350 then cellC5 else
  if i.lo = 5600 then cellC6 else
  if i.lo = 5800 then cellC7 else
  if i.lo = 5960 then cellC8 else
  if i.lo = 6120 then cellC9 else
  if i.lo = 6320 then cellC10 else
  if i.lo = 6540 then cellC11 else
  if i.lo = 6780 then cellC12 else
  if i.lo = 7050 then cellC13 else
  cellC14
def saleCorner (i : Bin) : Scheme :=
  if i.lo = 0 then lotsC0 else
  if i.lo = 2200 then lotsC1 else
  if i.lo = 3800 then lotsC2 else
  if i.lo = 4600 then lotsC3 else
  if i.lo = 5050 then lotsC4 else
  if i.lo = 5350 then lotsC5 else
  if i.lo = 5600 then lotsC6 else
  if i.lo = 5800 then lotsC7 else
  if i.lo = 5960 then lotsC8 else
  if i.lo = 6120 then lotsC9 else
  if i.lo = 6320 then lotsC10 else
  if i.lo = 6540 then lotsC11 else
  if i.lo = 6780 then lotsC12 else
  if i.lo = 7050 then lotsC13 else
  lotsC14
structure ReadyCorner (i : Bin) : Prop where
  good : Certified (venueCorner i)
  sale_eq : (venueCorner i).core.sheet.rate = saleCorner i
  high : (venueCorner i).core.sheet.law.hi = i.hi
  stop : (venueCorner i).stop = i.stop

structure TermsCheckedCorner (b : QuotePanel) : Prop where
  ok : b.well = true
  lines : CornerLines.Ready b.sheet.law (14974/1000)
  frame : Sheets.GoodFrame b.sheet.law.phase (14974/1000)
  upper : b.sheet.law.hi ≤ 8420
  initial : 11026 ≤ b.sheet.law.phase.L₀
  side : 30932 ≤ b.sheet.law.phase.L
  base : 2*(59868+11026) ≤ b.sheet.law.phase.L₂

def SpecsCorner (i : Bin) := Numbers72 (venueCorner i).core.sheet.law ∧ Ends72 (venueCorner i).panel
def LastCorner (i : Bin) : Prop :=
  let s := (venueCorner i).core.sheet
  (s.row s.n).C ≤ 1200*unit ∧ (s.row s.n).G ≤ 620*unit ∧
  (s.row s.n).H ≤ 595*unit ∧ (s.row s.n).J ≤ 595*unit
def EnrolledCorner (i : Bin) : Prop := ∃ m g0, StampedCorner m g0 i (venueCorner i).core.sheet
private theorem prependCorner {F : Bin → Prop} {i : Bin} {l : List Bin}
    (h : F i) (t : ∀ j ∈ l, F j) : ∀ j ∈ i::l, F j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj
theorem all_readyCorner : ∀ i ∈ cb0 :: cornerLane, ReadyCorner i := by
  exact
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb0) ⟨sealC0,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb1) ⟨sealC1,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb2) ⟨sealC2,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb3) ⟨sealC3,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb4) ⟨sealC4,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb5) ⟨sealC5,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb6) ⟨sealC6,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb7) ⟨sealC7,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb8) ⟨sealC8,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb9) ⟨sealC9,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb10) ⟨sealC10,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb11) ⟨sealC11,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb12) ⟨sealC12,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb13) ⟨sealC13,rfl,rfl,rfl⟩ <|
    prependCorner (F:=fun i => ReadyCorner i) (i:=cb14) ⟨sealC14,rfl,rfl,rfl⟩ <|
    fun _ h => by simp at h
theorem all_termsCorner : ∀ i ∈ cb0 :: cornerLane, TermsCheckedCorner (venueCorner i).panel := by
  exact
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb0) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb1) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb2) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb3) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb4) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb5) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb6) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb7) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb8) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb9) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb10) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb11) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb12) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb13) (by constructor <;> decide +kernel) <|
    prependCorner (F:=fun i => TermsCheckedCorner (venueCorner i).panel) (i:=cb14) (by constructor <;> decide +kernel) <|
    fun _ h => by simp at h
theorem specsCorner : ∀ i ∈ cb0 :: cornerLane, SpecsCorner i := by
  exact
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb0) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb1) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb2) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb3) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb4) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb5) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb6) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb7) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb8) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb9) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb10) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb11) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb12) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb13) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    prependCorner (F:=fun i => SpecsCorner i) (i:=cb14) ⟨⟨balancePeak,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPeak⟩,by decide +kernel⟩ <|
    fun _ h => by simp at h
theorem lastCorner : ∀ i ∈ cb0 :: cornerLane, LastCorner i := by
  exact
    prependCorner (F:=fun i => LastCorner i) (i:=cb0) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb1) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb2) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb3) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb4) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb5) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb6) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb7) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb8) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb9) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb10) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb11) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb12) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb13) (by unfold LastCorner;dsimp only;decide +kernel) <|
    prependCorner (F:=fun i => LastCorner i) (i:=cb14) (by unfold LastCorner;dsimp only;decide +kernel) <|
    fun _ h => by simp at h
theorem layoutsCorner : ∀ i ∈ cb0 :: cornerLane, CornerLayout (venueCorner i) := by
  exact
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb0) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb1) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb2) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb3) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb4) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb5) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb6) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb7) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb8) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb9) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb10) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb11) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb12) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb13) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    prependCorner (F:=fun i => CornerLayout (venueCorner i)) (i:=cb14) ⟨rfl,rfl,rfl,by decide +kernel⟩ <|
    fun _ h => by simp at h
theorem enrolledCorner : ∀ i ∈ cb0 :: cornerLane, EnrolledCorner i := by
  exact
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb0) ⟨pkgC0,g0C0,verifiedC0⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb1) ⟨pkgC1,g0C1,verifiedC1⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb2) ⟨pkgC2,g0C2,verifiedC2⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb3) ⟨pkgC3,g0C3,verifiedC3⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb4) ⟨pkgC4,g0C4,verifiedC4⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb5) ⟨pkgC5,g0C5,verifiedC5⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb6) ⟨pkgC6,g0C6,verifiedC6⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb7) ⟨pkgC7,g0C7,verifiedC7⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb8) ⟨pkgC8,g0C8,verifiedC8⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb9) ⟨pkgC9,g0C9,verifiedC9⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb10) ⟨pkgC10,g0C10,verifiedC10⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb11) ⟨pkgC11,g0C11,verifiedC11⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb12) ⟨pkgC12,g0C12,verifiedC12⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb13) ⟨pkgC13,g0C13,verifiedC13⟩ <|
    prependCorner (F:=fun i => EnrolledCorner i) (i:=cb14) ⟨pkgC14,g0C14,verifiedC14⟩ <|
    fun _ h => by simp at h
theorem physicalCorner : ∀ i ∈ cb0 :: cornerLane, Edge72.Pass 0 (venueCorner i).panel := by
  exact
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb0) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb1) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb2) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb3) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb4) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb5) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb6) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb7) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb8) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb9) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb10) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb11) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb12) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb13) (by decide +kernel) <|
    prependCorner (F:=fun i => Edge72.Pass 0 (venueCorner i).panel) (i:=cb14) (by decide +kernel) <|
    fun _ h => by simp at h
theorem auctionOkCorner : (cb0::cornerLane).all (fun i => legal (saleCorner i) i.hi (Settlement.cornerCost i)) = true := by decide +kernel
theorem quotesCorner {i : Bin} (hi : i ∈ cb0::cornerLane) {e : Entry} {z : ℚ}
    (h : Classified (venueCorner i) e z) :
    ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x (saleCorner i) := by
  rw [← (all_readyCorner i hi).sale_eq]
  exact (all_readyCorner i hi).good.award h
variable {N : Net Ω (Fin 5)} {G C h : ℕ} {L : Layers (value 11360328)}
variable {g : Decoders} {w : K} {t : Finset K} {i j : Bin}

theorem serviceCorner (pk : Packet72 g w t h) (lo : 1031 ≤ h) (hi : h ≤ 1165)
    (s : Selection N G C (14974/1000) L 5135242 (cb0::cornerLane) i j) :
    Service g w t N C i j (14974/1000) (venueCorner i).panel := by
  let p := (venueCorner i).panel
  have u : TermsCheckedCorner p := all_termsCorner i s.located.row
  have hh : p.sheet.law.hi = i.hi := (all_readyCorner i s.located.row).high
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have tune : Tuning72 p.sheet.law.phase h := by
    have := u.base
    refine ⟨by omega,by omega,?_,?_,by omega⟩
    · rw [hj];exact u.initial
    simpa only [jetFrame72,if_pos hi] using u.side
  refine ⟨CornerLines.pricedList pk (by omega) (by omega) s hh u.lines,?_⟩
  intro c J hj hd Γ hg hon e r hr he
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePay s c hj hd (hh.symm.trans_le u.upper) (by decide) hr he pk tune
    (Sheets.frame u.frame) hg hon
theorem TermsCheckedCorner.tuning {p : QuotePanel} {h : ℕ} (u : TermsCheckedCorner p)
    (lo : 1031 ≤ h) (hi : h ≤ 1165) : Tuning72 p.sheet.law.phase h := by
  have hj : jetCeiling71 h = 11026 := by simp [jetCeiling71,hi]
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  simpa only [jetFrame72,if_pos hi] using u.side
end Iris71.Certificate.Corridor.Auction.Peak
end
end
end

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {F : R} {Q : Motion}

private theorem linear_shape16 (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (h₂ : degreeOf 2 F ≠ 0) (hs : firstProjection.lens.magnitude F / Q.Y < Q.gain) :
    wt (jetF slots) F ≤ 1 ∧ wt (idxF slots) F = 2 ∧ wt (seedF slots 1) F ≤ 1 := by
  have h := (div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
  rw [hy] at h
  change 3/4 * intrinsic F +
    (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 1039/1000 * halfTop at h
  norm_num [halfTop] at h
  have ht := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by norm_num [topRate])).trans (high_factor F)
  unfold topRate at ht
  have hb : (0:ℚ) ≤ wt (seedF slots 1) F := Nat.cast_nonneg _
  have hx := Lens.linear_jet h₂ (show intrinsic F < 109/100 * topRate by
    unfold topRate
    linarith only [hb,h])
  refine ⟨hx, le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro d hd
    have hu := (Finset.le_sup (f:=jetF slots) hd).trans hx
    change d 0 + d 1 + d 2 ≤ 1 at hu
    change d 1 + 2*d 2 ≤ 2
    omega
  · have ha := Nat.pos_of_ne_zero h₂
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra hz
        rw [Finset.not_nonempty_iff_eq_empty] at hz
        simp [MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at ha
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1 + 2*d 2
    omega
  · by_contra! hc
    have hf : (2:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast Nat.succ_le_of_lt hc
    linarith only [ht,hf,h]

private theorem linear_size16 (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hm : ¬ Fixed F) (hf : SmallFactor F)
    (hx : wt (jetF slots) F ≤ 1) (hy : wt (idxF slots) F = 2)
    (hb : wt (seedF slots 1) F ≤ 1) (hsub : Δ ⊆ Γ)
    (hz : ∀ z ∈ Δ, MvPolynomial.aeval (point g w z) F = 0) :
    Δ.card ≤ 1002000000000000 := by
  obtain ⟨r,U,V,F₀,a,hc,hw,hd⟩ := p
  have ha := ((box_mem slots).mp hf).2.2 0
  change wt (seedF slots 0) F ≤ 3611999 at ha
  have he : 0 < wt (seedF slots 0) F + 2130706433 * wt (seedF slots 1) F := by
    rw [seed_wt,seed_wt]
    change 0 < degreeOf 3 F + 2130706433*degreeOf 4 F
    unfold Iris71.Geo.Fixed at hm
    omega
  have hg : ∀ z ∈ Δ, (g z).natDegree ≤ 132300 := by
    intro z h
    have := hc.degree z (hsub h)
    omega
  have hs := Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
    (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
    (hc.inj.mono (show (Δ : Set K) ⊆ Γ from fun _ h => hsub h))
    hg (fun z h => by have := hw z (hsub h); omega)
  omega

/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 14974/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    ∀ F : R, Prime F → ¬Fixed F → SmallFactor F → degreeOf 2 F ≠ 0 →
      Q.Y ≤ firstProjection.lens.magnitude F →
      firstProjection.lens.magnitude F / Q.Y < Q.gain →
      firstProjection.lens.magnitude F / Q.Y < firstProjection.lens.cutoff Q →
      ∀ I ⊆ U, (∀ P ∈ I, F ∈ id P ∧ weights P ≠ 0) →
      (∑ P ∈ I, weights P) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 := by
  intro F _ hm hf h₂ _ hq _ I hI hi
  obtain ⟨hx,ho,ht⟩ := linear_shape16 hy hg h₂ hq
  let map₀ := home N C i cut
  let B := I.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hi P hP).1
  have hsize := linear_size16 p hu hm hf hx ho ht hb hz
  have size : (∑ P ∈ I, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  have lower : (303/10000:ℚ)*(∑ P ∈ I, weights P) ≤ (B.card:ℚ)/Settlement.scale := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun P hp => cost P (hI hp)) size
  have upper : (B.card:ℚ) ≤ 1002000000000000 := by exact_mod_cast hsize
  rw [hv,hy]
  unfold Dual.V halfTop
  unfold Settlement.scale at lower
  linarith only [he,lower,upper]

end Iris71.Certificate.Corridor.Section
end

noncomputable section

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {P : Ideal R} {Q : Motion}
theorem Regular.full_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1039/1000)
    (he : 14974/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (hp : P ∈ sponsors N C i Δ cut)
    (cost : 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (cls : Iris71.Geo.Classified .full P) :
    firstProjection.lens.Rebates Q {P} id weights := by
  intro F prime hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
    · rw [h,sum_empty]
      have h₁ := zero_lt_one.trans Q.heavy
      have h₂ := Q.volume
      positivity
    have ha' : A = P := mem_singleton.mp (hI ha)
    subst A
    have lower := full_magnitude cls prime.ne_zero (hi P ha).1 h₂
    exact (((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw [hy];exact lower)).elim
  exact q.linear_rebate16 p hu hy hg he hv E pick weights {P}
    (singleton_subset_iff.mpr hp) (by intro P' hp'; rw [Finset.mem_singleton] at hp'; subst P'; exact cost)
    F prime hm hb h₂ hlo hq hc I hI hi
end Iris71.Certificate.Corridor.Section
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


theorem corner_screen : checkList (cb0::cornerLane) 11360328 14974 = true := by decide +kernel
structure CornerReport (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11360328))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : Ideal R → Bool
  z : Ideal R → ℚ
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (14974/1000) kept cut pick P).N)
  reg : Register N C (14974/1000) i (sponsors N C i kept cut) active (registerRow N C i (14974/1000) kept cut pick)
  src : FourSources Interval.billCorner N C L i (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick)
  grid : ∀ a ∈ (Peak.saleCorner i).lots, GridBound (sponsors N C i kept cut)
    (fun P => Peak.row (registerRow N C i (14974/1000) kept cut pick P) (z P) a.slot) a
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venueCorner i)
    (registerRow N C i (14974/1000) kept cut pick P) (z P)
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerReported : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (CornerReport N (c*1000) tab i t cut)

end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


structure CornerAllocation (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11360328))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  full : kept = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  z : Ideal R → ℚ
  dirs : ActiveDirections Interval.billCorner (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick)
  sites : ∀ P ∈ sponsors N C i kept cut,
    (registerRow N C i (14974/1000) kept cut pick P).g ≠ 0 →
      Weak.Site baseProjection Interval.billCorner.g P
  fifth : Peak.FifthCorner L i (sponsors N C i kept cut) (registerRow N C i (14974/1000) kept cut pick) z
  zbound : ∀ P ∈ sponsors N C i kept cut, z P ≤ 2*(registerRow N C i (14974/1000) kept cut pick P).H
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Classified (Peak.venueCorner i)
    (registerRow N C i (14974/1000) kept cut pick P) (z P)


theorem CornerAllocation.report {tab : Layers (value 11360328)}
    (r : CornerAllocation N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card) :
    Nonempty (CornerReport N C tab i Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub := r.full.subset
  have q : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  have inv := q.invoices u hn hh (d:=76142) (.inl ⟨by omega,rfl⟩) Interval.mgCorner
    (by norm_num [Interval.mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,Interval.mgCorner,Settlement.scale])
    (14974/1000) r.pick
  have reg := q.register (14974/1000) r.pick s.located.gap
  have sg : baseProjection.Rebates Interval.billCorner.g (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (14974/1000) r.kept cut r.pick P).g) := by
    apply Weak.rebates_g (ax:=isAxis)
      (by norm_num [Interval.billCorner,Interval.mgCorner,topRate]) rfl
      (by norm_num [Interval.billCorner,Interval.mgCorner,Dual.V])
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Dual.Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨reg.parent P hp hn,?_,r.sites P hp hw⟩
    unfold Dual.Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction
  have src := reg.sources s.survey s.located
    (show Screening Interval.billCorner _ _ from ⟨inv,r.dirs.base,r.dirs.projected⟩) sg
    (firstProjection.lens.rebate_free (by norm_num [Interval.billCorner,Interval.mhCorner]))
  have paid := q.corner_net_total s corner_limits hs.2.1 r.pick
  have debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (14974/1000) r.kept cut r.pick P).N) := by
    unfold remain jobs
    rw [r.full] at paid ⊢
    exact paid
  obtain ⟨m,g0,st⟩ := Peak.enrolledCorner i s.located.row
  refine ⟨⟨r.kept,sub,r.pick,_,r.z,debit,reg,src,?_,r.classified⟩⟩
  rw [← (Peak.all_readyCorner i s.located.row).sale_eq]
  exact st.receipt s src reg r.fifth r.zbound
end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerAllocated : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (CornerAllocation N (c*1000) tab i t cut)


theorem corner_by_allocated (alloc : CornerAllocated) : CornerReported := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  obtain ⟨r⟩ := alloc u hn hl hu hs hm h5 h6 lift s safe hits cut chosen
  exact r.report chosen s safe u ⟨by omega,by omega⟩ hu hn
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual
theorem allocateCorner {tab : Layers (value 11360328)}
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1031 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
    (handle : ∀ P ∈ sponsors N C i (keepOnly N C i Γ cut) cut, P ≠ ⊥ →
      let a := postedRow N C i billCorner (keepOnly N C i Γ cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → CornerChoiceAt (Peak.venueCorner i) P a) :
    Nonempty (CornerAllocation N C tab i Γ cut) := by
  let keepers := keepOnly N C i Γ cut
  let b := (Peak.venueCorner i).panel
  let pool := sponsors N C i keepers cut
  let r := postedRow N C i billCorner keepers cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w₀ Γ keepers cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have pay := Peak.serviceCorner (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have tb := Peak.all_termsCorner i s.located.row
  have pe := Peak.all_readyCorner i s.located.row
  have stop : b.stop = i.stop := pe.stop
  have each (P : Ideal R) : ∃ v z, P ∈ pool →
      CornerValueAt (Peak.venueCorner i) P (registerRow N C i (14974/1000) keepers cut (fun _ => v) P) z := by
    by_cases hp : P ∈ pool
    · have meas : Measured b (r P) := q.measured (D:=billCorner) s hn stop pe.high hp pay
      have real : (r P).t < val b.stop → P ≠ ⊥ := by
        intro h he
        change closeTime i N C P < value b.stop at h
        rw [closeTime,if_pos he,stop] at h
        exact (lt_irrefl _ h).elim
      have side : val b.sheet.law.tax.s ≤ Lines.V*(14974/1000) := tb.frame.2.2.1
      obtain ⟨v,z,hv,hz⟩ := meas.chooseCorner (c:=Peak.venueCorner i) (P:=P) tb.ok
        (fun h => q.control (D:=billCorner) s hp (real h) side)
        (fun o => handle P hp (real o.2.1) o)
      refine ⟨v,z,fun _ => ?_⟩
      have eq : registerRow N C i (14974/1000) keepers cut (fun _ => v) P =
          WithGrade (r P) v := by
        by_cases he : P = ⊥
        · simp [WithGrade,r,postedRow,registerRow,he,hv he]
        simp only [WithGrade,r,postedRow,registerRow,ite_eq_right he]
      rw [eq]
      exact hz
    exact ⟨.base,0,fun h => (hp h).elim⟩
  choose pick weights spec using each
  have got (P) (hp : P ∈ pool) : CornerValueAt (Peak.venueCorner i) P
      (registerRow N C i (14974/1000) keepers cut pick P) (weights P) := spec P hp
  have reg := q.register (14974/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgCorner,Settlement.scale])
    (14974/1000) pick
  exact ⟨⟨keepers,rfl,pick,weights,⟨fun P hp => (got P hp).grade.1,fun P hp => (got P hp).grade.2⟩,
    fun P hp => (got P hp).site,
    accumulatedCorner s reg inv (fun P hp => (got P hp).extra),
    fun P hp => (got P hp).bounded,fun P hp => (got P hp).route⟩⟩

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
def CornerGroups : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billCorner (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → CornerChoiceAt (Peak.venueCorner i) P a



theorem corner_of_groups (f : CornerGroups) : CornerAllocated := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen
  exact allocateCorner chosen s safe u (by omega) hu hn (f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen)
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual Live72
variable {R₀ : Entry} {v : Family} {c : Peak.Concert}
theorem ordinaryCorner {tab : Layers (value 11360328)}
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) (axis : isAxis P = false)
    (o : OpenGroup (Peak.venueCorner i).panel (postedRow N C i billCorner Δ cut P))
    (meas : Measured (Peak.venueCorner i).panel (postedRow N C i billCorner Δ cut P))
    (live : Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billCorner Δ cut P))
    (caps : AllGrades72 (Peak.venueCorner i).panel P (postedRow N C i billCorner Δ cut P)) :
    CornerChoiceAt (Peak.venueCorner i) P (postedRow N C i billCorner Δ cut P) := by
  let panel := ordinaryPanelCorner (Peak.venueCorner i)
  have terms := Peak.all_termsCorner i s.located.row
  have prices := Peak.specsCorner i s.located.row
  have tune := terms.tuning hl hu
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
  have pay := Peak.serviceCorner (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (14974/1000) panel := ⟨pay.lines,pay.face⟩
  have hi := (Peak.all_readyCorner i s.located.row).high.symm.trans_le terms.upper
  have it := q.cornerItem (p:=panel) (D:=billCorner) (v:=v) s hp hne
    (Sheets.frame terms.frame) tune u hi (by decide) paid corner_limits live.right cert
  have ctr := q.control (D:=billCorner) s hp hne terms.frame.2.2.1
  exact noAxisCaseCorner hne o meas hv terms.ok (fullObservationCorner meas ctr caps ⟨hv,hb⟩) it

end Iris71.Certificate.Corridor.Section
end
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def CornerAxes : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1031 ≤ h → h ≤ 1165 → 719 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11360328)} {i j : Bin},
    Selection N (c*14974) (c*1000) (14974/1000) tab 5135242 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (c*1000) i (keepOnly N (c*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (c*1000) i Iris71.Certificate.Interval.billCorner (keepOnly N (c*1000) i t cut) cut P
      OpenGroup (Peak.venueCorner i).panel a → isAxis P = true →
      Measured (Peak.venueCorner i).panel a →
      Live72 g w t (fiber (keepOnly N (c*1000) i t cut) (home N (c*1000) i cut) P) h P a →
      AllGrades72 (Peak.venueCorner i).panel P a → CornerChoiceAt (Peak.venueCorner i) P a




open Iris71.Certificate.Interval
theorem corner_groups_of_axes (f : CornerAxes) : CornerGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o
  let C := c*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billCorner Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_readyCorner i s.located.row
  have reg := q.register (14974/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgCorner,Settlement.scale])
    (14974/1000) pick
  have pay := Peak.serviceCorner (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  have meas : Measured (Peak.venueCorner i).panel r := q.measured (D:=billCorner) s hn ready.stop ready.high hp pay
  obtain ⟨d,g0,ok⟩ := Peak.enrolledCorner i s.located.row
  have tc := corner_book ok s.located.valid
  have coins := Peak.expandedCorner s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venueCorner i).panel P r := by
    intro v hv hb
    have sH : v = .full → firstProjection.lens.Rebates strongCorner.h {P} id
        (fun J => (registerRow N C i (14974/1000) Δ cut pick J).H) := by
      intro heq
      have hhigh := o.2.2.1
      norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
      apply q.full_rebate16 u (by omega) (by norm_num [strongCorner,mHCorner,halfTop]) (by norm_num [strongCorner,mHCorner])
        (by norm_num [strongCorner,mHCorner]) strongCorner.hc.volume (14974/1000) pick _ hp
      · change 303/10000 * r.H ≤ r.N
        linarith only [hhigh,meas.height]
      · subst v
        exact hv
    exact reg.tick hp hne s tc coins inv corner_gates0 rfl rfl ⟨hv,hb⟩ o meas.low
      (fun _ => baseProjection.rebate_free (by norm_num [strongCorner,mGCorner])) sH
      (fun _ => .inl (baseProjection.rebate_free (by norm_num [billCorner0,mgCorner0])))
      (fun _ => firstProjection.lens.rebate_free (by norm_num [billCorner0,mhCorner]))
  have lastCap : r.H ≤ 1460 ∧ r.J ≤ 1460 := by
    have ht' := o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specsCorner i s.located.row).2.1)
    obtain ⟨hc,_⟩ := Peak.lastCorner i s.located.row
    have v := caps .base trivial (by simp) _ le_rfl ht'
    have lim := (Iris71.Dual.val_le.mpr hc).trans
      (show Iris71.Dual.val (1200*Iris71.Dual.unit) ≤ 1460 by
        norm_num [Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
    exact ⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
  have live := q.liveCorner s corner_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
  cases he : isAxis P with
  | false => exact ordinaryCorner s q u (by omega) hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
section
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
theorem cornerAxes : CornerAxes := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
  let C := c*1000
  let Δ := keepOnly N C i t cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have loc := s.located.row
  have terms := Peak.all_termsCorner i loc
  have prices := Peak.specsCorner i loc
  have cfg := Peak.physicalCorner i loc
  have tune := terms.tuning hl hu
  have ctr := q.control (D:=billCorner) s hp hne terms.frame.2.2.1
  have lid := lids prices.2 o caps
  obtain ⟨left,right,full,hfront,hback⟩ := CornerFence.endpoints (c:=Peak.venueCorner i) (Peak.lastCorner i loc) prices.2 o caps
  have f : CornerFence r P (14974/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,hfront,hback⟩
    · simpa only [axis] using live.parent
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      rfl
    · simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
      change 14974/1000*degreeI P = 4*Lines.B*(14974/1000*(degreeG P/2+degreeI P/(4*Lines.B))-14974/1000*degreeG P/2)
      norm_num [Lines.B];ring
    simp only [r,postedRow,registerRow,ite_eq_right hne,axis]
    change 14974/1000*degreeJ P = 4*Lines.A*(14974/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-14974/1000*degreeG P/2)
    norm_num [Lines.A];ring
  have pay : Physical72 (Peak.venueCorner i).panel P r := by
    intro F d p hy b hx hz
    have hi := (live.budgetCorner hn).1
    have high := (Peak.all_readyCorner i loc).high.symm.trans_le terms.upper
    have srv := Peak.serviceCorner (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
    apply (q.batch (D:=billCorner) s hp).payCorner s (Sheets.frame terms.frame) tune u high
      (by decide) srv cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
  obtain ⟨hv,F,d,p⟩ := live.plane
  have hc := live.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · obtain ⟨v,hv,small⟩ := f.byProbe live hv p hy hx hn cfg tune
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFromCorner hne o meas hv.1 (fun h => (hn h).elim) (z:=0) (fun h => (h rfl).elim)
      (Peak.cornerSmall (fullObservationCorner meas ctr caps hv) terms.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
  subst d
  exact cornerClosed (Peak.layoutsCorner i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
    (live.cornerGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end

namespace Atlas71.Physical.Mixed.Numeric
theorem corner_report : CornerReported :=
  corner_by_allocated (corner_of_groups (corner_groups_of_axes cornerAxes))
end Atlas71.Physical.Mixed.Numeric
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor

def feesNarrow : List (ℕ × ℕ) := [(1024, 5135242), (937, 5108571), (863, 5042260), (809, 4967350), (788, 4931963), (767, 4892990), (745, 4848252), (718, 4787780), (700, 4743995), (674, 4675753), (651, 4610366), (1, 17305)]
def shapeNarrow : Shape := ⟨4,1,0,6⟩
def partsNarrow : List Block := [⟨200,16071723519493131305415475200000⟩,⟨200,15629523127360789917332275200000⟩,⟨200,15196297252363875048289075200000⟩,⟨200,14771926729907768330285875200000⟩,⟨200,14356293168303220995322675200000⟩,⟨200,13949278948766353875399475200000⟩,⟨200,13550767225418657402516275200000⟩,⟨200,13160641925286991608673075200000⟩,⟨200,12778787748303586125869875200000⟩,⟨200,12405090167306040186106675200000⟩,⟨200,12039435428037322621383475200000⟩,⟨200,11681710549145771863700275200000⟩,⟨200,11331803322185095945057075200000⟩,⟨200,10989602311614372497453875200000⟩,⟨200,10654996854798048752890675200000⟩,⟨200,10327877062005941543367475200000⟩,⟨200,10008133816413237300884275200000⟩,⟨200,9695658774100492057441075200000⟩,⟨200,9390344364053631445037875200000⟩,⟨200,9092083788163950695674675200000⟩,⟨200,8800771021228114641351475200000⟩,⟨200,8516300810948157714068275200000⟩,⟨200,8238568677931483945825075200000⟩,⟨200,7967470915690866968621875200000⟩,⟨200,7702904590644450014458675200000⟩,⟨200,7444767542115745915335475200000⟩,⟨200,7192958382333637103252275200000⟩,⟨200,6947376496432375610209075200000⟩,⟨200,6707922042451583068205875200000⟩,⟨200,6474495951336250709242675200000⟩,⟨200,6246999926936739365319475200000⟩,⟨200,6025336446008779468436275200000⟩,⟨200,4261262275168763644064563200000⟩,⟨200,2547127482285449895424819200000⟩,⟨200,2363940117940527055975219200000⟩,⟨200,2190128279086235855565619200000⟩,⟨200,2025403024619455910196019200000⟩,⟨200,1869478946718756435866419200000⟩,⟨200,1722074170844396248576819200000⟩,⟨200,1582910355738323764327219200000⟩,⟨200,1451712693424176999117619200000⟩,⟨200,1328209909207283568948019200000⟩,⟨200,1212134261674660689818419200000⟩,⟨200,1103221542695015177728819200000⟩,⟨200,1001211077418743448679219200000⟩,⟨200,905845724277931518669619200000⟩,⟨200,816871874986355003700019200000⟩,⟨200,734039454539479119770419200000⟩,⟨200,657101921214458682880819200000⟩,⟨200,585816266570138109031219200000⟩,⟨200,519943015447051414221619200000⟩,⟨200,459246225967422214452019200000⟩,⟨200,403493489535163725722419200000⟩,⟨200,352455930835878764032819200000⟩,⟨200,305908207836859745383219200000⟩,⟨200,263628511787088685773619200000⟩,⟨200,225398567217237201204019200000⟩,⟨200,191003631939666507674419200000⟩,⟨200,160232497048427421184819200000⟩,⟨200,132877486919260357735219200000⟩,⟨200,108734459209595333325619200000⟩,⟨200,87602804858551963956019200000⟩,⟨200,69285448086939465626419200000⟩,⟨200,53588846397256654336819200000⟩,⟨200,40322990573691946087219200000⟩,⟨200,29301404682123356877619200000⟩,⟨200,20341146070118502708019200000⟩,⟨200,13262805366934599578419200000⟩,⟨200,7890506483518463488819200000⟩,⟨200,4051906612506510439219200000⟩,⟨200,1578196228224756429619200000⟩,⟨200,304099086688817460019200000⟩,⟨47,2075688699676820766720000⟩]
theorem readyNarrow : shapeNarrow.fastSound partsNarrow = true := by decide +kernel
theorem certifiedNarrow : EnhancedLicensed shapeNarrow 3 feesNarrow := fastLicense readyNarrow (by decide +kernel)
theorem approvedNarrow {L : Layers (value 11360328)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (cb0::cornerLane)) s) :
    Ticketed L (available feesNarrow) s :=
  from_prices (by decide +kernel) (by decide +kernel) h
end Iris71.Certificate.Corridor

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor

def NarrowAt (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) : Prop :=
  ∀ {H : R}, Force N (z*unitC C) C H → ¬ Heavy H 4 1 0 6

def Narrow (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) : Prop :=
  NarrowAt N C (value (j.gap+215100))

variable {N : Net Ω (Fin 5)} {G h b₀ : ℕ}
theorem narrowCorner {L : Layers (value 11360328)} {j : Bin}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀))
    (hj : j ∈ cb0::cornerLane)
    (ht : Ticketed L (Prices 5135242 (cb0::cornerLane)) j.gap) :
    Narrow N (3*h*b₀) j := by
  have hs := gate_of_chosen hj (by decide +kernel)
  intro F hf
  have cut := m.exclude (approvedCorner ht) (show 3*h*b₀ ≤ b₀*(3*h) by rw [Nat.mul_comm b₀]) hf certifiedPeak_16
  exact m.enhanced_exclude pr hs (approvedNarrow ht) hf certifiedNarrow cut (by decide) (by decide)

end Iris71.Certificate.Corridor
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module

namespace View
def CornerPickedNarrow (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11360328)) (i j : Bin),
    Selection N (c*14974) (c*1000) (14974/1000:ℚ) rows 5135242 (cb0::cornerLane) i j ∧
    (Settlement.mkFrame 11360328 14974 i j).safe (Settlement.cornerCost i) ∧
    Narrow N (c*1000) j ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectCornerNarrow (r : View peakCorner16 h m nh) (u : peakCorner16.Works g w t h (bill h m) nh U) :
    CornerPickedNarrow g w t (peakCorner16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsCorner (r.meter u)
    ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14974;omega),fun _ _ => Iff.rfl⟩ (G:=(peakCorner16.cost h*peakCorner16.slope))
    (by change 3*(h-0)*14974 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.cornerSafe hl.row hl.chosen hl.adjacent,
    narrowCorner (r.meter u)
      ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
        (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14974;omega),fun _ _ => Iff.rfl⟩ hl.chosen hl.good,
    fun _ hz => r.sample hz⟩
end View
end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}
open Settlement
theorem charge_of_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha : Available F (d.pay*Settlement.scale) (loss*Settlement.scale) := by
    refine fee_valid d loss hp hl ?_
    intro hx hy h₆
    exact (hw hf ⟨hx,hy,Nat.zero_le _,h₆⟩).elim
  have h₁ := ha.bound u hs hf.1 hm (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling_narrow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  have moving : ∀ D : R, D ∣ ∏ P ∈ A₀, φ P → Fixed D → IsUnit D :=
    Koala29.Bivariate.moving_only A₀ φ (fun P hp => hr.prime P hp) hm
  refine charge_of_narrow d hp ss b (hr.force ?_) moving u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
theorem divisor_total_narrow (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : NarrowAt N C z) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling_narrow d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht

variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem cost_bound_narrow (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : Narrow N C j) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_interval s hs ok
  have hs₀ : median < value i.stop := by
    have h₀ := hd.2.2.1
    change mid < value i.stop at h₀
    exact lt_of_eq_of_lt (by norm_num [median,mid,value,rat]) h₀
  have hsg : value i.stop < gateTime j := hwin.order
  have hgd : gateTime j < d.mass := hd.2.2.2.2.1
  have hμ : d.mass < value M := Frame.mass_upper hs
  have h₀ : house*d.slope^3/(lastAt*beginAt*median*gateTime j) ≤ d.j*scale := by
    have hx : lastAt = Settlement.last := by norm_num [lastAt,Settlement.last]
    have hy : beginAt = Settlement.start := by norm_num [beginAt,Settlement.start,value,rat]
    have hz : median = Settlement.mid := by norm_num [median,Settlement.mid,value,rat]
    rw [hx,hy,hz]
    exact Frame.points_allow hd
  have h₁ : 2*(house*d.slope^2*710000000/(gateTime j-lastAt)) ≤ d.j*scale := by
    rw [show lastAt = Settlement.last by norm_num [lastAt,Settlement.last]]
    exact Frame.curves_allow hd
  have hx := (sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
    (p₁:=d.firstPay) (by
      change d.firstPay*scale ≤ d.j*scale*((d.mass-d.gate)/d.mass)
      unfold Frame.firstPay
      exact le_of_eq (by ring)) (Frame.blend_first hd)
  obtain ⟨hₐ,hb,hc⟩ := Frame.reserve_allow hd
  have hy := sel.quick_bill s.survey hsg.le
    (fun _ hP ha _ ht hz => hP.others s.survey hwin u hh ht hz ha)
    hgd hμ hₐ hb hc (w:=d.secondPay) (by
      change d.secondPay ≤ d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
      unfold Frame.secondPay
      exact le_of_eq (by ring)) (Frame.blend_second hd)
  have hz := divisor_total_narrow s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+loss)*scale at hz
  change _ ≤ (paid d+loss)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]
variable {w₀ : K}
open Atlas71.Last Auction
theorem Assignment.balanceNarrow (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) (narrow : Narrow N C j) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have charge := cost_bound_narrow s hs ok sel u hh hn d.trim le_rfl narrow
  have cover := sel.cover i
  change _ ≤ paid d+d.trim at charge
  rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw [add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.bill
  change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
  have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
  linarith only [charge,short,cover,h₁,h₂,hx]
end Iris71.Certificate.Corridor.Section
end
end
end

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Settlement Iris71.Dual
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {z : ι → ℚ}

theorem mainCorner : (cb0::cornerLane).all (fun i => decide (100000000 ≤ (saleCorner i).main)) = true := by
  decide +kernel

theorem weightedCorner {i j : Bin} {card : ℕ} {x : ℚ}
    (hi : i ∈ cb0::cornerLane)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (hgrid : ∀ a ∈ (saleCorner i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (saleCorner i))
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (he : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame 11360328 14974 i j).bill) :
    card < 264940000000000000 := by
  have hv := List.all_eq_true.mp auctionOkCorner i hi
  change legal (saleCorner i) i.hi (cornerCost i) = true at hv
  simp only [legal,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have ok : ∀ a ∈ (saleCorner i).lots, 0 < a.denom ∧ a.steps ≤ 150 :=
    fun a ha => ⟨hv.1.2 a ha,hv.2 a ha⟩
  have hc : ∀ a ∈ I, (r a).N ≤ charge (saleCorner i) (r a) (z a) := by
    intro a ha
    obtain ⟨x,u,h⟩ := hrow a ha
    exact cover u ok h
  have spare := of_decide_eq_true (List.all_eq_true.mp mainCorner i hi)
  have h₀ := (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr spare)
  have hu (y : ℕ) := combined (n:=y) hc h₀ hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (cornerCost i) := by
    rw [← hv.1.1]
    exact hu _ (collect_all hgrid ok)
  unfold budget at hr
  unfold Settlement.scale at he
  linarith only [hr,hb,he]
end Iris71.Certificate.Corridor.Auction.Peak

noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}


theorem CornerReport.bound {tab : Layers (value 11360328)}
    (r : CornerReport N C tab i Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14974/1000) tab 5135242 (cb0::cornerLane) i j)
    (hs : (mkFrame 11360328 14974 i j).safe (cornerCost i))
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    (narrow : Narrow N C j) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  refine Peak.weightedCorner s.located.row hs ?_ (fun P hp => Peak.quotesCorner s.located.row (r.classified P hp)) hx hq.le ?_
  · intro a ha
    obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid a ha
    exact Lot.of_grid hg hm hc
  exact sel.balanceNarrow s hs corner_screen u hh hn r.debit
    (by norm_num [Frame.fixedCharge,mkFrame]) narrow

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

theorem no_corner16 : ¬ Corner7116 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift⟩
  have ready : peakCorner16.Ready := ⟨valid88021_64474,peakCorner16_ok⟩
  have ok : peakCorner16.matches h m := by simp [Panel.matches,peakCorner16]; omega
  obtain ⟨r,B,V,f,a,ch,agree,he⟩ := u
  obtain ⟨nh,U,works⟩ := Panel.obtain_layer ready ok hm ch agree he
    (fun C τ ha hb hc => lift C τ ha hb (by omega))
  have view : View peakCorner16 h m nh := ⟨ready,ok,Donor.hi works⟩
  obtain ⟨N,tab,i,j,sel,safe,narrow,hits⟩ := view.selectCornerNarrow works
  obtain ⟨cut,chosen⟩ := chooseCut (peakCorner16.cost h*1000) (gateTime j) hits
  have u : Ruling.Tuned.Agreement g w t h := ⟨r,B,V,f,a,ch,agree,he⟩
  obtain ⟨ledger⟩ := corner_report u hn hl (by omega) (by omega) hm h5 h6 lift sel safe hits cut chosen
  exact ledger.bound chosen sel safe u ⟨by omega,by omega⟩ hn narrow

end Atlas71.Physical.Mixed.Numeric
end
