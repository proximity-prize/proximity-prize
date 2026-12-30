import ProximityPrize.SubmissionLower.LinesPhysical7112
set_option Elab.async false
set_option linter.all false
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
set_option Elab.async false
set_option linter.all false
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
  have hh' := Pair.rectangle_span1158 e hs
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
    (lo : 1004 ≤ h) (hi : h ≤ 5516) (hg : Γ ⊆ t)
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

theorem pricedList {ls : List Bin} (hp : Packet72 g w t h) (lo : 1004 ≤ h) (hi : h ≤ 5516)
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
