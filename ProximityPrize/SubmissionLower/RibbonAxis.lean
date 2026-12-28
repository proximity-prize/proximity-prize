import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.Sky020
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72
open Iris71.Census (scale p p_pos scale_pos)
variable {d r x y : ℚ} {f : Tax} {i : ℕ} {q : Tariff} {C : Dual.Sheet}
def touch : ℕ → ℚ
  | 1 => 13/33
  | 2 => 18/43
  | 3 => 77/177
  | 4 => 4/9
  | 5 => 83/183
  | 6 => 17/37
  | 7 => 22/47
  | 8 => 91/191
  | 9 => 47/97
  | _ => 97/197

def Checks (f : Tax) :=
  f.L ≤ 55775 ∧ 1670000000 ≤ f.loss ∧ f.A 0 ≤ 5221135959472 ∧
  ∀ j : Fin 10, let i := j.val+1; let v := touch i
                val (f.A i)*val 101000000*p ≤ (2*v-2*v^2)/(4001/1000)*scale ∧
                (2*v-v^2)*f.L*val 101000000/274860000/(4001/1000)*scale ≤ val (f.U i)*val 101000000*p
instance (f : Tax) : Decidable (Checks f) := by unfold Checks;infer_instance

theorem tangent (e v : ℚ) (he : 0 ≤ e) :
    ((2*v-v^2)*e-v^2)/(4001/1000) ≤ e^2/(4001/1000*(1+e)) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [sq_nonneg (e-v*(1+e))]

theorem support (hd : 0 < d) (h : Checks f) (hi : 1 ≤ i) (hj : i ≤ 10) :
    min (val (f.A 0) - val (f.U 0)*d) (val (f.A i)-val (f.U i)*d)*val 101000000*p ≤
      reciprocal (f.L*(val 101000000*d))*scale := by
  let e := max 0 (1-f.L*(val 101000000*d)/274860000)
  change _ ≤ min (10/89) (e^2/(4001/1000*(1+e))) * scale
  rw [min_mul_of_nonneg _ _ scale_pos.le,min_mul_of_nonneg _ _ (val_nn _),
    min_mul_of_nonneg _ _ p_pos.le]
  apply le_min
  · apply min_le_of_left_le
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (mul_nonneg (val_nn _) hd.le)).trans (val_le.mpr h.2.2.1)) (val_nn _)) p_pos.le).trans
    norm_num [val,unit,Certificate.rat,p,scale]
  apply min_le_of_right_le
  apply le_trans _ (mul_le_mul_of_nonneg_right (tangent e (touch i) (le_max_left _ _)) scale_pos.le)
  have ht := h.2.2.2 ⟨i-1,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel hi] at ht
  have h₀ : 0 ≤ 2*touch i-(touch i)^2 := by
    unfold touch
    split <;> norm_num
  have he : 1-f.L*(val 101000000*d)/274860000 ≤ e := le_max_right _ _
  linarith only [ht.1,mul_le_mul_of_nonneg_right ht.2 hd.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h₀) scale_pos.le]

theorem ramp (hd : 0 < d) (hc : d*r ≤ val f.C) (hl : f.L ≤ 68998) (hv : f.C ≤ 1960000000) :
    (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
      reciprocal (f.L*(val 101000000*d))*scale := by
  let e := max 0 (1-f.L*(val 101000000*d)/274860000)
  have he : 0 ≤ e := le_max_left _ _
  have hh : 1-(68998:ℚ)*(101/100*d)/274860000 ≤ e := by
    apply le_trans _ (le_max_right _ _)
    have hb : (f.L:ℚ) ≤ 68998 := by exact_mod_cast hl
    norm_num [val,unit,Certificate.rat]
    linarith only [mul_le_mul_of_nonneg_right hb hd.le]
  have ht : d*r ≤ 196/10 := hc.trans ((val_le.mpr hv).trans (by norm_num [val,unit,Certificate.rat]))
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
  change _ ≤ min (10/89) (e^2/(4001/1000*(1+e))) * scale
  rw [min_mul_of_nonneg _ _ scale_pos.le]
  apply le_min
  · have h₀ := mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
    norm_num [val,unit,Certificate.rat,p,scale]
    linarith only [h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tangent e (46/100) he) scale_pos.le)
  norm_num [val,unit,Certificate.rat,p,scale]
  linarith only [hh,ht,h₁,hd]

theorem adjusted (hd : 0 < d) (hc : d*r ≤ val f.C) (h : Checks f) :
    (52152-f.lossAt r*d)*val 101000000*p ≤ reciprocal (f.L*(val 101000000*d))*scale := by
  have old : (52152-val f.loss*d)*val 101000000*p ≤ reciprocal (f.L*(val 101000000*d))*scale := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (reciprocal_tangent
      (mul_nonneg (Nat.cast_nonneg f.L) (mul_nonneg (val_nn 101000000) hd.le))) scale_pos.le)
    have h₁ := mul_le_mul_of_nonneg_right (val_le.mpr h.2.1) hd.le
    have h₂ := mul_le_mul_of_nonneg_right (show (f.L:ℚ) ≤ 55775 by exact_mod_cast h.1) hd.le
    norm_num [val,Certificate.rat,unit,p,scale] at h₁ ⊢
    linarith only [hd,h₁,h₂]
  unfold Tax.lossAt
  split
  · rename_i hcfg
    rcases min_choice (val f.loss) (max 0 (209/10-280*r)) with he|he
    · rw [he];exact old
    rw [he];exact ramp hd hc hcfg.1 hcfg.2
  exact old
open Sheets
variable {e : Entry} {b : Bounds} {E z f' u : ℚ}
theorem cost (hd : 0 < d) (hr : 0 < r) (hs : C.Span q.phase (val 101000000*d))
    (ht : (x-y*d)*val 101000000*p ≤ reciprocal (q.tax.L*(val 101000000*d))*scale)
    (hn : f'*max 0 (d-b.tick) ≤ C.n) (hz : z ≤ C.N) (hz' : 0 ≤ z)
    (hx : val b.z*z ≤ Lines.B*f') :
    max 0 (axisCost x (val b.z) b.tick r d-y*r)*z ≤ r*(Card.mass C) := by
  have hc : (x/d-y)*C.N ≤ C.H := by
    apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0 < 101000000 by decide)) p_pos)
    apply le_of_mul_le_mul_right _ hd
    change reciprocal (q.tax.L*(val 101000000*d))*C.N*scale ≤ val 101000000*d*p*C.H at hs
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_right ht C.samples]
  have hm : (x/d-y)*z ≤ C.H := by
    rcases le_total 0 (x/d-y) with ha|ha
    · exact (mul_le_mul_of_nonneg_left hz ha).trans hc
    exact (mul_nonpos_of_nonpos_of_nonneg ha hz').trans C.height
  rw [max_mul_of_nonneg _ _ hz',zero_mul]
  apply max_le (mul_nonneg hr.le (mass_nn C))
  unfold axisCost Card.mass
  rw [← div_mul_eq_mul_div]
  have h₁ := mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-b.tick))
  have h₂ := mul_le_mul_of_nonneg_left hn Sheets.B_pos.le
  linarith only [mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left h₁ hr.le,
    mul_le_mul_of_nonneg_left h₂ hr.le]

theorem lowerCost (hd : 0 < d) (hc : d*r ≤ val q.tax.C) (hs : C.Span q.phase (val 101000000*d))
    (hn : f'*max 0 (d-b.tick) ≤ C.n) (hz : z ≤ C.N) (hz' : 0 ≤ z)
    (hx : val b.z*z ≤ Lines.B*f') (hf : Sheets.Frame q.phase E) (ha : OpenAt e r)
    (h : Checks q.tax) (hi : 1 ≤ i) (hj : i ≤ 10) (hu : u ≤ q.lower b i r d) :
    u*z ≤ Card.q C E e.t := by
  apply (mul_le_mul_of_nonneg_right hu hz').trans
  unfold Tariff.lower
  rw [mul_assoc]
  have h₁ : val q.tax.axis*(r*Card.mass C) ≤ Card.q C E e.t := by
    apply (le_div_iff₀ (Sheets.norm_pos hf.positive)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right ha.2.2 (mass_nn C))
    have hf' : val q.tax.axis*Sheets.norm E ≤ 1 := hf.axis
    linarith only [mul_le_mul_of_nonneg_right hf' (mul_nonneg ha.2.1.le (mass_nn C))]
  apply le_trans _ h₁
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  rw [max_mul_of_nonneg _ _ hz',min_mul_of_nonneg _ _ hz']
  refine max_le ?_ (cost hd ha.2.1 hs (adjusted hd hc h) hn hz hz' hx)
  have hs' := support hd h hi hj
  rcases min_choice (val (q.tax.A 0)-val (q.tax.U 0)*d) (val (q.tax.A i)-val (q.tax.U i)*d) with h₀|h₀
  · rw [h₀] at hs'
    exact min_le_of_left_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
  rw [h₀] at hs'
  exact min_le_of_right_le (cost hd ha.2.1 hs hs' hn hz hz' hx)

open Plane
def narrow (j f : ℚ) := j/f + f/θ + 1
variable {j : ℚ}

theorem room (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hf : f' = fee θ x y) :
    Room θ x y j (narrow j f') := by
  have hy' : 0 ≤ y := by linarith only [hy]
  have hx := hy'.trans hxy
  have hp : 0 < f' := by linarith only [hy,hf,slope.le_fee hxy]
  have h₀ := div_nonneg hj hp.le
  have hu : x ≤ f'/θ := by
    apply (le_div_iff₀ θ_pos).mpr
    rw [hf]
    unfold fee θ
    linarith only [hy']
  have hw : y ≤ θ*(f'/θ) := by
    rw [mul_div_cancel₀ _ θ_pos.ne',hf]
    exact slope.le_fee hxy
  refine ⟨by unfold narrow;linarith only [hu,h₀],?_,?_,?_⟩
  · unfold narrow
    linarith only [hw,mul_nonneg θ_pos.le h₀,θ_pos]
  · have h₃ : area x y ≤ f'/θ*f' := by
      apply le_of_mul_le_mul_right _ θ_pos
      rw [mul_right_comm,div_mul_cancel₀ _ θ_pos.ne',hf]
      unfold fee area θ
      linarith only [sq_nonneg (x-y),sq_nonneg y]
    rw [← hf]
    unfold narrow
    linarith only [h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
  · intro _
    have h₄ := hf.le.trans (slope.fee_le hxy)
    unfold narrow
    linarith only [hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
      mul_le_mul_of_nonneg_right hu hx]

theorem sheet (hs : C.Reads q.phase x y j) (hf : Sheets.Frame q.phase E)
    (hc : Card.Cartesian C q.phase E e.t) (ha : OpenAt e r)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hn : j ≤ C.n)
    (he : f' = fee θ x y) (h₆ : f'/θ+1 ≤ b.tick)
    (hz : z ≤ C.N) (hz' : 0 ≤ z) (hx : val b.z*z ≤ Lines.B*f')
    (h : Checks q.tax) (hi : 1 ≤ i) (hi' : i ≤ 10)
    (hu : ∀ d, 0 < d → d*r ≤ val q.tax.C → u ≤ q.lower b i r d) :
    u*z ≤ Card.q C E e.t := by
  let D := (E+2)/(e.t-val 215000)
  let d := min D (narrow j f')
  have hd : 0 < D := div_pos (by linarith only [hf.positive]) (Sheets.available ha)
  have hp : 0 < f' := by linarith only [hy,he,slope.le_fee hxy]
  have hw := room hxy hy hj he
  have hv : 0 < narrow j f' := by linarith only [hw.horizontal,hxy,hy]
  have ht : d*r ≤ val q.tax.C := by
    have h₁ : d*r ≤ D*(e.t-val 215000) := mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
    unfold D at h₁
    rw [div_mul_cancel₀ _ (Sheets.available ha).ne'] at h₁
    have h₂ : 1 ≤ val 101000000 := by norm_num [val,unit,Certificate.rat]
    exact h₁.trans ((le_mul_of_one_le_left (by linarith only [hf.positive]) h₂).trans hf.cart)
  have hn' : f'*max 0 (d-b.tick) ≤ C.n := by
    have h₂ : d ≤ narrow j f' := min_le_right _ _
    unfold narrow at h₂
    have h₃ : d-b.tick ≤ j/f' := by linarith only [h₆,h₂]
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
      ((mul_div_cancel₀ j hp.ne').le.trans hn))
  have hd' : 0 < d := lt_min hd hv
  refine lowerCost hd' ht ?_ hn' hz hz' hx hf ha h hi hi' (hu d hd' ht)
  rcases min_choice D (narrow j f') with h₁|h₁
  · change d = D at h₁
    rw [h₁]
    exact hc.1
  · change d = narrow j f' at h₁
    rw [h₁]
    exact hs _ hw

end Edge72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem capCount {I : Finset (Ideal R)} {x : Ideal R → ℚ} {z : ℚ}
    (hz : 0 ≤ z) (hn : ∀ J ∈ I, 0 ≤ x J) (hu : z ≤ ∑ J ∈ I, x J) :
    z ≤ ∑ J ∈ I, min z (x J) := by
  by_cases h : ∀ J ∈ I, x J ≤ z
  · exact hu.trans (sum_le_sum fun J hj => le_min (h J hj) le_rfl)
  push Not at h
  obtain ⟨J,hj,hm⟩ := h
  exact (le_min le_rfl hm.le).trans (single_le_sum (f:=fun J => min z (x J))
    (fun K hk => le_min hz (hn K hk)) hj)

theorem Batch.axisPay (u : Batch c g w t E e) (q : Service g w t N C i j E p)
    (he : 0 ≤ e.N)
    (hx : ∀ J ∈ u.nodes, c.dim J = 1 → ∀ r, OpenAt e r → ∀ m, 1 ≤ m → m ≤ 10 →
      ∀ z, (∀ d, 0 < d → d*r ≤ val p.sheet.law.tax.C → z ≤ p.sheet.law.lower a m r d) →
      z * min e.N (c.samples J (u.fibre J)) ≤ c.pay E J) :
    p.sheet.law.AxisPaid a e := by
  intro r hr m hm hm' z hz
  have hl : 0 ≤ p.sheet.law.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  have hp : 0 ≤ p.sheet.law.receipt z r :=
    le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
  have ht := capCount he (fun _ _ => le_max_left ..) (u.count hr.1)
  apply (mul_le_mul_of_nonneg_left ht hp).trans
  apply le_trans _ u.price
  rw [mul_sum]
  apply sum_le_sum
  intro J hj
  have hn : 0 ≤ c.samples J (u.fibre J) := le_max_left ..
  have hle := mul_le_mul_of_nonneg_left (min_le_right e.N (c.samples J (u.fibre J))) hp
  rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
  · apply hle.trans
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
    have hh : value 900000 ≤ c.hours J + value 215000 := by rw [u.time J hj,sub_add_cancel];exact hr.1.le
    have hh' : r ≤ c.hours J := by rw [u.time J hj];exact hr.2.2
    have hx' := q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
    simpa only [Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
      Lines.adjusted,Lines.due] using hx'
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min he hn)).trans
    rw [max_mul_of_nonneg _ _ (le_min he hn)]
    exact max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) (p.sheet.law.phase.cart_nn hr.2.1.le)).trans
      (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj)))
      (hx J hj hd r hr m hm hm' z hz)
end Iris71.Certificate.Corridor.Auction
end
