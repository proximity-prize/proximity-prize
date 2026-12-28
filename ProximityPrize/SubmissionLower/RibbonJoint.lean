import ProximityPrize.SubmissionLower.Sky020
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.RevisedService
import ProximityPrize.SubmissionLower.RibbonCases
import ProximityPrize.SubmissionLower.RibbonPort
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RibbonParents
set_option linter.all false
set_option Elab.async false

section AgMerge_RibbonAxis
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
  f.L ≤ 55762 ∧ 1670000000 ≤ f.loss ∧ f.A 0 ≤ 5221135959472 ∧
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
    have h₂ := mul_le_mul_of_nonneg_right (show (f.L:ℚ) ≤ 55762 by exact_mod_cast h.1) hd.le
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
end AgMerge_RibbonAxis

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {P : Ideal R} {F : R} {d : ℕ} {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem Batch.payPlane (u : Batch c g w t E e) (s : Selection N G C E L f (Settlement.lane laneNo) i j)
    (ok : Qualified p E height) (hh : h ≤ height) (lo : 970 ≤ h) (hi : h ≤ 5460)
    (pk : Packet72 g w t h) (fit : Fitted p i base E) (hM : 5411000 ≤ M)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay (ok.service lo hi hh pk s fit hM) he
  intro J hj hd r hr m hm hm' z hz
  have π := u.panel s ok hh lo hi pk fit hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  obtain ⟨hf,hm₀,h₁,h₂,h₃⟩ := ok
  have tune : Tuning72 p.sheet.law.phase h := ⟨lo,hi,by omega,by omega,by omega⟩
  have frame := Sheets.frame hf
  have ht := fit.1.symm.trans_le hm₀
  have cart := Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'
end Iris71.Certificate.Corridor.Auction
end
/- AtlasPowerGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem lead_monomial (n a : ℕ) :
    Coeff (fun i : ℕ => (↑(a*i^n) : ℤ)) n ((n.factorial:ℤ)*a) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have h := coeff_affine ih 1 0
    convert h using 1
    · ext m; simp [pow_succ]; ring
    · simp [Nat.factorial_succ];ring
theorem growth_from_coeff {f : ℕ → ℕ} {r : ℤ}
    (hc : Coeff (fun i => ↑(f i)) n r) (hr : 0 < r) : Growth f n := by
  constructor
  · let a := r.toNat+1
    have ha : r < (n.factorial:ℤ)*a := by
      have hp : (1:ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hl : r < (a:ℤ) := by unfold a;omega
      exact hl.trans_le (le_mul_of_one_le_left (by positivity) hp)
    obtain ⟨k,hk⟩ := coeff_plus (lead_monomial n a) (scale_coeff hc (-1))
    obtain ⟨p,hp⟩ := eventually_positive (d:=n)
      (f:=fun i => (↑(a*i^n):ℤ)+(-1)*(f i:ℤ))
      (show ∃ k, ∀ i ≥ k, _ from ⟨k,fun i hi => by rw [hk i hi];omega⟩)
    exact ⟨p,a,fun i hi => by have := hp i hi;omega⟩
  · rintro j rfl ⟨m,b,hb⟩
    have hl := hc.compare (coeff_up (lead_monomial j b) (Nat.lt_succ_self j))
      ⟨m,fun i hi => by exact_mod_cast hb i hi⟩
    omega
end Atlas71.Multi
end
end

/- AtlasPrimeGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem Ratios.cover (h : Ratios φ)
    {A : Submodule K L}
    (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
  have hp (f : MvPolynomial σ K) : ∃ m : ℕ, φ f ∈ A^m := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0,?_⟩
      rw [show C a = algebraMap K (MvPolynomial σ K) a from rfl, φ.commutes]
      simp
    | add p q h1 h2 =>
      obtain ⟨m,hm⟩ := h1
      obtain ⟨n,hn⟩ := h2
      refine ⟨max m n,?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
    | mul_X p i h1 =>
      obtain ⟨m,hm⟩ := h1
      refine ⟨m+1,?_⟩
      rw [map_mul,pow_succ]
      exact Submodule.mul_mem_mul hm (vars i)
  apply cover_from_ratios
  intro x
  obtain ⟨p,q,hq,rfl⟩ := h x
  obtain ⟨m,hm⟩ := hp p
  obtain ⟨n,hn⟩ := hp q
  refine ⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
  rw [mul_div_cancel₀ _ hq]
  exact pow_inc hA (le_max_left _ _) hm
theorem rank_table (φ : R →ₐ[K] L) (A B : Submodule K R)
    [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (B.map φ.toLinearMap) = ranks A B (RingHom.ker φ) := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (B.map φ.toLinearMap) (i,j) =
      (cell A B i j).map φ.toLinearMap := by
    change (A.map φ.toLinearMap)^i * (B.map φ.toLinearMap)^j = _
    rw [← scaled_plain,← scaled_plain φ B,scaled_pow,scaled_pow,scaled_prod,
        one_pow,one_pow,one_mul,scaled_plain,cell]
  rw [H,Hilb,he,ranks,col_ker]
theorem rank_col (φ : R →ₐ[K] L) (A : Submodule K R)
    (h : Good A) (i : ℕ) :
    col (RingHom.ker φ) (A^i) = term (A.map φ.toLinearMap) i := by
  have := (h.pow i).2
  rw [col_ker,term,Rk,← scaled_plain φ A,scaled_pow,one_pow,scaled_plain]
theorem prime_growth [Finite σ] [Infinite K] (φ : R →ₐ[K] L) (h : Good A) (ha : Ample A) :
    Growth (Rk (A.map φ.toLinearMap)) (dim (RingHom.ker φ)) := by
  have := h.2
  have h' := pure_symbol (RingHom.ker φ) h ha le_rfl
  simp_rw [rank_col φ A h] at h'
  apply growth_from_coeff h'
  have hp := deg_positive (RingHom.ker_isPrime φ).ne_top h ha
  rw [deg,mixed] at hp
  exact_mod_cast hp
end Atlas71.Multi
end
end

/- AtlasPrimeIndex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
variable [Fintype σ] [Infinite K]
theorem geom_pair_degree (hm : Ratios φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (RingHom.ker φ) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (RingHom.ker φ) (List.replicate v B ++ List.replicate u A) = r := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  obtain ⟨r,_,hr⟩ := degree_exists h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) u v hg
  refine ⟨r,hr,?_⟩
  obtain ⟨k,hk⟩ := symbol_pair ha hA hB hd
  obtain ⟨t,ht⟩ := hr
  have he := rank_table φ A B
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem geom_index_gen (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := geom_pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem geom_index_any (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := geom_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (RingHom.ker φ) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (RingHom.ker φ) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (RingHom.ker φ) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
theorem prime_index (hp : P.IsPrime) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hd : dim P = n+2) :
    mixed P (List.replicate (n+2) A) *
      mixed P (B::B::List.replicate n A) ≤
      mixed P (B::List.replicate (n+1) A) ^ 2 := by
  have hu := prime_growth (geomPoint P) hA (ample_coords hA.1 hx)
  have h := geom_index_any (geom_ratios P) hA hB hx (n:=n)
  rw [ker_geomPoint,hd] at hu
  rw [ker_geomPoint] at h
  exact h hu hd.le
end Atlas71.Multi
end
end

/- AtlasAxisMix71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_zero {A : System} (hp : Parent P true) (ha : Good A) : mixed P [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
theorem axis_cross (hp : Parent P true) :
    mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
  mixed_perm ((repeat_pair T_good S_good).cons jet_good) hp.size.le
    ((List.Perm.swap S T []).cons _)
theorem axis_seed_s (hp : Parent P true) :
    mixed P [S,stageBox,stageBox] = 88024^2*(degreeI P + 2*Lines.B*degreeG P) := by
  have hv := jet_good.mul (T_good.pow 276800)
  rw [other_face,full_seed S_good hv S_good hp.size,
    rotate3 hp.size.le hv S_good S_good,rotate3 hp.size.le S_good S_good hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) S_good,
    rotate3 hp.size.le hv hv S_good,rotate3 hp.size.le hv S_good hv,
    full_seed S_good jet_good T_good hp.size,seeds_right hp.prime hp.size hp.seeds,
    degreeI,degreeG,Lines.B]
  push_cast
  ring
theorem axis_seed_t (hp : Parent P true) :
    mixed P [T,stageBox,stageBox] = 88024^2*(degreeJ P + 2*Lines.A*degreeG P) := by
  have hv := jet_good.mul (S_good.pow 3120000)
  rw [Iris71.Certificate.Corridor.Section.full_face,full_seed T_good hv T_good hp.size,
    rotate3 hp.size.le hv T_good T_good,rotate3 hp.size.le T_good T_good hv,
    axis_zero hp hv,axis_zero hp T_good,
    rotate3 hp.size.le hv hv T_good,rotate3 hp.size.le hv T_good hv,
    full_seed T_good jet_good S_good hp.size,
    rotate3 hp.size.le S_good T_good S_good,rotate3 hp.size.le T_good S_good S_good,
    seeds_left hp.prime hp.size hp.seeds,axis_cross hp,
    degreeJ,degreeG,Lines.A]
  push_cast
  ring
end Iris71.Geo
end
end

/- AtlasAxisIndex71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_subset : «Y» ≤ stageBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem axis_double (hp : Parent P true) :
    2*88024*degreeG P ≤ mixed P [S*T,S*T,stageBox] := by
  have hd := hp.size.le
  have hg := S_good.mul T_good
  have he := mixed_mono (repeat_pair hg hg) hd jet_good (show Good stageBox from padded_good ..)
    axis_subset
  rw [rotate3 hd jet_good hg hg,rotate3 hd (show Good stageBox from padded_good ..) hg hg] at he
  apply le_trans _ he
  rw [mixed_mul (repeat_pair hg jet_good) hd S_good T_good,rotate3 hd S_good hg jet_good,
    rotate3 hd T_good hg jet_good,mixed_mul (repeat_pair jet_good S_good) hd S_good T_good,
    mixed_mul (repeat_pair jet_good T_good) hd S_good T_good,
    rotate3 hd T_good jet_good S_good,rotate3 hd S_good jet_good T_good,axis_cross hp,degreeG]
  linarith only [mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons S_good) hd,
    mixed_nonneg (I:=P) ((repeat_pair jet_good T_good).cons T_good) hd]
def thirdJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem axis_index (hp : Parent P true) (h : 0 ≤ degreeG P) :
    thirdJet P * (2*degreeG P) ≤
      (degreeI P + degreeJ P + 2*(Lines.A+Lines.B)*degreeG P)^2 := by
  have hv : Good stageBox := padded_good ..
  have he := prime_index hp.prime hv (S_good.mul T_good) (padded_coords slots Ω Atlas71.Physical.Revised.limits)
    (n:=1) hp.size
  change mixed P [stageBox,stageBox,stageBox] * mixed P [S*T,S*T,stageBox] ≤
    mixed P [S*T,stageBox,stageBox]^2 at he
  rw [mixed_mul (repeat_pair hv hv) hp.size.le S_good T_good,
    axis_seed_s hp,axis_seed_t hp] at he
  have hm := deg_mono P jet_good hv axis_subset
  rw [deg,deg,hp.size] at hm
  have hl := mul_le_mul hm (axis_double hp) (by positivity)
    (mixed_nonneg ((repeat_pair hv hv).cons hv) hp.size.le)
  change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [stageBox,stageBox,stageBox] * _ at hl
  unfold thirdJet
  linarith only [he,hl]
end Iris71.Geo
end
end

/- AtlasAxisSeed71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
theorem axis_dependent (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    surfaceN P = 0 := by
  let π : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := MvPolynomial.rename (seedSlot slots)
  let W (i : Fin 2) := varied Ω (MvPolynomial.X i : MvPolynomial (Fin 2) Ω)
  have hw (i : Fin 2) : Good (W i) := varied_good _
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  have hl : ProperList [W 0,W 1] :=
    ((show ProperList [] from by simp [ProperList]).cons (hw 1)).cons (hw 0)
  have he := projection_drop hp π _ hl hd.le hv
  have eq (i : Fin 2) : carry π (W i) = varied Ω (MvPolynomial.X (seedSlot slots i) : R) := by
    unfold carry W varied π
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
      map_one,MvPolynomial.rename_X]
  simp only [List.map_cons,List.map_nil,eq] at he
  rw [surfaceN,S_varied,T_varied]
  exact he
theorem axis_edges (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    edgeCost S P 1 = surfaceH P ∧ edgeCost T P 1 = surfaceJ P := by
  have hs : mixed P [S,S] = 0 := by rw [S_varied,square_null hp hd.le]
  have ht : mixed P [T,T] = 0 := by rw [T_varied,square_null hp hd.le]
  have hn : mixed P [S,T] = 0 := axis_dependent hp hd hi
  have hn' : mixed P [T,S] = 0 :=
    (mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap _ _ _)).trans hn
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ]
  constructor
  · rw [other_face,single_seed S_good (jet_good.mul (T_good.pow _)) S_good hd,
      mixed_plus (proper1 S_good) hd.le jet_good T_good,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
  rw [Iris71.Certificate.Corridor.Section.full_face,single_seed T_good (jet_good.mul (S_good.pow _)) T_good hd,
    mixed_plus (proper1 T_good) hd.le jet_good S_good,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end Iris71.Geo
end
end

/- AtlasAxisArea71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
def secondJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem secondJet_nn (hd : dim P = 2) : 0 ≤ secondJet P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good jet_good) hd.le) (by positivity)
theorem axis_area (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    Iris71.Certificate.Corridor.Section.area5 P 2 = secondJet P + 2*Lines.A*surfaceH P + 2*Lines.B*surfaceJ P := by
  have hw : Good stageBox := padded_good ..
  have h₁ := (axis_edges hp hd hi).1
  have h₂ := (axis_edges hp hd hi).2
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ] at h₁ h₂
  have he : mixed P [stageBox,stageBox] = mixed P [«Y»,stageBox]+
      3120000*mixed P [S,stageBox]+276800*mixed P [T,stageBox] := by
    conv_lhs => arg 2; lhs; rw [Iris71.Certificate.Corridor.Section.full_face]
    rw [mixed_plus (proper1 hw) hd.le (jet_good.mul (S_good.pow _)) T_good,
      mixed_plus (proper1 hw) hd.le jet_good S_good]
    push_cast
    rfl
  have ht : mixed P [«Y»,stageBox] = mixed P [«Y»,«Y»]+3120000*mixed P [«Y»,S]+276800*mixed P [«Y»,T] := by
    rw [Iris71.Certificate.Corridor.Section.full_face,single_seed jet_good (jet_good.mul (S_good.pow _)) T_good hd,
      mixed_plus (proper1 jet_good) hd.le jet_good S_good,
      mixed_perm (repeat_pair S_good jet_good) hd.le (List.Perm.swap _ _ _)]
    push_cast
    rfl
  rw [Iris71.Certificate.Corridor.Section.area5,deg,hd,secondJet,surfaceH,surfaceJ,Lines.A,Lines.B]
  simp only [List.replicate_succ,List.replicate_zero]
  linarith only [he,ht,h₁,h₂]
end Iris71.Geo
end
end

/- AtlasAxisThin71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
def axisBill (u : ℚ) (P : Ideal R) :=
  u*Census.p*surfaceH P + surfaceN P + 800000*surfaceJ P + 38*secondJet P
theorem bill_loss {u : ℚ} (hd : dim P = 2) (hu : 0 ≤ u) :
    surfaceLoss P ≤ axisBill u P := by
  have hl := mul_nonneg (mul_nonneg hu (show 0 ≤ Census.p by norm_num [Census.p])) (surfaceH_nn hd.le)
  rw [surfaceLoss,axisBill]
  linarith only [hl,secondJet_nn hd]
theorem axis_thin {u : ℚ} (hu : 7 ≤ u) (hp : P.IsPrime) (hd : dim P = 2)
    (hi : seedIdeal P ≠ ⊥) (hj : surfaceJ P ≤ 3490000) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ axisBill u P := by
  have h₀ : 0 ≤ axisBill u P :=
    (surfaceLoss_nn hd.le).trans (bill_loss hd (by linarith only [hu]))
  have e := axis_edges hp hd hi
  have h₁ := surfaceH_nn hd.le
  have h₂ := surfaceJ_nn hd.le
  have h₃ := secondJet_nn hd
  have h₄ := surfaceN_nn hd.le
  have h₅ := mul_le_mul_of_nonneg_right hu h₁
  unfold axisBill Census.p
  by_cases hn : Nonconstant P 3
  · by_cases ht : pEquation ∈ P
    · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp only [Finset.card_empty,Nat.cast_zero]; exact h₀
      have hm : P ≤ stamp g s v := fun _ hh => hz v hv _ hh
      have he := graph_minimum hp (d:=1) hd hn ht hm
      rw [e.2,pow_one] at he
      norm_num [p7000] at he
      linarith only [he,hj]
    have he := edge_charge hp (d:=1) hd hi ht hz
    rw [e.1,e.2,pow_one] at he
    norm_num [p7000] at he
    linarith only [he,h₁,h₂,h₃,h₄,h₅]
  have hh := area5_floor hp hd
  rw [axis_area hp hd hi,Lines.A,Lines.B] at hh
  linarith only [hh,single_s hz hn,h₁,h₂,h₃,h₄,h₅]
end Iris71.Geo
end
end

/- AtlasAxisRead71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {Q N D₀ : R}
def AxisRead (P : Ideal R) (F : R) (w : ℚ) : Prop :=
  ∀ Q N D₀, Flow.Probe P F Q N D₀ → Q ∉ P →
    ∀ J : Ideal R, J.IsPrime → dim J = 2 → P ≤ J → Q ∈ J → seedIdeal J = ⊥ →
      ∃ k : Bool, Reading (projected k J) w
theorem axis_read_low (hp : Parent P true) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) :
    AxisRead P F (2*degreeG P/θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi false)
  have he := (p.exactG hp.size).ge
  rw [hy,Nat.cast_one] at hr he
  have h₀ := p.one_le hp.size (by omega)
  have h₁ := hr.low_degree Dual.slope (by exact_mod_cast (show planeX F ≤ 6 by omega)) he
  refine ⟨false,reading_value ?_ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩
  unfold θ
  linarith only [h₀]
theorem axis_read_high (hp : Parent P true) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hy' : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    AxisRead P F (degreeG P/Plane.a θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi true)
  refine ⟨true,plane_reading hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.exactG hp.size).ge)⟩
  exact_mod_cast (show 2 ≤ planeY F ∨ 4 ≤ planeX F by omega)
end Iris71.Geo
end
end

/- AtlasAxisRate71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u v a b r : ℚ}
structure AxisRate (w u : ℚ) : Prop where
  positive : 0 < 101/100*w
  ceiling : 101/100*w ≤ 3252
  seven : 7 ≤ u
  pay : 101/100*w ≤ reciprocal (72936*(101/100*w))*u
theorem axis_rate (hv : 1 ≤ v) (ha : v ≤ a) (hb : 0 < b) (hr : 7 ≤ r)
    (h₁ : 101/100*b*a ≤ 3252)
    (h₂ : 101/100*b ≤ reciprocal (72936*(101/100*b*a))*r) :
    AxisRate (b*v) (r*v) := by
  have h₀ : 0 < v := by linarith only [hv]
  have hr' : 0 < r := by linarith only [hr]
  have hl := mul_le_mul_of_nonneg_left ha (show (0:ℚ) ≤ 101/100*b by positivity)
  rw [mul_assoc (101/100:ℚ) b v] at hl
  refine ⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
  have he := reciprocal_anti (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℚ) ≤ 72936))
  rw [←mul_assoc,←mul_assoc _ r]
  rw [←mul_assoc (101/100:ℚ) b v] at he
  exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem axis_rate_tall (hv : 1 ≤ v) (ha : v ≤ 185) :
    AxisRate (v/Plane.a θ) (40*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]
theorem axis_rate_low (hv : 1 ≤ v) (ha : v ≤ 228) :
    AxisRate (2*v/θ) (105*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_front (hv : 1 ≤ v) (ha : v ≤ 93) :
    AxisRate (2*v/θ) (64*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_full (hv : 1 ≤ v) (ha : v ≤ 82) :
    AxisRate (v/Plane.a θ) (34*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]
theorem AxisRate.price (r : AxisRate w u) (hc : c.L ≤ 72936)
    {D : Dual.Sheet} (hd : D.Span c (val 101000000*w)) :
    D.N*Census.scale ≤ u*Census.p*D.H := by
  rw [Dual.Sheet.Span,show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]] at hd
  have hw := r.positive
  have hp := r.pay
  have hL : (c.L:ℚ) ≤ 72936 := by exact_mod_cast hc
  have h₁ := reciprocal_anti (mul_le_mul_of_nonneg_right hL hw.le)
  have hu : 0 ≤ u := by linarith only [r.seven]
  have h₂ := hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
  have h₃ : 0 < reciprocal (↑c.L * (101/100*w)) := by
    by_contra! hh
    exact (not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
  apply le_of_mul_le_mul_left _ h₃
  rw [←mul_assoc _ D.N _,←mul_assoc _ (u*Census.p) _,←mul_assoc _ u Census.p]
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ Census.p_pos.le) D.height)
end Iris71.Geo
end
end

/- AtlasAxisFlat71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u : ℚ} {Q N D₀ : R}
theorem axis_piece (pk : Packet72 g s t h) (tc : Tuning72 c h) (pr : c.L ≤ 72936) (sub : Γ ⊆ t)
    (hr : AxisRead P F w) (r : AxisRate w u)
    (p : Flow.Probe P F Q N D₀) (hn : Q ∉ P)
    (hj : J.IsPrime) (hJ : dim J = 2) (hl : P ≤ J) (hm : Q ∈ J)
    (hj' : surfaceJ J ≤ 3490000) (hn' : surfaceN J < p7000)
    (Δ : Finset K) (hΔ : Δ ⊆ Γ) (hz : On g s J Δ) : (Δ.card:ℚ) ≤ axisBill u J := by
  by_cases hi : seedIdeal J = ⊥
  · obtain ⟨k,hk⟩ := hr Q N D₀ p hn J hj hJ hl hm hi
    have hq := r.price pr
      (hk.flat72 hj hJ hi hj' hn' hz pk tc (hΔ.trans sub) pr r.ceiling)
    change _ ≤ u*Census.p*surfaceH J at hq
    apply (sheet_count J hJ.le Δ.card).trans
    rw [surfaceLoss,axisBill]
    linarith only [hq,secondJet_nn hJ]
  exact axis_thin r.seven hj hJ hi hj' hz
def axisPairSum (L : List (Ideal R)) (A B : System) :=
  (L.map (fun J => mixed J [A,B])).sum
theorem axis_list (L : List (Ideal R)) (u : ℚ) :
    (L.map (axisBill u)).sum =
      u*Census.p*(axisPairSum L «Y» S/88024) + axisPairSum L S T +
        800000*(axisPairSum L «Y» T/88024)+38*(axisPairSum L «Y» «Y»/88024^2) := by
  induction L with
  | nil => simp [axisPairSum]
  | cons J L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [axisBill,axisPairSum,surfaceN,surfaceH,surfaceJ,secondJet,List.map_cons,List.sum_cons]
    ring
end Iris71.Geo
end
end

/- AtlasAxisCuts71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {Q N D₀ : R} {k : ℚ} {L : List (Ideal R)}
structure AxisSums (L : List (Ideal R)) (P : Ideal R) (F : R) (k : ℚ) : Prop where
  count : axisPairSum L S T ≤ k*degreeG P
  front : axisPairSum L «Y» S/88024 ≤ k*degreeI P+planeB F*degreeG P
  reverse : axisPairSum L «Y» T/88024 ≤ k*degreeJ P+planeA F*degreeG P
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ k*thirdJet P+planeA F*degreeI P+planeB F*degreeJ P
theorem axis_sums (hp : Parent P true) (r : Flow.Probe P F Q N D₀) (q : Divisor P Q 2 L)
    {v : ℚ} (hx : θ*(planeX F:ℚ) ≤ v) (hy : (planeY F:ℚ)+1 ≤ v) :
    AxisSums L P F (v/θ) := by
  have hd := hp.size.le
  have hy' : (↑(planeY F+1):ℚ) ≤ v := by simpa using hy
  have ht (A B : System) (ha : Good A) (hb : Good B) :
      axisPairSum L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
        ((planeA F:ℚ)*mixed P [S,A,B]+(planeB F:ℚ)*mixed P [T,A,B]) :=
    (q.globals _ _ (repeat_pair ha hb) rfl (budget_good ..) r.polar.budget).trans
      (budget_bound (repeat_pair ha hb) hd hx hy' _ _)
  constructor
  · have hq := ht S T S_good T_good
    rw [seeds_left hp.prime hp.size hp.seeds,seeds_right hp.prime hp.size hp.seeds,
      mul_zero,mul_zero,zero_add,add_zero] at hq
    exact hq
  · have hq := ht «Y» S jet_good S_good
    rw [edge_square hp.prime hp.size (seed_first hp.seeds) jet_good,rotate3 hd T_good jet_good S_good] at hq
    rw [degreeI,degreeG]
    linarith only [hq]
  · have hq := ht «Y» T jet_good T_good
    rw [axis_zero hp jet_good,rotate3 hd S_good jet_good T_good,axis_cross hp] at hq
    rw [degreeJ,degreeG]
    linarith only [hq]
  have hq := ht «Y» «Y» jet_good jet_good
  rw [rotate3 hd S_good jet_good jet_good,rotate3 hd T_good jet_good jet_good] at hq
  rw [thirdJet,degreeI,degreeJ]
  linarith only [hq]
end Iris71.Geo
end
end

/- AtlasAxisBound71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
structure AxisBounds (P : Ideal R) (F : R) : Prop where
  one : 1 ≤ degreeG P
  width : degreeG P ≤ 228
  front : 0 ≤ degreeI P
  reverse : 0 ≤ degreeJ P
  maxI : degreeI P ≤ 1270
  maxJ : degreeJ P ≤ 16480
  seedA : (planeA F:ℚ) ≤ 11800
  paired : (planeA F:ℚ)*degreeG P ≤ 11800*93
  seedB : (planeB F:ℚ) ≤ 183/100*degreeI P
theorem height_axis {b : ℕ} {y : ℚ} (hd : 1 ≤ d)
    (h : (2*θ-θ^2)*((d:ℚ)*b) ≤ y) : (b:ℚ) ≤ 183/100*y := by
  have hb := Nat.cast_nonneg (α:=ℚ) b
  have hk := le_mul_of_one_le_left hb (show (1:ℚ) ≤ d by exact_mod_cast hd)
  unfold θ at h
  linarith only [h,hb,hk]
end Iris71.Geo
end
end
/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {k u : ℚ} {L : List (Ideal R)}
theorem AxisBounds.jets (b : AxisBounds P F) (hp : Parent P true) :
    thirdJet P ≤ 161000000 := by
  have h₀ := degreeG_nn hp
  have hl : 0 ≤ degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P :=
    add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
      (by norm_num [Lines.A,Lines.B]) h₀)
  have hu : degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P ≤ 17750+89*degreeG P := by
    rw [Lines.A,Lines.B]; linarith only [b.maxI,b.maxJ,h₀,b.width]
  have hh := (axis_index hp h₀).trans (sq_le_sq' (by linarith only [hl,hu]) hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2*degreeG P by linarith only [b.one])
  linarith only [hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
structure AxisExtra (L : List (Ideal R)) : Prop where
  count : axisPairSum L S T ≤ 20520
  reverse : axisPairSum L «Y» T/88024 ≤ 3490000
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ 14700000000
theorem AxisSums.extra (h : AxisSums L P F k) (b : AxisBounds P F)
    (hp : Parent P true) (hk : 0 ≤ k) (hk' : k ≤ 90) : AxisExtra L := by
  have hs : (planeB F:ℚ) ≤ 2330 := by linarith only [b.seedB,b.maxI]
  constructor
  · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
  · linarith only [h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
  linarith only [h.jets,mul_le_mul hk' (b.jets hp)
    (show 0 ≤ thirdJet P from div_nonneg
      (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
theorem AxisExtra.total (e : AxisExtra L) (h : AxisSums L P F k) (hu : 0 ≤ u) :
    (L.map (axisBill u)).sum ≤
      u*Census.p*(k*degreeI P+planeB F*degreeG P)+3500000000000 := by
  rw [axis_list]
  linarith only [e.count,e.reverse,e.jets,
    mul_le_mul_of_nonneg_left h.front (mul_nonneg hu Census.p_pos.le)]
end Iris71.Geo
end
end

/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {w u v : ℚ} {L : List (Ideal R)} {J : Ideal R}
theorem AxisExtra.piece (a : AxisExtra L) (hd : ∀ J ∈ L, dim J = 2) (hj : J ∈ L) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  constructor
  · have h₀ := list_bound (f:=fun C => mixed C [«Y»,T]) hj
      (fun C hc => mixed_nonneg (repeat_pair jet_good T_good) (hd C hc).le)
    exact (div_le_div_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 88024)).trans a.reverse
  have h₀ := list_bound (f:=fun C => mixed C [S,T]) hj
    (fun C hc => mixed_nonneg (repeat_pair S_good T_good) (hd C hc).le)
  exact (h₀.trans a.count).trans_lt (by norm_num [p7000])
theorem axis_sum (hp : Parent P true) (pk : Packet72 g s t h) (tc : Tuning72 c h)
    (pr : c.L ≤ 72936) (sub : Γ ⊆ t) (onP : On g s P Γ)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hn : ParentProbe P F)
    (b : AxisBounds P F) (hr : AxisRead P F w) (r : AxisRate w u)
    (hx : θ*(planeX F:ℚ) ≤ v) (hy' : (planeY F:ℚ)+1 ≤ v) (hv : v/θ ≤ 90) :
    (Γ.card:ℚ) ≤ u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000 := by
  obtain ⟨Q,N,D₀,a,hn⟩ := hn hy
  obtain ⟨L,hL⟩ := proper_cut hp.prime hn (show dim P = 2+1 from hp.size)
  have hs := axis_sums hp a hL hx hy'
  have h₀ : 0 ≤ v := by linarith only [hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have he := hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
  apply le_trans _ (he.total hs (by linarith only [r.seven]))
  have hl := div_sum hL hp.prime hp.size hn onP
    (fun x hx' => a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
    (price:=axisBill u)
  rw [one_mul] at hl
  apply hl
  intro J hJ Δ hΔ hz
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := hL.has J hJ
  obtain ⟨ht,hk⟩ := he.piece (fun M hM => (hL.has M hM).2.2.2) hJ
  rw [one_mul]
  exact axis_piece pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}

structure Fence72 (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 11 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1460
  right : r.J ≤ 1460
  wide : 1595/100 ≤ E ∨ (r.H ≤ 207 ∧ r.J ≤ 207 ∧
    (Iris71.Geo.Classified .full P → r.G ≤ 75) ∧ (Iris71.Geo.Classified .front P → r.H ≤ 64))
  full : Iris71.Geo.Classified .full P → r.G ≤ 365
  first : Iris71.Geo.Classified .front P → r.H ≤ 640
  second : Iris71.Geo.Classified .back P → r.J ≤ 640

namespace Fence72
variable (a : Fence72 r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree
  have h₁ := a.front
  have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    rcases a.wide with he|⟨hh,hj',_⟩
    · have hs := mul_le_mul_of_nonneg_right he h₀
      have ht := mul_le_mul_of_nonneg_right he hi
      have hu := mul_le_mul_of_nonneg_right he hj
      constructor
      · linarith only [ht,h₁,a.left,hd,hs,hi]
      constructor
      · linarith only [ht,h₁,a.left,hd,hs,h₀]
      linarith only [hu,h₂,a.right,hd,hs,h₀]
    have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hu := mul_le_mul_of_nonneg_right a.size hj
    constructor
    · linarith only [ht,h₁,hh,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,hh,hd,hs,h₀]
    linarith only [hu,h₂,hj',hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        rcases a.wide with he|⟨_,hj',_⟩
        · have hs := mul_le_mul_of_nonneg_right he h₀
          have hu := mul_le_mul_of_nonneg_right he hj
          constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
        have hs := mul_le_mul_of_nonneg_right a.size h₀
        have hu := mul_le_mul_of_nonneg_right a.size hj
        constructor <;> linarith only [hu,h₂,hj',hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

end Fence72
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasAxisRoom71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y : ℚ}
structure AxisRoom (v i y : ℚ) : Prop where
  one : 1 ≤ v
  front : 0 ≤ i
  spare : 149/20*v ≤ y
  price : i ≤ 17/20*(y-149/20*v)
theorem AxisRoom.low (q : AxisRoom v i y) : 7 ≤ y :=
  by linarith only [q.one,q.spare]
theorem AxisRoom.prod (q : AxisRoom v i y) : v*i ≤ 29/1000*y^2 := by
  have hv : 0 ≤ v := by linarith only [q.one]
  linarith only [mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem axis_base (hv : 1 ≤ v) (hy : 11/2*v ≤ y)
    (hi : i ≤ 115/100*(y-11/2*v)) (hb : b ≤ 18)
    (h : u*Census.scale ≤ 40*v*Census.p*(2/θ*i+b*v)+3500000000000) :
    u ≤ val 8400*(y+35)*y := by
  have hv' : 0 ≤ v := by linarith only [hv]
  have hy' : 0 ≤ y := by linarith only [hv,hy]
  have hm : 2/θ*i+b*v ≤ 71/10*y-20*v := by
    rw [θ];linarith only [mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
  have hp := mul_le_mul_of_nonneg_left hm hv'
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,sq_nonneg (71*y-400*v),hy,hv,(show (50:ℚ) ≤ 2*y^2 by nlinarith only [hv,hy])]
theorem axis_short (hv : 1 ≤ v) (hv' : v ≤ 12) (hy : 11/2*v ≤ y)
    (hi : i ≤ 115/100*(y-11/2*v)) (hn : 0 ≤ i) (hb : b ≤ 183/100*i) (hk : k ≤ 25)
    (h : u*Census.scale ≤ 34*v*Census.p*(k*i+b*v)+3500000000000) :
    u ≤ val 6000000*y := by
  have hv₀ : 0 ≤ v := by linarith only [hv]
  have hm : k*i+b*v ≤ 47*i := by
    have h₀ := mul_le_mul_of_nonneg_right hb hv₀
    linarith only [mul_le_mul_of_nonneg_right hk hn,h₀,mul_le_mul_of_nonneg_right hv' hn,hn]
  have hp := mul_le_mul hm hv' hv₀ (by linarith only [hn])
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,hy,hi,hv]
end Iris71.Geo
end
end

/- AtlasAxisHeavy71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y n x : ℚ}
theorem axis_heavy (q : AxisRoom v i y) (hx : y ≤ x)
    (h : n*Census.scale ≤ u*v*Census.p*(k*i+b*v)+3500000000000)
    (h₁ : u*(k*i+b*v) ≤ (380+167*v)*i) :
    n ≤ val 157*(x+38)^2*y := by
  have hv : 0 ≤ v := by linarith only [q.one]
  have hy : 0 ≤ y := by linarith only [q.low]
  have ht : 380+167*v ≤ 45/2*(x+38)-470 := by linarith only [q.spare,hx,hv]
  have hp := mul_le_mul_of_nonneg_left h₁ hv
  have h₂ := mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only [hx,hy])
  have h₃ : y^2 ≤ (x+38)*y := by
    linarith only [mul_le_mul_of_nonneg_right hx hy,hy]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith only [hx,hy] : 0 ≤ x+38)
  have h₅ : 14175 ≤ (x+38)^2*y := by
    have hh : (45:ℚ) ≤ x+38 := by linarith only [q.low,hx]
    have he : (45:ℚ)^2 ≤ (x+38)^2 := sq_le_sq' (by linarith only [hh]) hh
    exact (show (14175:ℚ) ≤ 45^2*7 by norm_num).trans
      (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,h₂,h₄,h₅,show (49:ℚ) ≤ y^2 by nlinarith only [q.low]]
theorem AxisRoom.medium (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 34*v*Census.p*(2/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
theorem AxisRoom.large (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Fence72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {φ : Phase}

theorem proper (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front
  norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 11/2*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 115/100*(r.H-11/2*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 1595/100 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 23 := by
      rcases a.wide with he'|hs
      · linarith only [mul_le_mul_of_nonneg_right he' h₀,a.full hc,hg]
      linarith only [h₁,hg,hs.2.2.1 hc]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 := by rw [θ];linarith only [hv']
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
    rcases a.wide with h₃|h₃
    · exact .inr ⟨.inl hc,fun _ h => (room' h₃).large b.seedB hs h⟩
    have hu : degreeG P ≤ 7 := by linarith only [h₁,hg,h₃.2.2.1 hc]
    exact (not_le.mpr high (axis_short b.one (by linarith only [hu]) hm he b.front b.seedB
      (by unfold θ; linarith only [hu]) hs)).elim
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega];norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' hk)))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    rcases a.wide with he'|hs
    · linarith only [(room' he').spare,a.first hc,mul_le_mul_of_nonneg_right he' h₀,
        hg,hf,h₂,b.front]
    linarith only [hm,hs.2.2.2 hc]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' hk)
  rcases a.wide with h₃|h₃
  · exact .inr ⟨.inr hc,fun _ h => (room' h₃).medium b.seedB hs h⟩
  exact (not_le.mpr high (axis_short b.one (by linarith only [hm,h₃.2.2.2 hc]) hm he b.front b.seedB
    (by norm_num [θ]) hs)).elim
end Iris71.Certificate.Corridor.Section.Fence72
end
end

end

section
set_option autoImplicit false
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
variable {E : ℚ} {D : Certificate.Interval.Terms E}

theorem second_grows (F : R) : secondPane.rate F ≤ secondProjection.rate F := by
  rw [second_eq,Projection.rate,seed_wt]
  change _ ≤ 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3119999:ℕ)+1:ℚ))
  apply add_le_add le_rfl
  rw [show (planeA F:ℚ) / (4*Dual.A) = (planeA F:ℚ) * (1/(4*Dual.A)) by ring,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num [Dual.A]) (Nat.cast_nonneg _)

def Eligible72 (v : Family) (P : Ideal R) := Admissible72 v P ∧ (v = .back → Classified .back P)

theorem Eligible72.screens {v : Family} (hv : Eligible72 v P)
    (g : D.g.Y = topRate) (h : D.h.Y = halfTop) :
    (v.strongG → baseProjection.Screen D.g P) ∧
    (v.strongH → firstProjection.lens.Screen D.h P) ∧
    (v.strongJ → secondProjection.lens.Screen D.h P) := by
  cases v with
  | full =>
    have f : Classified .full P := hv.1
    rcases f with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨fun _ => ⟨F,d,q,g.le.trans ht⟩,
      fun _ => ⟨F,d,q,h.le.trans ((top_half (l:=firstPane) ht).trans (first_grows F))⟩,
      fun _ => ⟨F,d,q,h.le.trans ((top_half (l:=secondPane) ht).trans (second_grows F))⟩⟩
  | front =>
    have f : Classified .front P := hv.1
    rcases f with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨by simp [Family.strongG],fun _ => ⟨F,d,q,h.le.trans (le_trans ht (first_grows F))⟩,
      by simp [Family.strongJ]⟩
  | back =>
    rcases hv.2 rfl with he|⟨F,d,q,ht⟩
    · contradiction
    exact ⟨by simp [Family.strongG],by simp [Family.strongH],
      fun _ => ⟨F,d,q,h.le.trans (le_trans ht (second_grows F))⟩⟩
  | weak | base => simp [Family.strongG,Family.strongH,Family.strongJ]

variable {G C M : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (Dual.val M)}
variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {U : Motion}

theorem WindowSurvey.tightRight (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : secondProjection.lens.TightSource N C U tab I w t n) :
    U.Timed (secondProjection.lens.cutoff U) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical

def AtTick (M : ℕ) (i : Bin) (p : Sheet) (F : Motion) (cut : ℚ) (mode : ℕ)
    (a : Span → ℕ) (factor : ℕ) (xx : ℕ → ℕ) : Prop :=
  ∀ {L : Layers (value M)} {I : Finset (Ideal R)} {w t n : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) →
    ∀ j ≤ p.n, a (p.row j) < factor * (p.row j).C →
      AtMass I w t (value (a (p.row j))) (value (p.tick j + 1))

def OuterTick (M : ℕ) (i : Bin) (p : Sheet) (E : ℚ) (xx : ℕ → ℕ) : Prop :=
  ∀ {L : Layers (value M)} {I : Finset (Ideal R)} {w t : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    CoarseSource L (value 215000) (value i.gap) (E*Dual.V) I w t →
    ∀ j ≤ p.n, AtMass I w t (value (p.row j).C) (value (p.tick j + 1))

structure TickBook {E : ℚ} (M : ℕ) (i : Bin) (p : Sheet)
    (a b : Iris71.Certificate.Interval.Terms E) (xx : ℕ → ℕ) : Prop where
  highG : b.g.Y = topRate
  highH : b.h.Y = halfTop
  fg : b.g.f = 3/100
  fh : b.h.f = 303/10000
  budget : b.g.A = a.g.A
  limit : b.g.L = a.g.L
  full : AtTick M i p b.g (baseProjection.cutoff b.g) 3 Span.G 2 xx
  strong : AtTick M i p b.h (firstProjection.lens.cutoff b.h) 5 Span.H 1 xx
  weak : AtTick M i p a.g (baseProjection.cutoff a.g) 3 Span.g 2 xx
  half : AtTick M i p a.h (firstProjection.lens.cutoff a.h) 5 Span.h 1 xx
  outer : OuterTick M i p E xx

theorem Trail.atTick {M d h : ℕ} {i : Bin} {p : Sheet}
    {v : Trail} {rt pt xx : ℕ → ℕ} {u : Span → ℕ}
    {F : Motion} {cut : ℚ} {cfg : DualRate} {mode : ℕ}
    (hi : i.check = true) (hD : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hC : cfg.Valid F 100000000 cut) (audit : v.test i M d u h cfg rt pt xx p = true) :
    AtTick M i p F cut mode u h xx := by
  intro L I w t N hx H j hj hcap
  simp only [Trail.test,Bool.and_eq_true] at audit
  obtain ⟨hc,hx₀⟩ := audit
  have hit := allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
  rw [ite_eq_left hcap] at hit
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hx hC hc hit

theorem Bundle72.onOuter {E : ℚ} {a : Interval.Terms E} {i : Bin} {p : Sheet}
    {M : ℕ} {xx : ℕ → ℕ} {v : Bundle72} (h : v.outer M i p a.hl xx = true) :
    OuterTick M i p E xx := by
  intro L I w t hx H j hj
  have hit := allN_eq.mp h j (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true] at hit
  obtain ⟨hz,hp⟩ := hit
  rw [←a.hc.heavy,←a.hc.volume] at H
  have hw := Ribbon.Store.payOuter H Ribbon.Store.average hx a.hv hp
  exact fun J hJ hpos hmass =>
    (val_le.mpr (of_decide_eq_true hz)).trans (hw J hJ hpos hmass)

def Correct {E : ℚ} (a b : Interval.Terms E) : Prop :=
  Gates72 a ∧ a.g.f = 3/100 ∧ a.h.f = 303/10000 ∧ b.g.Y = topRate ∧ b.h.Y = halfTop ∧
    b.g.f = 3/100 ∧ b.h.f = 303/10000 ∧ b.g.A = a.g.A ∧ b.g.L = a.g.L

theorem Stamped.onSheet {k M : ℕ} {E : ℚ} {a b : Interval.Terms E}
    {i : Bin} {p : Sheet} {d : Docket} (r : Stamped k M i p a b d)
    (hi : i.check = true) (hc : Correct a b) :
    TickBook M i p a b (d.parcel.cap i) := by
  obtain ⟨u,hu⟩ := r
  simp only [Bundle72.test,Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩ := hu
  obtain ⟨_,_,_,yg,yh,fg,fh,ha,hl⟩ := hc
  exact ⟨yg,yh,fg,fh,ha,hl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic b.gv hG,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic a.gv hg,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic a.hv hh,
    Bundle72.onOuter (a:=a) ho⟩
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : Sheet} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {t w : Ideal R → ℚ}

theorem takeTick {cost z : ℕ} (h : AtMass I w t (value cost) (value (z+1)))
    (hp : P ∈ I) (ht : t P ≤ value z) : w P ≤ value cost :=
  h.single (val_nn _) hp (ht.trans_lt (rat_lt (by decide) (Nat.lt_succ_self z)))

theorem AtTick.single {F : Motion} {cut : ℚ} {mode factor j : ℕ} {u : Span → ℕ}
    {n : Ideal R → ℚ} (c : AtTick M i p F cut mode u factor xx)
    (hx : PayTable L 8192 100000000 (maxClock i xx))
    (s : F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hp : P ∈ I) (hj : j ≤ p.n) (ht : t P ≤ value (p.tick j))
    (h : w P ≤ factor * value (p.row j).C) : w P ≤ value (u (p.row j)) := by
  rcases lt_or_ge (u (p.row j)) (factor * (p.row j).C) with he|he
  · exact takeTick (c hx s j hj he) hp ht
  apply h.trans
  rw [← show value (factor * (p.row j).C) = factor * value (p.row j).C by
    unfold value rat; rw [Nat.cast_mul,mul_div_assoc]]
  exact val_le.mpr he

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : QuotePanel} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {row : Ideal R → Entry} {ax : Ideal R → Bool}
variable {v : Family}

theorem Register.single (reg : Register N C E i I ax row) (hp : P ∈ I) :
    Register N C E i {P} ax row := by
  have hsub : ({P} : Finset (Ideal R)) ⊆ I := singleton_subset_iff.mpr hp
  exact ⟨fun P h => reg.time P (hsub h),fun P h => reg.stop P (hsub h),
    fun P h => reg.samples P (hsub h),fun P h => reg.idle P (hsub h),
    fun P h => reg.parent P (hsub h),fun P h => reg.start P (hsub h),
    fun P h => reg.jet P (hsub h),fun P h => reg.first P (hsub h),fun P h => reg.second P (hsub h)⟩

theorem Register.tick (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hc : TickBook M i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g I id (fun J => (row J).N))
    (hg : Gates72 a) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
    (hv : Eligible72 v P) (o : Section.OpenGroup p (row P))
    (low : (row P).G/2 ≤ (row P).H) :
    Section.CapsAt p (Section.WithGrade (row P) v) := by
  have nn : 0 ≤ (row P).H := by
    rw [reg.first P hp hn]
    exact firstProjection.actual_nn s.survey.scale.large (reg.parent P hp hn)
  have cost : (3:ℚ)/100*(row P).G ≤ (row P).N ∧
      303/10000*(row P).H ≤ (row P).N ∧ 303/10000*(row P).J ≤ (row P).N := by
    have hi := o.2.2.1
    have hj := o.2.2.2
    norm_num [Dual.val,Dual.unit,rat] at hi hj
    exact ⟨by linarith only [low,hi],by linarith only [nn,hi],hj.le⟩
  have single := reg.single hp
  have sub : ({P} : Finset (Ideal R)) ⊆ I := singleton_subset_iff.mpr hp
  have hz {F : Motion} (hl : F.L = a.g.L) (ha : F.A = a.g.A) :
      Lens.Invoices F {P} id (fun J => (row J).N) := by
    intro U hu hq hsmall hcost J hJ hmem
    rw [ha]
    rw [hl] at hcost
    exact inv U hu hq hsmall hcost J (hJ.trans sub) hmem
  have mv := hv.1.directions hg
  have sv := hv.screens (D:=b) hc.highG hc.highH
  have right : secondProjection.lens.Compatible b.h E :=
    ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
  have sho := s.survey
  have outerH := reg.outer sho s.located.valid firstProjection Entry.H sho.left reg.first
    (fun J hJ he => (reg.idle J hJ he).2.1)
  have outerJ := reg.outer sho s.located.valid secondProjection Entry.J sho.right reg.second
    (fun J hJ he => (reg.idle J hJ he).2.2)
  intro j hj ht
  change (row P).t ≤ value (p.sheet.tick j) at ht
  have hH : (row P).H ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerH j hj) hp ht
  have hJ : (row P).J ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerJ j hj) hp ht
  have hG : (row P).G ≤ (↑(2:ℕ):ℚ) * value (p.sheet.row j).C := by
    norm_num;linarith only [low,hH]
  have hH' := hH.trans_eq (one_mul _).symm
  have hJ' := hJ.trans_eq (one_mul _).symm
  have here : P ∈ ({P} : Finset (Ideal R)) := mem_singleton_self _
  refine ⟨?_,?_,?_,?_,?_,hH,hJ⟩
  · change (if v.strongG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho Lens.flight_thin b.gm b.gc
          (hz (F:=b.g) hc.limit hc.budget) Entry.G (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
            rw [hc.fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.strongH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
          (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
            rw [hc.fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
  · change (if v.strongJ then (row P).J else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin secondProjection) b.hm right
          (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
            rw [hc.fh];exact cost.2.2)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightRight s.located.lower src) here hj ht hJ'
    exact val_nn _
  · change (if v.useG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho Lens.flight_thin a.gm a.gc
          (hz (F:=a.g) rfl rfl) Entry.G (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
            rw [fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.useH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
          (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
            rw [fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

def Geometry72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      ∃ v : Dual.Family, Eligible72 v P ∧ ParentCase (venue (band h m) i) (WithGrade r v) P

theorem shaped72 (f : Geometry72) : Shape72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have loc := s.sel.located
  have hq := quoted_at hk loc.row
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  have hc' : Correct plan.terms plan.strong :=
    ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
  have hb := (plan.stamped i loc.row).onSheet loc.valid hc'
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices s.data s.count ⟨s.low,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
  have ok := plan.ordered i loc.row
  simp only [Docket.ok,Bool.and_eq_true] at ok
  have pay := expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
  intro _ _ _ P hp _ hn ho
  obtain ⟨v,hv,hv'⟩ := f s cut sel P hp hn ho
  refine ⟨v,hv.1,hv',?_⟩
  have hm := q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
  exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 hv ho hm.low

end Atlas71.Physical.Mixed.Numeric
end

end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

theorem motion72 : MotionGrades72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  let pick := choose N C i plan.terms Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have loc := s.sel.located
  have hq := quoted_at hk loc.row
  have reg := q.register ((panel h m).slope/1000) pick loc.gap
  have hc' : Correct plan.terms plan.strong :=
    ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
  have hb := (plan.stamped i loc.row).onSheet loc.valid hc'
  obtain ⟨d,hc,hd⟩ := plan.bound
  have inv := q.invoices s.data s.count ⟨s.low,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
  have ok := plan.ordered i loc.row
  simp only [Docket.ok,Bool.and_eq_true] at ok
  have pay := expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
  intro _ _ _ P hp _ hn ho
  intro v hv hback
  have hm := q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
  exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 ⟨hv,hback⟩ ho hm.low

end Atlas71.Physical.Mixed.Numeric
end

section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72

def tree : ℕ → ℕ → Bounds
  | 0 => forest0
  | 1 => forest1
  | 2 => forest2
  | 3 => forest3
  | _ => forest4

def Pass (k : ℕ) (b : QuotePanel) : Prop :=
  Checks b.sheet.law.tax ∧ 8400 ≤ b.sheet.law.tax.proper ∧ 157 ≤ b.sheet.law.tax.curve ∧
  (k = 4 → (b.sheet.row b.sheet.n).C ≤ 207*unit ∧ (b.sheet.row b.sheet.n).G ≤ 75*unit ∧
    (b.sheet.row b.sheet.n).H ≤ 64*unit)
instance (k : ℕ) (b : QuotePanel) : Decidable (Pass k b) := by unfold Pass;infer_instance

def Aligned (k : ℕ) (b : QuotePanel) := b.sheet.book = tree k ∧ Pass k b
theorem nextEdge {k : ℕ} {l : List Bin} {i : Bin}
    (h : Aligned k (venue k i))
    (next : ∀ j ∈ l, Aligned k (venue k j)) :
    ∀ j ∈ i::l, Aligned k (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem edgeBand0 : ∀ i ∈ Settlement.lane 0, Aligned 0 (venue 0 i) :=
  nextEdge (i:=b0_0) (show Aligned 0 panel0 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_1) (show Aligned 0 panel26 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_2) (show Aligned 0 panel52 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_3) (show Aligned 0 panel78 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_4) (show Aligned 0 panel1 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_5) (show Aligned 0 panel27 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_6) (show Aligned 0 panel53 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_7) (show Aligned 0 panel79 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_8) (show Aligned 0 panel2 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_9) (show Aligned 0 panel28 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_10) (show Aligned 0 panel54 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_11) (show Aligned 0 panel80 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_12) (show Aligned 0 panel3 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_13) (show Aligned 0 panel29 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_14) (show Aligned 0 panel55 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_15) (show Aligned 0 panel81 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_16) (show Aligned 0 panel4 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_17) (show Aligned 0 panel30 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_18) (show Aligned 0 panel56 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_19) (show Aligned 0 panel82 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_20) (show Aligned 0 panel5 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_21) (show Aligned 0 panel31 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_22) (show Aligned 0 panel57 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_23) (show Aligned 0 panel83 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_24) (show Aligned 0 panel6 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_25) (show Aligned 0 panel32 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_26) (show Aligned 0 panel58 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_27) (show Aligned 0 panel84 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_28) (show Aligned 0 panel7 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_29) (show Aligned 0 panel33 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_30) (show Aligned 0 panel59 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_31) (show Aligned 0 panel85 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_32) (show Aligned 0 panel8 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_33) (show Aligned 0 panel34 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_34) (show Aligned 0 panel60 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_35) (show Aligned 0 panel86 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_36) (show Aligned 0 panel9 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_37) (show Aligned 0 panel35 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_38) (show Aligned 0 panel61 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_39) (show Aligned 0 panel87 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_40) (show Aligned 0 panel10 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_41) (show Aligned 0 panel36 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_42) (show Aligned 0 panel62 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_43) (show Aligned 0 panel88 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_44) (show Aligned 0 panel11 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_45) (show Aligned 0 panel37 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_46) (show Aligned 0 panel63 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_47) (show Aligned 0 panel89 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_48) (show Aligned 0 panel12 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_49) (show Aligned 0 panel38 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_50) (show Aligned 0 panel64 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_51) (show Aligned 0 panel90 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_52) (show Aligned 0 panel13 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_53) (show Aligned 0 panel39 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_54) (show Aligned 0 panel65 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_55) (show Aligned 0 panel91 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_56) (show Aligned 0 panel14 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_57) (show Aligned 0 panel40 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_58) (show Aligned 0 panel66 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_59) (show Aligned 0 panel92 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_60) (show Aligned 0 panel15 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b0_61) (show Aligned 0 panel41 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand1 : ∀ i ∈ Settlement.lane 1, Aligned 1 (venue 1 i) :=
  nextEdge (i:=b1_0) (show Aligned 1 panel67 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_1) (show Aligned 1 panel93 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_2) (show Aligned 1 panel16 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_3) (show Aligned 1 panel42 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_4) (show Aligned 1 panel68 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_5) (show Aligned 1 panel94 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_6) (show Aligned 1 panel17 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_7) (show Aligned 1 panel43 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_8) (show Aligned 1 panel69 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_9) (show Aligned 1 panel95 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_10) (show Aligned 1 panel18 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_11) (show Aligned 1 panel44 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b1_12) (show Aligned 1 panel70 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand2 : ∀ i ∈ Settlement.lane 2, Aligned 2 (venue 2 i) :=
  nextEdge (i:=b2_0) (show Aligned 2 panel96 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_1) (show Aligned 2 panel19 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_2) (show Aligned 2 panel45 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_3) (show Aligned 2 panel71 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_4) (show Aligned 2 panel97 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_5) (show Aligned 2 panel20 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_6) (show Aligned 2 panel46 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_7) (show Aligned 2 panel72 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_8) (show Aligned 2 panel98 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_9) (show Aligned 2 panel21 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b2_10) (show Aligned 2 panel47 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand3 : ∀ i ∈ Settlement.lane 3, Aligned 3 (venue 3 i) :=
  nextEdge (i:=b3_0) (show Aligned 3 panel73 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_1) (show Aligned 3 panel99 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_2) (show Aligned 3 panel22 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_3) (show Aligned 3 panel48 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_4) (show Aligned 3 panel74 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_5) (show Aligned 3 panel100 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_6) (show Aligned 3 panel23 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_7) (show Aligned 3 panel49 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_8) (show Aligned 3 panel75 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_9) (show Aligned 3 panel101 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_10) (show Aligned 3 panel24 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_11) (show Aligned 3 panel50 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b3_12) (show Aligned 3 panel76 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeBand4 : ∀ i ∈ Settlement.lane 4, Aligned 4 (venue 4 i) :=
  nextEdge (i:=b4_0) (show Aligned 4 panel102 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b4_1) (show Aligned 4 panel25 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b4_2) (show Aligned 4 panel51 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b4_3) (show Aligned 4 panel77 from ⟨rfl,by decide +kernel⟩) <|
  nextEdge (i:=b4_4) (show Aligned 4 panel103 from ⟨rfl,by decide +kernel⟩) <|
  (by simp)
theorem edgeAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    Aligned k (venue k i) := by
  interval_cases k
  · exact edgeBand0 i hi
  · exact edgeBand1 i hi
  · exact edgeBand2 i hi
  · exact edgeBand3 i hi
  · exact edgeBand4 i hi
end Edge72
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
open MvPolynomial
theorem seed_positive (p : PlaneLaw P F d) (v : InGraph P F H) (l : TwoLight P)
    (hy : 1 ≤ planeY F) : 1 ≤ planeA F ∧ 1 ≤ planeB F := by
  obtain ⟨G,u⟩ := make_law p v hy
  have hn : tangent F (jetH H) ∉ P := axis_det l v
  have h₃ : degreeOf 3 (jetH H) ≤ planeA F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (3:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.1
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.1
  have h₄ : degreeOf 4 (jetH H) ≤ planeB F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.2
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.2
  rw [tangent_apply] at hn
  constructor
  · by_contra! ha
    apply hn
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
      pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H) = 0 by omega),
      zero_mul,mul_zero,sub_zero]
    exact P.zero_mem
  by_contra! hb
  apply hn
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H) = 0 by omega),
    zero_mul,mul_zero,sub_zero]
  exact P.zero_mem
end Radial
end Iris71.Geo
end
end


noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual

def desk : ℕ → Panel
  | 0 => desk0
  | 1 => desk1
  | 2 => desk2
  | 3 => desk3
  | _ => desk4

def factor72 : ℕ → ℕ
  | 0 => 15959
  | 1 => 16374
  | 2 => 17484
  | 3 => 16095
  | _ => 11070

theorem prices {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    (desk k).ok (venue k i).sheet.book (factor72 k) = true := by
  rw [(Edge72.edgeAt hk hi).1]
  interval_cases k
  · exact voted0
  · exact voted1
  · exact voted2
  · exact voted3
  · exact voted4
end Iris71.Certificate.Corridor.Auction.Port

namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

def Physical72 (b : QuotePanel) (P : Ideal R) (r : Entry) :=
  ∀ {F d}, PlaneLaw P F d → 1 ≤ planeY F → ∀ {a : Bounds},
    Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick →
    val a.z*r.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F) →
    b.sheet.law.AxisPaid a r

theorem Fence72.floors (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢
    linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢
  linarith only [hg,hh]

theorem Fence72.voted (a : Fence72 r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F)
    (pay : Physical72 b P r)
    (chosen : Port.Covered b.sheet.book E (planeX F) (planeY F) (planeA F) (planeB F) r.N) :
    Live72.Outlet72 b P r := by
  obtain ⟨k,i,hk,ht,path,bid⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := a.floors hv p
  refine ⟨Radial.family (planeX F) (planeY F) (planeB F),?_,?_,ParentCase.axis hk ht path
    ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩⟩
  · unfold Radial.family
    split
    · exact p.full (by omega)
    split
    · exact ⟨F,d,p,hy,by omega,hb⟩
    split
    · exact p.front hy (by omega)
    trivial
  · unfold Radial.family;split_ifs <;> simp
  intro hz
  have h := bid.paid.resolve_left hz
  exact pay p hy h.1 h.2
end Iris71.Certificate.Corridor.Section
end

end
