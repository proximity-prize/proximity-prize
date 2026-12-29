import ProximityPrize.SubmissionLower.PriceSurfaces7112
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}

/-- For a common parent, debit exactly one surface or line error per child. -/
def Children.loss (c : Children N C i j) (J : Ideal R) :=
  if c.dim J = 1 then surfaceLoss J else Lines.charge J (c.hours J)

def Children.samples (c : Children N C i j) (J : Ideal R) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ) - c.loss J)/Lines.scale)

def Children.pay (c : Children N C i j) (E : ℚ) (J : Ideal R) :=
  firstProjection.payment E (value 170000) (c.hours J) J (c.dim J)

structure Batch (c : Children N C i j) (g : Decoders) (w : K) (t : Finset K)
    (E : ℚ) (e : Dual.Entry) where
  nodes : Finset (Ideal R)
  some : nodes ⊆ c.nodes
  fibre : Ideal R → Finset K
  subset : ∀ J ∈ nodes, fibre J ⊆ t
  onCurve : ∀ J ∈ nodes, On g w J (fibre J)
  time : ∀ J ∈ nodes, c.hours J = e.t-value 215000
  count : value 900000 < e.t → e.N ≤ ∑ J ∈ nodes, c.samples J (fibre J)
  price : (∑ J ∈ nodes, c.pay E J) ≤ e.Q

structure Service (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5))
    (C : ℕ) (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop where
  lines : Lines.LinePaid g w t N C i j E p
  face : ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 1 →
    ∀ Γ ⊆ t, On g w J Γ → ∀ (e : Dual.Entry) r, OpenAt e r → c.hours J = e.t-value 215000 →
    p.sheet.law.phase.cart r * c.samples J Γ ≤ c.pay E J

theorem service (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (frame : Sheets.Frame p.sheet.law.phase E) (hM : 5411000 ≤ M) (hm : i.hi ≤ 8100)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E) :
    Service g w t N C i j E p := by
  refine ⟨Lines.priced pk tune.low tune.high s fit,?_⟩
  intro c J hj hd Γ hg hon e r hr hh
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePay s c hj hd (hm.trans (by decide)) hM hr hh pk tune frame hg hon

theorem Batch.paid (u : Batch c g w t E e) (q : Service g w t N C i j E p)
    {d : ℚ → ℚ} (hx : ∀ J ∈ u.nodes, c.dim J = 1 → ∀ r, OpenAt e r →
      d r * c.samples J (u.fibre J) ≤ c.pay E J) :
    p.sheet.law.Paid e d := by
  intro r hr
  have hl : 0 ≤ p.sheet.law.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  have hp : 0 ≤ p.sheet.law.receipt (d r) r :=
    le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
  apply (mul_le_mul_of_nonneg_left (u.count hr.1) hp).trans
  apply le_trans _ u.price
  rw [mul_sum]
  apply sum_le_sum
  intro J hj
  have hn : 0 ≤ c.samples J (u.fibre J) := le_max_left ..
  rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
    have hh : value 900000 ≤ c.hours J + value 215000 := by rw [u.time J hj,sub_add_cancel];exact hr.1.le
    have hh' : r ≤ c.hours J := by rw [u.time J hj];exact hr.2.2
    have hx' := q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
    simpa only [Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
      Lines.adjusted,Lines.due] using hx'
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
    rw [max_mul_of_nonneg _ _ hn]
    exact max_le (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr
      (u.time J hj)) (hx J hj hd r hr)

theorem Batch.plain (u : Batch c g w t E e) (q : Service g w t N C i j E p) :
    p.sheet.law.Paid e (fun _ => 0) := by
  apply u.paid q
  intro J hj hd r hr
  exact (mul_le_mul_of_nonneg_right (p.sheet.law.phase.cart_nn hr.2.1.le)
    (show 0 ≤ c.samples J (u.fibre J) by exact le_max_left ..)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj))
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Dual
open Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j}

def Qualified (p : QuotePanel) (E : ℚ) (height : ℕ) : Prop :=
  let P := p.sheet.law.phase
  Sheets.GoodFrame P E ∧ p.sheet.law.hi ≤ 8100 ∧
  (jetCeiling71 height) ≤ P.L₀ ∧ 88024*(jetCeiling71 height)+122840*28896 ≤ 88024*P.L ∧
  2*(131071+height) ≤ P.L₂
instance (p : QuotePanel) (E : ℚ) (height : ℕ) : Decidable (Qualified p E height) := by
  unfold Qualified;dsimp only;infer_instance

theorem Qualified.service (u : Qualified p E height) (lo : 1008 ≤ h)
    (hi : h ≤ 5464) (hh : h ≤ height) (pk : Packet72 g w t h)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E)
    (hM : 5411000 ≤ M) : Service g w t N C i j E p := by
  obtain ⟨hf,hm,ha,hb,hc⟩ := u
  have hjc := jetCeiling71_mono hh
  have ht : Tuning72 p.sheet.law.phase h := ⟨lo,hi,by omega,by omega,by omega⟩
  exact Auction.service pk ht (Sheets.frame hf) hM (fit.1.symm.trans_le hm) s fit

end Iris71.Certificate.Corridor.Auction
end
