-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky024

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualRoot -/
section
namespace Iris71.Dual
structure Step where
  g : ℕ
  v : ℕ
  y : ℕ
def Step.large (a : Step) : Bool :=
  decide ((unit+timesUp 119700000 a.g)*unit ≤ a.v^2)
def Phase.recN (P : Phase) (g : ℕ) := reciprocalN (P.L₂*g)
def Phase.argument (P : Phase) (g h : ℕ) :=
  overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root (a : Step) (P : Phase) (h : ℕ) : Bool :=
  decide (P.recN a.g = 0 ∨ (P.argument a.g h)^3 * unit ≤ a.y^4)
def Step.top (a : Step) (P : Phase) (h : ℕ) : ℕ :=
  if P.recN a.g = 0 then 246*unit else
    min (246*unit) (timesUp 546709 (timesUp a.g h)+timesUp 146867 a.y)
variable {a : Step} {P : Phase} {z : Entry} {h t y : ℕ}
theorem Step.large_bound (hv : a.large = true) :
    1+val 119700000 * val a.g ≤ (val a.v)^2 := by
  apply le_trans (add_le_add le_rfl (le_timesUp _ _))
  rw [← val_unit, ← val_add]
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hv)
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  push_cast
  linarith only [h']
theorem root_bound (hv : t^3 * unit ≤ y^4) : (val t)^3 ≤ (val y)^4 := by
  have h' := Nat.cast_le (α := ℚ) |>.mpr hv
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  linarith only [h']
theorem Phase.recN_bound (P : Phase) (g : ℕ) :
    val (P.recN g) ≤ reciprocal (P.L₂*val g) :=
  reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound (P : Phase) (g h : ℕ) (hu : 0 < P.recN g) :
    val g ^2 * val h / reciprocal (P.L₂*val g) ≤ val (P.argument g h) := by
  have hn := P.recN_bound g
  apply (div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
  apply le_trans _ (le_overUp _ hu)
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : z.N ≤ val (a.top P h) := by
  have hn : z.N ≤ val (246*unit) := by rw [val_whole]; norm_num; exact hz.limit
  unfold top
  split
  · exact hn
  rename_i he
  rw [val_min,val_add]
  refine le_min hn ?_
  have hp : 0 < P.recN a.g := Nat.pos_of_ne_zero he
  have hx := (val_pos hp).trans_le (P.recN_bound _)
  have hy := root_bound ((of_decide_eq_true hu).resolve_left he)
  have ht : (val a.g ^ 2 * val h / reciprocal (P.L₂ * val a.g)) ^ 3 ≤ val a.y ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
      (P.argument_bound _ _ hp) _).trans hy
  apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
  rw [mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : Price z (val 0) (val 0) (val (a.top P h)) :=
  ⟨by simpa using hz.front, by simpa using hz.reverseHalf, top_bound hz hb hg hh hu⟩
end Iris71.Dual
end

/- IrisDualProjected -/
section
namespace Iris71.Dual
def Phase.projectN (P : Phase) (W : Window) (d c : ℕ) :=
  P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable {P : Phase} {W : Window} {z : Entry} {a : Step} {c d g : ℕ} {D : ℚ → ℚ}
theorem Phase.Projected.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < c) (hh : z.H ≤ val c) (hq : P.Projected z D)
    (hd : Active z (val W.r) → 0 < D (val W.r) ∧ D (val W.r) ≤ val d) :
    val (P.projectN W d c) * z.N ≤ z.Q := by
  apply Phase.Paid.localBound hp (hq _ hh) hz hi
  intro ht
  obtain ⟨hl,hr⟩ := hd ht
  exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.C) (hg : z.G ≤ val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x)) :
    val (P.projectN W (lowDegreeN g) W.C) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hi.front (fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H)
    (hg : z.G ≤ val g) (hx : 0 < val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x)) :
    val (P.projectN W (jetDegreeN g) W.H) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hh (fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H) (hg : z.G ≤ val a.g) (hx : 0 < val a.g)
    (hv : a.large = true) (hq : P.LargePaid z) :
    val (P.projectN W (invDegreeN a.g W.r a.v) W.H) * z.N ≤ z.Q := by
  apply (hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
  intro ht
  have hr : 0 < W.r := Nat.pos_of_ne_zero fun h =>
    ht.2.1.ne' (by rw [h,val_zero])
  exact ⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half {l b : ℕ} {x u : ℚ} (hl : val l ≤ x)
    (hv : x/2 ≤ u) (hb : u ≤ val b) :
    l ≤ 2*b ∧ u-x/2 ≤ val (b-l/2) := by
  constructor
  · apply val_le.mp
    rw [val_scale]
    norm_num
    linarith only [hl,hv,hb]
  · rw [val_ramp]
    apply le_max_of_le_right
    linarith only [hl,hb,val_half l]
end Iris71.Dual
end

/- IrisDualLow -/
section
namespace Iris71.Dual
open Certificate
def Score.low (s : Score) (P : Phase) (W : Window) (l g : ℕ) : Bool :=
  let u := P.lowRateN g
  let q := P.projectN W (lowDegreeN g) W.C
  s.direct P .base l u W.C 362221118 0 q &&
    (if l ≤ W.g then s.direct P .weak l u (min W.C W.h) (246*unit) 0 q else true) &&
    (if l ≤ 2*W.H then s.direct P .front l u W.H (246*unit) 0 q else true)
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {l g n ρ : ℕ}
theorem Score.low_sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hl : val l ≤ z.G) (hg : z.G ≤ val g) (hcase : LowCase z.family n ρ)
    (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val n))
    (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
    (hs : (w.atTime p W.t).low P W l g = true) :
    z.N ≤ w.charge p z := by
  have hq' := Phase.Projected.low hp hi hz.toBasic hc hg hq
  have hb' := (hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
  unfold low at hs
  dsimp only at hs
  obtain ⟨h₀₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₀₁
  have side := fun h : l ≤ 2*W.H => by
    rw [ite_eq_left h] at h₂
    exact h₂
  generalize hf : z.family = f at hcase
  cases hcase with
  | medium =>
    have hG : z.G ≤ val W.g := by simpa [Entry.g,hf,Family.useG] using hi.g
    have hH : z.H ≤ val W.h := by simpa [Entry.h,hf,Family.useH] using hi.h
    rw [ite_eq_left (val_le.mp (hl.trans hG))] at h₁
    exact direct_sound hb' hz hf (by rw [val_min]; exact le_min hi.front hH) hl hq' hi.right h₁
  | front =>
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1)
  | cheap => exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
end Iris71.Dual
end

/- IrisDualHigh -/
section
namespace Iris71.Dual
open Certificate
def Score.high (s : Score) (P : Phase) (W : Window) (l : ℕ) (a : Step) : Bool :=
  if l ≤ W.G ∧ l ≤ 2*W.H then
    let h := W.H-l/2
    let q := P.projectN W (invDegreeN a.g W.r a.v) W.H
    a.large && a.root P h &&
      s.direct P .full l (P.properRateN a.g) W.H (246*unit) 0
        (P.projectN W (jetDegreeN a.g) W.H) &&
      s.direct P .full l («over» unit (graphCostN a.g h)) W.H (246*unit) 0 q &&
      s.direct P .full l 0 W.H (a.top P h) 0 q
  else true
def Step.check (a : Step) (s : Score) (P : Phase) (W : Window) (l : ℕ) :=
  s.low P W l a.g && s.high P W l a
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {a : Step} {l : ℕ}
theorem Price.round_zero {x : ℚ} {u : ℕ} (h : Price z x 0 246)
    (hn : 0 ≤ z.N) (hu : val u ≤ x) : Price z (val u) (val 0) (val (246*unit)) := by
  have hr : Price z x 0 (val (246*unit)) := by rw [val_whole]; norm_num; exact h
  exact hr.round hn hu val_zero.le
theorem Step.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val l ≤ z.G)
    (hx : 0 < z.G) (hg : z.G ≤ val a.g) (hr : Linked P z)
    (hs : a.check (w.atTime p W.t) P W l = true) :
    z.N ≤ w.charge p z := by
  have hx' := hx.trans_le hg
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hs
  have high := fun hf : z.family = .full => by
    have hG : z.G ≤ val W.G := by simpa [Entry.sG,hf,Family.strongG] using hi.G
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    have hJ : z.J ≤ val W.H := by simpa [Entry.sJ,hf,Family.strongJ] using hi.J
    obtain ⟨hlt,hh⟩ := floor_half hl hz.front hH
    have hj := (floor_half hl hz.reverseHalf hJ).2
    have hlg := val_le.mp (hl.trans hG)
    rw [Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact And.intro hH (And.intro hh (And.intro hj h₁))
  cases hr with
  | low hf hb hq => exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
  | proper hf hb hq =>
    obtain ⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩ := high hf
    have hq' := Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
    have hb' := (hb _ hg).round_zero hz.samples (P.properRateN_bound _)
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | graph hf hb hq =>
    obtain ⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := (hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | dormant hf hb hq =>
    obtain ⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := Step.sleeping_price hz hb hg hj hu
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end Iris71.Dual
end

/- IrisDualPlan -/
section
namespace Iris71.Dual
open Certificate Finset
structure Strip where
  size : ℕ
  step : ℕ → Step
def Strip.left (S : Strip) (i : ℕ) := if i = 0 then 15000000 else (S.step (i-1)).g
def Strip.check (S : Strip) (s : Score) (P : Phase) (W : Window) : Bool :=
  decide (0 < S.size ∧ 2*W.C ≤ (S.step (S.size-1)).g) &&
    allN S.size fun i => (S.step i).check s P W (S.left i)
structure Plan where
  atlas : Atlas
  row : ℕ → ℕ
  strip : ℕ → Strip
  w : Weights
def Plan.check (A : Plan) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  decide (0 < P.C) && A.w.free P &&
    allN A.atlas.size fun i =>
      let W := A.atlas.window i
      let s := A.w.atTime p W.t
      decide (0 < W.C ∧ 0 < W.H) && s.small P W && D.axes s P W && (A.strip i).check s P W
def Plan.fits (A : Plan) (b : Bin) (n : ℕ) : Bool :=
  A.atlas.covers b.table A.row && A.w.check b n
structure Bound (P : Phase) (p : Parameters) (D : Catalog) (b : Bin) (n : ℕ) : Prop where
  result : ∀ {ι : Type*} {I : Finset ι} {r : ι → Entry},
    b.table.Valid → Upper I r b.table → Totals p b r I →
    (∀ i ∈ I, (r i).Basic) → (∀ i ∈ I, Local P D (r i)) →
    (∑ i ∈ I, (r i).N) ≤ val n
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {S : Strip} {A : Plan} {D : Catalog} {b : Bin} {n : ℕ}
theorem Strip.cover (hs : 0 < S.size) (hl : val 15000000 ≤ z.G)
    (hu : z.G ≤ val (S.step (S.size-1)).g) :
    ∃ i < S.size, val (S.left i) ≤ z.G ∧ z.G ≤ val (S.step i).g := by
  by_contra! h
  have hh : ∀ i < S.size, val (S.step i).g < z.G := by
    intro i
    induction i with
    | zero => exact fun hi => h _ hi hl
    | succ i ih =>
      intro hi
      exact h _ hi (by simpa [left] using (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val 15000000 ≤ z.G) (hr : Linked P z)
    (hs : S.check (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true hu
  have hh : z.G ≤ val (2*W.C) := by
    rw [val_scale]
    norm_num
    linarith only [hz.front,hi.front]
  obtain ⟨i,hh',hl',hg⟩ := cover h₀ hl (hh.trans (val_le.mpr h₁))
  exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
    (allN_eq.mp hv i hh')
theorem Plan.local_bound (hd : D.valid = true) (ha : A.check P p D = true)
    {i : ℕ} (hi : i < A.atlas.size) (hw : (A.atlas.window i).Inside z)
    (hz : z.Basic) (hc : Local P D z) :
    z.N ≤ A.w.charge p z := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hP,hF⟩ := Bool.and_eq_true_iff.mp h₀
  have hp := of_decide_eq_true hP
  have hm := allN_eq.mp h₁ i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩ := hm
  cases hc with
  | free ht hf hq => exact Weights.free_sound hp hF ht hz hf hq
  | small hc hq => exact Score.small_sound hp hw hz hc hq hs
  | axis hc ha => exact Catalog.sound hp hd hw hc ha hx
  | linked hc hg ha => exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound (hd : D.valid = true) (ha : A.check P p D = true)
    (hc : A.fits b n = true) : Bound P p D b n := by
  obtain ⟨hc',hn⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_⟩
  intro ι I r hv hu ht hz hl
  apply ht.bound (Weights.check.sound hn)
  intro z h
  obtain ⟨i,hi,hw⟩ := Atlas.exists_window hc' hv hu hz h
  exact local_bound hd ha hi hw (hz z h) (hl z h)
end Iris71.Dual
end

/- IrisDualSource -/
section
namespace Iris71.Dual
open Certificate Finset
structure Sources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop where
  basic : ∀ i ∈ I, (r i).Basic
  localBound : ∀ i ∈ I, Local P D (r i)
  total : (∑ i ∈ I, (r i).Q) ≤ Q
  pressure : Pressure L (val 250000) (val p.gap) (val 205000) Q
  sG : Motion.Source κ p.G L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
  sH : Motion.Source κ p.H L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
  sJ : Motion.Source κ p.H L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
  g : Motion.Source κ p.g L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
  h : Motion.Source κ p.h L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
  H : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).H) (fun i => (r i).t)
  J : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).J) (fun i => (r i).t)
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}
theorem Sources.mass (h : Sources κ p P D I r L Q) {f : ι → ℚ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    Mass I f (fun i => (r i).t) (val 250000) (val 5800000) :=
  ⟨hf,fun i hi => (h.basic i hi).time,fun i hi => (h.basic i hi).endTime⟩
theorem Sources.sum_bound (h : Sources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.g (h.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.h (h.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual
end

/- IrisAxis880 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a880c : ℕ → ℕ := entry 3 0x892492492492492492492492489249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a880G : ℕ → ℕ := entry 34 0x331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd331c4d7f4cc7135fd3b90581c4ee4160713b90581c4ee4160713b90581c4ee416071a100d779a6a0447c09a1d041f66874107d9a1d041f66874107d9a1d041f646a3e60891a8f982246a3e60891a8f982246a3e60891a8f982246a3e60891a8f982246a3e60891a8f982246a3e6088934eee5224d3bb948934eee5224d3bb948934eee5224d3bb948934eee5224d3bb948934eee5224d3bb948934eee5224d3bb948934eee5224d3bb9488d0e11462343845188d0e11462343845188d0e1146234384518808c5732202315cc87a4b7a260303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e44820303912080c0e4482017359dd805cd6776017359dd805cd6776017359dd805cd6776017359dd805cd6776017359dd805cd6776017359dd805cd6775dfa32f6877e8cbda1dfa32f6877e8cbda1dfa32f6877e8cbda1dfa32f6877e8cbda1dfa32f6877e8cbda1dfa32f6877e8cbda1dfa32f6877e8cbda1de12f8267784be099de12f8267784be099de12f8267784be099de12f8267784be099bc42cdb16f10b36c5bc42cdb16f10b36c5bc42cdb16f10b36c5bc42cdb16f10b36c5bc42cdb16f10b36c59a72a33d669ca8cf59a72a33d669ca8cf59a72a33d669ca8cf59a72a33d669ca8cf59a72a33d669ca8cf59a72a33d669ca8cf556d24e54555085c4553b1dfce54ec77f39350223e04cdc7b2753371ec9d4cdc7b2753371ec9d4cdc7b2753371ec9d4cdc7b27531e1b55a4c786d56931e1b55a4c786d56931e1b55a4c786d56911a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a111a1c2284468708a110118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6440462b9910118ae6
def a880H : ℕ → ℕ := entry 35 0xd5ecbcf98a304642e4164111f482c8223e6a6ae857ed4d5d0afd77e31cb52efc6396a534dcf51ca69b9ea392749215724e9242ae49d24855c830c6472d0618c8e5a0c3191cb3a698cfc674d319f8cd1f1627b9a3e2c4f72f26dcb125e4db9624a9a464cc95348c99926430e24e4c861c49c8ad2ee19915a5dc331fbe2157c3f7c42af87c99a3a00f93347401939348a820aacbfc9b21fabfd300ae4ea4556ad1f90aad5a3f203def39db07bde73b628d7ee4e24e6ff9d74a3988b1b1427352b8284e6a570509cd4ae09edac79d16f2e2ae42c1e9c0d4583d381a8b07a703515779596e2aef2b2dc55de565b8a6fee93914dfdd27229bfba4e4525003bd0bfbb370d96c7f60232d8fec0465791856a4af230ad49500ccb2f2a019965e51a4510d0a348a21a13d15bd3827a2b7a7045c9e85208b93d0a411727a148365ab71c86598c8fc0cb3191f817eae527a2fd5ca4f45aedd1208eb99cec89b14581a12280e65847ba47dcace90fb11b9b0ef09c5361de138a69dce0b24ca3e3a689947c74d131601dbaa5f31e8d6cbe63d1ad9734c1c5f2d3a12ac65a742558cadcba574956d9876b2adb30ed652280f3c4a4501e7893a66f277274cde4ee4c3adadec9875b5bd9f745628538fb77f3271f6efe64e3eddfcc9a1eda3aa343db4754687b68ea8c2bd875b1857b0eb630af61d6c5b718f500b6e31ea0249ee56a140f1b4b7a81e3696f4e9b31fa99d3663f5335174bfca6a2e97f94c3c503b99878a07732d62ee4fe5ac5dc9fca9b1508515362a10a28a52ad20879e96e450f3d2dc89e59531aa3cb2a63546d8ae3af8db15c75f1903d72ce3207ae59c8e0f897151c1f12e2a383e25c53ebbae9c27d775d384faeeba709c1b60e783836c1cf065c28bc28cb85178525201eff943bb5131e8776a263d0312dc0c9db79d8ab3b6f3b1567220b2accd3a939209a7527241332324f8e5f29a4b4cbe534969a561fe17442f69b0da72c4213b0e588427621f49b04a504253bfc8fec7b46d1fd8f68da3fb1ed1b40d99866681b330ccc4f3b5ce62e01dc83537450df646e8a1bec8a8ecd16f151d9a2de21ef1e3f4c4979fe015e8360522bd06c0a44e25511889c4aa23111764ebf022ec9d7e03ebc95bf27d792b7e4faf256fc9c67b0b0d38cf6161a66f3cae7ccde795cf99bcf2b9f2ebc21f5e5d7843ebcaa585b9e954b0b73d2a9616e7a4e0f889246f144ff80de289ff01a95a31e82e0ea100046c75249375276d346232cc7bcc46598f7988cb31ef2bc3ea5035787d4a069c189b48d38313691a2e01bc3f45c03787e7d472495cfa8e492b9c5b2ef6b38b65ded666c1c3ff8cd8387ff17518f40e2ea31e81c5d463d0386eb042270d3e4fd5216ee4d0bc2a4e47790523dad3309fbd96e8135ffa6d4259083fb048c2263708cc688f1
def a880J : ℕ → ℕ := entry 33 0x3350a30c19a8518610ead7c5a66a1461843ab5f1699a8518610ead7c5a66a1461843ab5f1699a8518610ead7c5a6ecea41d3350a30c21d5af8b4dd9d483a66a1461843ab5f1699a8518610ead7c5a66a1461843ab5f1699a8518610ead7c5a66a1461843ab5f1699a8518610ead7c5a66a1461843ab5f1699a8518610ead7c5a66a146183350a30c19a851860ef12b6a477895b524c1f69b39de256d48efe40cd877895b52a1352d06cd5ab3be6694566b155582b6d9e6808aecd28acd62aab056db23ba9e1ea2380b19caf9ff08e47753c3d4470163395f3fe11c8eea787a88e02c672be7fc2391dd4f0f511c058ce25a511c9338800f9896944724ce2003e625a511c9338800f9896944724ce2003e625a511c9338800f9896944724ce2003e635ffcdd312d288e4890536a14caff955e2414da8532bfe557890536a144829b50a20f46bff107a35ff87d90d2f407a9cea6453fd77f229febbf850be8d7c07a9cea6453fd77f0a17d1af80f539d4c8a7faefe142fa35f01ea73a9914ff5dfc285f46be03d4e753229febbf850be8d7c8a7faefe03d4e753229febbf80f539d4c8a7faefe03d4e7530122580890ebe80ec253ed8360244b01121d7d01d84a7db06c0489602243afa03b094fb60d80912c044875f40760244b010f03a42ce8877dd71bc0e90b3a21df75c6f03a42ce8877dd71bc0e90b3a21df75c6f03a42ce8877dd71bc0e90b3a21df75c6f03a42ce8877dd71c409e7d09dee44e5910279f4277b913964409e7d09dee44e5910279f4277b913963fcfe281dcd6edfeede8a11f27f9fc503b9addbfddbd1423e4ff3f8a076f4508f93fcfe281dbd1423e4cda1fcb8772bba66b573d6af59b43f970ee5774cd6ae7ad5eb3687f2e1dcaee99ad5cf5abd66d0fe5c3b95dd335ab9eb57aabd1d24465df975bb2bdc4c59548336029ae9bd094d10d0b42eb5c65f5449dfeda9a21a1685d6b8cbea688685a1344342d0995985c75d077eee26566171d741dfbb8995985c74cacc2e3a24e630b953de088689398c2e54f78221a24e630b953de088689398c2e54f78221a459ba8cd1273185ca9ef0443449cc6172a7bc110d22cdd46689398c2e54f78221a24e630b953de08869166ea33449cc6172a7bc110d22cdd46689398c2e449cc617224e630b91273185c8871708c549374512427b3a4910e2e118a926e8a24438b8462a49ba28910e2e118a926e8a24438b8462a49ba28910e2e118a926e8a24438b8462a49ba28910e2e118a926e8a2484f6749221c5c23110e2e1188871708c4438b846221c5c23110e2e1188871708c4438b846221c5c23110e2e1188871708c
def a880g : ℕ → ℕ := entry 30 0xe1c3de840d4c0bd06961ad41a78087086c481c21d41d60b3b3d842d19a000c5501ec3194b3e0d7323143613b450d8557e43a7ed0d0eb527f83ad8a0f0fe9b4c43fdeb92110c8824448ca721212b4ac48fd39512fa70544c2cfa013efffb050113af1486714852366ac14c0a3185339ca41753892c5d70935228f166ce1c3fde03dfc3202e58ea80cc958a833753b10d004200340219a0a78c52828323ac0a060cc02b199e90b9eef642ecc2e00d3f3a5025e532509794c9426031300987e41c284d7710ae960282bc636b0b14eb943021dc30c12d66c32f99e508ec8c6823b231a096e236427a97490aaf23dc2aa2bc00b7b869c3087a1b0d16b93832806540d9ece0c384c14e0f3fb2583d0203008e60a7823c14c009b38430290cfdc0b293da43238e8408d9069827e60120fa25c5c251bf9308ec497425a380c0a4b0a2c29ff97609e768a82b4def10b03e85829ad71b0b601ac42e2931b0af90b142fdb28d0c6937d8307929c0d1fa23c342bc4f0d3dc1fc354384b0e4832383a9d8f20fb0a70c216529309114ddc26037fe098756c029f3de30b01a6402c268030bef10dc320bae50c835d0835720220dd0f8141f3228807cf71f820ba6df0900316425c41dd0a46bc542afb4180b90a388305f2660cc3f4943587f350def1be43a478f00f878e6828926830a8e7bf82f110240c371a2036165430dddc2983ce20430fcd14402740bea0a45be582924b460b6233982f9fb8c0bfbb2d8344238c0daef99c3a9cfeb0f62939025b1be109e5860428c11f00ae7910c2d755880ba33274321300c0d041e0435800060e4be7f43a9a7b00f14c0d4164c1e10df620343963b3b0e5f8a141f90f5204ffc56832b71290cadc72032f3eec0dbf84f83827d4a0ff3404c13e50de0e19f6f43881cf710ad390c42f1a9311b72c6811cc14f0a36a910292d9730b5fdf442daee1d0ca425a833358310daa9a10378b8d00de72e2c3b0db130ef538b03e4d7b10fd1aee03f74e3f10849f3042ea507112d137045a04b5117f566c47346cf11d32f80474f6da11e4d13451ed87c15479cc811b20d30bdf29742fbe1f40bf1e83c34cf5c80d3f6dcc3981fd10e7e55d03e995190fb829d843eee8a111415dc49295ca125f2a8c4d958cc138046d051c00c0148b2e4c522fe83150b95f8544a9d9182195e069836c71a62249c69ade101a7d50a86a60d471abcf4646bb2543
def a880h : ℕ → ℕ := entry 29 0xec3c95119a36665299f08e958215d46266e0a337a3a94a66988a5d78935066243a867c66136d164a9c363ec4e1d887a57eecf92daf6f896e1fc048bebbd247f4f21181f6868cc9a0642b161fa1aafb9cfbf70007e6b0ed3bb3a469df83a54deff6b06fa69d3338ddac19d814dce376f7271e574044386d2a41309c070f15869587a83495882da4e581b03612e341b09ffe0aa03df851a03c02a8fc04168b6510c28385061ea100369e3b817e1b3b0b7a6f585c1be0c2e3074e17c247c0cdd76786738d6432d1d7c1b975b90dd79220733961031e19de17b50850c86a5c06540a70368d05c1a1b2790e0fc6f07381a183e4e3161d2d61d0fbd0100728a2e43e0c9361f07eda0e2416a86a343b439a1aec1cb48ad0f9bec0885833743d4b65a1fc4f210fe84f508e8b77c409b7a81fa3d90114e29808a2065c3e3a40a2202c4910e59b307b422b44348b5c21478f80f6ae588867b6c04302d5c2044e62117914b88528cd84397cce20841de117004c08ad0d184a50d2a20bbaad1019dc6886ffc9843adce02225d2d11eae8808fbf230486b7e025f65e812fbdb60984b6ac4ebd766261bfd410ebae808dcec28462b35424cd6ed123321e0983e5d44b86b4a277ca711353c450a21840c4ee0528293ce32150e4fe8b82674c5fd46682fce40818d06ef8c64a68065abbf032f87ed1a750500c8d45d4691d19434a01ca19b82148d7322306c4bb8434e658a1bb3e638d6cf5f470c4c00368d48a1a214640d7353d86e207b834a91381af66550dec68986b6511c372d9861c7fbeb0d9656746fe3ce026e70442bd54fe13639a089b64518377fa9414e162c97bdbedcbdee1be5f68f182e6611017b0a4fc41c4c382fe0a2e28c48ca146ba730935b47e49f0c2e1f720178cc95768d154ab2697ed7f33f97f09a17d16cce84be468932a4322236599785864cc01c00621546e31b00f91770e4f8be756425f802982d239fd16db894cab1545056b07582b922909450231c73c666439e56161bd0bd50dca3884581195439922c9448eed8a276ba4513ecb8687ebdee443196920fe91650a185c0806396c407af2a9f47e578fba61627a00e953d45e9c9d4d75d0ebb0aa2701b64938583659c2d329888fe36e41a605b208ab00106830707f9a4c23e0c3e11e2eb960eb009c0726861837b9a00
def a880j : ℕ → ℕ := entry 29 0xe2ab0a081ab352c22e17c00d499150b26e06043ed8183b7b0e816a3e701053d198638ef0c473a9861d4f4100d9330189ae4c003fc5a4c1d8a711151182b080403e85a4a3ba22696bf17edabf0928febc6481ed6263d7cf1a659940a0c66dc6cb322229454c81b79d4f0a71e0447b88ce42ee820422b27951c5565300f8caa01740d1a105757c06744e2c345c6a41a17e5e0a7c2c88507fb082825d0817dd91a0bf1ce585db82483aae68012f967f0a8d02c84e43c18262d42e16712f70b3bb46857abe1c315db3e18c682d0c172ce8718a3d023bfcf214008540971bc3058e5a8c2accdc817e3fdf0b7fe7d06cc5f74346edd21c4c5510da400007e2ed203ee75ac1e8ca4108e971d8502a3e826dce8a170272c0b2d829064983c42371b7e13faad40fa864904a561d42848446153d5ba0aa2e66854215302cb5f0e165fc950b0862885e134302f04d00171dfa80c624fc062e74d431b90d21b5a8c00d8fa78075c2e24350c8f41e0e95a0e4e0058844ed1c3edc1ec10b96360a3cc0f84e91ee8262ce5217aea8a0b5fe278587100835e4af619dc14d0c88771078adfe0375a6860f9fe3008e38ee841916d428f98f612ea4cc0bb206d0561c07834a5f36183a2170e873e386b3ea0c3f6ed541d307f411ac8f605c62d002a4c6d41acb2d80c3c73687b29604378f53c22a8b390fd3ff805a35d9c2aad912149c0bb0d14af0062edf1830056161e066630db56c3886b43803da74da12e27bd0b7e5e0854eb3c42bb48321a65a730c1fd6e864591543c775521bde8130e533290881ef843ed91ca0b2cddc10abd5b08928bb439a19660fd32bc05032cc87b483fc358c466198b50210b5c248709c2203ff872209f955b1127aa107150f6c5126b64218fbcd11c34c2823b364c32be43e14a68be0e20b8a05ba3a983ecdf6019ae58210f97990760fd6437c744224ac8b20f00aa289ac4700433f4e81fd2b7e14843430863b0345555bc624ff710118cb940b0e19c84bc638023c2fdc11f281a8a4586a4555f91808dfd550ec30cc865831782fec64420d55580d499f408f042703a25f2826eb5a10fc44220a8f17f44484e762d7c867126d4d48c0f1bdc4e3d20032d381115d71fe8a4de49c546f1d42a45bc518342710d3a937869d9c5a34ff9881a91b260d5655c46b461c4360298c
def a880Z : ℕ → ℕ := entry 28 0x9bc181f024b1d6048b3f60490b3405cf9fb05d5a8907bfa2907c756a088206e088d2e709476da0953b370953fd20a16ca40a259710a2647e0afa75a0b0419c0bc319d0bd2b6e0c77f9a0c96bec0d17d930d237140dc142c0dcf45a0e290d60e2dfe40e513370e5aba91017c6d101db7217d7a0726f065e02ac38107fe68908d24a108e00f908f82c408f85b7000000006eed0306ea52e076f07b08046a3081249e09239db06893830689383068e5f7069349606f382c0787280078ccc607a532b084d385085460508cabda06281d806281d8068185006d7392075efac075a86707ebfc6085ec5f0907ac108b5d5209658e109b5bb70a852b60a85b9d0623a03062ab8606b162407148b607b337908a980b061aa5806e1aa90ac93cf06668370627ef5067de390719eb9073e63106d52f407780d90799760073038007d911607f62d70791f73084106a088ff86085c471090dd1b08ff8b509229a1092fcb409da6b20a1c17b0ad319205c28580641792068e7230692e7d073c5d70797e72079d67d083bb2708a1b3c08a20210937d00098829d05616ad05636c005a51310635ab0068383a0716f360769cb007fa8d40857ca808ce91f093b98d099cf4f0a0d4270ab6bee06ff66d0748734081e28f086d65209542760990fce0a803510ae6b5b06c529c07164420718a2607da83b0836c64084469909036ab0970b5f0a1bfed0a9d3bb068058506d3e2407077570785e8907d728708075ae08a2f7108fad5e093a39d09dcfa50a1b8fc0a678af03d882c09a1cc409e5f5c09ea85e0571c490372eac08bf43608bf45108c9c29097c1ff09af7ad0b010b7036e6d709ba85f09beffc0b8158d0b8bd400c38d3b0311d01070bdc4071a2ac07d8e8507e114e08b8a0208d5122096db19099486809977ca0a2f6ed0a51c9f0abee560ae9e2d0af1d8d0b655610b8a8fa0bd98d90c024170c124e40c47f560c4c2710c4c9da0c585110e216c10eae522030d52c0830b99083c048083da84091bc280923c1309eb2f009ffc4e0acbf9f0ad847a0bb781e0bc84fe0c9e5b90cacb9b0d61a1f0d742ef0e1993c0e2c5240e2cded0e84e880e89c8d10a5ee51232cfb1233b30123a22412467201258ffa127259b1293357
def a880R : ℕ → ℕ := entry 36 0xcb73535ac1a2df76b924bb52f2a24d1177a7297a6aa80298fa92402fcda1be42fe5064b0320e504d1322e9569b343d5c74a345f4fbf734601b509366f59b1a36968dd993698617c038be20f4138d696e523ab28a0543ad8bec4d3c6707a443caffeef13dde451ad3df91e0043f61e384b3f818224c404a97140405594acf40a3ac42840b8bd2234472d4d47447f308d752eeb4f886939496311c3e77ad1308aea6f432f4a649b331bbe71d335fe657533606b5b90000000002d40b3a202d323de992ed5ffa94309cde8ac30c63c76733d9c58f02bf4bf4262bf4bf4262c05d4a792c16186082d4fcfb682f20aceaa2f3211d412f7cfe35f31745ff15318959cac32df2b24a2aada41122aada41122bdb2bbdd2cf482c1b2ea40c4eb2e9625a6a3053adcd431a7c2de3338b8400f32a379a8934908a879356b5349f3790ffb313792717332a9e454c42ab68c88b2c79301972db97dc322fa7d2d583280235172a7f763482d164df00384090bab2b80fbd8d2aad060d12bcf171e92dca985862e3df0c152cede6e432ef1fbd3f2f590340b2e11440d1301aafef1307244bd32f41fa1b531508c53e3236a36ee31a077fad339cc593f3374a97b533d6f0a6b33fbb992235ce378b5367d68cf13859cf83b294c23b3b2b04098052c0612c322c14d5ac32e37935b52f543a5782f651e0ba3140dbbd93269bab35326a9bdda3412081f834ef6f18327ee62ea527f5bb73428e35b8182adbe76f42be1cd5402dc1267fc2ec5b9734307f5f99a319358e2a32ea12025341c8bc9635281d14a36560b2673811179f02d75f7a472e5d909cd30e984de831d26692e346090070350784b4d37841c5f3388be29762cb9d2d322dbef8cfd2dc681956301f0e043313258b59315a82257337f8e4b334af34a76367d26e3b37cf533032bd7439bf2ce9aecf52d8fbf5c02f1cd334e3014eb0d630a5a5def326d5c30b3367673c23418bcdb335d5168c5367c008e33743de07021d27af2435354626835ed2ca5635f964b9f282a249a6200c03e6932be6f7e832be7450332dc5ffef34ce8132a355a656ed38ced74591ff754fc33578485a935846038f3a1080a433a2a74b593bd021ec41e3ff82c82d9dce5f02dcb613a3301a33edb3032dcd0f32ab7742a32fc8e37534a6eb6d53511292ff35193a35e36b090097370af30223826093723893fa5ce38a83da8539cae83063a27522563ae9726f93b4c73eed3b734e6bc3bf46ef743bfe7aa6f3bff9685d3c1b933d240399a31841705aaa81e2a0489931207d09b3141cd8163146a1d6a33c3d1cff33da28aaa35fb2961236322382c384794b9d38670f09e3a961a81a3abf4d5de3cc1fdeb93ce3e5aaf3e884fedd3eb2c397e40281de0d4051dcda340531578f4115a847841205d26c459824a7548b0feb1b48b2ba72048bf48d3748d74893548fb6321c492c99ada496c2e140
def catalog880 : Catalog :=
  ⟨232,fun i =>
    let f := match a880c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i⟩⟩
theorem catalog880_valid : catalog880.valid = true := by decide +kernel
end Iris71.Dual.Data
end
