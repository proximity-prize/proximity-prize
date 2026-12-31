import ProximityPrize.SubmissionLower.PeakMeter7114
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ u v α β : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R} {V : System}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

/-- Information needed from the raw layer inequality. The clock and the
    two tag directions are fixed across the entire pressure search. -/
structure MeterFlex (N : Net Ω (Fin 5)) (h b₀ : ℕ) {M : ℕ}
    (rows : Layers (value M)) : Prop where
  pos : 0 < h
  step : 0 < b₀
  scale : rows.scale = (h*88024:ℕ)
  box : ∀ i, N.V i ≤ boxSpace slots Ω 88021 28892 tuned
  ceiling : ∀ i < rows.n, b₀*(i+1) ≤ N.T
  rank : ∀ i < rows.n, rows.R i ≤ allowed (finrank Ω (N.V (b₀*(i+1))))


namespace MeterFlex

private theorem copies (f : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ range (3*n), f (i/3)) = 3 * ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ f n]
    have h : ∀ i ∈ range 3, f ((3*n+i)/3) = f n := by
      intro i hi
      rw [show (3*n+i)/3 = n by have := mem_range.mp hi; omega]
    rw [sum_congr (s₂:=range 3) rfl h,sum_const,card_range]
    norm_num
    ring

/-- Give each layer three identical copies so the licensed integer
widths apply to every integral net cost. -/
def expand (r : Layers (value M)) : Layers (value M) where
  n := 3*r.n
  R := fun i => r.R (i/3)
  scale := 3*r.scale
  pos := mul_pos (by norm_num) r.pos
  lower := fun _ hi => r.lower _ (by omega)
  upper := fun _ hi => r.upper _ (by omega)
  total := by
    rw [copies]
    linarith only [r.total]

theorem scale3 (m : MeterFlex N h b₀ rows) :
    (expand rows).scale = (3*h*88024:ℕ) := by
  change 3*rows.scale = _
  rw [m.scale]
  push_cast
  ring

theorem expanded (ht : Ticketed rows (available fees) s) :
    Ticketed (expand rows) (available fees) s := by
  obtain ⟨k,f,hf,hr⟩ := ht
  refine ⟨k,f,hf,?_⟩
  unfold Reserve at hr ⊢
  change _*(3*rows.scale) ≤ ∑ i ∈ range (3*rows.n), min (k:ℚ) (1024*rows.R (i/3))
  rw [copies (fun i => min (k:ℚ) (1024*rows.R i))]
  linarith only [hr]

private theorem charge (m : MeterFlex N h b₀ rows) {i j : ℕ}
    (hj : value (s+215100)*(expand rows).scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1)
    (hd : 3*D ≤ b₀*(w*h)) :
    value (s+215100)*unitC (h*b₀)+(j:ℚ)*D < (↑(b₀*(i/3+1):ℕ):ℚ) := by
  rw [m.scale3] at hj
  have hk : (i:ℚ)+1 ≤ 3*((↑(i/3:ℕ):ℚ)+1) := by
    exact_mod_cast (show i+1 ≤ 3*(i/3+1) by omega)
  have h₁ := mul_lt_mul_of_pos_left (hj.trans_le hk) (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
  have h₂ := mul_le_mul_of_nonneg_left (show (↑(3*D:ℕ):ℚ) ≤ ↑(b₀*(w*h):ℕ) by exact_mod_cast hd) (Nat.cast_nonneg (α:=ℚ) j)
  unfold Atlas71.Physical.factor
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end MeterFlex
open MeterFlex

theorem MeterFlex.forces (m : MeterFlex N h b₀ rows)
    (hf : Force N (value (s+215100)*unitC (h*b₀)) D H)
    (hd : 3*D ≤ b₀*(w*h)) (hh : Heavy H p.u p.v p.a p.b) :
    Forces (expand rows) s h w p := by
  intro i hi hr j hj
  change i < 3*rows.n at hi
  change 0 < rows.R (i/3) at hr
  have hi₀ : i/3 < rows.n := by omega
  have hd₂ := m.charge hj hd
  have hrank := m.rank (i/3) hi₀
  have hn : N.V (b₀*(i/3+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price hh hf.1 (m.box _) (hf.2 _ (m.ceiling (i/3) hi₀) j hd₂) hn
  exact ⟨he,hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb) (by norm_num)) (Nat.cast_nonneg _))⟩

theorem MeterFlex.exclude (m : MeterFlex N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : 3*D ≤ b₀*(w*h)) (hf : Force N (value (s+215100)*unitC (h*b₀)) D H)
    (hp : Licensed p w fees) : ¬ Heavy H p.u p.v p.a p.b :=
  fun hh => hp.excludes m.pos m.scale3 (expanded ht) (m.forces hf hd hh)

theorem MeterFlex.enhanced_forces (m : MeterFlex N h b₀ rows)
    (pr : Presented N (h*b₀)) (hs : value (s+215100)*88024 < 6499)
    (hf : Force N (value (s+215100)*unitC (h*b₀)) (h*b₀) H)
    (hy : wt (idxF slots) H = 1) (hh : Heavy H p.u p.v p.a p.b) :
    EnhancedForces (expand rows) s h 3 p := by
  intro i hi hr j hj
  change i < 3*rows.n at hi
  change 0 < rows.R (i/3) at hr
  have hi₀ : i/3 < rows.n := by omega
  have he : 3*(h*b₀) ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀, Nat.mul_assoc]
  have hd := m.charge hj he
  have hl : Shape.bump (j+1) ≤ j := by
    unfold Shape.bump
    split <;> omega
  have hg : 0 < Shape.bump (j+1) → value (s+215100)*unitC (h*b₀) < (j:ℚ)*(h*b₀:ℕ) := by
    intro hj'
    have he : 6499 ≤ (j:ℚ) := by
      exact_mod_cast (show 6499 ≤ j by unfold Shape.bump at hj'; split at hj' <;> omega)
    have hC : 0 < ((h*b₀:ℕ):ℚ) := by
      have := m.pos
      have := m.step
      positivity
    have hu := mul_lt_mul_of_pos_right (hs.trans_le he) hC
    unfold Atlas71.Physical.factor
    push_cast at hu ⊢
    linarith only [hu]
  obtain ⟨W,hw,hdW,hx,hy',hz⟩ := pr.boost hf hy hl hg (m.ceiling (i/3) hi₀) hd
  let q : Shape := ⟨(j+1)*p.u+Shape.bump (j+1),(j+1)*p.v+Shape.bump (j+1),
    (j+1)*p.a,(j+1)*p.b⟩
  have hh' : Heavy W q.u q.v q.a q.b := by
    refine ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
    · exact (Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
    exact (Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
  have hrank := m.rank (i/3) hi₀
  have hn : N.V (b₀*(i/3+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price (n:=1) hh' hw (m.box _)
    (fun f h => by rw [pow_one];exact hdW f h) hn
  constructor
  · simpa only [Shape.fits,Shape.fastFits,q,one_mul] using he
  have hb' : finrank Ω (N.V (b₀*(i/3+1))) ≤ p.fastRoom (j+1) := by
    simpa only [Shape.room,Shape.fastRoom,q,one_mul,Nat.sub_sub] using hb
  exact hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb') (by norm_num)) (Nat.cast_nonneg _))

theorem MeterFlex.enhanced_exclude (m : MeterFlex N h b₀ rows) (pr : Presented N (h*b₀))
    (hs : value (s+215100)*88024 < 6499) (ht : Ticketed rows (available fees) s)
    (hf : Force N (value (s+215100)*unitC (h*b₀)) (h*b₀) H)
    (hp : EnhancedLicensed p 3 fees)
    (cut : ¬ Heavy H shape16.u shape16.v shape16.a shape16.b)
    (hu : shape16.u ≤ p.u) (hv : 1 ≤ p.v) : ¬ Heavy H p.u p.v p.a p.b := by
  intro hh
  have hy : wt (idxF slots) H = 1 := by
    simp only [shape16] at cut hu
    unfold Heavy at hh cut
    omega
  exact hp.excludes m.pos m.scale3 (expanded ht) (m.enhanced_forces (p:=p) pr hs hf hy hh)

theorem MeterFlex.bounded (m : MeterFlex N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : 3*G ≤ b₀*(w*h)) (rate : Rates w fees) (hq : Weigh N G (h*b₀)) :
    Bounded N (value (s+215100)*unitC (h*b₀)) G (h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale3 (expanded ht)
    intro i hi hr j hj
    change i < 3*rows.n at hi
    change 0 < rows.R (i/3) at hr
    have hi₀ : i/3 < rows.n := by omega
    have ht' : value (s+215100)*unitC (h*b₀) < (↑(b₀*(i/3+1):ℕ):ℚ) := by
      exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (m.charge hj hd)
    have hn : N.V (b₀*(i/3+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank (i/3) hi₀
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling (i/3) hi₀,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 110*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    exact stallCuts cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
  intro F hf
  have he : 3*(h*b₀) ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀, Nat.mul_assoc]
  have cut14 := m.exclude ht he hf rate.cut14
  have cut15 := m.exclude ht he hf rate.cut15
  have cut16 := m.exclude ht he hf rate.cut16
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.exclude ht he hf rate.cut20
  have cut21 := m.exclude ht he hf rate.cut21
  have cut22 := m.exclude ht he hf rate.cut22
  have cut23 := m.exclude ht he hf rate.cut23
  have cut24 := m.exclude ht he hf rate.cut24
  have cut25 := m.exclude ht he hf rate.cut25
  have cut26 := m.exclude ht he hf rate.cut26
  have cut27 := m.exclude ht he hf rate.cut27
  have cut28 := m.exclude ht he hf rate.cut28
  have cut29 := m.exclude ht he hf rate.cut29
  have cut30 := m.exclude ht he hf rate.cut30
  have cut31 := m.exclude ht he hf rate.cut31
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21,shape22,shape23,shape24,shape25,shape26,shape27,shape28,shape29,shape30,shape31] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31

  have hindex : wt (idxF slots) F ≤ 2 * wt (jetF slots) F := by
    apply Finset.sup_le
    intro e he
    have hle : jetF slots e ≤ wt (jetF slots) F := Finset.le_sup (f := jetF slots) he
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
    unfold idxF jetF
    omega
  have r := billCuts hindex cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩

theorem MeterFlex.enhanced_bounded (m : MeterFlex N h b₀ rows) (pr : Presented N (h*b₀))
    (hs : value (s+215100)*88024 < 6499) (ht : Ticketed rows (available fees) s)
    (hd : 3*G ≤ b₀*(w*h)) (rate : EnhancedRates w fees) (hq : Weigh N G (h*b₀)) :
    Bounded N (value (s+215100)*unitC (h*b₀)) G (h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale3 (expanded ht)
    intro i hi hr j hj
    change i < 3*rows.n at hi
    change 0 < rows.R (i/3) at hr
    have hi₀ : i/3 < rows.n := by omega
    have ht' : value (s+215100)*unitC (h*b₀) < (↑(b₀*(i/3+1):ℕ):ℚ) := by
      exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (m.charge hj hd)
    have hn : N.V (b₀*(i/3+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank (i/3) hi₀
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling (i/3) hi₀,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 110*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    exact stallCuts cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
  intro F hf
  have he : 3*(h*b₀) ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀, Nat.mul_assoc]
  have cut16 := m.exclude ht he hf rate.cut16
  have cut14 := m.enhanced_exclude pr hs ht hf rate.cut14 cut16 (by decide) (by decide)
  have cut15 := m.enhanced_exclude pr hs ht hf rate.cut15 cut16 (by decide) (by decide)
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.enhanced_exclude pr hs ht hf rate.cut20 cut16 (by decide) (by decide)
  have cut21 := m.exclude ht he hf rate.cut21
  have cut22 := m.exclude ht he hf rate.cut22
  have cut23 := m.exclude ht he hf rate.cut23
  have cut24 := m.exclude ht he hf rate.cut24
  have cut25 := m.exclude ht he hf rate.cut25
  have cut26 := m.exclude ht he hf rate.cut26
  have cut27 := m.exclude ht he hf rate.cut27
  have cut28 := m.exclude ht he hf rate.cut28
  have cut29 := m.exclude ht he hf rate.cut29
  have cut30 := m.exclude ht he hf rate.cut30
  have cut31 := m.exclude ht he hf rate.cut31
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21,shape22,shape23,shape24,shape25,shape26,shape27,shape28,shape29,shape30,shape31] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31

  have hindex : wt (idxF slots) F ≤ 2 * wt (jetF slots) F := by
    apply Finset.sup_le
    intro e he
    have hle : jetF slots e ≤ wt (jetF slots) F := Finset.le_sup (f := jetF slots) he
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
    unfold idxF jetF
    omega
  have r := billCuts hindex cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩

theorem boundsPeakFlex {L : Layers (value 11431922)}
    (m : MeterFlex N h b₀ L) (pr : Presented N (h*b₀)) (hd : 3*G ≤ b₀*(47*h)) (q : Weigh N G (h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (h*b₀)) 4 L) :
    ∃ i j, Located N (h*b₀) L (Prices 5135242 (bp0::peakLane)) (bp0::peakLane) i j ∧
      Bounded N (value (j.gap+215100)*unitC (h*b₀)) G (h*b₀) := by
  obtain ⟨i,j,a⟩ := locate firstPeak routePeak hL hR
  exact ⟨i,j,a,m.enhanced_bounded pr (gate_of_chosen a.chosen (by decide +kernel))
    (approvedPeak a.good) hd chargesPeak q⟩

end Iris71.Certificate.Corridor
end
