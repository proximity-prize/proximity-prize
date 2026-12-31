import ProximityPrize.SubmissionLower.NarrowFull
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
namespace Iris71.Certificate.Corridor
open Finset
def feesLater : List (ℕ × ℕ) := [(254,2608804)]
def Shape.surge (n : ℕ) : ℕ := if 7100 ≤ n then n-2 else 0

def Shape.lateFits (p : Shape) (n : ℕ) : Bool :=
  decide (n*p.u + Shape.surge n ≤ 88021 ∧ n*p.v + Shape.surge n ≤ 28892 ∧
    n*p.a ≤ 3119999 ∧ n*p.b ≤ 276799)

def Shape.lateRoom (p : Shape) (n : ℕ) : ℕ :=
  boxes (88021-n*p.u-Shape.surge n) (28892-n*p.v-Shape.surge n) *
    ((3119999-n*p.a+1)*(276799-n*p.b+1))

def LateLicensed (p : Shape) (w : ℕ) (fees : List (ℕ × ℕ)) : Prop :=
  ∃ n, p.lateFits (n+1) = false ∧ ∀ k f, (k,f) ∈ fees →
    100000000*w*sumN n (fun i => min (k*denominator) (6144*p.lateRoom (i+1))) <
      1024*f*3*88024*denominator


theorem laterLicense {p : Shape} {t : List Block}
    (hs : p.fastSound t = true) (hn : 7100 ≤ length t + 1)
    (fee : 100000000*3*(invoice (254*denominator) t + 600*(254*denominator)) <
      1024*2608804*3*88024*denominator) : LateLicensed p 3 feesLater := by
  simp only [Shape.fastSound,Bool.and_eq_true,Bool.not_eq_true'] at hs
  refine ⟨length t, ?_, ?_⟩
  · have he : Shape.surge (length t+1) = Shape.bump (length t+1) := by
      simp only [Shape.surge,Shape.bump,if_pos hn,if_pos (show 6500 ≤ length t+1 by omega)]
    simpa only [Shape.lateFits,he,Shape.fastFits] using hs.1
  intro k f hk
  simp only [feesLater,List.mem_singleton,Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,rfl⟩
  apply lt_of_le_of_lt _ fee
  apply Nat.mul_le_mul_left
  have hv := block_bound (254*denominator) hs.2
  simp only [Nat.zero_add,Shape.fastCell] at hv
  rw [sumN_eq]
  let J : Finset ℕ := Ico 6499 7099
  have ha : (∑ i ∈ range (length t), if i ∈ J then 254*denominator else 0) ≤ 600*(254*denominator) := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (show {i ∈ range (length t) | i ∈ J} ⊆ J from
      fun _ h => (mem_filter.mp h).2)).trans (by rw [show J = Ico 6499 7099 from rfl,Nat.card_Ico]))
  apply le_trans _ (Nat.add_le_add hv ha)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases he : i ∈ J
  · rw [if_pos he]
    exact (min_le_left _ _).trans (Nat.le_add_left _ _)
  rw [if_neg he,add_zero]
  have h₁ : Shape.surge (i+1) = Shape.bump (i+1) := by
    simp only [J,mem_Ico] at he
    unfold Shape.surge Shape.bump
    split <;> split <;> omega
  simp only [Shape.fastRoom,Shape.lateRoom,h₁,le_refl]
theorem late14 : LateLicensed shape14 3 feesLater := laterLicense readyPeak14 (by decide +kernel) (by decide +kernel)
theorem late15 : LateLicensed shape15 3 feesLater := laterLicense readyPeak15 (by decide +kernel) (by decide +kernel)
theorem late20 : LateLicensed shape20 3 feesLater := laterLicense readyPeak20 (by decide +kernel) (by decide +kernel)
theorem lateNarrow5 : LateLicensed shapeNarrow5 3 feesLater := laterLicense readyNarrow5 (by decide +kernel) (by decide +kernel)
variable {M s w h : ℕ} {rows : Layers (value M)} {p : Shape} {fees : List (ℕ × ℕ)}
def LateForces (rows : Layers (value M)) (s h w : ℕ) (p : Shape) :=
  ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
    value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
    p.lateFits (j+1) = true ∧ rows.R i ≤ allowed (p.lateRoom (j+1))
theorem LateLicensed.excludes (ht : LateLicensed p w fees) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hm : Ticketed rows (available fees) s)
    (hb : LateForces rows s h w p) : False := by
  let z := value (s+215100)
  have hz : 0 ≤ z := rat_nonneg _ _
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨a,b,hab,ht⟩ := hm
  change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤ _ at ht
  let cost := fun j => clipped a (p.lateRoom (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold allowed at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipped
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]
end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ u v α β : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R} {V : System}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

theorem Meter.late_forces (m : Meter N h b₀ rows)
    (pr : Presented N (3*h*b₀)) (hs : value (s+215100)*88024 < 7099)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
    (hy : wt (idxF slots) H = 1) (hh : Heavy H p.u p.v p.a p.b) :
    LateForces rows s h 3 p := by
  intro i hi hr j hj
  rw [m.scale] at hj
  have hstep : 0 < (b₀:ℚ) := by exact_mod_cast m.step
  have hd : value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*(3*h*b₀:ℕ) < (↑(b₀*(i+1):ℕ):ℚ) := by
    have hh' := mul_lt_mul_of_pos_left hj hstep
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have hl : Shape.surge (j+1) ≤ j := by
    unfold Shape.surge
    split <;> omega
  have hg : 0 < Shape.surge (j+1) → value (s+215100)*unitC (3*h*b₀) < (j:ℚ)*(3*h*b₀:ℕ) := by
    intro hj'
    have he : 7099 ≤ (j:ℚ) := by
      exact_mod_cast (show 7099 ≤ j by unfold Shape.surge at hj'; split at hj' <;> omega)
    have hC : 0 < ((3*h*b₀:ℕ):ℚ) := by
      have := m.pos
      have := m.step
      positivity
    have hu := mul_lt_mul_of_pos_right (hs.trans_le he) hC
    unfold Atlas71.Physical.factor
    push_cast at hu ⊢
    linarith only [hu]
  obtain ⟨W,hw,hdW,hx,hy',hz⟩ := pr.boost hf hy hl hg (m.ceiling i hi) hd
  let q : Shape := ⟨(j+1)*p.u+Shape.surge (j+1),(j+1)*p.v+Shape.surge (j+1),
    (j+1)*p.a,(j+1)*p.b⟩
  have hh' : Heavy W q.u q.v q.a q.b := by
    refine ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
    · exact (Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
    exact (Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
  have hrank := m.rank i hi
  have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price (n:=1) hh' hw (m.box _)
    (fun f h => by rw [pow_one];exact hdW f h) hn
  constructor
  · simpa only [Shape.fits,Shape.lateFits,q,one_mul] using he
  have hb' : finrank Ω (N.V (b₀*(i+1))) ≤ p.lateRoom (j+1) := by
    simpa only [Shape.room,Shape.lateRoom,q,one_mul,Nat.sub_sub] using hb
  exact hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb') (by norm_num)) (Nat.cast_nonneg _))

theorem Meter.late_exclude (m : Meter N h b₀ rows) (pr : Presented N (3*h*b₀))
    (hs : value (s+215100)*88024 < 7099) (ht : Ticketed rows (available fees) s)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
    (hp : LateLicensed p 3 fees)
    (cut : ¬ Heavy H shape16.u shape16.v shape16.a shape16.b)
    (hu : shape16.u ≤ p.u) (hv : 1 ≤ p.v) : ¬ Heavy H p.u p.v p.a p.b := by
  intro hh
  have hy : wt (idxF slots) H = 1 := by
    simp only [shape16] at cut hu
    unfold Heavy at hh cut
    omega
  exact hp.excludes m.pos m.scale ht (m.late_forces (p:=p) pr hs hf hy hh)

set_option backward.isDefEq.respectTransparency false in
theorem Meter.late_bounded (m : Meter N h b₀ rows) (pr : Presented N (3*h*b₀))
    (hs : value (s+215100)*88024 < 7099) (ht : Ticketed rows (available fees) s)
    (later : Ticketed rows (available feesLater) s) (hd : G ≤ b₀*(w*h)) (rate : EnhancedRates w fees) (hq : Weigh N G (3*h*b₀)) :
    Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale ht
    intro i hi hr j hj
    rw [m.scale] at hj
    have ht' : value (s+215100)*unitC (3*h*b₀) < (↑(b₀*(i+1):ℕ):ℚ) := by
      have hj' := (le_add_of_nonneg_right (show 0 ≤ (j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
      have hh' := mul_lt_mul_of_pos_left hj' (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
      unfold Atlas71.Physical.factor
      push_cast at hh' ⊢
      linarith only [hh']
    have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank i hi
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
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
  have he : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  have cut16 := m.exclude ht he hf rate.cut16
  have cut14 := m.late_exclude pr hs later hf late14 cut16 (by decide) (by decide)
  have cut15 := m.late_exclude pr hs later hf late15 cut16 (by decide) (by decide)
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.late_exclude pr hs later hf late20 cut16 (by decide) (by decide)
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

/-- Check the gate at the selected row using its membership in the certified lane. -/
theorem late_gate {j : Bin} {bins : List Bin} (hj : j ∈ bins)
    (h : bins.all (fun r => decide ((r.gap+215100)*88024 < 7099*100000000)) = true) :
    value (j.gap+215100)*88024 < 7099 := by
  have hh := of_decide_eq_true (List.all_eq_true.mp h j hj)
  change (↑(j.gap+215100 : ℕ) : ℚ)/100000000*88024 < 7099
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  exact_mod_cast hh

end Iris71.Certificate.Corridor
end
