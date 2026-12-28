import ProximityPrize.SubmissionLower.AffineTrace
import ProximityPrize.SubmissionLower.Slateord6_21
import ProximityPrize.SubmissionLower.QuadraticComplete
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem slope_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

theorem slope_strong_5 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+5 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤12) (hm : b≤m+2) (d : ℕ) (hd : d≤262144) :
    262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  by_cases hdeg : b ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-7)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree+1 by omega,mul_add,mul_one]
  omega

theorem slope_strong_6 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+6 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤11) (hm : b≤m+1) (d : ℕ) (hd : d≤262144) :
    2*262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-6)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree by omega]
  omega

end

theorem pure_iter {F : Form k} (hi : Raw.index F≤0)
    (he : F.totalDegree=n) (hn : F≠0) (hj : j≤n) (hc : n<2130706433) :
    iter 0 j F ≠ 0 := by
  obtain ⟨x,hx,he'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hdeg : x.degree=n := he'.symm.trans he
  have hw := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at hw
  rw [deg_eq] at hdeg
  have hx' : x = Finsupp.single 0 (n-j) + Finsupp.single 0 j := by
    ext i
    fin_cases i <;> simp <;> omega
  have hh := mem_support_iff.mp hx
  rw [hx'] at hh
  have hd := nonzero_after 0 (by rw [Finsupp.single_eq_same];omega) hh
  intro hz
  exact hd (by simp [hz])

theorem iter_eight_short {F : Form k} (hs : topSlope F≤7) : iter 0 8 F=0 := by
  have ha := iter_slope 0 7 F
  rw [show Bevel.slope 0=1 by decide] at ha
  have hb := (degreeOf_le_totalDegree (iter 0 7 F) 0).trans (slope_range _).1
  rw [iter_more]
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem fourth_top_short (hs : topSlope H≤14) (hz : fourth H=0) :
    iter 0 10 (pd 3 (pd 3 H))=0 := by
  have he := congrArg (iter 0 8) hz
  have hcut (a b c d : Coord)
      (ht : 7 ≤ Bevel.slope a + Bevel.slope b + Bevel.slope c + Bevel.slope d) :
      iter 0 8 (pd a (pd b (pd c (pd d H))))=0 := by
    apply iter_eight_short
    have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
    have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
    have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
    have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
    unfold topSlope at hs ⊢
    omega
  simp only [Aster71.Contact.Triple.fourth,iter_plus,iter_scalar,iter_null,
    hcut 1 1 2 2 (by decide),hcut 0 2 2 2 (by decide),
    hcut 1 1 1 3 (by decide),hcut 0 1 2 3 (by decide),mul_zero,zero_add] at he
  have h216 : (216 : Form k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (small_unit (k:=k) (n:=216) (by decide) (by decide)).ne_zero
  rw [iter_next,iter_next]
  exact (mul_eq_zero.mp he).resolve_left h216

theorem Trace.fourth_twelve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=12)
    (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hs : 15 ≤ topSlope H
  · exact τ.slope_three g hh hu hb hp hs
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := twice_ne ht
  have hi : Raw.index F≤0 := index_lo 3 (index_lo 3 hu.le)
  have hd : F.totalDegree ≤ 10 := degree_step 3 (degree_step 3 hb.le)
  have hx : F.totalDegree≠10 :=
    fun he => pure_iter hi he hn le_rfl (by decide) (fourth_top_short (by omega) hz)
  have hsz := τ.short
  by_cases hl : F.totalDegree≤7
  · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hl hp)
  let d := 131071+D.natDegree
  by_cases hr : F.totalDegree=9
  · have hv := fourth_high (grid_inj ρ) IRSProfile.card_index hp hu ht hz hr (by decide) (by decide) d
    exact le_trans (by unfold d;omega) hv
  have hf : F.totalDegree=8 := by omega
  have hne := pure_iter (j:=7) hi hf hn (by decide) (by decide)
  apply τ.linear_reserve g hh hu hp hne
  · have ha := iter_slope 0 7 F
    rw [show Bevel.slope 0=1 by decide] at ha
    have := (slope_range F).2
    omega
  · have ha := iter_cost 0 hne d
    have hc : altitude d F+2*d≤altitude d H := twice_height hn d
    change altitude d _ + 9*d ≤ altitude d H
    omega
  · intro α β m h hm j _
    have hdiv : lineX α^1 ∣ F := by
      rw [pow_one]
      exact fourth_flat h hm (by omega) (by decide) hu.le hz hf.le
    simpa only [pow_one] using carries (tube α β) (iter_clean 0 j (iter_clean 0 7 hdiv))
  · exact fun h hm => fourth_row9 hu.le h hm hz

def Affine.Uses (b χ : ℕ) :=
  if b=11 then χ=10 ∨ χ=11 ∨ χ=13 ∨ χ=20 ∨ χ=21 ∨ χ=23 else if b=12 then χ=15 ∨ χ=20 ∨ χ=25 else χ=15 ∨ χ=25

def Affine.All : Prop := Affine.Plan 12 6 2 14 ∧ ∀ b r χ, 8 ≤ b → b ≤ 15 → (r=2 ∨ r=3) → Affine.Uses b χ → Affine.Plan b 6 r χ

theorem Trace.reject_affine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (plans : Affine.All) : False := by
  obtain ⟨hu₆,hl,hr,htop⟩ := τ.quadratic_center g hh
  have hp := topPair_cases hu₆ htop
  let F := pd 3 (pd 3 H)
  let corner := H.totalDegree=12 ∧ DoubleCut.topPair H=2 ∧ 15≤topSlope H
  let baseMode : ℕ := if H.totalDegree=11 then
    (if fourth H≠0 then 0 else if F.totalDegree=8 then 1 else 3) else if corner then 4 else 5
  let gap := ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  let mode := if H.totalDegree=12 ∧ ¬gap ∧ fourth H≠0 then 0 else if ¬gap ∧ corner then 5 else baseMode
  let χ : ℕ := if gap then 10+mode else 20+mode
  have h14 : χ=14 → corner := by
    intro ht
    unfold χ mode baseMode at ht
    split_ifs at ht <;> first | assumption | omega
  have hlow : DoubleCut.topPair H=2 → χ=15 → H.totalDegree=12 → topSlope H≤14 := by
    intro ha hb hc
    by_contra! hd
    have hx : corner := ⟨hc,ha,hd⟩
    by_cases hg : gap <;> simp [χ,mode,baseMode,hg,hc,hx] at hb <;> omega
  have hc : Affine.Plan H.totalDegree 6 (DoubleCut.topPair H) χ := by
    by_cases hx : χ=14
    · obtain ⟨hb,hr,_⟩ := h14 hx
      rw [hb,hr,hx]
      exact plans.1
    apply plans.2 _ _ _ hl hr hp
    unfold Affine.Uses χ mode baseMode
    unfold χ mode baseMode at hx
    split_ifs at * <;> first | solve | simp | omega | grind
  have hs : 10≤χ ∧ χ%10=mode ∧ (χ<20 ↔ gap) := by
    have hm : mode≤5 := by unfold mode baseMode;split_ifs <;> decide
    unfold χ
    by_cases h : gap
    · rw [if_pos h];exact ⟨by omega,by omega,iff_of_true (by omega) h⟩
    rw [if_neg h];exact ⟨by omega,by omega,iff_of_false (by omega) h⟩
  have ha : mode=0 → fourth H≠0 := by
    intro he hn
    by_cases hC : corner <;> by_cases h₀ : gap <;> by_cases h₁ : H.totalDegree=11 <;> by_cases h₂ : F.totalDegree=8 <;> simp [mode,baseMode,hC,h₀,h₁,h₂,hn] at he
  have hχ : χ<30 := by
    have hm : mode≤5 := by unfold mode baseMode;split_ifs <;> decide
    unfold χ
    split <;> omega
  apply τ.affine (χ:=χ) g hh (by omega) hu₆ htop rfl hl hr (fun h => ha (by omega)) hχ (fun h => by obtain ⟨h₁,_,h₂⟩ := h14 h;omega) hlow _ _
    (by rw [hu₆];exact hc)
  · by_cases hg : gap
    · exact Or.inl (hs.2.2.mpr hg)
    unfold gap at hg
    push Not at hg
    right
    refine lt_of_lt_of_le (show 250580000000000000 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  intro μ hμ L₀ L₁ y hS M
  let d := 131071+D.natDegree
  have hd : d≤262144 := by have := τ.short;unfold d;omega
  have hv : ∀ n : ℕ, 1 ≤ n → n ≤ (if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hx
    split at hx <;> omega
  rw [Bevel.credit,if_neg (by omega : ¬ χ<10),if_neg (Nat.not_le_of_lt hχ),enhanced]
  try dsimp only
  rw [hs.2.1]
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0) = G at hv ⊢
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hs.2.2.mp ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hμ (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := τ.second_reserve g hh hu₆ htop hμ M h.2
      exact le_trans (by omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb⟩ := h
      have hin := τ.floor_reserve g hh hu₆ htop hμ 8 (by decide) (by decide) hb
      norm_num at hin
      exact le_trans (by unfold d at *;omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hs',hm,hb⟩ := h
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆
        (hv 4 (by decide) hs') (by omega) hb (by omega) d hd
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb,hs'⟩ := h
      rcases hs' with hs'|hc'
      · have h₃ := hv 3 (by decide) hs'
        exact τ.slope_three g hh hu₆ hb hμ (by omega)
      have hn : fourth H=0 := by
        by_contra hn
        have hng : ¬gap := fun he => by have := hs.2.2.mpr he;omega
        have hm : mode=0 := if_pos ⟨hb,hng,hn⟩
        omega
      exact τ.fourth_twelve g hh hu₆ hb htop hn hμ
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree=8 := by
        unfold mode baseMode at hm
        split_ifs at hm <;> simp_all
      exact le_trans (by unfold d; omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        ha'.2 (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree≠8 ∧ H.totalDegree=11 := by
        unfold mode baseMode at hm
        split_ifs at hm <;> simp_all
      have hdeg : F.totalDegree ≤ 9 := degree_step 3 (degree_step 3 ha'.2.2.le)
      by_cases hmin : F.totalDegree ≤ 7
      · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu₆ htop ha'.1 hmin hμ)
      have he : F.totalDegree=9 := by omega
      exact le_trans (by unfold d;omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        he (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      exact le_trans (by omega) (τ.fourth_reserve g hh hu₆ (ha hm) hμ 9 (by decide))
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=5) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+5-6=H.totalDegree-1 by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=6) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+6-6=H.totalDegree by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) (by omega)
      exact slope_strong_5 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) (by omega)
      exact slope_strong_6 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
end Aster71.Swell
end
end
