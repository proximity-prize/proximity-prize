-- TwinMeter
import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.TwinSlope
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TwinMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

def shortCost (a w m : ℕ) := cost a w w m

def leftRank (H : Form k) (a w d n m : ℕ) (α β : k) :=
  finrank k ((physical k a w w d n).map
    (modTest H α β (a-H.totalDegree) (w-Raw.index H) m))

theorem split_pick (h₂ : (∑ i,leftRank H a w d n (r₀ i) (pin i) (msg i))+columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      d (n-altitude d H) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ ∀ i,∃ G,lineX (pin i)^(r₀ i) ∣
      tube (pin i) (msg i) (F-H*G) := by
  by_contra! h
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  have he : ∀ F ∈ physical k a w w d n,(∀ i,f i F=0) → F ∈ multiple H a w d n := by
    intro F hF hh
    apply factor_physical hF
    by_contra hn
    obtain ⟨i,hi⟩ := h F hF hn
    obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
    exact hi G hg
  let T (i : ι) := Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (r₀ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n) (W:=multiple H a w d n)
    (P:=T) f he
  rw [physical_dim] at ht
  apply h₂.not_ge
  exact ht.trans (Nat.add_le_add le_rfl (multiple_dim ..))

theorem split_right (hs : (∑ i,shortCost a w (r₀ i)) < columns a w w d n) :
    ∃ F ∈ physical k a w w d n,F ≠ 0 ∧ ∀ i,lineX (pin i)^(r₀ i) ∣ tube (pin i) (msg i) F := by
  by_contra! hx
  have ht := simultaneous (P:=fun i => Image (pin i) (r₀ i)) (V:=physical k a w w d n)
    (W:=(⊥ : Submodule k (Form k))) (fun i => channel (pin i) (msg i) (r₀ i))
    (by
      intro F hF he
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨i,hi⟩ := hx F hF hn
      exact hi (channel_ker.mp (LinearMap.mem_ker.mpr (he i))))
  rw [physical_dim,finrank_bot,add_zero] at ht
  apply hs.not_ge
  refine ht.trans (sum_le_sum fun i _ => ?_)
  exact (Submodule.finrank_mono (show _ ≤ rangeAt (pin i) (msg i) a w w (r₀ i)
    from Submodule.map_mono phys_le)).trans (upper_dim ..)

structure TwinMeter (b u a w m e A U M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*shortCost A U (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def TwinGain (d L b u a w m e A U M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L)
    < p*columns a w w d n + q*columns A U U d (M*178324-r*L)

theorem TwinMeter.cover {μ : ι → ℕ}
    (h : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : TwinGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178324-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := h.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      h.degree h.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := h.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  by_cases he : (∑ i,rightCost i) < columns A U U d (M*178324-r*altitude d H)
  · exact Or.inr (split_right (r₀:=fun i => M-r*μ i) he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  have ht := Nat.add_le_add (Nat.mul_le_mul_left p hn) (Nat.mul_le_mul_left q (le_of_not_gt he))
  rw [mul_add,add_right_comm] at ht
  exact hg.not_ge (ht.trans (Nat.add_le_add_right hb _))

variable {Y₀ : ℕ}

private theorem slope_budget {l v a b c i z p q : ℕ}
    (hl : a ≤ l+v) (hr : b ≤ i+c)
    (hs : p*l+q*i ≤ z) :
    p*a+q*b ≤ z+p*v+q*c := by
  have he := Nat.add_le_add (Nat.mul_le_mul_left p hl) (Nat.mul_le_mul_left q hr)
  rw [Nat.mul_add,Nat.mul_add q] at he
  omega

structure SlopeMeter (b u a w m e A U Y₀ M r p q δ : ℕ) : Prop where
  degree : b≤a
  width : u≤w
  enough : ∃ n,m≤n ∧ Balanced (a-b) (w-u) n
  two : 2*U≤A
  narrow : 2*Y₀≤U
  tariff : ∀ j≤b+u, p*shortCost a w (m-e*j)+q*cropCost A U Y₀ (M-r*j)
    ≤ δ+p*shortCost (a-b) (w-u) (m-(e+1)*j)

def SlopeGain (d L b u a w m e A U Y₀ M r p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ + p*columns (a-b) (w-u) (w-u) d (n-L)
      + q*(d*cropDegree A U Y₀)
    < p*columns a w w d n + q*((M*178324-r*L)*cropCount A U Y₀)

theorem SlopeMeter.cover {μ : ι → ℕ}
    (h : SlopeMeter H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hg : SlopeGain d (altitude d H) H.totalDegree (Raw.index H) a w m e A U Y₀ M r p q δ) :
    (∃ F ∈ physical k a w w d (limitAt d (altitude d H) m e),
      ¬ H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F) ∨
    (∃ F ∈ physical k A U U d (M*178324-r*altitude d H),F ≠ 0 ∧
      ∀ i,lineX (pin i)^(M-r*μ i) ∣ tube (pin i) (msg i) F) := by
  let n := limitAt d (altitude d H) m e
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := cropCost A U Y₀ (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := h.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      h.degree h.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := h.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  by_cases he : (∑ i,rightCost i) + d*cropDegree A U Y₀ <
      (M*178324-r*altitude d H)*cropCount A U Y₀
  · exact Or.inr (split_crop (r₀:=fun i => M-r*μ i) h.two h.narrow he)
  left
  apply split_pick (r₀:=fun i => m-e*μ i)
  by_contra! hn
  exact hg.not_ge (slope_budget hn (le_of_not_gt he) hb)

end Aster71.Contact
end
end TwinMeter

section TwinSeed
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {A U M L : ℕ}

def TwinUsable (L b u n A U : ℕ) :=
  ∃ a w m e M r p q δ, 0<r ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    TwinGain 132078 L b u a w m e A U M r p q δ ∧
    Below b u (a+b) (w+u) n ∧ M≤186

def SlopeUsable (L b u n A U : ℕ) :=
  ∃ a w m e Y₀ M r p q δ, 0<r ∧
    SlopeMeter b u a w m e A U Y₀ M r p q δ ∧
    SlopeGain 132078 L b u a w m e A U Y₀ M r p q δ ∧
    Below b u (a+b) (w+u) n ∧ M≤186

structure TwinPlan (b u n A U : ℕ) : Prop where
  reduced : A+b≤251 ∧ U+u≤109
  tall : Below b u (251+b) (109+u) n
  care : ∀ L,132078*b≤L → L≤(b+u)*178324 → TwinUsable L b u n A U ∨ SlopeUsable L b u n A U

theorem TwinPlan.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132078) (s : TwinPlan H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178324 ≤ altitude 132078 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have useBoth : ∃ a w m e M r : ℕ, 0<r ∧
      Below H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) n ∧ M≤186 ∧
      ((∃ F ∈ physical k a w w 132078 (limitAt 132078 (altitude 132078 H) m e),
          ¬ H ∣ F ∧ congruent (grid ρ) (word ρ fam) (fun i => m-e*μ i) H F) ∨
        (∃ F ∈ physical k A U U 132078 (M*178324-r*altitude 132078 H),F ≠ 0 ∧
          ∀ i,lineX (grid ρ i)^(M-r*μ i) ∣ tube (grid ρ i) (word ρ fam i) F)) := by
    rcases s.care _ (altitude_degree _ h.prime.ne_zero) (le_of_not_ge ht) with he|he
    · obtain ⟨a,w,m,e,M,r,p,q,δ,hr,hm,hg,hb,hM⟩ := he
      exact ⟨a,w,m,e,M,r,hr,hb,hM,hm.cover h.toAtom hμ IRSProfile.card_index hg⟩
    obtain ⟨a,w,m,e,Y₀,M,r,p,q,δ,hr,hm,hg,hb,hM⟩ := he
    exact ⟨a,w,m,e,M,r,hr,hb,hM,hm.cover h.toAtom hμ IRSProfile.card_index hg⟩
  obtain ⟨a,w,m,e,M,r,hr,hb,hM,hcov⟩ := useBoth
  rcases hcov with
    ⟨F,hF,hn,he⟩|⟨F,hF,h0,hg⟩
  · exfalso
    obtain ⟨table⟩ := src.table
    have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
    obtain ⟨x,hx⟩ := support_nonempty.mpr hf
    have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
    obtain ⟨hb₀,hh⟩ := (physical_iff hp).mp hF
    refine hb.sound.not_ge (regular_section h table.toSetup hb₀ hn ?_).le
    intro z hz h₁ h₂
    obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
    exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz))
      hs hc hμ he h₁ h₂ hh
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude 132078 (H^j*F) = j*altitude 132078 H + altitude 132078 F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude 132078 (H^r*F) < M*178324 := by
    rw [hx]
    omega
  have hk : altitude 132078 (H*F) < M*178324 := by
    rw [altitude_mul hH h0]
    have := Nat.mul_le_mul_right (altitude 132078 H) (show 1≤r from hr)
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine ⟨F,⟨mul_ne_zero hH h0,?_,?_,lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hM),?_,src.seed.count⟩,ht,hu⟩
  · rw [totalDegree_mul_of_isDomain hH h0]
    have := s.reduced.1
    omega
  · rw [index_mul hH h0]
    have := s.reduced.2
    omega
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=46246) hz (fit z hz) (by decide)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

theorem return_factor {S : Form k} (hr : Seed fam jets R) (g : Setup fam jets)
    (h : Rich fam jets S H n) (hb : Below H.totalDegree (Raw.index H)
      (251+H.totalDegree) (109+Raw.index H) n) : H ∣ R := by
  by_contra hn
  refine hb.sound.not_ge (regular_section h g (full_box.mpr ⟨hr.degree,hr.order⟩) hn ?_).le
  intro z hz _ _
  exact read_zero.mp (hr.vanishes z hz)

end Aster71.Contact
end
end TwinSeed
