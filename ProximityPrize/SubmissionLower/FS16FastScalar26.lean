import ProximityPrize.SubmissionLower.FS16FastScalar25
set_option Elab.async false

/- Scalar031 -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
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

variable {δ : Derivation ℤ E E}

theorem point_aligned (hd : NaturalDeriv k δ) (P : Polynomial k) :
    Aligned δ (point E P) 3 := by
  intro i hi
  unfold point
  rw [hd]
  fin_cases i <;> first | rfl | exact (lt_irrefl _ hi).elim

theorem sample_init (ρ : K →+* k) (fam : Family) (z : K) :
    fieldJet E ρ fam z 0 =
      (translate ((lifted E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0 := by
  rw [FS16Aster71.translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
  rfl

theorem sample_inj (ρ : K →+* k) (fam : Family) :
    Set.InjOn (fun z => fieldJet E ρ fam z 0) (fam.labels : Set K) := by
  intro x hx y hy he
  exact fam.inj hx hy
    (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))

theorem sample_fresh (ρ : K →+* k) (i : I) :
    nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i ≠ 0 := by
  intro he
  exact Polynomial.X_ne_C (ρ (P1.node i))
    (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)

variable [CharP E 2130706433]

theorem sample_char (n : ℕ) (hn : n+1 < 2130706433) : (n+1:E) ≠ 0 := by
  rw [←Nat.cast_add_one]
  exact fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
    ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)

theorem sample_base (ρ : K →+* k) (hd : NaturalDeriv k δ) :
    PhysicalBase k δ ((lifted E).comp ρ) 2130706433 :=
  ⟨⟨ρ,rfl⟩,hd,sample_char,by decide,le_rfl⟩

theorem sample_data (ρ : K →+* k) (hd : NaturalDeriv k δ) (fam : Family) :
    JetData fam ((lifted E).comp ρ) (ν Polynomial.X) δ (fieldJet E ρ fam)
      fam.labels 3 2130706433 :=
  ⟨fun c => hd.constant (ρ c),hd.var,sample_char,sample_fresh ρ,Subset.rfl,
    sample_inj ρ fam,fun z _ => sample_init ρ fam z,fun _ _ => point_aligned hd _⟩

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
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

structure TwoSurpluses : Prop where
  one : 262144*cost 7619 3284 3284 5645 + 41136241697176932249 ≤
    columns 7619 3284 3284 131071 (5645*178315)
  two : 3*columns 148213 20813 20813 131071 (110060*178315) +
    3*columns 146311 18851 18851 131071 (110060*178315) +
    3*columns 144293 16757 16757 131071 (110060*178315) +
    3*columns 142131 14495 14495 131071 (110060*178315) +
    3*columns 139780 12003 12003 131071 (110060*178315) +
    3*columns 137166 9164 9164 131071 (110060*178315) +
    3*columns 134148 5673 5673 131071 (110060*178315) +
    262144*cost 148213 63000 63000 110060 + 112132122035555534515971084 ≤
    columns 148213 63000 63000 131071 (110060*178315) + 3*columns 146311 20813 20813 131071 (110060*178315) +
    3*columns 144293 18851 18851 131071 (110060*178315) +
    3*columns 142131 16757 16757 131071 (110060*178315) +
    3*columns 139780 14495 14495 131071 (110060*178315) +
    3*columns 137166 12003 12003 131071 (110060*178315) +
    3*columns 134148 9164 9164 131071 (110060*178315) +
    3*columns 130356 5673 5673 131071 (110060*178315) +
    262144*18698897990438665334

theorem step_scalar {r a b n : ℕ} {s : ℚ} (he : 47244*s=(r:ℚ))
    (hh : a+r ≤ b) (ht : b ≤ a+47244*n) : s ≤ (n:ℚ) := by
  apply le_of_mul_le_mul_left _ (by decide : (0:ℚ)<47244)
  rw [he]
  have hx : r ≤ 47244*n := Nat.le_of_add_le_add_left (hh.trans ht)
  exact_mod_cast hx

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

def long_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) :
    Supply fam.labels (fieldJet E ρ fam) 148213 63000 148213 (fun _ _ => True) longSum where
  spaces := tier E ρ fam 110060 148213 63000
  proper := fun j _ => tier_stage ρ fam hdeg 110060 148213 63000 j
  rows := fun _ _ _ _ => Submodule.subset_span trivial
  lower := by
    have hr := FS16Aster71.Contact.ScalarLongCut.corner_bound (grid ρ) (word ρ fam) 131071 (110060*178315)
    rw [IRSProfile.card_index] at hr
    have ht : finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178315)) ≤
        47244*∑ j ∈ range 148213,finrank E (tier E ρ fam 110060 148213 63000 j) := by
      apply tally (fun n => finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 n))
        (fun j => finrank E (tier E ρ fam 110060 148213 63000 j)) (110060*178315) 47244 148213
      · rw [vault_zero,finrank_bot]
      · exact fun j i hi => strata_step hi
      obtain ⟨z,hz,_⟩ := fam.pair
      rw [(tier_stage ρ fam hdeg 110060 148213 63000 148213).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
    have hx := h.two
    exact step_scalar (r:=112132122035555534515971084) (a:=0) (b:=finrank k (vault (grid ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178315))) (by unfold longSum;norm_num) (by omega) (by simpa using ht)

def short_supply (h : TwoSurpluses) (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) :
    Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
      (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
  spaces := tier E ρ fam 5645 7619 3284
  proper := fun j _ => tier_stage ρ fam hdeg 5645 7619 3284 j
  rows := fun j _ => tier_short ρ fam hdeg j
  lower := step_scalar (by unfold shortSum;norm_num) h.one (tier_bill ρ fam hdeg 5645 7619 3284)

theorem realized (h : TwoSurpluses) (ρ : K →+* k) (fam : Family) (hdeg : ∀ {z}, z ∈ fam.labels → (fam.g z).natDegree ≤ 131071) :
    Nonempty (Concrete k fam (fieldJet E ρ fam)) := by
  obtain ⟨δ,hd⟩ := natural_exists k E
  obtain ⟨B⟩ := fam.basis
  obtain ⟨rate,hr⟩ := Rate.valid B.range
  exact ⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
    long_supply h ρ fam hdeg⟩,hdeg,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def wedge (x : ℤ) : ℚ :=
  if 0 ≤ x then (x:ℚ)*(x+1)/2 else 0

theorem line_cut (a b : ℕ) :
    (line a b : ℚ) = ((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1) := by
  by_cases h : b ≤ a
  · rw [line_eq h,wedge,ite_eq_right (by omega),add_zero]
  have h₀ : line a b = line a a := by
    unfold line
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hn
    rw [mem_range] at hi hn
    omega
  rw [h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
  push_cast
  ring

theorem slice_zero (b : ℕ) : slice 0 b = 1 := by
  unfold slice
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    intros;omega
  intro i _ hn
  exact sum_eq_zero fun j _ => by omega

theorem raw_zero (b : ℕ) : raw 1 3 0 b = 1 := by
  unfold raw
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa only [slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
  intro i _ hn
  exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => by omega

def firstCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0

def secondCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0

def stair (x : ℤ) : ℤ := if 0 ≤ x then 144*x*(x+1)*(x+2) else 0

theorem stair_diff (x : ℤ) :
    (stair x : ℚ) - stair (x-1) = 864*wedge x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [stair,wedge,h.not_ge,show ¬1 ≤ x by omega]
  · norm_num [stair,wedge]
  simp only [stair,wedge,ite_eq_left h.le,ite_eq_left (show 0 ≤ x-1 by omega)]
  push_cast
  ring

theorem first_diff (x : ℤ) : firstCut x - firstCut (x-2) = stair x := by
  by_cases h : x < 0
  · simp [firstCut,stair,h.not_ge,show ¬2 ≤ x by omega]
  by_cases h' : x < 2
  · interval_cases x <;> decide
  simp only [firstCut,stair,ite_eq_left (show 0 ≤ x by omega),ite_eq_left (show 0 ≤ x-2 by omega),
    show (x-2)%2=x%2 by omega]
  ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def rail (x : ℤ) := secondCut x - secondCut (x-1)

theorem start_slice (b : ℕ) :
    1 = tri 0 b (b%2:ℕ) + ((stair (b-1):ℚ)-rail (b-2))/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [tri,stair,rail,secondCut]
  have he : ((b:ℤ)-2)%2 = ↑(b%2:ℕ) := by omega
  have he' : ((b:ℤ)-2-1)%2 = 1-↑(b%2:ℕ) := by omega
  simp only [tri,stair,rail,secondCut,ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2-1 by omega),he,he']
  generalize hq : b%2=r
  push_cast
  ring

theorem slice_cut (a b : ℕ) :
    (slice a b:ℚ) = tri a b (b%2:ℕ) +
      ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864 := by
  induction a generalizing b with
  | zero =>
    rw [slice_zero,Nat.cast_one,Nat.cast_zero]
    simpa only [Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
  | succ a ih =>
    by_cases hb : b < 2
    · rw [slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
        ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
      norm_num
    obtain ⟨b,rfl⟩ : ∃ t,b=t+2 := ⟨b-2,by omega⟩
    rw [slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
    rw [show ((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
      show ((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
    unfold tri
    push_cast
    linear_combination -(1/864)*stair_diff ((b:ℤ)-a)

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefD : ℕ → ℤ
  | 0 => 0 | 1 => -22 | 2 => 64 | 3 => -54 | 4 => 32 | _ => 10

def thirdCut (x : ℤ) : ℤ :=
  if 0 ≤ x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0

def extra (a b : ℤ) :=
  firstCut (b-(a+1)) - secondCut (b-2*(a+1)) + thirdCut (b-3*(a+1))

theorem start_raw (b : ℕ) :
    1 = FS16Aster71.Census.portion 0 b (b%6) + (extra 0 b:ℚ)/864 := by
  by_cases h : b < 3
  · interval_cases b <;> norm_num [FS16Aster71.Census.portion,quartic,coefA,coefB,coefC,
      extra,firstCut,secondCut,thirdCut,coefD]
  have he : ((b:ℤ)-1)%2 = ↑((b%6+1)%2:ℕ) := by omega
  have hf : ((b:ℤ)-2)%2 = ↑((b%6)%2:ℕ) := by omega
  have hg : ((b:ℤ)-3)%3 = ↑((b%6)%3:ℕ) := by omega
  have hh : (((b:ℤ)-3)%6).toNat = (b%6+3)%6 := by omega
  simp only [extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
    ite_eq_left (show 0 ≤ (b:ℤ)-1 by omega),ite_eq_left (show 0 ≤ (b:ℤ)-2 by omega),
    ite_eq_left (show 0 ≤ (b:ℤ)-3 by omega),he,hf,hg,hh]
  have hb : b%6 < 6 := by omega
  generalize b%6=r at hb ⊢
  interval_cases r <;> norm_num [FS16Aster71.Census.portion,quartic,coefA,coefB,coefC,coefD] <;> ring

theorem extra_diff (a b : ℤ) :
    extra (a+1) (b+3) - extra a b = stair (b-a+1) - rail (b-2*a-1) := by
  unfold extra rail
  rw [←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
    show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
    show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
  ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem raw_cut (a b : ℕ) :
    (raw 1 3 a b:ℚ) = FS16Aster71.Census.portion a b (b%6) + (extra a b:ℚ)/864 := by
  induction a generalizing b with
  | zero =>
    rw [raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
    exact start_raw b
  | succ a ih =>
    by_cases hb : b ≤ a+1
    · rw [raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
        ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
      norm_num
    by_cases hb' : b < 3
    · obtain rfl : a=0 := by omega
      obtain rfl : b=2 := by omega
      rw [show raw 1 3 (0+1) 2 = 4 by decide]
      norm_num [FS16Aster71.Census.portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
    obtain ⟨b,rfl⟩ : ∃ t,b=t+3 := ⟨b-3,by omega⟩
    rw [raw_step (by decide),Nat.cast_add,slice_cut,ih,show (b+3)%6=(b%6+3)%6 by omega,
      show (b+3)%2=(b%6+3)%2 by omega]
    rw [show ((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
      show ((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
    have he := congrArg (Int.cast (R := ℚ)) (extra_diff (a:ℤ) b)
    simp only [Int.cast_sub] at he
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [portion_step _ _ _ (by omega)]
    linarith only [he]

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def Fourth (n : ℕ) (f : ℕ → ℤ) :=
  ∀ i : ℕ, i+5 < n → f (i+5)+10*f (i+3)+5*f (i+1) =
      f i + 5*f (i+4)+10*f (i+2)

def interp (a b c d e p q r s t : ℤ) : ℤ :=
  a*p + b*(q-p) + c*(r-2*q+p) + d*(s-3*r+3*q-p) + e*(t-4*s+6*r-4*q+p)

def mid (n : ℕ) (f : ℕ → ℤ) :=
  interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)

theorem mid_succ {f : ℕ → ℤ} (h : Fourth (n+1) f) :
    mid (n+1) f = mid n (fun i => f (i+1))+f 0 := by
  have he : (n.choose 5:ℤ) * (f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2)) = 0 := by
    by_cases hn : 5 ≤ n
    · rw [h 0 (by omega),sub_self,mul_zero]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  unfold mid interp
  simp only [show ∀ i, (n+1).choose (i+1) = n.choose i + n.choose (i+1) from
    fun i => Nat.choose_succ_succ' n i, Nat.choose_one_right]
  push_cast
  linear_combination -he

theorem mid_eq {f : ℕ → ℤ} (h : Fourth n f) :
    mid n f = ∑ i ∈ range n,f i := by
  induction n generalizing f with
  | zero => simp [mid,interp]
  | succ n ih =>
    rw [mid_succ h,sum_range_succ',ih]
    intro i hi
    simpa only [Nat.add_right_comm _ 1] using h (i+1) (by omega)

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

abbrev PairN := ℕ × ℕ
def amt (x : PairN) : ℤ := (x.1:ℤ)-x.2
def flipN (x : PairN) : PairN := (x.2,x.1)
def plusN (x y : PairN) : PairN := (x.1+y.1,x.2+y.2)
def timesN (x y : PairN) : PairN := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN (f : ℕ → PairN) : ℕ → PairN
  | 0 => (0,0)
  | n+1 => plusN (totalN f n) (f n)

theorem amt_flip (x : PairN) : amt (flipN x) = -amt x := by
  unfold amt flipN;dsimp only;ring

theorem amt_plus (x y : PairN) : amt (plusN x y) = amt x+amt y := by
  unfold amt plusN;dsimp only;push_cast;ring

theorem amt_times (x y : PairN) : amt (timesN x y) = amt x*amt y := by
  unfold amt timesN;dsimp only;push_cast;ring

theorem amt_total (f : ℕ → PairN) (n : ℕ) :
    amt (totalN f n) = ∑ i ∈ range n,amt (f i) := by
  induction n with
  | zero => simp [totalN,amt]
  | succ n ih => rw [totalN,amt_plus,ih,sum_range_succ]

def bin (n k : ℕ) := n.descFactorial k / k.factorial

def series (n : ℕ) (f : ℕ → PairN) : PairN :=
  if n=0 then (0,0) else
  let b := bin n 2
  let c := bin n 3
  let d := bin n 4
  let e := bin n 5
  plusN (timesN (n+c+e,b+d) (f 0))
    (plusN (timesN (b+3*d,2*c+4*e) (f 1))
      (plusN (timesN (c+6*e,3*d) (f 2))
        (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))

theorem amt_series {f : ℕ → PairN} (h : Fourth n (fun i => amt (f i))) :
    amt (series n f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [series,amt]
  rw [series,ite_eq_right hn,←mid_eq h]
  simp only [amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
  unfold amt
  push_cast
  ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def lane (n m r : ℕ) := (n+m-1-r)/m

theorem lane_lt (hm : 0 < m) : j < lane n m r ↔ r+m*j < n := by
  change j+1 ≤ (n+m-1-r)/m ↔ _
  rw [Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
  omega

theorem by_lane {M : Type} [AddCommMonoid M] (hm : 0 < m) (f : ℕ → M) (n : ℕ) :
    ∑ r ∈ range m,∑ j ∈ range (lane n m r),f (r+m*j) = ∑ i ∈ range n, f i := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => x.1 + m*x.2) (fun i _ => ⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
  · intro i hi
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
      ((lane_lt hm).mpr (by rw [Nat.mod_add_div];exact mem_range.mp hi))⟩
  · rintro ⟨r,j⟩ hx
    have hr : r < m := mem_range.mp (mem_sigma.mp hx).1
    dsimp only
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hr,zero_add]
  · exact fun i _ => Nat.mod_add_div i m
  exact fun _ _ => rfl

def grouped (n m : ℕ) (f : ℕ → PairN) :=
  if n=0 then (0,0) else
    totalN (fun r => series (lane n m r) (fun i => f (r+m*i))) m

theorem amt_grouped {f : ℕ → PairN} (hm : 0 < m)
    (h : ∀ r : ℕ, r < m → Fourth (lane n m r) (fun i => amt (f (r+m*i)))) :
    amt (grouped n m f) = ∑ i ∈ range n,amt (f i) := by
  by_cases hn : n=0
  · subst n;simp [grouped,amt]
  rw [grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i => amt (f i)) n]
  exact sum_congr rfl fun r hr => amt_series (h r (mem_range.mp hr))

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def coefPlus : ℕ → ℕ
  | 0 => 54 | 1 => 32 | 2 => 118 | 3 => 0 | 4 => 86 | _ => 64

theorem plus_eq (r : ℕ) : (coefPlus r:ℤ)-54 = coefD r := by
  by_cases hr : r < 5
  · interval_cases r <;> decide
  obtain ⟨r,rfl⟩ : ∃ i,r=i+5 := ⟨r-5,by omega⟩
  rfl

def adjOne (x : ℕ) : PairN :=
  (18*x*(x+2)^2*(x+4)+54*(x%2),0)

def adjTwo (x : ℕ) : PairN :=
  (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)

def adjThree (x : ℕ) : PairN :=
  (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)

theorem amt_one (x : ℕ) :
    amt (adjOne x) = 18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ) := by
  simp only [adjOne,amt];push_cast;ring

theorem amt_two (x : ℕ) :
    amt (adjTwo x) = 9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x) := by
  simp only [adjTwo,amt];push_cast;ring

theorem amt_three (x : ℕ) :
    amt (adjThree x) = 2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6) := by
  simp only [adjThree,amt,←plus_eq];push_cast;ring

def adjust (f : ℕ → PairN) (x y : ℕ) : PairN :=
  if y ≤ x then f (x-y) else (0,0)

theorem adjust_eq {F : ℤ → ℤ} {f : ℕ → PairN} (ht : ∀ x : ℕ,amt (f x) = F x)
    (hn : ∀ x : ℤ, x < 0 → F x = 0) (x y : ℕ) :
    amt (adjust f x y) = F ((x:ℤ)-y) := by
  unfold adjust
  split
  · rw [ht,Nat.cast_sub (by assumption)]
  rw [hn _ (by omega)]
  rfl

theorem adj_one : ∀ x : ℕ,amt (adjOne x) = firstCut x := by
  intro x
  rw [amt_one,firstCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_two : ∀ x : ℕ,amt (adjTwo x) = secondCut x := by
  intro x
  rw [amt_two,secondCut,ite_eq_left (by omega)]
  push_cast
  rfl

theorem adj_three : ∀ x : ℕ,amt (adjThree x) = thirdCut x := by
  intro x
  rw [amt_three,thirdCut,ite_eq_left (by omega)]
  push_cast
  rw [show ((x:ℤ)%6).toNat = x%6 by omega]

end FS16Scalar7109.Census
end
end
end

/- Scalar032 -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def gradeA : ℕ → ℕ
  | 0 => 864 | 1 => 660 | 2 => 672 | 3 => 756 | 4 => 768 | _ => 564

def gradeB : ℕ → ℕ
  | 0 => 360 | 1 => 446 | 2 => 424 | 3 => 414 | 4 => 392 | _ => 478

def gradeC : ℕ → ℕ
  | 0 => 864 | 1 => 655 | 2 => 608 | 3 => 783 | 4 => 736 | _ => 527

def sourceN (a b : ℕ) : PairN :=
  let r := b%6
  (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)

def rubric (a b : ℕ) : PairN :=
  plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
    (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))

theorem amt_source (a b : ℕ) :
    amt (sourceN a b) =
      a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6)) + b*gradeB (b%6)+gradeC (b%6)
      -(11*b^4+94*b^3+132*b^2) := by
  simp only [amt,sourceN]
  push_cast
  ring

theorem grade_eq (hr : r < 6) :
    (gradeA r:ℚ) = coefA r ∧ (gradeB r:ℚ) = coefB r ∧ (gradeC r:ℚ) = coefC r := by
  interval_cases r <;> norm_num [gradeA,gradeB,gradeC,coefA,coefB,coefC]

theorem source_eq (a b : ℕ) :
    (amt (sourceN a b):ℚ) = 864*FS16Aster71.Census.portion a b (b%6) := by
  obtain ⟨ha,hb,hc⟩ := grade_eq (show b%6 < 6 by omega)
  rw [amt_source]
  unfold FS16Aster71.Census.portion quartic
  push_cast
  rw [ha,hb,hc]
  ring

theorem amt_rubric (a b : ℕ) : amt (rubric a b) = 864*raw 1 3 a b := by
  simp only [rubric,amt_plus,amt_flip,
    adjust_eq adj_one (fun x hx => by rw [firstCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_two (fun x hx => by rw [secondCut,ite_eq_right hx.not_ge]),
    adjust_eq adj_three (fun x hx => by rw [thirdCut,ite_eq_right hx.not_ge])]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [source_eq,raw_cut,extra]
  push_cast
  ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem Fourth.transfer {f g : ℕ → ℤ} (h : Fourth n g)
    (he : ∀ i : ℕ,i<n → f i = g i) : Fourth n f := by
  intro i hi
  rw [he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
    he (i+4) (by omega),he (i+2) (by omega)]
  exact h i hi

theorem lane_mod {x : ℕ} {z t : ℤ} (hx : (x:ℤ) = z + m*t) :
    x%m = (z%m).toNat := by
  rw [←Int.toNat_natCast (x%m)]
  simp only [Int.natCast_emod,hx,Int.add_mul_emod_self_left]

def Regular (m : ℕ) (f : ℕ → PairN) :=
  ∀ {n : ℕ} {x : ℕ → ℕ} (z t : ℤ),
    (∀ i : ℕ,i<n → (x i:ℤ) = z+m*(i*t)) → Fourth n (fun i => amt (f (x i)))

theorem reg_one : Regular 2 adjOne := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    18*y*(y+2)^2*(y+4)+54*r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_two : Regular 2 adjTwo := by
  intro n x z t hx
  let r := (z%2).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+2*(i*t)
    9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
  rfl

theorem reg_three : Regular 6 adjThree := by
  intro n x z t hx
  let r := (z%6).toNat
  let s := (z%3).toNat
  apply Fourth.transfer (g := fun i =>
    let y : ℤ := z+6*(i*t)
    2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  have he : (x i:ℤ) = z+(↑(3:ℕ):ℤ)*(2*(i*t)) := by rw [hx i hi];push_cast;ring
  rw [amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
  rfl

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

theorem reg_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+(↑(6:ℕ):ℤ)*(i*t)) :
    Fourth n (fun i => amt (sourceN (x i) (y i))) := by
  let r := (z%6).toNat
  apply Fourth.transfer (g := fun i =>
    let w : ℤ := z+6*(i*t)
    (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
      -(11*w^4+94*w^3+132*w^2))
  · intro i _
    dsimp only
    push_cast
    ring
  intro i hi
  dsimp only
  rw [amt_source,lane_mod (m:=6) (hy i hi)]
  push_cast
  rw [hx i hi,hy i hi]
  rfl

theorem grouped_source {x y : ℕ → ℕ} (a b z t : ℤ)
    (hx : ∀ i : ℕ,i<n → (x i:ℤ) = a+i*b)
    (hy : ∀ i : ℕ,i<n → (y i:ℤ) = z+i*t) :
    amt (grouped n 6 (fun i => sourceN (x i) (y i))) =
      ∑ i ∈ range n,amt (sourceN (x i) (y i)) := by
  apply amt_grouped (by decide)
  intro r _
  apply reg_source (a+r*b) (6*b) (z+r*t) t
  · intro i hi
    rw [hx _ ((lane_lt (by decide)).mp hi)];push_cast;ring
  intro i hi
  rw [hy _ ((lane_lt (by decide)).mp hi)];push_cast;ring

theorem Regular.group {f : ℕ → PairN} {x : ℕ → ℕ} (h : Regular m f) (hm : 0 < m)
    (z t : ℤ) (hx : ∀ i : ℕ,i<n → (x i:ℤ)=z+i*t) :
    amt (grouped n m (fun i => f (x i))) = ∑ i ∈ range n,amt (f (x i)) := by
  apply amt_grouped hm
  intro r _
  apply h (z+r*t) t
  intro i hi
  rw [hx _ ((lane_lt hm).mp hi)];push_cast;ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def enter (a b p q : ℕ) :=
  if q < p then (b-a+(p-q)-1)/(p-q) else 0

def leave (a b p q n : ℕ) :=
  if p < q then min n ((a+(q-p)-b)/(q-p))
    else if p=q ∧ a<b then 0 else n

theorem clip (a b p q i n : ℕ) :
    enter a b p q ≤ i ∧ i < leave a b p q n ↔ i < n ∧ b+i*q ≤ a+i*p := by
  unfold enter leave
  rcases lt_trichotomy p q with h|rfl|h
  · rw [ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
      Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
      Nat.add_mul,one_mul,Nat.mul_sub]
    have he := Nat.mul_le_mul_left i h.le
    omega
  · split_ifs <;> omega
  rw [ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
    ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
  have he := Nat.mul_le_mul_left i h.le
  omega

theorem sum_interval {M : Type} [AddCommMonoid M] {lo hi : ℕ} {g : ℕ → M}
    (hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n)
    (hz : ∀ i : ℕ,i < n → ¬(lo ≤ i ∧ i < hi) → g i = 0) :
    ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ range n,g j := by
  let s := (range n).filter (fun j => lo ≤ j ∧ j < hi)
  have he : ∑ i ∈ range (hi-lo),g (lo+i) = ∑ j ∈ s,g j := by
    refine sum_bij' (fun x _ => lo+x) (fun y _ => y-lo) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [mem_range] at hx
      exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
    · intro y hy
      have := (mem_filter.mp hy).2
      rw [mem_range];omega
    · intros;omega
    intro y hy
    have := (mem_filter.mp hy).2
    omega
  rw [he]
  refine sum_subset (filter_subset _ _) fun i hi hn => hz i (mem_range.mp hi) ?_
  exact fun h => hn (mem_filter.mpr ⟨hi,h⟩)

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def clipped (f : ℕ → PairN) (m a b p q n : ℕ) : PairN :=
  let lo := enter a b p q
  let hi := leave a b p q n
  grouped (hi-lo) m (fun i => f (a+(lo+i)*p-(b+(lo+i)*q)))

theorem amt_clipped {f : ℕ → PairN} (hf : Regular m f) (hm : 0 < m)
    {x y : ℕ → ℕ} (hxy : ∀ i : ℕ,i < n → x i+(b+i*q)=y i+(a+i*p)) :
    amt (clipped f m a b p q n) = ∑ i ∈ range n,amt (adjust f (x i) (y i)) := by
  let lo := enter a b p q
  let hi := leave a b p q n
  have hc : ∀ i : ℕ,lo ≤ i → i < hi → i < n ∧ b+i*q ≤ a+i*p :=
    fun i h₁ h₂ => (clip a b p q i n).mp ⟨h₁,h₂⟩
  have hz : ∀ i : ℕ,i<n → ¬(lo ≤ i ∧ i < hi) → amt (adjust f (x i) (y i)) = 0 := by
    intro i hn hi
    rw [clip] at hi
    have := hxy i hn
    rw [adjust,ite_eq_right (by omega)]
    rfl
  rw [←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂ => (hc i h₁ h₂).1) hz]
  unfold clipped
  dsimp only
  rw [hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
  · refine sum_congr rfl fun i hi' => ?_
    rw [mem_range] at hi'
    obtain ⟨hn,he⟩ := hc (lo+i) (by omega) (by omega)
    have hh := hxy (lo+i) hn
    rw [adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
  intro i hi'
  obtain ⟨_,he⟩ := hc (lo+i) (by omega) (by omega)
  rw [Nat.cast_sub he]
  push_cast
  ring

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Census
open FS16Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.FS16Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

def running (a w b u n : ℕ) : PairN :=
  plusN (plusN (grouped n 6 (fun i => sourceN (a-i*b) (w-i*u)))
    (clipped adjOne 2 w (a+1) b u n))
    (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
      (clipped adjThree 6 w (3*(a+1)) (3*b) u n))

theorem amt_running (ha : ∀ i : ℕ,i<n → i*b ≤ a) (hw : ∀ i : ℕ,i<n → i*u ≤ w) :
    amt (running a w b u n) = ∑ i ∈ range n,amt (rubric (a-i*b) (w-i*u)) := by
  have hs := grouped_source (x:=fun i => a-i*b) (y:=fun i => w-i*u) (n:=n)
    a (-(b:ℤ)) w (-(u:ℤ))
    (fun i hi => by rw [Nat.cast_sub (ha i hi)];push_cast;ring)
    (fun i hi => by rw [Nat.cast_sub (hw i hi)];push_cast;ring)
  have hx : ∀ i : ℕ,i<n → w-i*u+(a+1+i*u) = (a-i*b+1)+(w+i*b) := by
    intro i hi
    have := ha i hi
    have := hw i hi
    omega
  have h₁ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => a-i*b+1)
    (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one (by decide) hx
  have hh (t : ℕ) : ∀ i : ℕ,i<n → w-i*u+(t*(a+1)+i*u) = t*(a-i*b+1)+(w+i*(t*b)) := by
    intro i hi
    have he := Nat.sub_add_cancel (hw i hi)
    have hf := congrArg (fun v => t*v) (Nat.sub_add_cancel (ha i hi))
    linarith only [he,hf]
  have h₂ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 2*(a-i*b+1))
    (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two (by decide) (hh 2)
  have h₃ := amt_clipped (x:=fun i => w-i*u) (y:=fun i => 3*(a-i*b+1))
    (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three (by decide) (hh 3)
  simp only [running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]

end FS16Scalar7109.Census
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def debitI (a w c d : ℕ) : PairN :=
  if c ≤ a ∧ d ≤ w then rubric (a-c) (w-d) else (0,0)

theorem debitI_eq (a w c d : ℕ) : amt (debitI a w c d) = 864*debit a w c d := by
  unfold debitI debit
  split
  · rw [amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) (by decide)]
  simp [amt]

def tailI (a w b u n : ℕ) :=
  running (a-b) (w-u) b u (min n (min (a/b) (w/u)))

theorem tailI_eq (hb : 0 < b) (hu : 0 < u) (a w n : ℕ) :
    amt (tailI a w b u n) =
      864*∑ i ∈ range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ) := by
  let m := min n (min (a/b) (w/u))
  have hc (i : ℕ) : i < m ↔ i<n ∧ (i+1)*b ≤ a ∧ (i+1)*u ≤ w := by
    unfold m
    rw [lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
    rfl
  have ha (i : ℕ) (hi : i<m) : i*b ≤ a-b := by
    have := ((hc i).mp hi).2.1
    rw [Nat.add_mul,one_mul] at this
    omega
  have hw (i : ℕ) (hi : i<m) : i*u ≤ w-u := by
    have := ((hc i).mp hi).2.2
    rw [Nat.add_mul,one_mul] at this
    omega
  change amt (running (a-b) (w-u) b u m) = _
  rw [amt_running ha hw,mul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (show m ≤ n from min_le_left ..)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨_,hg⟩ := (hc i).mp (mem_range.mp hi)
    rw [←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    rw [show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
  intro i hi hn
  rw [mem_range] at hi hn
  rw [hc] at hn
  rw [debit,ite_eq_right (by tauto)]
  simp

end FS16Scalar7109.Tests
end
end

open FS16Aster71

section

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def floorN (a w b u r t z : ℕ) : PairN :=
  plusN (totalN (fun i => debitI a w ((i+1)*b) ((i+1)*u)) z)
    (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))

def occI (a w b u r t z : ℕ) :=
  let x := floorN a w b u r t z
  (x.1-x.2)/864

theorem roomAt_tail (ha : z*b ≤ a) (hw : z*u ≤ w) (r t i : ℕ) :
    roomAt a w b u r t z (z+i+1) =
      debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)) := by
  rw [roomAt,show z+i+1-z=i+1 by omega,
    show (i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
    show (i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
  unfold debit
  simp only [show z*b+(i+1)*(b+r) ≤ a ↔ (i+1)*(b+r) ≤ a-z*b by omega,
    show z*u+(i+1)*(u+t) ≤ w ↔ (i+1)*(u+t) ≤ w-z*u by omega,
    Nat.sub_add_eq]

theorem floorN_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    amt (floorN a w b u r t z) = 864*occupancy a w b u r t z a := by
  have hz := (Nat.le_mul_of_pos_right z hb).trans ha
  have he : ∀ f : ℕ → ℕ,∑ i ∈ range a,f i = (∑ i ∈ range z,f i)+
      ∑ j ∈ range (a-z),f (z+j) := fun f => by
    rw [←sum_range_add,Nat.add_sub_of_le hz]
  rw [floorN,amt_plus,amt_total,tailI_eq (by omega) (by omega),occupancy,he]
  simp only [Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1 ≤ z from hi)]
  simp

theorem occI_eq (hb : 0 < b) (hu : 0 < u) (ha : z*b ≤ a) (hw : z*u ≤ w) (r t : ℕ) :
    occI a w b u r t z = occupancy a w b u r t z a := by
  have he := floorN_eq hb hu ha hw r t
  unfold amt at he
  unfold occI
  dsimp only
  omega

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {k : ℕ}

def powerI (z k n m : ℕ) :=
  let x := series (min n (z/k+1)) (fun i => ((z-i*k)^m,0))
  x.1-x.2

theorem powerI_eq (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    powerI z k n m = ∑ i ∈ range n,(z-i*k)^m := by
  let l := min n (z/k+1)
  let f : ℕ → PairN := fun i => ((z-i*k)^m,0)
  have hi (i : ℕ) : i<l ↔ i<n ∧ i*k ≤ z := by
    unfold l
    rw [lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
  have hf : Fourth l (fun i => amt (f i)) := by
    apply Fourth.transfer (g:=fun i => ((z:ℤ)-i*k)^m)
    · intro i _
      rcases hm with rfl|rfl <;> push_cast <;> ring
    intro i hj
    simp only [amt,f,Nat.cast_zero,sub_zero,Nat.cast_pow,Nat.cast_sub ((hi i).mp hj).2,
      Nat.cast_mul]
  have he := amt_series hf
  simp only [amt,f,Nat.cast_zero,sub_zero,←Nat.cast_sum] at he
  change (series l f).1-(series l f).2 = _
  refine Eq.trans (show (series l f).1-(series l f).2 = ∑ i ∈ range l,(z-i*k)^m by
    unfold f at *
    omega) ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hin hn => ?_
  rw [mem_range] at hin hn
  rw [hi] at hn
  rw [Nat.sub_eq_zero_of_le (by omega),zero_pow (by omega)]

theorem powerI_score (hk : 0 < k) (hm : m=3 ∨ m=4) (z n : ℕ) :
    (powerI z k n m:ℚ) = powers z k n m := by
  rw [powerI_eq hk hm,powers,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow]
  by_cases h : i*k ≤ z
  · rw [Nat.cast_sub h,Nat.cast_mul,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
  exact sub_nonpos.mpr (by exact_mod_cast (show z ≤ i*k by omega))

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k : ℕ}

theorem cast_pospart (a b : ℕ) :
    ((a-b:ℕ):ℚ) = max 0 ((a:ℚ)-b) := by
  by_cases he : b ≤ a
  · rw [Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
    max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega)))]

theorem powerI_scale (hk : 0 < k) (hf : 0 < f) (z q n : ℕ) :
    (powerI (z*f-q) (k*f) n 4:ℚ) =
      powers (z-(q:ℚ)/f) k n 4 * (f:ℚ)^4 := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
    zero_mul]
  push_cast
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
  congr 2
  ring

def normI (h : ℕ) := 24*720*h^2

theorem gross_score (hk : 0 < k) (h z n : ℕ) :
    gross h z k n = (powerI z k n 4:ℚ)/normI h := by
  rw [gross,←powerI_score hk (Or.inr rfl),normI]
  norm_num

theorem gross_shift (hk : 0 < k) (hf : 0 < f) (h z q n : ℕ) :
    gross h (z-(q:ℚ)/(2*f)) k n =
      (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4) := by
  have hf' : (0:ℚ)<f := by exact_mod_cast hf
  rw [gross,powerI_scale hk (show 0<2*f by omega),normI]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (2*(f:ℚ))^4 ≠ 0)]
  norm_num

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f q k h : ℕ}

def Step (n : ℕ) (x : ℚ) := (n:ℚ) ≤ x ∧ x ≤ (n:ℚ)+1

theorem band_div (a : ℕ) (hb : 0 < b) : Step (a/b) ((a:ℚ)/b) := by
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ hb']
  have h₁ : a < (a/b+1)*b := by
    by_contra! hn
    have := (Nat.le_div_iff_mul_le hb).mpr hn
    omega
  exact_mod_cast h₁.le

def grossI (h z k n : ℕ) := powerI z k n 4 / normI h

def rawI (h z k f q n : ℕ) :=
  powerI z k n 4*f/(normI h*q)

def centerI (h z k f q n : ℕ) :=
  powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)

theorem normI_pos (hh : 0 < h) : 0 < normI h := by unfold normI; positivity

theorem grossI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    Step (grossI h z k n) (gross h z k n) := by
  rw [grossI,gross_score hk]
  exact band_div _ (normI_pos hh)

theorem rawI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)) := by
  rw [rawI,gross_score hk]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
  simpa only [Nat.cast_mul] using he

theorem centerI_ok (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hq : 0 < q) (z n : ℕ) :
    Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n) := by
  rw [centerI,basic,div_div,show (q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
    gross_shift hk hf]
  have hx := normI_pos hh
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  have he := band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
    (show 0 < normI h*(2*f)^4*q by positivity)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he

end FS16Scalar7109.Tests
end
end
end
end

/- Scalar033 -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ} {x : ℚ}

def premI (h z k n : ℕ) :=
  (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1

theorem premI_ok (hh : 0 < h) (hk : 0 < k) (z n : ℕ) :
    premium h z k n ≤ premI h z k n := by
  have he := (band_div (z*powerI z k n 3-powerI z k n 4)
    (show 0 < 6*720*k*h^2 by positivity)).2
  rw [premI,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ he
  rw [premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
    cast_pospart,Nat.cast_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)

def budget := 2373467996688585524425

theorem budget_lt : (budget:ℚ) < longSum := by norm_num [budget,longSum]

def pay (A a κ d f : ℕ) := (budget-A-a-2)*d/(κ*f)

theorem pay_ok (hd : 0 < d) (hf : 0 < f) (ha : A+a+2 ≤ budget)
    (hx : Step a x) (κ : ℕ) :
    (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f) < longSum := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have ht : pay A a κ d f*(κ*f) ≤ (budget-A-a-2)*d := Nat.div_mul_le_self ..
  have he : (pay A a κ d f:ℚ)*(κ*f) ≤ ((budget-A-a-2:ℕ):ℚ)*d := by exact_mod_cast ht
  have ht' : (κ:ℚ)*pay A a κ d f/((d:ℚ)/f) ≤ ((budget-A-a-2:ℕ):ℚ) := by
    rw [div_div_eq_mul_div,div_le_iff₀ hd']
    linarith only [he]
  have ha' : (A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ) = (budget:ℚ) := by
    exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
  linarith only [ha',hx.2,ht',budget_lt]

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q : ℕ} {x y : ℚ}

def premiumOK (b p t q d : ℕ) :=
  p ≤ t ∨ p^2*q ≤ 4*b*t*d

instance : Decidable (premiumOK b p t q d) := by unfold premiumOK;infer_instance

theorem premiumOK.sound (ht : premiumOK b p t q d) (hf : 0 < f)
    (hp : x ≤ p) (hx : 0 ≤ x) (hb : Step b y) :
    x ≤ t ∨ x^2*((q:ℚ)/f) ≤ 4*y*t*((d:ℚ)/f) := by
  rcases ht with ht|ht
  · left;exact hp.trans (by exact_mod_cast ht)
  right
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht' : (p:ℚ)^2*q ≤ 4*(b:ℚ)*t*d := by exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
    (Nat.cast_nonneg q)).trans (ht'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))

def centeredI (A h k c z d f κ n : ℕ) :=
  let g := k+c
  let q := c*f+d
  let b := centerI h z g f q n
  A+b+2 ≤ budget ∧ premiumOK b (premI h z g n) (pay A b κ d f) q d

instance : Decidable (centeredI A h k c z d f κ n) := by
  unfold centeredI;dsimp only;infer_instance

theorem add_ratio (hf : 0 < f) (c d : ℕ) :
    (((c*f+d:ℕ):ℚ)/f) = c+(d:ℚ)/f := by
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ (by positivity)]

theorem centeredI.sound (hg : centeredI A h k c z d f κ n) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (m : ℕ) :
    Valid h k c z ((d:ℚ)/f) n m A κ longSum := by
  obtain ⟨ha,hp⟩ := hg
  have hb := centerI_ok hh (show 0 < k+c by omega) hf (show 0 < c*f+d by omega) z n
  have ht := hp.sound hf (premI_ok hh (show 0 < k+c by omega) z n)
    (premium_pos (by positivity) z h n) hb
  rw [add_ratio hf,Nat.cast_add] at ht hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  exact (centered_bound (Nat.cast_nonneg c) hr (by positivity : 0 < (h:ℚ)) (by positivity)
    (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h p q e : ℕ} {x y : ℚ}

theorem surcharge (hx : Step u x) (hy : Step v y)
    (he : d*(u+1) ≤ d*(e*v)+p) :
    d*(x-e*y) ≤ (p:ℚ) := by
  have he' : (d:ℚ)*(u+1) ≤ d*(e*v)+p := by exact_mod_cast he
  have h₁ := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
  have h₂ := mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ (d:ℚ)*e by positivity)
  linarith only [he',h₁,h₂]

def insideI (a h k c z d f n t e : ℕ) :=
  d*(a+1) ≤ d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f

def outsideI (h k c z d f n t e : ℕ) :=
  d*(grossI h z (k+c) n+1) ≤
    d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)

instance : Decidable (insideI a h k c z d f n t e) := by unfold insideI;infer_instance
instance : Decidable (outsideI h k c z d f n t e) := by unfold outsideI;infer_instance

theorem insideI.sound (hg : insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
    (hh : 0 < h) (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
      (t:ℚ)*c*e*((e:ℚ)-1) := by
  have hi := surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
    (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
    (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
  rw [add_ratio hf,add_ratio hf] at hi
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [←mul_div_assoc] using hi

theorem outsideI.sound (hg : outsideI h k c z d f n t e) (hh : 0 < h)
    (hk : 0 < k) (hf : 0 < f) (he : 2 ≤ e) :
    (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
      (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1) := by
  have hg' := hg
  unfold outsideI at hg'
  have hi := surcharge (grossI_ok hh (show 0<k+c by omega) z n)
    (grossI_ok hh (show 0<k+e*c by omega) z n)
    (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
  push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
  rw [one_mul] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine hi.trans_eq ?_
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  field_simp

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {A f κ k h : ℕ}

def splitI (A h k c z d f κ n m l : ℕ) :=
  let b := rawI h z (k+c) f (c*f+d) n
  let t := pay A b κ d f
  0 < c ∧ 2 ≤ m ∧ A+b+2 ≤ budget ∧
    check (fun i => decide (insideI b h k c z d f n t (i+2))) (m-2) = true ∧
    (m ≤ l → outsideI h k c z d f n t m)

instance : Decidable (splitI A h k c z d f κ n m l) := by unfold splitI;dsimp only;infer_instance

theorem splitI.sound (hg : splitI A h k c z d f κ n m l) (hh : 0 < h)
    (hk : 0 < k) (hd : 0 < d) (hf : 0 < f) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hc,hm,ha,hi,ho⟩ := hg
  have hb := rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
  rw [add_ratio hf,Nat.cast_add] at hb
  have hr : 0 < (d:ℚ)/f := by positivity
  intro J
  refine (split_bound (by positivity : (0:ℚ)<c) hr (by positivity : (0:ℚ)<h) hm
    (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
    ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
  · intro e he he'
    obtain ⟨i,rfl⟩ : ∃ i,e=i+2 := ⟨e-2,by omega⟩
    exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
  exact fun hm' => (ho hm').sound hh hk hf hm

def validI (A h k c z d f κ n l j : ℕ) :=
  0 < h ∧ 0 < k ∧ 0 < d ∧ 0 < f ∧
    (if j ≤ 2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)

instance : Decidable (validI A h k c z d f κ n l j) := by unfold validI;infer_instance

theorem validI.sound (hg : validI A h k c z d f κ n l j) :
    Valid h k c z ((d:ℚ)/f) n l A κ longSum := by
  obtain ⟨hh,hk,hd,hf,he⟩ := hg
  split at he
  · exact centeredI.sound he hh hk hd hf l
  exact splitI.sound he hh hk hd hf

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

theorem density_eq (n f : ℕ) : density f n = (↑(720*n:ℕ):ℚ)/f := by
  rw [density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]

theorem marginI (hf : 0 < f) (hq : 0 < q)
    (hh : 117532*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f)) :
    117532*(y:ℚ)*(p/q)*(density f n+κ/2) ≤ (ε:ℚ)^2*f := by
  have he : 117532*(y:ℚ)*p*(2*(720*n)+κ*f) ≤ (ε:ℚ)^2*f*(q*2*f) := by exact_mod_cast hh
  have hf' : (0:ℚ) < f := by exact_mod_cast hf
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [density_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [he]

theorem horizontalI (hq : 0 < q) (hh : 148216*20*q ≤ p*s) :
    ((148213+3:ℕ):ℚ)*20 ≤ (p:ℚ)/q*s := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

theorem verticalI (hq : 0 < q) (hh : 63003*q ≤ p*v) :
    ((63000+3:ℕ):ℚ) ≤ (p:ℚ)/q*v := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  rw [div_mul_eq_mul_div,le_div_iff₀ hq']
  exact_mod_cast hh

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {f κ p q ε : ℕ}

def gateI (b u r t z n m s f κ ε p q j : ℕ) :=
  let k := mv b u s b u
  let c := mv b u s r t
  let y := mv b u s 148216 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 148213 ∧ z*u ≤ 63000 ∧
    33*vRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 148216*20*q ≤ p*s ∧ 63003*q ≤ p*vRate u ∧
    117532*y*p*(2*(720*n)+κ*f) ≤ ε^2*f*(q*2*f) ∧
    validI (occI 148213 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ 148213 m j

instance : Decidable (gateI b u r t z n m s f κ ε p q j) := by
  unfold gateI;dsimp only;infer_instance

theorem gateI.sound (hg : gateI b u r t z n m s f κ ε p q j) :
    Gate 148213 63000 b u r t z n m s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_⟩
  · rw [←hv_eq hs]
    exact_mod_cast hg'.1
  · rw [←mv_eq hs]
    exact_mod_cast hk
  · rw [←mv_eq hs]
    exact marginI hg'.2.2.2.1 hq he
  rw [←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (hv b u s) (mv b u s b u) (mv b u s r t)
      (↑(mv b u s 148216 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      148213 m (occI 148213 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

structure Window where
  lo : ℕ
  hi : ℕ
  left : ℕ
  right : ℕ
  eps : ℕ
  first : ℕ
  last : ℕ

variable {D : Window} {f : ℕ}

def windowI (D : Window) (u r t z n f : ℕ) :=
  let κ := max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := vRate u
  let p := max (148216*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 229 ∧ 0 < D.eps ∧
    gateI D.lo u r t z n D.hi D.left f κ D.eps p q D.first ∧
    gateI D.hi u r t z n D.hi D.right f κ D.eps p q D.last

instance : Decidable (windowI D u r t z n f) := by
  unfold windowI;dsimp only;infer_instance

theorem windowI.sound (h : windowI D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) :
    Licensed 148213 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact Licensed.between h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv

def light (l u r t z : ℕ) :=
  0 < l ∧ 0 < u ∧ z*l ≤ 7619 ∧ z*u ≤ 3284 ∧
    occI 7619 3284 l u r t z*47244 < 41136241697176932249

instance : Decidable (light l u r t z) := by unfold light;infer_instance

theorem light.sound (h : light l u r t z) (hl : l ≤ b) :
    (occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum := by
  obtain ⟨hb,hu,ha,hw,hh⟩ := h
  refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
  rw [←occI_eq hb hu ha hw,shortSum,lt_div_iff₀ (by norm_num)]
  exact_mod_cast hh

theorem fee_mono (h : b ≤ v) (u : ℕ) : fee b u b u ≤ fee v u v u := by
  unfold fee mv originRate
  dsimp only
  gcongr

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {D : Window} {foreign : Bool} {L : List Window}

def prize (W : Trial) (foreign : Bool) (u : ℕ) := W.price (if foreign then 2*u else u)

def testI (W : Trial) (foreign : Bool) (u : ℕ) (D : Window) :=
  let n := prize W foreign u
  if foreign = true ∧ D.first=0 then Below D.hi u D.hi u n
  else if foreign = false ∧ light D.lo u W.r W.t W.z then
    windowI D u W.r W.t W.z n (shortPrice u)
  else windowI D u W.r W.t W.z n (117532^2)

instance : Decidable (testI W foreign u D) := by unfold testI;dsimp only;infer_instance

def allowed (W : Trial) (foreign : Bool) (u b : ℕ) :=
  let n := prize W foreign u
  if foreign then discard b u < n ∨ Plain b u W.r W.t W.z n
  else Afford b u W.r W.t W.z n

theorem testI.sound (h : testI W foreign u D)
    (hu : 3 ≤ u) (hl : D.lo ≤ b) (hv : b ≤ D.hi) : allowed W foreign u b := by
  unfold testI at h
  dsimp only at h
  split at h
  · rename_i hh
    rw [allowed,hh.1]
    left
    exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa [hh.1] using
      (show fee D.hi u D.hi u < 720*prize W foreign u from h)))
  split at h
  · rename_i hh
    rw [hh.1] at h ⊢
    exact Or.inr ⟨hh.2.sound hl,h.sound hu hl hv⟩
  have he : Plain b u W.r W.t W.z (prize W foreign u) := by
    simpa only [Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
  cases foreign
  · exact Or.inl he
  exact Or.inr he

def coverI (W : Trial) (foreign : Bool) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ testI W foreign u D) && coverI W foreign u v (D.hi+1) L

theorem covered (h : coverI W foreign u v l L = true)
    (hu : 3 ≤ u) (hl : l ≤ b) (hv : b ≤ v) : allowed W foreign u b := by
  induction L generalizing l with
  | nil =>
    have := of_decide_eq_true (show decide (v < l) = true from h)
    omega
  | cons D L ih =>
    rw [coverI,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt b D.hi with he|he
    · exact h.1.2.sound hu (h.1.1.trans hl) he
    exact ih h.2 he

end FS16Scalar7109.Tests
end
end

section

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (97-W.r)/2 else 97-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (39 < weightI foreign i+W.t)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanI W foreign (i+1) M

def scanChunk (W : Trial) (foreign : Bool) (stop : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (i=stop)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanChunk W foreign stop (i+1) M

theorem scanJoin {j : ℕ}
    (h : scanChunk W foreign j i L=true) (g : scanI W foreign j M=true) :
    scanI W foreign i (L++M)=true := by
  induction L generalizing i with
  | nil =>
    rw [scanChunk,decide_eq_true_eq] at h
    rwa [List.nil_append,h]
  | cons x xs ih =>
    rw [scanChunk,Bool.and_eq_true] at h
    rw [List.cons_append,scanI,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem scan_ok (h : scanI W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 39)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanI,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanI,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def scans (W : Trial) (L M : List (List Window)) :=
  decide (0 < W.c) && scanI W false 3 L && scanI W true 3 M

theorem verify_trial (hp : trials.all checkProjection = true) (hw : W ∈ trials) (h : scans W L M = true) : W.Checked := by
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,complete_projection hp hw,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end FS16Scalar7109.Tests
end
end
end

/- ScalarSection -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.





set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open FS16Aster71

noncomputable section
namespace FS16Scalar7109.Tests
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census Finset
theorem projection_checked : trials.all checkProjection = true := by decide +kernel
def primary0 : List (List Window) := [
  [⟨17,25,640,960,406010950,1,1⟩,⟨26,34,1000,1320,475636754,1,1⟩,⟨35,97,1360,3840,810561186,1,1⟩],
  [⟨14,34,520,1320,668247591,1,1⟩,⟨35,54,1360,2120,845937348,1,1⟩,⟨55,97,2160,3840,1140179870,1,1⟩],
  [⟨8,18,280,680,623601619,1,1⟩,⟨19,28,720,1080,781418849,1,1⟩,⟨29,97,1120,3840,1478246170,1,1⟩],
  [⟨2,17,271,680,839905204,1,1⟩,⟨18,97,680,3840,1828724967,1,1⟩],
  [⟨3,40,337,1600,1553212526,1,1⟩,⟨41,97,1600,3840,2194879795,1,1⟩],
  [⟨3,48,403,1920,2009010041,1,1⟩,⟨49,97,1920,3840,2579547337,1,1⟩],
  [⟨3,50,469,2000,2371965172,1,1⟩,⟨51,97,2000,3840,2985213561,1,1⟩],
  [⟨4,57,535,2280,2903194615,1,1⟩,⟨58,97,2280,3840,3414046325,1,1⟩],
  [⟨4,55,601,2200,3209526445,1,1⟩,⟨56,97,2200,3840,3867919219,1,1⟩],
  [⟨4,52,627,2040,3554534927,1,1⟩,⟨53,97,2080,3840,4348435313,1,1⟩],
  [⟨5,54,733,2160,3935967134,1,1⟩,⟨55,97,2160,3840,4856952210,1,1⟩],
  [⟨5,51,799,2040,4191817481,1,1⟩,⟨52,97,2040,3840,5394607857,1,1⟩],
  [⟨5,48,865,1920,4425905250,1,1⟩,⟨49,97,1920,3840,5962346061,1,1⟩],
  [⟨6,48,931,1920,4822483280,1,1⟩,⟨49,97,1920,3840,6560940823,1,1⟩],
  [⟨6,45,957,1760,5081790990,1,1⟩,⟨46,97,1800,3840,7191018866,1,1⟩],
  [⟨6,42,1023,1640,5244596328,1,1⟩,⟨43,97,1680,3840,7853079986,1,1⟩],
  [⟨7,42,1089,1640,5634906776,1,1⟩,⟨43,97,1680,3840,8547515105,1,1⟩],
  [⟨7,42,1195,1680,5996125882,1,1⟩,⟨43,97,1680,3840,9274622052,1,1⟩],
  [⟨7,44,1261,1760,6618562662,1,1⟩,⟨45,97,1760,3840,10034619202,1,1⟩],
  [⟨8,50,1327,2000,7730267805,1,1⟩,⟨51,97,2000,3840,10827657156,1,1⟩],
  [⟨8,52,1393,2080,8489277200,1,1⟩,⟨53,97,2080,3840,11653828685,1,1⟩],
  [⟨8,53,1419,2080,9220900112,1,1⟩,⟨54,97,2120,3840,12513177155,1,1⟩],
  [⟨9,59,1525,2360,10600229246,1,1⟩,⟨60,97,2360,3840,13405703629,1,1⟩],
  [⟨9,60,1591,2400,11420797777,1,1⟩,⟨61,97,2400,3840,14331372855,1,1⟩],
  [⟨9,61,1657,2440,12285370872,1,1⟩,⟨62,97,2440,3840,15290118293,1,1⟩],
  [⟨10,65,1683,2560,13774570739,1,1⟩,⟨66,97,2600,3840,16281846340,1,1⟩],
  [⟨10,65,1789,2600,14529061801,1,1⟩,⟨66,97,2600,3840,17306439879,1,1⟩],
  [⟨10,73,1815,2880,19172743011,1,1⟩,⟨74,97,2920,3840,20534599046,1,1⟩],
  [⟨11,78,1921,3120,21340581755,1,1⟩,⟨79,97,3120,3840,21728632940,1,1⟩],
  [⟨11,78,1987,3120,22509730249,1,1⟩,⟨79,97,3120,3840,22957735331,1,1⟩],
  [⟨11,77,2053,3080,23442094079,1,1⟩,⟨78,97,3080,3840,24221728279,1,1⟩],
  [⟨12,80,2119,3200,25511612567,1,1⟩,⟨81,97,3200,3840,25520417606,1,1⟩],
  [⟨12,78,2185,3120,26203735835,1,1⟩,⟨79,97,3120,3840,26853594525,1,1⟩],
  [⟨12,76,2251,3040,26854921728,1,1⟩,⟨77,97,3040,3840,28737931503,1,1⟩],
  [⟨13,77,2317,3080,28479714217,1,1⟩,⟨78,97,3080,3840,30412560405,1,1⟩],
  [⟨13,73,2383,2920,28378225320,1,1⟩,⟨74,97,2920,3840,33219260989,1,1⟩],
  [⟨13,68,2449,2720,27768160890,1,1⟩,⟨69,97,2720,3840,36550816516,1,1⟩]]
def primary1 : List (List Window) := [
  [⟨1,48,0,0,0,0,0⟩],
  [⟨2,48,0,0,0,0,0⟩],
  [⟨2,48,0,0,0,0,0⟩],
  [⟨2,48,0,0,0,0,0⟩],
  [⟨3,48,0,0,0,0,0⟩],
  [⟨3,48,0,0,0,0,0⟩],
  [⟨3,48,0,0,0,0,0⟩],
  [⟨4,48,0,0,0,0,0⟩],
  [⟨4,48,0,0,0,0,0⟩],
  [⟨4,48,0,0,0,0,0⟩],
  [⟨5,48,0,0,0,0,0⟩],
  [⟨5,48,0,0,0,0,0⟩],
  [⟨5,48,0,0,0,0,0⟩],
  [⟨6,48,0,0,0,0,0⟩],
  [⟨6,48,0,0,0,0,0⟩],
  [⟨6,48,0,0,0,0,0⟩],
  [⟨7,48,0,0,0,0,0⟩]]
theorem scan_primary : scans primary primary0 primary1 = true := by decide +kernel

def backup0 : List (List Window) := [
  [⟨1,11,33,400,137761435,4,1⟩,⟨12,95,440,3760,630855199,1,1⟩],
  [⟨2,73,139,2920,788396859,1,1⟩,⟨74,95,2920,3760,890567150,1,1⟩],
  [⟨2,95,165,3760,1386242933,4,1⟩],
  [⟨2,95,231,3760,1727059211,4,1⟩],
  [⟨3,95,297,3760,2090137619,1,1⟩],
  [⟨3,95,363,3760,2479110281,4,1⟩],
  [⟨3,95,429,3760,2897025512,4,1⟩],
  [⟨4,95,495,3760,3346408034,4,1⟩],
  [⟨4,95,561,3760,3829318874,4,1⟩],
  [⟨4,95,627,3760,4347416646,4,1⟩],
  [⟨5,95,693,3760,4902017322,4,1⟩],
  [⟨5,95,759,3760,5494149616,4,1⟩],
  [⟨5,95,825,3760,6124604242,4,1⟩],
  [⟨6,95,891,3760,6793976365,4,1⟩],
  [⟨6,95,957,3760,7502701350,5,1⟩],
  [⟨6,95,1063,3800,8138342093,5,1⟩],
  [⟨7,95,1129,3800,8926636265,5,1⟩],
  [⟨7,89,1195,3560,9237306803,5,1⟩,⟨90,95,3560,3760,8263874121,1,1⟩],
  [⟨7,84,1261,3360,9572715167,5,1⟩,⟨85,95,3360,3760,8990993642,1,1⟩],
  [⟨8,86,1327,3440,10585383929,5,1⟩,⟨87,95,3440,3760,9751609252,1,1⟩],
  [⟨8,82,1393,3280,10980319998,5,1⟩,⟨83,95,3280,3760,10545667824,1,1⟩],
  [⟨8,80,1459,3200,11577516595,5,1⟩,⟨81,95,3200,3760,11373083137,1,1⟩],
  [⟨9,84,1525,3360,12987921634,6,1⟩,⟨85,95,3360,3760,12233741364,1,1⟩],
  [⟨9,83,1591,3320,13778407696,6,1⟩,⟨84,95,3320,3760,13127505485,1,1⟩],
  [⟨9,84,1657,3360,14901192492,6,1⟩,⟨85,95,3360,3760,14054218829,1,1⟩],
  [⟨10,94,1723,3760,17649594944,7,1⟩,⟨95,95,3760,3760,15013707938,1,1⟩],
  [⟨10,90,1789,3600,18073739521,7,1⟩,⟨91,95,3600,3760,16005784873,1,1⟩],
  [⟨10,95,1815,3760,22572130151,7,1⟩],
  [⟨11,95,1881,3760,23951151044,7,1⟩],
  [⟨11,95,1947,3760,25371626889,8,1⟩],
  [⟨11,95,2013,3760,26833274140,8,1⟩],
  [⟨12,95,2079,3760,28335796905,9,1⟩],
  [⟨12,95,2145,3760,29878888069,10,1⟩],
  [⟨12,94,2251,3760,31052374650,10,1⟩,⟨95,95,3760,3760,26349024875,1,1⟩]]
def backup1 : List (List Window) := [
  [⟨1,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨5,47,0,0,0,0,0⟩],
  [⟨5,47,0,0,0,0,0⟩],
  [⟨5,47,0,0,0,0,0⟩],
  [⟨6,47,0,0,0,0,0⟩],
  [⟨6,47,957,1840,3422144389,1,1⟩],
  [⟨6,47,1023,1840,3711371446,1,1⟩]]
theorem scan_backup : scans backup backup0 backup1 = true := by decide +kernel

def corner0 : List (List Window) := [
  [⟨1,14,33,520,215784238,4,1⟩,⟨15,89,560,3520,468868035,1,1⟩],
  [⟨2,89,99,3520,794839452,4,1⟩],
  [⟨2,89,165,3520,1044964355,1,1⟩],
  [⟨2,89,231,3520,1315697862,1,1⟩],
  [⟨3,89,297,3520,1611417694,1,1⟩],
  [⟨3,89,363,3520,1935620116,1,1⟩],
  [⟨3,89,429,3520,2291044261,4,1⟩],
  [⟨4,89,495,3520,2679791216,4,1⟩],
  [⟨4,89,561,3520,3103439994,4,1⟩],
  [⟨4,89,627,3520,3563153048,4,1⟩],
  [⟨5,89,693,3520,4059766501,4,1⟩],
  [⟨5,89,759,3520,4593863875,4,1⟩],
  [⟨5,89,825,3520,5165834458,4,1⟩],
  [⟨6,89,891,3520,5775918537,5,1⟩],
  [⟨6,89,957,3520,6424241984,5,1⟩],
  [⟨6,89,1023,3520,7110842477,5,1⟩],
  [⟨7,89,1089,3520,7835689319,5,1⟩],
  [⟨7,89,1155,3520,8598698376,5,1⟩],
  [⟨7,89,1221,3520,9399743374,6,1⟩],
  [⟨8,89,1287,3520,10238664439,6,1⟩],
  [⟨8,89,1353,3520,11115274589,6,6⟩],
  [⟨8,89,1419,3520,12029364685,7,6⟩],
  [⟨9,89,1485,3520,12980707222,7,7⟩],
  [⟨9,89,1551,3520,13969059247,7,7⟩],
  [⟨9,89,1617,3520,14994164606,8,7⟩],
  [⟨10,89,1683,3520,16055755700,8,7⟩],
  [⟨10,89,1749,3520,17153554840,9,7⟩],
  [⟨10,89,1815,3520,20185453198,8,1⟩],
  [⟨11,89,1881,3520,21462033926,8,1⟩],
  [⟨11,89,1947,3520,22777072755,9,1⟩],
  [⟨11,89,2013,3520,24130239684,10,1⟩],
  [⟨12,89,2079,3520,25521196526,10,1⟩],
  [⟨12,89,2145,3520,26949597387,12,1⟩],
  [⟨12,89,2211,3520,28415089063,13,7⟩]]
def corner1 : List (List Window) := [
  [⟨1,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨5,44,0,0,0,0,0⟩],
  [⟨5,44,759,1720,2086798011,1,1⟩],
  [⟨5,44,825,1720,2306712826,1,1⟩],
  [⟨6,44,891,1720,2537871510,1,1⟩],
  [⟨6,44,957,1720,2780336962,1,1⟩],
  [⟨6,44,1023,1720,3034119297,1,1⟩]]
theorem scan_corner : scans corner corner0 corner1 = true := by decide +kernel

def sixth0 : List (List Window) := [
  [⟨1,15,33,560,119697918,1,1⟩,⟨16,92,600,3640,457672128,1,1⟩],
  [⟨2,92,99,3640,777244328,4,1⟩],
  [⟨2,92,165,3640,1024569295,1,1⟩],
  [⟨2,92,231,3640,1294273102,1,1⟩],
  [⟨3,92,297,3640,1590955843,1,1⟩],
  [⟨3,92,363,3640,1918228055,4,1⟩],
  [⟨3,92,429,3640,2278861798,4,1⟩],
  [⟨4,92,495,3640,2674937697,4,1⟩],
  [⟨4,92,561,3640,3107984114,4,1⟩],
  [⟨4,92,627,3640,3579099293,4,1⟩],
  [⟨5,92,693,3640,4089052251,4,1⟩],
  [⟨5,92,759,3640,4638362606,5,1⟩],
  [⟨5,92,825,3640,5227361968,5,1⟩],
  [⟨6,92,931,3680,5762795988,5,5⟩],
  [⟨6,86,997,3440,6068023579,5,1⟩,⟨87,92,3440,3640,5464631923,1,1⟩],
  [⟨6,81,1063,3240,6387714531,5,1⟩,⟨82,92,3240,3640,6058241583,1,5⟩],
  [⟨7,83,1129,3320,7198009298,5,1⟩,⟨84,92,3320,3640,6685268992,1,5⟩],
  [⟨7,80,1195,3200,7650647372,5,1⟩,⟨81,92,3200,3640,7345622958,1,5⟩],
  [⟨7,78,1261,3120,8177532929,6,1⟩,⟨79,92,3120,3640,8039180760,1,5⟩],
  [⟨8,86,1327,3440,9744733083,6,1⟩,⟨87,92,3440,3640,8765794725,1,6⟩],
  [⟨8,90,1393,3600,11049826834,7,6⟩,⟨91,92,3600,3640,9525297158,6,6⟩],
  [⟨8,91,1459,3640,12100636593,7,6⟩,⟨92,92,3640,3640,10317504056,6,6⟩],
  [⟨9,92,1485,3640,13304440201,8,6⟩],
  [⟨9,92,1551,3640,14327761158,9,6⟩],
  [⟨9,92,1657,3680,15300021088,9,6⟩],
  [⟨10,92,1683,3640,16489046667,10,6⟩],
  [⟨10,89,1789,3560,16978834558,11,6⟩,⟨90,92,3560,3640,14761828289,6,6⟩],
  [⟨10,92,1815,3640,20727321696,10,1⟩],
  [⟨11,92,1881,3640,22050203010,11,1⟩],
  [⟨11,92,1947,3640,23413236900,12,1⟩],
  [⟨11,85,2053,3400,22857589777,13,1⟩,⟨86,92,3400,3640,20783010553,1,6⟩],
  [⟨12,80,2119,3200,22755953144,14,1⟩,⟨81,92,3200,3640,21990944652,1,6⟩],
  [⟨12,63,2185,2520,18866916897,14,1⟩,⟨64,92,2520,3640,25592844151,1,6⟩]]
def sixth1 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,693,1800,1882662339,1,1⟩],
  [⟨5,46,759,1800,2097167957,4,1⟩],
  [⟨5,46,825,1800,2323711138,4,1⟩],
  [⟨6,46,891,1800,2562409552,1,1⟩],
  [⟨6,46,957,1800,2813318135,1,1⟩]]
theorem scan_sixth : scans sixth sixth0 sixth1 = true := by decide +kernel

def medium0 : List (List Window) := [
  [⟨1,13,33,480,222368093,4,1⟩,⟨14,93,520,3680,513729735,1,1⟩],
  [⟨2,93,99,3680,869660870,4,1⟩],
  [⟨2,93,165,3680,1140994296,1,1⟩],
  [⟨2,93,231,3680,1433023657,1,1⟩],
  [⟨3,93,297,3680,1750275109,1,1⟩],
  [⟨3,93,363,3680,2096416086,4,1⟩],
  [⟨3,93,429,3680,2474369423,4,1⟩],
  [⟨4,93,495,3680,2886419877,4,1⟩],
  [⟨4,93,561,3680,3334320142,4,1⟩],
  [⟨4,93,627,3680,3819390206,4,1⟩],
  [⟨5,93,693,3680,4342604827,4,1⟩],
  [⟨5,93,759,3680,4904666954,4,1⟩],
  [⟨5,93,825,3680,5506067283,5,1⟩],
  [⟨6,93,891,3680,6147131424,5,1⟩],
  [⟨6,93,957,3680,6828056688,5,1⟩],
  [⟨6,90,1063,3600,7243000101,5,1⟩,⟨91,93,3600,3680,6322095370,1,1⟩],
  [⟨7,91,1129,3640,8055657719,5,1⟩,⟨92,93,3640,3680,6959302577,1,1⟩],
  [⟨7,87,1195,3480,8496295711,5,1⟩,⟨88,93,3480,3680,7629955070,1,1⟩],
  [⟨7,84,1261,3360,8996564944,5,1⟩,⟨85,93,3360,3680,8333976713,1,1⟩],
  [⟨8,88,1327,3520,10208138230,6,1⟩,⟨89,93,3520,3680,9071258758,1,1⟩],
  [⟨8,88,1393,3520,11077201594,6,1⟩,⟨89,93,3520,3680,9841666129,1,1⟩],
  [⟨8,89,1459,3560,12109146371,6,1⟩,⟨90,93,3560,3680,10645042256,1,1⟩],
  [⟨9,93,1485,3680,13709219322,7,1⟩],
  [⟨9,93,1551,3680,14746586926,7,1⟩],
  [⟨9,93,1617,3680,15822646138,8,1⟩],
  [⟨10,93,1683,3680,16937143119,8,1⟩],
  [⟨10,93,1749,3680,18089812763,9,1⟩],
  [⟨10,93,1815,3680,21301919221,8,1⟩],
  [⟨11,93,1881,3680,22642921721,9,1⟩],
  [⟨11,93,1947,3680,24024544451,9,1⟩],
  [⟨11,93,2013,3680,25446469880,10,1⟩],
  [⟨12,93,2079,3680,26908371750,11,1⟩],
  [⟨12,93,2145,3680,28409915684,13,1⟩]]
def medium1 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,759,1800,2251848919,1,1⟩],
  [⟨5,46,825,1800,2485565616,4,1⟩],
  [⟨6,46,891,1800,2730961460,1,1⟩],
  [⟨6,46,957,1800,2988137111,1,1⟩]]
theorem scan_medium : scans medium medium0 medium1 = true := by decide +kernel

def fifth0 : List (List Window) := [
  [⟨1,26,73,1040,138085857,1,1⟩,⟨27,95,1040,3760,471883018,1,1⟩],
  [⟨2,95,99,3760,801390954,4,1⟩],
  [⟨2,95,165,3760,1056466874,1,1⟩],
  [⟨2,95,231,3760,1334698959,1,1⟩],
  [⟨3,95,297,3760,1640850534,4,1⟩],
  [⟨3,95,363,3760,1978660895,4,1⟩],
  [⟨3,95,429,3760,2351001607,4,1⟩],
  [⟨4,95,495,3760,2760028950,4,1⟩],
  [⟨4,95,561,3760,3207328219,4,1⟩],
  [⟨4,95,627,3760,3694040327,4,1⟩],
  [⟨5,95,693,3760,4220966303,4,1⟩],
  [⟨5,95,759,3760,4788649932,5,1⟩],
  [⟨5,89,865,3560,5022532913,5,1⟩,⟨90,95,3560,3760,3091559234,7,9⟩],
  [⟨6,87,931,3480,5524358857,5,1⟩,⟨88,95,3480,3760,3493126306,7,9⟩],
  [⟨6,81,997,3240,5793079515,5,1⟩,⟨82,95,3240,3760,3921170015,6,9⟩],
  [⟨6,75,1063,3000,6005424815,5,1⟩,⟨76,95,3000,3760,6257641983,1,1⟩],
  [⟨7,77,1129,3080,6766663103,5,1⟩,⟨78,95,3080,3760,6906094460,1,1⟩],
  [⟨7,74,1195,2960,7166778880,5,1⟩,⟨75,95,2960,3760,7589101926,1,1⟩],
  [⟨7,72,1261,2880,7638215442,6,1⟩,⟨73,95,2880,3760,8306546205,1,1⟩],
  [⟨8,78,1327,3120,8938062933,6,1⟩,⟨79,95,3120,3760,9058283671,1,1⟩],
  [⟨8,79,1393,3160,9816308688,7,1⟩,⟨80,95,3160,3760,9844150330,1,1⟩],
  [⟨8,81,1459,3240,10874136942,7,1⟩,⟨82,95,3240,3760,7648313441,7,8⟩],
  [⟨9,85,1525,3400,12283863993,8,1⟩,⟨86,95,3400,3760,8283355690,7,9⟩],
  [⟨9,82,1591,3280,12779280590,8,1⟩,⟨83,95,3280,3760,8943545276,7,9⟩],
  [⟨9,79,1657,3160,13235699307,9,1⟩,⟨80,95,3160,3760,13325106355,1,5⟩],
  [⟨10,79,1723,3160,14170487253,10,1⟩,⟨80,95,3160,3760,14278668338,1,5⟩],
  [⟨10,72,1789,2880,13824589756,10,1⟩,⟨73,95,2880,3760,15265108874,1,5⟩],
  [⟨10,86,1855,3440,19359781207,10,1⟩,⟨87,95,3440,3760,11832166976,9,10⟩],
  [⟨11,87,1921,3480,20827120686,11,1⟩,⟨88,95,3480,3760,12615357753,9,10⟩],
  [⟨11,76,1987,3040,19349364221,11,1⟩,⟨77,95,3040,3760,20280971080,1,1⟩],
  [⟨11,64,2053,2560,17270094362,12,1⟩,⟨65,95,2560,3760,22763082827,1,1⟩],
  [⟨12,56,2119,2240,15943862640,13,1⟩,⟨57,95,2240,3760,26170467334,1,1⟩]]
def fifth1 : List (List Window) := [
  [⟨1,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨2,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨3,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨4,47,0,0,0,0,0⟩],
  [⟨5,47,693,1840,1928655310,1,1⟩],
  [⟨5,47,759,1840,2148267639,4,1⟩],
  [⟨5,47,825,1840,2380220405,4,1⟩],
  [⟨6,47,891,1840,2624642685,4,1⟩],
  [⟨6,47,957,1840,2881599553,4,1⟩]]
theorem scan_fifth : scans fifth fifth0 fifth1 = true := by decide +kernel

def thirdBand0 : List (List Window) := [
  [⟨1,17,33,640,226177466,4,1⟩,⟨18,86,680,3400,436041870,1,1⟩],
  [⟨2,86,99,3400,740104060,4,1⟩],
  [⟨2,86,165,3400,974736134,1,4⟩],
  [⟨2,86,231,3400,1229920580,1,4⟩],
  [⟨3,86,297,3400,1509916265,1,1⟩],
  [⟨3,86,363,3400,1818081734,1,1⟩],
  [⟨3,86,429,3400,2157009535,4,1⟩],
  [⟨4,86,495,3400,2528656117,4,1⟩],
  [⟨4,86,561,3400,2934465755,4,1⟩],
  [⟨4,86,627,3400,3375480531,4,1⟩],
  [⟨5,86,693,3400,3852432166,4,1⟩],
  [⟨5,86,759,3400,4365815450,4,1⟩],
  [⟨5,86,825,3400,4915945244,4,1⟩],
  [⟨6,86,891,3400,5502999886,4,1⟩],
  [⟨6,86,957,3400,6127053868,5,1⟩],
  [⟨6,86,1023,3400,6788102265,5,1⟩],
  [⟨7,86,1089,3400,7486078960,5,1⟩],
  [⟨7,86,1155,3400,8220870244,5,1⟩],
  [⟨7,86,1221,3400,8992324979,5,1⟩],
  [⟨8,86,1287,3400,9800262222,6,6⟩],
  [⟨8,86,1353,3400,10644476962,6,6⟩],
  [⟨8,86,1419,3400,11524744470,6,6⟩],
  [⟨9,86,1485,3400,12440823597,6,6⟩],
  [⟨9,86,1551,3400,13392459297,7,6⟩],
  [⟨9,86,1617,3400,14379384559,7,6⟩],
  [⟨10,86,1683,3400,15401321902,7,6⟩],
  [⟨10,86,1749,3400,16457984522,8,6⟩],
  [⟨10,86,1815,3400,19356556100,7,1⟩],
  [⟨11,86,1881,3400,20584836694,7,1⟩],
  [⟨11,86,1947,3400,21849942737,8,1⟩],
  [⟨11,86,2013,3400,23151534953,8,1⟩],
  [⟨12,86,2079,3400,24489266201,9,1⟩],
  [⟨12,86,2145,3400,25862781864,9,1⟩],
  [⟨12,86,2211,3400,27271720168,10,6⟩]]
def thirdBand1 : List (List Window) := [
  [⟨1,43,0,0,0,0,0⟩],
  [⟨2,43,0,0,0,0,0⟩],
  [⟨2,43,0,0,0,0,0⟩],
  [⟨2,43,0,0,0,0,0⟩],
  [⟨3,43,0,0,0,0,0⟩],
  [⟨3,43,0,0,0,0,0⟩],
  [⟨3,43,0,0,0,0,0⟩],
  [⟨4,43,0,0,0,0,0⟩],
  [⟨4,43,0,0,0,0,0⟩],
  [⟨4,43,0,0,0,0,0⟩],
  [⟨5,43,693,1680,1781128996,1,1⟩],
  [⟨5,43,759,1680,1982158297,1,1⟩],
  [⟨5,43,825,1680,2194183494,1,1⟩],
  [⟨6,43,891,1680,2417300494,1,1⟩],
  [⟨6,43,957,1680,2651545686,1,1⟩],
  [⟨6,43,1023,1680,2896904493,1,1⟩]]
theorem scan_thirdBand : scans thirdBand thirdBand0 thirdBand1 = true := by decide +kernel

def upperFourth0 : List (List Window) := [
  [⟨1,31,33,1200,174832852,4,1⟩,⟨32,88,1240,3480,447429671,1,1⟩],
  [⟨2,88,99,3480,759343833,4,1⟩],
  [⟨2,88,165,3480,999933481,1,1⟩],
  [⟨2,88,231,3480,1261516627,1,1⟩],
  [⟨3,88,297,3480,1548456750,1,1⟩],
  [⟨3,88,363,3480,1864199802,1,1⟩],
  [⟨3,88,429,3480,2211410263,4,1⟩],
  [⟨4,88,495,3480,2592102814,4,1⟩],
  [⟨4,88,561,3480,3007768280,4,1⟩],
  [⟨4,88,627,3480,3459485638,4,1⟩],
  [⟨5,88,693,3480,3948015743,4,1⟩],
  [⟨5,88,759,3480,4473876388,4,1⟩],
  [⟨5,88,825,3480,5037400666,4,1⟩],
  [⟨6,88,891,3480,5638781473,4,1⟩],
  [⟨6,88,957,3480,6278105036,5,1⟩],
  [⟨6,88,1023,3480,6955376015,5,1⟩],
  [⟨7,88,1089,3480,7670536245,5,1⟩],
  [⟨7,88,1155,3480,8423478721,5,1⟩],
  [⟨7,88,1221,3480,9214058074,5,1⟩],
  [⟨8,88,1287,3480,10042098420,6,1⟩],
  [⟨8,88,1353,3480,10907399286,6,1⟩],
  [⟨8,88,1419,3480,11809740086,6,1⟩],
  [⟨9,88,1485,3480,12748883535,6,1⟩],
  [⟨9,88,1551,3480,13724578253,7,1⟩],
  [⟨9,88,1617,3480,14736560768,7,1⟩],
  [⟨10,88,1683,3480,15784557056,7,1⟩],
  [⟨10,88,1749,3480,16868283737,8,5⟩],
  [⟨10,88,1815,3480,19840302864,7,1⟩],
  [⟨11,88,1881,3480,21100311023,7,1⟩],
  [⟨11,88,1947,3480,22398249825,8,1⟩],
  [⟨11,21,2275,2275,6793216050,24,9⟩,⟨22,84,2053,3360,14926132033,28,9⟩,⟨85,88,3360,3480,13153640899,9,10⟩],
  [⟨12,36,2431,2431,8624082982,31,8⟩,⟨37,88,2079,3480,16643087468,16,10⟩],
  [⟨12,31,2694,2694,9095227495,21,9⟩,⟨32,88,2145,3480,17605289438,35,11⟩]]
def upperFourth1 : List (List Window) := [
  [⟨1,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨2,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨3,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨4,44,0,0,0,0,0⟩],
  [⟨5,44,693,1720,1826355090,1,1⟩],
  [⟨5,44,759,1720,2032455206,1,1⟩],
  [⟨5,44,825,1720,2249857617,1,1⟩],
  [⟨6,44,891,1720,2478669559,1,1⟩],
  [⟨6,44,957,1720,2718937537,1,1⟩]]
theorem scan_upperFourth : scans upperFourth upperFourth0 upperFourth1 = true := by decide +kernel

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner
  · exact verify_trial projection_checked hw scan_sixth
  · exact verify_trial projection_checked hw scan_medium
  · exact verify_trial projection_checked hw scan_fifth
  · exact verify_trial projection_checked hw scan_thirdBand
  · exact verify_trial projection_checked hw scan_upperFourth

end FS16Scalar7109.Tests
end
end
