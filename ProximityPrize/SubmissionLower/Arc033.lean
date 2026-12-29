import ProximityPrize.SubmissionLower.Arc032
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section Arc033
set_option autoImplicit false
/- AsterSurpluses71 -/
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources : Contact.TwoSurpluses := by
  constructor
  · exact @Contact.BriefTrim.rank178382
  rewrite [reserve_cost,
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide)]
  decide +kernel

end Aster71.Biv
end
end
end Arc033

section Arc034
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨1983,0,0,0,List.replicate 109 256⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home : List (List Window) := List.replicate 109 []
def far : List (List Window) := [
  [⟨1,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨2,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨3,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨4,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨5,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨6,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨7,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨8,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨9,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨10,128,0,0,0,0,0⟩],
  [⟨11,128,0,0,0,0,0⟩],
  [⟨11,128,0,0,0,0,0⟩],
  [⟨11,126,0,0,0,0,0⟩,⟨127,128,5040,5080,32601329267,1,1⟩],
  [⟨12,119,0,0,0,0,0⟩,⟨120,128,4760,5080,33965297317,1,1⟩],
  [⟨12,114,0,0,0,0,0⟩,⟨115,128,4560,5080,35356427769,1,1⟩],
  [⟨12,108,0,0,0,0,0⟩,⟨109,128,4320,5080,36774903910,1,1⟩],
  [⟨13,104,0,0,0,0,0⟩,⟨105,128,4160,5080,38220885395,1,1⟩],
  [⟨13,99,0,0,0,0,0⟩,⟨100,128,3960,5080,39694509495,1,1⟩],
  [⟨13,95,0,0,0,0,0⟩,⟨96,128,3800,5080,41195892275,1,1⟩],
  [⟨14,92,0,0,0,0,0⟩,⟨93,128,3680,5080,42725129732,1,1⟩],
  [⟨14,89,0,0,0,0,0⟩,⟨90,128,3560,5080,44282298865,1,1⟩],
  [⟨14,86,0,0,0,0,0⟩,⟨87,128,3440,5080,47077329342,1,1⟩],
  [⟨15,83,0,0,0,0,0⟩,⟨84,128,3320,5080,50229973560,1,1⟩],
  [⟨15,80,0,0,0,0,0⟩,⟨81,128,3200,5080,53581152424,1,1⟩],
  [⟨15,78,0,0,0,0,0⟩,⟨79,128,3120,5080,56779772870,1,1⟩],
  [⟨16,76,0,0,0,0,0⟩,⟨77,128,3040,5080,60139624801,1,1⟩],
  [⟨16,74,0,0,0,0,0⟩,⟨75,128,2960,5080,63669840660,1,1⟩],
  [⟨16,68,0,0,0,0,0⟩,⟨69,128,3003,5080,65985987588,1,1⟩],
  [⟨17,63,0,0,0,0,0⟩,⟨64,128,3069,5080,68086300726,1,1⟩],
  [⟨17,59,3135,3135,45286451807,1,1⟩,⟨60,128,3135,5080,70219533090,1,1⟩],
  [⟨17,57,3201,3201,46602433002,1,1⟩,⟨58,128,3201,5080,72385607786,1,1⟩],
  [⟨18,60,3267,3267,48855770625,1,1⟩,⟨61,128,3267,5080,74584435565,1,1⟩],
  [⟨18,57,3333,3333,50042774830,1,1⟩,⟨58,128,3333,5080,76815915442,1,1⟩],
  [⟨18,54,3399,3399,51228264495,1,1⟩,⟨55,128,3399,5080,79079935265,1,1⟩],
  [⟨19,55,3465,3465,53241182308,1,1⟩,⟨56,128,3465,5080,81376372248,1,1⟩]]
theorem coverage : scans focusOnly home far = true := by decide +kernel
theorem valid : focusOnly.Checked := by
  have h := coverage
  let W := focusOnly
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassfocusOnly

def broad : Trial := ⟨2373,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩

end Aster71.Tests
end
end Arc034

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors
namespace Trial
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

structure Scoped (W : Trial) (v : ℕ) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 111 → u≤v →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 256 → 2*u+W.t ≤ 111 → 2*u≤v →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

namespace Scoped
variable {V : ℕ}
theorem positive (h : Scoped W V) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem full (h : Scoped W V) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 256) (hw : u+W.t ≤ 111) (hx : W.price u ≤ T.card) (hv : u≤V) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw hv
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

theorem descent (h : W.Scoped V) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 256) (hw : u+W.t ≤ 111) (hx : W.price u ≤ T.card) (hv : u≤V) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Scoped V) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 256) (hw : u+W.t ≤ 111)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) (hv : u≤V) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx hv
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx hv
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Scoped
end Trial
end Aster71.Layers
end
end

section TrimTrial
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def limitA (W : Trial) (a : ℕ) := if a=0 then 256-W.r else a
def limitU (W : Trial) (v : ℕ) := if v=0 then 111-W.t else v
def flood (W : Trial) : Trial := ⟨W.c,W.r,W.t,W.z,List.replicate 109 256⟩

def smallProjection (W : Trial) (v : ℕ) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (limitU W v)

theorem small_sound (h : smallProjection W v = true)
    (hu : 0 < u) (hv : u≤limitU W v) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < limitU W v by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

structure Trimmed (W : Trial) (a v : ℕ) : Prop where
  globalCheck : (flood W).Scoped (limitU W v)
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

theorem Trimmed.checked (h : Trimmed W 0 0) : W.Checked := by
  refine ⟨h.globalCheck.rate,fun u hu hv => h.globalCheck.project u hu hv (by simp [limitU];omega),?_,fun b u hu he hb ht => h.globalCheck.foreign b u hu he hb ht (by simp [limitU];omega)⟩
  rintro b u ⟨hu,hb,hr,ht⟩ hl
  exact h.charge b u hu hb (by simp [limitA];omega) (by simp [limitU];omega) hl

def scanHere (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => coverI W false i (limitA W a) (lowerI W false i) L &&
    scanHere W a v (i+1) M

theorem scanHere.sound {M : List (List Window)} (h : scanHere W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [scanHere,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [scanHere,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def scanCap (v : ℕ) (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < weightI foreign i)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanCap v W foreign (i+1) M

theorem scanCap_ok {foreign : Bool} {L : List (List Window)} (h : scanCap v W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u ≤ limitU W v)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanCap,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanCap,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def trimTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && smallProjection W v && scanHere W a v 3 M && scanCap v W true 3 N

theorem trimTest.sound {M N : List (List Window)} (h : trimTest W a v M N = true) :
    Trimmed W a v := by
  simp only [trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu _ hv => small_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤256 at hb
    change u+W.t≤111 at ht
    have hh : u-3 < 109 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤256 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

end Aster71.Tests
end
end TrimTrial
