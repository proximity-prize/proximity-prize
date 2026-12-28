import ProximityPrize.SubmissionLower.Arc032
import ProximityPrize.SubmissionLower.ScalarGrid

set_option linter.all false
set_option Elab.async false

section UnitArc033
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
  rewrite [reserve_cost,linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),
    linear_fast (by decide) (by decide),linear_fast (by decide) (by decide)]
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
def focusOnly : Trial := ⟨2360,0,0,0,List.replicate 104 247⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home : List (List Window) := List.replicate 104 []
def far : List (List Window) := [
  [⟨1,123,0,0,0,0,0⟩],
  [⟨2,123,0,0,0,0,0⟩],
  [⟨2,123,0,0,0,0,0⟩],
  [⟨2,123,0,0,0,0,0⟩],
  [⟨3,123,0,0,0,0,0⟩],
  [⟨3,123,0,0,0,0,0⟩],
  [⟨3,123,0,0,0,0,0⟩],
  [⟨4,123,0,0,0,0,0⟩],
  [⟨4,123,0,0,0,0,0⟩],
  [⟨4,123,0,0,0,0,0⟩],
  [⟨5,123,0,0,0,0,0⟩],
  [⟨5,123,0,0,0,0,0⟩],
  [⟨5,123,0,0,0,0,0⟩],
  [⟨6,123,0,0,0,0,0⟩],
  [⟨6,123,0,0,0,0,0⟩],
  [⟨6,123,0,0,0,0,0⟩],
  [⟨7,123,0,0,0,0,0⟩],
  [⟨7,123,0,0,0,0,0⟩],
  [⟨7,123,0,0,0,0,0⟩],
  [⟨8,123,0,0,0,0,0⟩],
  [⟨8,123,0,0,0,0,0⟩],
  [⟨8,123,0,0,0,0,0⟩],
  [⟨9,123,0,0,0,0,0⟩],
  [⟨9,123,0,0,0,0,0⟩],
  [⟨9,123,0,0,0,0,0⟩],
  [⟨10,123,0,0,0,0,0⟩],
  [⟨10,123,0,0,0,0,0⟩],
  [⟨10,123,0,0,0,0,0⟩],
  [⟨11,123,0,0,0,0,0⟩],
  [⟨11,123,0,0,0,0,0⟩],
  [⟨11,123,0,0,0,0,0⟩],
  [⟨12,123,0,0,0,0,0⟩],
  [⟨12,123,0,0,0,0,0⟩],
  [⟨12,123,0,0,0,0,0⟩],
  [⟨13,123,4880,4880,39337235564,1,1⟩],
  [⟨13,123,4880,4880,40798656502,1,1⟩],
  [⟨13,123,4880,4880,42285419173,1,1⟩],
  [⟨14,123,4880,4880,43797639118,1,1⟩],
  [⟨14,123,4880,4880,45335413426,1,1⟩],
  [⟨14,123,4880,4880,46898821586,1,1⟩],
  [⟨15,123,4880,4880,48487926303,1,1⟩],
  [⟨15,123,4880,4880,50102774276,1,1⟩],
  [⟨15,123,4880,4880,51743396945,1,1⟩],
  [⟨16,123,4880,4880,53409811198,1,1⟩],
  [⟨16,123,4880,4880,55102020045,1,1⟩],
  [⟨16,123,4880,4880,56820013265,1,1⟩],
  [⟨17,123,4880,4880,58563768005,1,1⟩],
  [⟨17,123,4880,4880,60333249365,1,1⟩],
  [⟨17,123,4880,4880,62128410936,1,1⟩],
  [⟨18,123,4880,4880,63949195321,1,1⟩],
  [⟨18,123,4880,4880,65795534616,1,1⟩]]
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

def broad : Trial := ⟨2360,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩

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
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 106 → u≤v →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 247 → 2*u+W.t ≤ 106 → 2*u≤v →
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
    (hb : b+W.r ≤ 247) (hw : u+W.t ≤ 106) (hx : W.price u ≤ T.card) (hv : u≤V) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw hv
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

theorem descent (h : W.Scoped V) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 247) (hw : u+W.t ≤ 106) (hx : W.price u ≤ T.card) (hv : u≤V) :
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
    (hu : 0 < u) (hb : b+W.r ≤ 247) (hw : u+W.t ≤ 106)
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

def limitA (W : Trial) (a : ℕ) := if a=0 then 247-W.r else a
def limitU (W : Trial) (v : ℕ) := if v=0 then 106-W.t else v
def flood (W : Trial) : Trial := ⟨W.c,W.r,W.t,W.z,List.replicate 104 247⟩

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
    change b+W.r≤247 at hb
    change u+W.t≤106 at ht
    have hh : u-3 < 104 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht hv
    exact scanCap_ok hf hu hu hv (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤247 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

end Aster71.Tests
end
end TrimTrial
end UnitArc033

section UnitArc035
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
structure First (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible broad H.totalDegree (index H)
  choice : Favored f y R H

end Aster71.Raw
end
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

structure Source (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  fits : accepts (grid ρ) (word ρ fam) 183 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end Aster71.Contact
end
end

/- AsterSectionCharge71 -/
section
/-! Combining the regular and exceptional points in a single proper section. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

theorem regular_section (h : Rich fam jets R H n) (g : Setup fam jets)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hH
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.frame_mul hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩ := mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end Aster71.Contact
end
end

/- AsterTallStrip71 -/
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433]

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178344) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178344 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178344 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178344 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩ := precision_exists hH (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩

end Aster71.Contact
end
end

/- AsterQuotientObstruction71 -/
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178344 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H)
    (hd : d ≤ 132078) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (247+H.totalDegree) (106+Raw.index H) := by
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

end Aster71.Contact
end
end

/- AsterGridRoute71 -/
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

open Aster71.Bevel Aster71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

def Tight (d b u n a w m : ℕ) :=
  d ≤ 132080 ∧ a+b ≤ 7652 ∧
  m*178344+(132080-d)*a+32637500+(a+b+(w+u))*102332 < 2130706433 ∧
  7685000000*mv b u (originRate b u) (a+b) (w+u) < 720*n
instance : Decidable (Tight d b u n a w m) := by unfold Tight;infer_instance

theorem tight_section (h : Rich fam jets R H n)
    (g : Concrete k fam jets) (hr : Seed fam jets R)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0)
    (hh : altitude d F < m*178344)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  obtain ⟨hd,hdeg,hg,hnn⟩ := hc
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨((flat.mem_frame.mp hH).1.pd 3).mono (Nat.sub_le ..),
      ((flat.mem_frame.mp hH).2.pd 3).mono (Nat.sub_le ..)⟩
  let G := F * pderiv 3 H
  have hmap : toE G = toE F * pderiv 3 (toE H) := by rw [pderiv_map];exact map_mul _ _ _
  have hcap : toE G ∈ flat.frame E (a+H.totalDegree) (w+Raw.index H) := by
    rw [hmap];exact flat.frame_mul hf hp
  have hout : toE G ∉ Ideal.span {toE H} := by
    rw [hmap]
    intro he
    rcases h.full.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp he) with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  have heval : ∀ z ∈ hits fam jets H,eval (jets z) (toE G)=0 := by
    intro z hz'
    obtain ⟨hl,he⟩ := mem_filter.mp hz'
    rw [hmap,map_mul,mul_eq_zero,pderiv_map]
    exact or_iff_not_imp_right.mpr fun ht =>
      read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
  have hs : ShortEq k (toE G) := by
    refine ⟨G,_,_,⟨?_,?_⟩,hg,rfl⟩
    · have hG : G ≠ 0 := by
        intro he
        exact hout (by rw [he,map_zero];exact zero_mem _)
      have hh' : altitude 132080 F ≤ m*178344+(132080-d)*a := by
        apply altitude_iff.mpr
        intro i hi
        have h₀ : i.degree ≤ a := (le_totalDegree hi).trans (full_box.mp hb).1
        have h₁ := (ceiling d F i hi).trans hh.le
        have h₂ := Nat.mul_le_mul_left (132080-d) h₀
        rw [show 132080 = d + (132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
        exact Nat.add_le_add h₁ h₂
      have hh'' : Sheet Fin.val (H.totalDegree+Raw.index H) 32637500 H := by
        constructor
        · intro i hi
          have h₀ := (le_totalDegree hi).trans (h.toAtom.degree hr)
          have h₁ := (ceiling 132078 H i hi).trans (h.toAtom.short_height hr).le
          omega
        · intro i hi
          exact Nat.add_le_add (le_totalDegree hi) (le_weightedTotalDegree Fin.val hi)
      apply altitude_iff.mp
      rw [show G = F * pderiv 3 H from rfl,altitude_mul (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
      exact Nat.add_le_add hh' (altitude_iff.mpr (Layers.sheet_partial hh'').1)
    intro i hi
    have H₀ := hcap
    rw [flat_mem,base_degree,base_index] at H₀
    exact Nat.add_le_add ((le_totalDegree hi).trans H₀.1)
      ((le_weightedTotalDegree Fin.val hi).trans H₀.2)
  obtain ⟨B,l,hB⟩ := origin_gauge h.full.low h.full.small
  have hband := hB.band h.full.toTypeCap h.full.active
  have hj := g.jets_at h.full.inside
  have hrate := hband.solid g.rates g.properties hj (h.toAtom.box hr) (by decide)
    ⟨_,hout,(flat_mem.mp hcap).1.trans hdeg,hs,heval⟩
  have scene := hband.scene g.rates (by decide) hj (w₀:=fun _ => 1)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact h.full.vanishes z hz))
    (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
  rw [←cap_eq hB.toStandard] at hcap
  have hh₁ := (h.full.model hB.toRoom).portion_bound scene hout hcap
  rw [filter_true_of_mem heval] at hh₁
  have he : (7685000000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
      (a+H.totalDegree) (w+Raw.index H):ℚ) < 720*n := by exact_mod_cast hnn
  rw [mv_eq (show 33*vRate (Raw.index H) ≤ originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
  have heq := renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7685000000
  have hn₁ := Nat.cast_lt (α:=ℚ) |>.mpr h.large
  linarith only [hh₁,he,heq,hn₁]

theorem tight_cost (h : Rich fam jets R H n) (hr : Seed fam jets R)
    (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply tight_section h table hr hb hn _ (hh.trans_le (Nat.sub_le ..)) hc
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh


def SlopeSupply (d b u n r L : ℕ) :=
  ∃ a w y m e δ, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (limitAt d L m e) L δ ∧ Below b u (a+b) (w+u) n

structure GridCertificate (d b u n : ℕ) : Prop where
  tall : Below b u (247+b) (106+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178344 →
    ∀ r : ℕ,b ≤ r → r ≤ b+u →
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n) ∨
      SlopeSupply d b u n r L ∨
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Tight d b u n a w m)

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132078) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

end Aster71.Contact
end
end
end UnitArc035

section UnitTrialChoice
set_option autoImplicit false
section
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests




def priority (b u : ℕ) := 211*u+b

def ShortPick (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  (∀ G,Atom R G → (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G)) → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)) ∧
  (∀ G,Atom R G → G.totalDegree = H.totalDegree → index G = index H →
    (hits f y G).card ≤ (hits f y H).card)

end Aster71.Raw
end
end
end UnitTrialChoice

section UnitFirm5List0
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm5x2f11800 : Trial := ⟨3089,2,5,6,[37, 34, 31, 27, 22, 15, 8]⟩
namespace Passfirm5x2f11800
def home : List (List Window) := [
  [⟨38,85,1480,3360,1465597888,4,1⟩,⟨86,177,3400,7040,3805622120,1,1⟩],
  [⟨35,136,1360,5400,2598867739,4,1⟩,⟨137,177,5440,7040,5321529729,1,1⟩],
  [⟨32,140,1240,5560,3391802390,4,1⟩,⟨141,177,5600,7040,6839150028,1,1⟩],
  [⟨28,106,1080,4200,3606498697,4,1⟩,⟨107,177,4240,7040,8364432672,1,1⟩],
  [⟨23,88,880,3480,3886457561,4,1⟩,⟨89,177,3520,7040,9901177115,1,1⟩],
  [⟨16,35,600,1360,2823674641,4,1⟩,⟨36,177,1400,7040,11452424203,1,1⟩],
  [⟨9,29,429,1120,3443813270,4,1⟩,⟨30,177,1160,7040,13020863596,1,1⟩],
  [⟨4,56,495,2200,5369454339,4,1⟩,⟨57,177,2240,7040,14608981665,1,1⟩],
  [⟨4,142,561,5640,17057059367,4,1⟩,⟨143,177,5680,7040,16219122862,1,1⟩],
  [⟨4,177,627,7040,21049395989,4,1⟩],
  [⟨5,177,693,7040,23007461873,4,1⟩],
  [⟨5,177,759,7040,24999032811,4,1⟩],
  [⟨5,177,825,7040,29455978050,4,1⟩],
  [⟨6,177,891,7040,31690015936,4,1⟩],
  [⟨6,177,957,7040,33964539243,4,1⟩],
  [⟨6,177,1023,7040,36281582080,4,1⟩],
  [⟨7,177,1089,7040,38643081344,4,1⟩],
  [⟨7,177,1155,7040,41050878011,4,1⟩],
  [⟨7,177,1221,7040,43506718623,4,1⟩],
  [⟨8,177,1287,7040,46012256999,4,1⟩],
  [⟨8,177,1353,7040,48569056182,4,1⟩],
  [⟨8,177,1419,7040,51178590593,4,1⟩],
  [⟨9,177,1485,7040,53842248399,4,1⟩],
  [⟨9,177,1551,7040,56561334032,4,1⟩],
  [⟨9,177,1617,7040,59337070853,4,1⟩],
  [⟨10,177,1683,7040,62170603930,4,1⟩],
  [⟨10,177,1749,7040,65063002880,4,1⟩],
  [⟨10,177,1815,7040,73193109406,4,1⟩],
  [⟨11,177,1881,7040,76391675332,4,1⟩],
  [⟨11,177,1947,7040,79653169841,4,1⟩],
  [⟨11,177,2013,7040,82978452618,4,1⟩],
  [⟨12,177,2079,7040,86368321425,4,1⟩],
  [⟨12,177,2145,7040,89823514769,4,1⟩],
  [⟨12,177,2211,7040,93344714515,4,1⟩],
  [⟨13,177,2277,7040,96932548454,4,1⟩],
  [⟨13,177,2343,7040,100587592806,4,1⟩],
  [⟨13,177,2409,7040,104310374653,4,1⟩],
  [⟨14,177,2475,7040,108101374297,4,1⟩],
  [⟨14,177,2541,7040,111961027541,4,1⟩],
  [⟨14,177,2607,7040,115889727879,4,1⟩],
  [⟨15,177,2673,7040,119887828610,4,1⟩],
  [⟨15,177,2739,7040,123955644853,4,1⟩],
  [⟨15,177,2805,7040,128093455487,4,1⟩],
  [⟨16,177,2871,7040,132301504991,4,1⟩],
  [⟨16,177,2937,7040,136580005212,4,1⟩],
  [⟨16,177,3003,7040,140929137032,4,1⟩],
  [⟨17,177,3069,7040,145349051967,4,1⟩],
  [⟨17,177,3135,7040,149839873672,4,1⟩],
  [⟨17,177,3201,7040,159587443017,4,1⟩],
  [⟨18,177,3267,7040,164342122935,4,1⟩],
  [⟨18,177,3333,7040,169169103501,4,1⟩],
  [⟨18,177,3399,7040,174068425481,4,1⟩],
  [⟨19,177,3465,7040,179040107343,5,1⟩],
  [⟨19,177,3531,7040,184084146369,5,1⟩],
  [⟨19,177,3597,7040,189200519686,5,1⟩],
  [⟨20,177,3663,7040,194389185259,5,1⟩],
  [⟨20,177,3729,7040,199650082811,5,1⟩],
  [⟨20,177,3795,7040,204983134704,5,1⟩],
  [⟨21,177,3861,7040,210388246761,5,1⟩],
  [⟨21,177,3927,7040,215865309046,5,1⟩],
  [⟨21,177,3993,7040,221414196598,5,1⟩],
  [⟨22,177,4059,7040,227034770118,5,1⟩],
  [⟨22,177,4125,7040,232726876621,5,1⟩],
  [⟨22,177,4191,7040,238490350050,5,1⟩],
  [⟨23,177,4257,7040,244325011845,5,1⟩],
  [⟨23,177,4323,7040,250230671493,5,1⟩],
  [⟨23,177,4389,7040,256207127030,5,1⟩],
  [⟨24,177,4455,7040,262254165524,5,1⟩],
  [⟨24,177,4521,7040,268371563524,6,1⟩],
  [⟨24,177,4587,7040,274559087483,6,1⟩],
  [⟨25,177,4653,7040,280816494158,6,1⟩],
  [⟨25,177,4719,7040,287143530979,6,1⟩]]
def far : List (List Window) := [
  [⟨1,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨15,122,2673,4840,61853766337,4,1⟩],
  [⟨15,122,2739,4840,63822434977,4,1⟩],
  [⟨15,122,2805,4840,65819648135,4,1⟩],
  [⟨16,122,2871,4840,67845467593,4,1⟩],
  [⟨16,122,2937,4840,69899938615,4,1⟩],
  [⟨16,122,3003,4840,71983090584,4,1⟩],
  [⟨17,122,3069,4840,74094937621,1,1⟩],
  [⟨17,122,3135,4840,76235479167,1,1⟩]]
theorem valid : Trimmed firm5x2f11800 177 74 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x2f11800

def firm5x3f11800 : Trial := ⟨3089,3,5,6,[36, 33, 30, 26, 21, 14, 7]⟩
namespace Passfirm5x3f11800
def home : List (List Window) := [
  [⟨37,86,1440,3400,1474280847,4,1⟩,⟨87,177,3440,7040,3805622120,1,1⟩],
  [⟨34,140,1320,5560,2637091862,4,1⟩,⟨141,177,5600,7040,5321529729,1,1⟩],
  [⟨31,146,1200,5800,3464470076,5,1⟩,⟨147,177,5840,7040,6839150028,1,1⟩],
  [⟨27,111,1040,4400,3691599748,4,1⟩,⟨112,177,4440,7040,8364432672,1,1⟩],
  [⟨22,93,840,3680,3996828713,5,1⟩,⟨94,177,3720,7040,9901177115,1,1⟩],
  [⟨15,37,560,1440,2903426617,4,1⟩,⟨38,177,1480,7040,11452424203,1,1⟩],
  [⟨8,30,429,1160,3502483054,4,1⟩,⟨31,177,1200,7040,13020863596,1,1⟩],
  [⟨4,70,495,2760,6013681260,4,1⟩,⟨71,177,2800,7040,14608981665,1,1⟩],
  [⟨4,156,561,6200,17907377479,4,1⟩,⟨157,177,6240,7040,16219122862,1,1⟩],
  [⟨4,177,627,7040,21049395989,4,1⟩],
  [⟨5,177,693,7040,23007461873,4,1⟩],
  [⟨5,177,759,7040,24999032811,4,1⟩],
  [⟨5,177,825,7040,29455978050,4,1⟩],
  [⟨6,177,891,7040,31690015936,4,1⟩],
  [⟨6,177,957,7040,33964539243,4,1⟩],
  [⟨6,177,1023,7040,36281582080,4,1⟩],
  [⟨7,177,1089,7040,38643081344,4,1⟩],
  [⟨7,177,1155,7040,41050878011,4,1⟩],
  [⟨7,177,1221,7040,43506718623,4,1⟩],
  [⟨8,177,1287,7040,46012256999,4,1⟩],
  [⟨8,177,1353,7040,48569056182,4,1⟩],
  [⟨8,177,1419,7040,51178590593,4,1⟩],
  [⟨9,177,1485,7040,53842248399,4,1⟩],
  [⟨9,177,1551,7040,56561334032,4,1⟩],
  [⟨9,177,1617,7040,59337070853,4,1⟩],
  [⟨10,177,1683,7040,62170603930,4,1⟩],
  [⟨10,177,1749,7040,65063002880,4,1⟩],
  [⟨10,177,1815,7040,73193109406,4,1⟩],
  [⟨11,177,1881,7040,76391675332,4,1⟩],
  [⟨11,177,1947,7040,79653169841,4,1⟩],
  [⟨11,177,2013,7040,82978452618,4,1⟩],
  [⟨12,177,2079,7040,86368321425,4,1⟩],
  [⟨12,177,2145,7040,89823514769,4,1⟩],
  [⟨12,177,2211,7040,93344714515,4,1⟩],
  [⟨13,177,2277,7040,96932548454,4,1⟩],
  [⟨13,177,2343,7040,100587592806,4,1⟩],
  [⟨13,177,2409,7040,104310374653,4,1⟩],
  [⟨14,177,2475,7040,108101374297,4,1⟩],
  [⟨14,177,2541,7040,111961027541,4,1⟩],
  [⟨14,177,2607,7040,115889727879,4,1⟩],
  [⟨15,177,2673,7040,119887828610,4,1⟩],
  [⟨15,177,2739,7040,123955644853,4,1⟩],
  [⟨15,177,2805,7040,128093455487,4,1⟩],
  [⟨16,177,2871,7040,132301504991,4,1⟩],
  [⟨16,177,2937,7040,136580005212,4,1⟩],
  [⟨16,177,3003,7040,140929137032,4,1⟩],
  [⟨17,177,3069,7040,145349051967,4,1⟩],
  [⟨17,177,3135,7040,149839873672,4,1⟩],
  [⟨17,177,3201,7040,159587443017,4,1⟩],
  [⟨18,177,3267,7040,164342122935,4,1⟩],
  [⟨18,177,3333,7040,169169103501,4,1⟩],
  [⟨18,177,3399,7040,174068425481,4,1⟩],
  [⟨19,177,3465,7040,179040107343,4,1⟩],
  [⟨19,177,3531,7040,184084146369,5,1⟩],
  [⟨19,177,3597,7040,189200519686,5,1⟩],
  [⟨20,177,3663,7040,194389185259,5,1⟩],
  [⟨20,177,3729,7040,199650082811,5,1⟩],
  [⟨20,177,3795,7040,204983134704,5,1⟩],
  [⟨21,177,3861,7040,210388246761,5,1⟩],
  [⟨21,177,3927,7040,215865309046,5,1⟩],
  [⟨21,177,3993,7040,221414196598,5,1⟩],
  [⟨22,177,4059,7040,227034770118,5,1⟩],
  [⟨22,177,4125,7040,232726876621,5,1⟩],
  [⟨22,177,4191,7040,238490350050,5,1⟩],
  [⟨23,177,4257,7040,244325011845,5,1⟩],
  [⟨23,177,4323,7040,250230671493,5,1⟩],
  [⟨23,177,4389,7040,256207127030,5,1⟩],
  [⟨24,177,4455,7040,262254165524,5,1⟩],
  [⟨24,177,4521,7040,268371563524,5,1⟩],
  [⟨24,177,4587,7040,274559087483,6,1⟩],
  [⟨25,177,4653,7040,280816494158,1,1⟩],
  [⟨25,177,4719,7040,287143530979,6,1⟩]]
def far : List (List Window) := [
  [⟨1,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨14,122,0,0,0,0,0⟩],
  [⟨15,122,2673,4840,61853766337,4,1⟩],
  [⟨15,122,2739,4840,63822434977,4,1⟩],
  [⟨15,122,2805,4840,65819648135,4,1⟩],
  [⟨16,122,2871,4840,67845467593,4,1⟩],
  [⟨16,122,2937,4840,69899938615,4,1⟩],
  [⟨16,122,3003,4840,71983090584,4,1⟩],
  [⟨17,122,3069,4840,74094937621,1,1⟩],
  [⟨17,122,3135,4840,76235479167,1,1⟩]]
theorem valid : Trimmed firm5x3f11800 177 74 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x3f11800

def firm5x4f11800 : Trial := ⟨2930,4,5,6,[35, 32, 29, 25, 19, 13, 6]⟩
namespace Passfirm5x4f11800
def home : List (List Window) := [
  [⟨36,85,1400,3360,1427397150,4,1⟩,⟨86,186,3400,7400,3799977742,1,1⟩],
  [⟨33,138,1280,5480,2550009905,4,1⟩,⟨139,186,5520,7400,5313985097,1,1⟩],
  [⟨30,143,1160,5680,3339630594,4,1⟩,⟨144,186,5720,7400,6830373207,1,1⟩],
  [⟨26,110,1000,4360,3579927379,4,1⟩,⟨111,186,4400,7400,8355352493,1,1⟩],
  [⟨20,20,760,760,1796187278,5,5⟩,⟨21,91,800,3600,3851344241,4,1⟩,⟨92,186,3640,7400,9892980929,1,1⟩],
  [⟨14,36,520,1400,2789679642,5,1⟩,⟨37,186,1440,7400,11446551292,1,1⟩],
  [⟨7,28,429,1080,3296552989,4,1⟩,⟨29,186,1120,7400,13018996510,1,1⟩],
  [⟨4,81,495,3200,6315208354,4,1⟩,⟨82,186,3240,7400,14613036194,1,1⟩],
  [⟨4,167,561,6640,18089282277,4,1⟩,⟨168,186,6680,7400,16231237008,1,1⟩],
  [⟨4,186,627,7400,21075949775,4,1⟩],
  [⟨5,186,693,7400,23049289170,4,1⟩],
  [⟨5,186,759,7400,25059354601,4,1⟩],
  [⟨5,186,825,7400,29534366180,4,1⟩],
  [⟨6,186,891,7400,31793787253,4,1⟩],
  [⟨6,186,957,7400,34097530272,4,1⟩],
  [⟨6,186,1023,7400,36447797197,4,1⟩],
  [⟨7,186,1089,7400,38846678827,4,1⟩],
  [⟨7,186,1155,7400,41296156512,4,1⟩],
  [⟨7,186,1221,7400,43798104136,4,1⟩],
  [⟨8,186,1287,7400,46354290407,4,1⟩],
  [⟨8,186,1353,7400,48966381421,4,1⟩],
  [⟨8,186,1419,7400,51635943495,4,1⟩],
  [⟨9,186,1485,7400,54364446207,4,1⟩],
  [⟨9,186,1551,7400,57153265630,4,1⟩],
  [⟨9,186,1617,7400,60003687700,4,1⟩],
  [⟨10,186,1683,7400,62916911682,4,1⟩],
  [⟨10,186,1749,7400,65894053708,4,1⟩],
  [⟨10,186,1815,7400,74115972535,4,1⟩],
  [⟨11,186,1881,7400,77410939042,4,1⟩],
  [⟨11,186,1947,7400,80774163986,4,1⟩],
  [⟨11,186,2013,7400,84206536055,4,1⟩],
  [⟨12,186,2079,7400,87708876921,4,1⟩],
  [⟨12,186,2145,7400,91281944394,4,1⟩],
  [⟨12,186,2211,7400,94926435519,4,1⟩],
  [⟨13,186,2277,7400,98642989583,4,1⟩],
  [⟨13,186,2343,7400,102432191028,4,1⟩],
  [⟨13,186,2409,7400,106294572267,4,1⟩],
  [⟨14,186,2475,7400,110230616395,4,1⟩],
  [⟨14,186,2541,7400,114240759788,4,1⟩],
  [⟨14,186,2607,7400,118325394595,4,1⟩],
  [⟨15,186,2673,7400,122484871113,4,1⟩],
  [⟨15,186,2739,7400,126719500058,4,1⟩],
  [⟨15,186,2805,7400,131029554718,4,1⟩],
  [⟨16,186,2871,7400,135415273000,4,1⟩],
  [⟨16,186,2937,7400,139876859371,4,1⟩],
  [⟨16,186,3003,7400,144414486699,4,1⟩],
  [⟨17,186,3069,7400,149028297987,4,1⟩],
  [⟨17,186,3135,7400,153718408011,5,1⟩],
  [⟨17,186,3201,7400,163708799830,4,1⟩],
  [⟨18,186,3267,7400,168676668225,4,1⟩],
  [⟨18,186,3333,7400,173722331711,5,1⟩],
  [⟨18,186,3399,7400,178845822052,5,1⟩],
  [⟨19,186,3465,7400,184047148734,5,1⟩],
  [⟨19,186,3531,7400,189326300134,5,1⟩],
  [⟨19,186,3597,7400,194683244624,5,1⟩],
  [⟨20,186,3663,7400,200117931602,5,1⟩],
  [⟨20,186,3729,7400,205630292469,5,1⟩],
  [⟨20,186,3795,7400,211220241542,5,1⟩],
  [⟨21,186,3861,7400,216887676911,5,1⟩],
  [⟨21,186,3927,7400,222632481252,5,1⟩],
  [⟨21,186,3993,7400,228454522576,5,1⟩],
  [⟨22,186,4059,7400,234353654948,5,1⟩],
  [⟨22,186,4125,7400,240329719148,5,1⟩],
  [⟨22,186,4191,7400,246382543301,5,1⟩],
  [⟨23,186,4257,7400,252511943459,5,1⟩],
  [⟨23,186,4323,7400,258717724156,5,1⟩],
  [⟨23,186,4389,7400,264999678924,6,1⟩],
  [⟨24,186,4455,7400,271357590774,6,1⟩],
  [⟨24,186,4521,7400,277791232652,6,1⟩],
  [⟨24,186,4587,7400,284300367862,6,1⟩],
  [⟨25,186,4653,7400,290884750470,6,1⟩],
  [⟨25,186,4719,7400,297544125672,6,1⟩],
  [⟨25,186,4785,7400,304278230146,6,1⟩],
  [⟨26,186,4851,7400,311086792382,6,1⟩],
  [⟨26,186,4917,7400,317969532990,6,1⟩],
  [⟨26,186,4983,7400,324926164985,7,1⟩]]
def far : List (List Window) := [
  [⟨1,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨14,121,0,0,0,0,0⟩],
  [⟨14,121,0,0,0,0,0⟩],
  [⟨14,121,2607,4800,58542618587,4,1⟩],
  [⟨15,121,2673,4800,60451325436,4,1⟩],
  [⟨15,121,2739,4800,62388456328,4,1⟩],
  [⟨15,121,2805,4800,64354079875,4,1⟩],
  [⟨16,121,2871,4800,66348247585,4,1⟩],
  [⟨16,121,2937,4800,68370994544,4,1⟩],
  [⟨16,121,3003,4800,70422340064,4,1⟩],
  [⟨17,121,3069,4800,72502288312,1,1⟩],
  [⟨17,121,3135,4800,74610828909,1,1⟩]]
theorem valid : Trimmed firm5x4f11800 186 78 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x4f11800

def firm5x5f11800 : Trial := ⟨2756,5,5,7,[34, 31, 28, 24, 19, 12, 5]⟩
namespace Passfirm5x5f11800
def home : List (List Window) := [
  [⟨35,83,1360,3280,1367833371,4,1⟩,⟨84,186,3320,7400,3685484553,1,1⟩],
  [⟨32,133,1240,5280,2427837462,4,1⟩,⟨134,186,5320,7400,5154214314,1,1⟩],
  [⟨29,138,1120,5480,3182015598,4,1⟩,⟨139,186,5520,7400,6625708680,1,1⟩],
  [⟨25,105,960,4160,3392320576,4,1⟩,⟨106,186,4200,7400,8106159064,1,1⟩],
  [⟨20,87,760,3440,3652624850,4,1⟩,⟨88,186,3480,7400,9599664067,1,1⟩],
  [⟨13,32,480,1240,2615590949,4,1⟩,⟨33,186,1280,7400,11109574050,1,1⟩],
  [⟨6,26,429,1000,3082095701,4,1⟩,⟨27,186,1040,7400,12638883492,1,1⟩],
  [⟨4,91,495,3600,6509590369,4,1⟩,⟨92,186,3640,7400,14190372439,1,1⟩],
  [⟨4,176,561,7000,18057866828,4,1⟩,⟨177,186,7040,7400,15766664536,1,1⟩],
  [⟨4,186,627,7400,20479624265,4,1⟩],
  [⟨5,186,693,7400,22405245667,4,1⟩],
  [⟨5,186,759,7400,24368515817,4,1⟩],
  [⟨5,186,825,7400,28724916422,4,1⟩],
  [⟨6,186,891,7400,30934563691,4,1⟩],
  [⟨6,186,957,7400,33189584477,4,1⟩],
  [⟨6,186,1023,7400,35492206755,4,1⟩],
  [⟨7,186,1089,7400,37844541305,4,1⟩],
  [⟨7,186,1155,7400,40248583724,4,1⟩],
  [⟨7,186,1221,7400,42706216766,4,1⟩],
  [⟨8,186,1287,7400,45219213014,4,1⟩],
  [⟨8,186,1353,7400,47789237847,4,1⟩],
  [⟨8,186,1419,7400,50417852677,4,1⟩],
  [⟨9,186,1485,7400,53106518412,4,1⟩],
  [⟨9,186,1551,7400,55856599087,4,1⟩],
  [⟨9,186,1617,7400,58669365634,4,1⟩],
  [⟨10,186,1683,7400,61545999726,4,1⟩],
  [⟨10,186,1749,7400,64487597677,4,1⟩],
  [⟨10,186,1815,7400,72527039069,4,1⟩],
  [⟨11,186,1881,7400,75784054809,4,1⟩],
  [⟨11,186,1947,7400,79110372731,4,1⟩],
  [⟨11,186,2013,7400,82506857363,4,1⟩],
  [⟨12,186,2079,7400,85974305187,4,1⟩],
  [⟨12,186,2145,7400,89513448030,4,1⟩],
  [⟨12,186,2211,7400,93124956366,4,1⟩],
  [⟨13,186,2277,7400,96809442508,4,1⟩],
  [⟨13,186,2343,7400,100567463692,4,1⟩],
  [⟨13,186,2409,7400,104399525038,4,1⟩],
  [⟨14,186,2475,7400,108306082393,4,1⟩],
  [⟨14,186,2541,7400,112287545046,4,1⟩],
  [⟨14,186,2607,7400,116344278318,4,1⟩],
  [⟨15,186,2673,7400,120476606024,4,1⟩],
  [⟨15,186,2739,7400,124684812814,4,1⟩],
  [⟨15,186,2805,7400,128969146388,4,1⟩],
  [⟨16,186,2871,7400,133329819598,4,1⟩],
  [⟨16,186,2937,7400,137767012424,4,1⟩],
  [⟨16,186,3003,7400,142280873850,5,1⟩],
  [⟨17,186,3069,7400,146871523622,5,1⟩],
  [⟨17,186,3135,7400,151539053909,5,1⟩],
  [⟨17,186,3201,7400,161380680395,5,1⟩],
  [⟨18,186,3267,7400,166325348076,5,1⟩],
  [⟨18,186,3333,7400,171348361509,5,1⟩],
  [⟨18,186,3399,7400,176449731820,5,1⟩],
  [⟨19,186,3465,7400,181629448510,5,1⟩],
  [⟨19,186,3531,7400,186887480620,5,1⟩],
  [⟨19,186,3597,7400,192223777829,5,1⟩],
  [⟨20,186,3663,7400,197638271478,5,1⟩],
  [⟨20,186,3729,7400,203130875532,5,1⟩],
  [⟨20,186,3795,7400,208701487485,5,1⟩],
  [⟨21,186,3861,7400,214349989209,5,1⟩],
  [⟨21,186,3927,7400,220076247737,5,1⟩],
  [⟨21,186,3993,7400,225880116015,5,1⟩],
  [⟨22,186,4059,7400,231761433593,5,1⟩],
  [⟨22,186,4125,7400,237720027277,5,1⟩],
  [⟨22,186,4191,7400,243755711735,6,1⟩],
  [⟨23,186,4257,7400,249868290074,6,1⟩],
  [⟨23,186,4323,7400,256057554367,6,1⟩],
  [⟨23,186,4389,7400,262323286156,6,1⟩],
  [⟨24,186,4455,7400,268665256921,6,1⟩],
  [⟨24,186,4521,7400,275083228515,6,1⟩],
  [⟨24,186,4587,7400,281576953574,6,1⟩],
  [⟨25,186,4653,7400,288146175899,6,1⟩],
  [⟨25,186,4719,7400,294790630817,6,1⟩],
  [⟨25,186,4785,7400,301510045516,6,1⟩],
  [⟨26,186,4851,7400,308304139354,7,1⟩],
  [⟨26,186,4917,7400,315172624160,7,1⟩],
  [⟨26,186,4983,7400,322115204503,7,1⟩]]
def far : List (List Window) := [
  [⟨1,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨12,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨13,121,0,0,0,0,0⟩],
  [⟨14,121,0,0,0,0,0⟩],
  [⟨14,121,2541,4800,55522574475,4,1⟩],
  [⟨14,121,2607,4800,57383284617,4,1⟩],
  [⟨15,121,2673,4800,59272692978,4,1⟩],
  [⟨15,121,2739,4800,61190876458,4,1⟩],
  [⟨15,121,2805,4800,63137894103,4,1⟩],
  [⟨16,121,2871,4800,65113787844,4,1⟩],
  [⟨16,121,2937,4800,67118583206,4,1⟩],
  [⟨16,121,3003,4800,69152289988,4,1⟩],
  [⟨17,121,3069,4800,71214902906,1,1⟩],
  [⟨17,121,3135,4800,73306402220,1,1⟩]]
theorem valid : Trimmed firm5x5f11800 186 78 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x5f11800

def firm5x6f11800 : Trial := ⟨2583,6,5,8,[33, 30, 27, 23, 18, 11, 4]⟩
namespace Passfirm5x6f11800
def home : List (List Window) := [
  [⟨34,81,1320,3200,1308007367,4,1⟩,⟨82,186,3240,7400,3568008888,1,1⟩],
  [⟨31,128,1200,5080,2305720401,4,1⟩,⟨129,186,5120,7400,4990293070,1,1⟩],
  [⟨28,132,1080,5240,3012896734,4,1⟩,⟨133,186,5280,7400,6415750960,1,1⟩],
  [⟨24,101,920,4000,3221326682,5,1⟩,⟨102,186,4040,7400,7850559825,1,1⟩],
  [⟨19,83,720,3280,3454301297,4,1⟩,⟨84,186,3320,7400,9298864880,1,1⟩],
  [⟨12,28,440,1080,2474313969,4,1⟩,⟨29,186,1120,7400,10764079989,1,1⟩],
  [⟨5,24,920,920,2432616500,4,1⟩,⟨25,186,960,7400,12249266623,1,1⟩],
  [⟨4,101,495,4000,6660324503,4,1⟩,⟨102,186,4040,7400,13757270061,1,1⟩],
  [⟨4,186,561,7400,18027908369,5,1⟩],
  [⟨4,186,627,7400,19868990378,4,1⟩],
  [⟨5,186,693,7400,21746001493,4,1⟩],
  [⟨5,186,759,7400,23661659253,4,1⟩],
  [⟨5,186,825,7400,27896843620,4,1⟩],
  [⟨6,186,891,7400,30055936359,4,1⟩],
  [⟨6,186,957,7400,32261533974,4,1⟩],
  [⟨6,186,1023,7400,34515889782,4,1⟩],
  [⟨7,186,1089,7400,36821133247,4,1⟩],
  [⟨7,186,1155,7400,39179272373,4,1⟩],
  [⟨7,186,1221,7400,41592196482,4,1⟩],
  [⟨8,186,1287,7400,44061679334,4,1⟩],
  [⟨8,186,1353,7400,46589382577,4,1⟩],
  [⟨8,186,1419,7400,49176859460,4,1⟩],
  [⟨9,186,1485,7400,51825558775,4,1⟩],
  [⟨9,186,1551,7400,54536828956,4,1⟩],
  [⟨9,186,1617,7400,57311922290,4,1⟩],
  [⟨10,186,1683,7400,60151999201,4,1⟩],
  [⟨10,186,1749,7400,63058132541,4,1⟩],
  [⟨10,186,1815,7400,70911949079,4,1⟩],
  [⟨11,186,1881,7400,74131132478,4,1⟩],
  [⟨11,186,1947,7400,77420703941,4,1⟩],
  [⟨11,186,2013,7400,80781500423,4,1⟩],
  [⟨12,186,2079,7400,84214289924,4,1⟩],
  [⟨12,186,2145,7400,87719775120,4,1⟩],
  [⟨12,186,2211,7400,91298596888,4,1⟩],
  [⟨13,186,2277,7400,94951337686,4,1⟩],
  [⟨13,186,2343,7400,98678524815,4,1⟩],
  [⟨13,186,2409,7400,102480633528,4,1⟩],
  [⟨14,186,2475,7400,106358090007,4,1⟩],
  [⟨14,186,2541,7400,110311274187,4,1⟩],
  [⟨14,186,2607,7400,114340522447,4,1⟩],
  [⟨15,186,2673,7400,118446130152,4,1⟩],
  [⟨15,186,2739,7400,122628354064,4,1⟩],
  [⟨15,186,2805,7400,126887414609,4,1⟩],
  [⟨16,186,2871,7400,131223498026,4,1⟩],
  [⟨16,186,2937,7400,135636758379,5,1⟩],
  [⟨16,186,3003,7400,140127319455,5,1⟩],
  [⟨17,186,3069,7400,144695276547,5,1⟩],
  [⟨17,186,3135,7400,149340698121,5,1⟩],
  [⟨17,186,3201,7400,159032155754,5,1⟩],
  [⟨18,186,3267,7400,163954113751,5,1⟩],
  [⟨18,186,3333,7400,168954968625,5,1⟩],
  [⟨18,186,3399,7400,174034710038,5,1⟩],
  [⟨19,186,3465,7400,179193306763,5,1⟩],
  [⟨19,186,3531,7400,184430707833,5,1⟩],
  [⟨19,186,3597,7400,189746843631,5,1⟩],
  [⟨20,186,3663,7400,195141626899,5,1⟩],
  [⟨20,186,3729,7400,200614953687,5,1⟩],
  [⟨20,186,3795,7400,206166704243,5,1⟩],
  [⟨21,186,3861,7400,211796743835,5,1⟩],
  [⟨21,186,3927,7400,217504923531,5,1⟩],
  [⟨21,186,3993,7400,223291080917,5,1⟩],
  [⟨22,186,4059,7400,229155040781,5,1⟩],
  [⟨22,186,4125,7400,235096615736,6,1⟩],
  [⟨22,186,4191,7400,241115606816,6,1⟩],
  [⟨23,186,4257,7400,247211804024,6,1⟩],
  [⟨23,186,4323,7400,253384986847,6,1⟩],
  [⟨23,186,4389,7400,259634924737,6,1⟩],
  [⟨24,186,4455,7400,265961377563,6,1⟩],
  [⟨24,186,4521,7400,272364096022,6,1⟩],
  [⟨24,186,4587,7400,278842822040,6,1⟩],
  [⟨25,186,4653,7400,285397289132,6,1⟩],
  [⟨25,186,4719,7400,292027222744,7,1⟩],
  [⟨25,186,4785,7400,298732340572,7,1⟩],
  [⟨26,186,4851,7400,305512352862,7,1⟩],
  [⟨26,186,4917,7400,312366962684,7,1⟩],
  [⟨26,186,4983,7400,319295866196,7,1⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨13,120,0,0,0,0,0⟩],
  [⟨13,120,0,0,0,0,0⟩],
  [⟨13,120,2409,4760,50486123066,4,1⟩],
  [⟨14,120,2475,4760,52256493080,4,1⟩],
  [⟨14,120,2541,4760,54055392724,4,1⟩],
  [⟨14,120,2607,4760,55882924156,4,1⟩],
  [⟨15,120,2673,4760,57739170178,4,1⟩],
  [⟨15,120,2739,4760,59624195060,4,1⟩],
  [⟨15,120,2805,4760,61538045329,4,1⟩],
  [⟨16,120,2871,4760,63480750535,4,1⟩],
  [⟨16,120,2937,4760,65452323974,4,1⟩],
  [⟨16,120,3003,4760,67452763382,4,1⟩],
  [⟨17,120,3069,4760,69482051598,1,1⟩],
  [⟨17,120,3135,4760,71540157194,1,1⟩]]
theorem valid : Trimmed firm5x6f11800 186 78 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x6f11800

def firm5x7f11800 : Trial := ⟨2723,7,5,10,[32, 29, 26, 22, 17, 10, 3]⟩
namespace Passfirm5x7f11800
def home : List (List Window) := [
  [⟨33,82,1280,3240,1351322285,4,1⟩,⟨83,165,3280,6560,3449283890,1,1⟩],
  [⟨30,133,1160,5280,2413311027,4,1⟩,⟨134,165,5320,6560,4823772506,1,1⟩],
  [⟨27,139,1040,5520,3174636690,4,1⟩,⟨140,165,5560,6560,6200237554,1,1⟩],
  [⟨23,107,880,4240,3404567252,4,1⟩,⟨108,165,4280,6560,7584198568,1,1⟩],
  [⟨18,88,680,3480,3652121304,5,1⟩,⟨89,165,3520,6560,8979219042,1,1⟩],
  [⟨11,26,400,1000,2567187864,4,1⟩,⟨27,165,1040,6560,10388168434,1,1⟩],
  [⟨4,24,920,920,2497214763,4,1⟩,⟨25,165,960,6560,11813591314,1,1⟩],
  [⟨4,120,495,4760,7472612917,5,1⟩,⟨121,165,4800,6560,13257841128,1,1⟩],
  [⟨4,165,561,6560,17358658374,4,1⟩],
  [⟨4,165,627,6560,19113544471,4,1⟩],
  [⟨5,165,693,6560,20898093935,4,1⟩],
  [⟨5,165,759,6560,22714564785,4,1⟩],
  [⟨5,165,825,6560,26768358583,4,1⟩],
  [⟨6,165,891,6560,28808145324,1,1⟩],
  [⟨6,165,957,6560,30886411809,1,1⟩],
  [⟨6,165,1023,6560,33005054679,1,1⟩],
  [⟨7,165,1089,6560,35165874715,1,1⟩],
  [⟨7,165,1155,6560,37370578315,1,1⟩],
  [⟨7,165,1221,6560,39620779177,1,1⟩],
  [⟨8,165,1287,6560,41918000221,1,1⟩],
  [⟨8,165,1353,6560,44263675729,4,1⟩],
  [⟨8,165,1419,6560,46659153699,4,1⟩],
  [⟨9,165,1485,6560,49105698377,4,1⟩],
  [⟨9,165,1551,6560,51604492941,4,1⟩],
  [⟨9,165,1617,6560,54156642306,4,1⟩],
  [⟨10,165,1683,6560,56763176011,4,1⟩],
  [⟨10,165,1749,6560,59425051174,4,1⟩],
  [⟨10,165,1815,6560,66845592895,4,1⟩],
  [⟨11,165,1881,6560,69789943347,4,1⟩],
  [⟨11,165,1947,6560,72793337290,4,1⟩],
  [⟨11,165,2013,6560,75856530337,4,1⟩],
  [⟨12,165,2079,6560,78980219248,4,1⟩],
  [⟨12,165,2145,6560,82165044600,4,1⟩],
  [⟨12,165,2211,6560,85411593390,4,1⟩],
  [⟨13,165,2277,6560,88720401582,4,1⟩],
  [⟨13,165,2343,6560,92091956579,4,1⟩],
  [⟨13,165,2409,6560,95526699610,4,1⟩],
  [⟨14,165,2475,6560,99025028038,4,1⟩],
  [⟨14,165,2541,6560,102587297577,4,1⟩],
  [⟨14,165,2607,6560,106213824420,4,1⟩],
  [⟨15,165,2673,6560,109904887273,4,1⟩],
  [⟨15,165,2739,6560,113660729301,4,1⟩],
  [⟨15,165,2805,6560,117481559978,4,1⟩],
  [⟨16,165,2871,6560,121367556854,4,1⟩],
  [⟨16,165,2937,6560,125318867225,4,1⟩],
  [⟨16,165,3003,6560,129335609723,4,1⟩],
  [⟨17,165,3069,6560,133417875819,4,1⟩],
  [⟨17,165,3135,6560,137565731246,4,1⟩],
  [⟨17,165,3201,6560,146504813372,4,1⟩],
  [⟨18,165,3267,6560,150895765413,4,1⟩],
  [⟨18,165,3333,6560,155353466810,4,1⟩],
  [⟨18,165,3399,6560,159877905704,4,1⟩],
  [⟨19,165,3465,6560,164469049672,4,1⟩],
  [⟨19,165,3531,6560,169126846753,4,1⟩],
  [⟨19,165,3597,6560,173851226407,5,1⟩],
  [⟨20,165,3663,6560,178642100423,5,1⟩],
  [⟨20,165,3729,6560,183499363776,5,1⟩],
  [⟨20,165,3795,6560,188422895423,5,1⟩],
  [⟨21,165,3861,6560,193412559065,5,1⟩],
  [⟨21,165,3927,6560,198468203852,5,1⟩],
  [⟨21,165,3993,6560,203589665052,5,1⟩],
  [⟨22,165,4059,6560,208776764678,5,1⟩],
  [⟨22,165,4125,6560,214029312075,5,1⟩],
  [⟨22,165,4191,6560,219347104472,5,1⟩],
  [⟨23,165,4257,6560,224729927503,1,1⟩],
  [⟨23,165,4323,6560,230177555688,1,1⟩],
  [⟨23,165,4389,6560,235689752897,5,1⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨11,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨12,120,0,0,0,0,0⟩],
  [⟨13,120,0,0,0,0,0⟩],
  [⟨13,120,0,0,0,0,0⟩],
  [⟨13,120,0,0,0,0,0⟩],
  [⟨14,120,0,0,0,0,0⟩],
  [⟨14,120,2541,4760,54991294891,4,1⟩],
  [⟨14,120,2607,4760,56834688270,4,1⟩],
  [⟨15,120,2673,4760,58706495629,4,1⟩],
  [⟨15,120,2739,4760,60606789683,4,1⟩],
  [⟨15,120,2805,4760,62535625410,4,1⟩],
  [⟨16,120,2871,4760,64493040787,1,1⟩],
  [⟨16,120,2937,4760,66479057489,1,1⟩],
  [⟨16,120,3003,4760,68493681564,1,1⟩],
  [⟨17,120,3069,4760,70536904076,1,1⟩],
  [⟨17,120,3135,4760,72608701722,1,1⟩]]
theorem valid : Trimmed firm5x7f11800 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x7f11800

def firm5x8f11800 : Trial := ⟨2377,8,5,11,[31, 28, 25, 21, 16, 9]⟩
namespace Passfirm5x8f11800
def home : List (List Window) := [
  [⟨32,77,1240,3040,1223077424,4,1⟩,⟨78,225,3080,8960,3766370564,1,1⟩],
  [⟨29,120,1120,4760,2141392718,4,1⟩,⟨121,225,4800,8960,5269042824,1,1⟩],
  [⟨26,125,1000,4960,2812714393,5,1⟩,⟨126,225,5000,8960,6777518771,1,1⟩],
  [⟨22,94,840,3720,2981189063,4,1⟩,⟨95,225,3760,8960,8299295837,1,1⟩],
  [⟨17,77,640,3040,3191833913,4,1⟩,⟨78,225,3080,8960,9839700985,1,1⟩],
  [⟨10,19,363,720,2154073863,4,1⟩,⟨20,225,760,8960,11403254056,1,1⟩],
  [⟨3,21,800,800,2184615527,4,1⟩,⟨22,225,840,8960,12994061268,1,1⟩],
  [⟨4,124,495,4920,7128577536,5,1⟩,⟨125,225,4960,8960,14615954010,1,1⟩],
  [⟨4,207,561,8240,18349507520,4,1⟩,⟨208,225,8280,8960,16272543780,1,1⟩],
  [⟨4,225,627,8960,21183481906,4,4⟩],
  [⟨5,225,693,8960,23230285527,4,4⟩],
  [⟨5,225,759,8960,25329423710,4,4⟩],
  [⟨5,225,825,8960,29889140186,4,1⟩],
  [⟨6,225,891,8960,32270866613,4,1⟩],
  [⟨6,225,957,8960,34715255243,4,1⟩],
  [⟨6,225,1023,8960,37225200264,4,1⟩],
  [⟨7,225,1089,8960,39803410086,4,1⟩],
  [⟨7,225,1155,8960,42452412853,4,1⟩],
  [⟨7,225,1221,8960,45174562611,4,1⟩],
  [⟨8,225,1287,8960,47972046039,4,1⟩],
  [⟨8,225,1353,8960,50846889603,4,1⟩],
  [⟨8,225,1419,8960,53800967008,4,1⟩],
  [⟨9,225,1485,8960,56836006843,4,1⟩],
  [⟨9,225,1551,8960,59953600296,4,1⟩],
  [⟨9,225,1617,8960,63155208849,4,1⟩],
  [⟨10,225,1683,8960,66442171880,4,1⟩],
  [⟨10,225,1749,8960,69815714090,4,1⟩],
  [⟨10,225,1815,8960,78474419509,4,1⟩],
  [⟨11,225,1881,8960,82219623707,4,1⟩],
  [⟨11,225,1947,8960,86056830072,4,1⟩],
  [⟨11,225,2013,8960,89986968746,4,1⟩],
  [⟨12,225,2079,8960,94010884460,4,1⟩],
  [⟨12,225,2145,8960,98129342153,4,1⟩],
  [⟨12,225,2211,8960,102343032279,4,1⟩],
  [⟨13,225,2277,8960,106652575836,4,1⟩],
  [⟨13,225,2343,8960,111058529090,4,1⟩],
  [⟨13,225,2409,8960,115561388021,5,1⟩],
  [⟨14,225,2475,8960,120161592490,5,1⟩],
  [⟨14,225,2541,8960,124859530126,5,1⟩],
  [⟨14,225,2607,8960,129655539965,5,1⟩],
  [⟨15,225,2673,8960,134549915839,5,1⟩],
  [⟨15,225,8960,8960,118356449657,1,1⟩],
  [⟨15,225,8960,8960,122675194559,1,1⟩],
  [⟨16,225,8960,8960,127077914235,1,1⟩],
  [⟨16,225,8960,8960,131564729447,1,1⟩],
  [⟨16,225,8960,8960,136135734208,1,1⟩],
  [⟨17,225,8960,8960,140790997625,1,1⟩],
  [⟨17,225,8960,8960,145530565593,1,1⟩],
  [⟨17,225,8960,8960,154958605333,1,1⟩],
  [⟨18,225,8960,8960,159986098572,1,1⟩],
  [⟨18,225,8960,8960,165099509283,1,1⟩],
  [⟨18,225,8960,8960,170298817365,1,1⟩],
  [⟨19,225,8960,8960,175583985327,1,1⟩],
  [⟨19,225,8960,8960,180954959390,1,1⟩],
  [⟨19,225,8960,8960,186411670528,1,1⟩],
  [⟨20,225,8960,8960,191954035411,1,1⟩],
  [⟨20,225,8960,8960,197581957295,1,1⟩],
  [⟨20,225,8960,8960,203295326835,1,1⟩],
  [⟨21,225,8960,8960,209094022846,1,1⟩],
  [⟨21,225,8960,8960,214977912999,1,1⟩],
  [⟨21,225,8960,8960,220946854473,1,1⟩],
  [⟨22,225,8960,8960,227000694558,1,1⟩],
  [⟨22,225,8960,8960,233139271207,1,1⟩],
  [⟨22,225,8960,8960,239362413558,1,1⟩],
  [⟨23,225,8960,8960,245669942410,1,1⟩],
  [⟨23,225,8960,8960,252061670664,1,1⟩],
  [⟨23,225,8960,8960,258537403740,1,1⟩],
  [⟨24,225,8960,8960,265096939954,1,1⟩],
  [⟨24,225,8960,8960,271740070874,1,1⟩],
  [⟨24,225,8960,8960,278466581649,1,1⟩],
  [⟨25,225,8960,8960,285276251312,1,1⟩],
  [⟨25,225,8960,8960,292168853063,1,1⟩],
  [⟨25,225,8960,8960,299144154535,1,1⟩],
  [⟨26,225,8960,8960,306201918036,1,1⟩],
  [⟨26,225,8960,8960,313341900775,1,1⟩],
  [⟨26,225,8960,8960,320563855074,1,1⟩],
  [⟨27,225,8960,8960,327867528563,1,1⟩],
  [⟨27,225,8960,8960,335252664364,1,1⟩],
  [⟨27,225,8960,8960,342719001261,1,1⟩],
  [⟨28,225,8960,8960,350266273851,1,1⟩],
  [⟨28,225,8960,8960,357894212700,1,1⟩],
  [⟨28,225,8960,8960,365602544472,1,1⟩],
  [⟨29,225,8960,8960,375960426152,1,1⟩],
  [⟨29,225,8960,8960,383875734204,1,1⟩],
  [⟨29,225,8960,8960,391871038353,1,1⟩],
  [⟨30,225,8960,8960,399946049884,1,1⟩],
  [⟨30,225,8960,8960,408100476689,1,1⟩],
  [⟨30,225,8960,8960,416334023351,9,1⟩],
  [⟨31,225,8960,8960,424646391231,9,1⟩],
  [⟨31,225,8960,8960,433037278546,10,1⟩],
  [⟨31,225,8960,8960,441506380441,10,1⟩],
  [⟨32,225,8960,8960,450053389059,11,1⟩],
  [⟨32,225,8960,8960,458677993601,11,12⟩],
  [⟨32,225,8960,8960,467379880386,12,13⟩]]
def far : List (List Window) := [
  [⟨1,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨13,119,0,0,0,0,0⟩],
  [⟨13,119,2343,4720,47140969122,4,1⟩],
  [⟨13,119,2409,4720,48845549347,4,1⟩],
  [⟨14,119,2475,4720,50578685283,4,1⟩],
  [⟨14,119,2541,4720,52340483243,4,1⟩],
  [⟨14,119,2607,4720,54131029375,4,1⟩],
  [⟨15,119,2673,4720,55950390561,4,1⟩],
  [⟨15,119,2739,4720,57798615283,4,1⟩],
  [⟨15,119,2805,4720,59675734449,4,1⟩],
  [⟨16,119,2871,4720,61581762175,4,1⟩],
  [⟨16,119,2937,4720,63516696543,4,1⟩],
  [⟨16,119,3003,4720,65480520312,4,1⟩],
  [⟨17,119,3069,4720,67473201595,1,1⟩],
  [⟨17,119,3135,4720,69494694504,1,1⟩]]
theorem valid : Trimmed firm5x8f11800 225 96 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x8f11800

end Aster71.Tests
end
end UnitFirm5List0

section UnitFirm5List1
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm5x8f22000 : Trial := ⟨2075,8,5,6,[31, 28, 25, 21, 16, 9]⟩
namespace Passfirm5x8f22000
def home : List (List Window) := [
  [⟨32,78,1240,3080,1150265458,4,1⟩,⟨79,204,3120,8120,3350169877,1,1⟩],
  [⟨29,117,1120,4640,1975888732,4,1⟩,⟨118,204,4680,8120,4687351732,1,1⟩],
  [⟨26,120,1000,4760,2575850093,5,1⟩,⟨121,204,4800,8120,6030148422,1,1⟩],
  [⟨22,91,840,3600,2742213256,4,1⟩,⟨92,204,3640,8120,7385360783,1,1⟩],
  [⟨17,75,640,2960,2945670878,4,1⟩,⟨76,204,3000,8120,8757848953,1,1⟩],
  [⟨10,22,363,840,2165892384,5,1⟩,⟨23,204,880,8120,10151745593,1,1⟩],
  [⟨3,21,800,800,2042099563,4,1⟩,⟨22,204,840,8120,11570805600,1,1⟩],
  [⟨4,142,495,5640,12691539236,4,1⟩,⟨143,204,5680,8120,13018529244,1,1⟩],
  [⟨4,196,561,7800,16730721888,5,1⟩,⟨197,204,7840,8120,14498210825,1,1⟩],
  [⟨4,204,627,8120,18879367746,4,1⟩],
  [⟨5,204,693,8120,20710067003,4,1⟩],
  [⟨5,204,759,8120,22588825437,4,1⟩],
  [⟨5,204,825,8120,26659193256,4,1⟩],
  [⟨6,204,891,8120,28792754244,4,1⟩],
  [⟨6,204,957,8120,30983720683,4,1⟩],
  [⟨6,204,1023,8120,33234689942,4,1⟩],
  [⟨7,204,1089,8120,35548085421,4,1⟩],
  [⟨7,204,1155,8120,37926162179,4,1⟩],
  [⟨7,204,1221,8120,40371013144,4,1⟩],
  [⟨8,204,1287,8120,42884575818,4,1⟩],
  [⟨8,204,1353,8120,45468639332,4,1⟩],
  [⟨8,204,1419,8120,48124851731,4,1⟩],
  [⟨9,204,1485,8120,50854727397,4,1⟩],
  [⟨9,204,1551,8120,53659654483,4,1⟩],
  [⟨9,204,1617,8120,56540902288,4,1⟩],
  [⟨10,204,1683,8120,59499628499,4,1⟩],
  [⟨10,204,1749,8120,62536886228,4,1⟩],
  [⟨10,204,1815,8120,70288197684,4,1⟩],
  [⟨11,204,1881,8120,73660184273,4,1⟩],
  [⟨11,204,1947,8120,77115479455,4,1⟩],
  [⟨11,204,2013,8120,80654867144,4,1⟩],
  [⟨12,204,2079,8120,84279053986,4,1⟩],
  [⟨12,204,2145,8120,87988674558,4,1⟩],
  [⟨12,204,2211,8120,91784296290,4,1⟩],
  [⟨13,204,2277,8120,95666424088,4,1⟩],
  [⟨13,204,2343,8120,99635504681,5,1⟩],
  [⟨13,204,2409,8120,103691930690,5,1⟩],
  [⟨14,204,2475,8120,107836044425,5,1⟩],
  [⟨14,204,2541,8120,112068141438,5,1⟩],
  [⟨14,204,8120,8120,98717495490,1,1⟩],
  [⟨15,204,8120,8120,102456900684,1,1⟩],
  [⟨15,204,8120,8120,106271471935,1,1⟩],
  [⟨15,204,8120,8120,110161327338,1,1⟩],
  [⟨16,204,8120,8120,114126557455,1,1⟩],
  [⟨16,204,8120,8120,118167227235,1,1⟩],
  [⟨16,204,8120,8120,122283377791,1,1⟩],
  [⟨17,204,8120,8120,126475028040,1,1⟩],
  [⟨17,204,8120,8120,130742176222,1,1⟩],
  [⟨17,204,8120,8120,139202914602,1,1⟩],
  [⟨18,204,8120,8120,143728175505,1,1⟩],
  [⟨18,204,8120,8120,148330258219,1,1⟩],
  [⟨18,204,8120,8120,153009101008,1,1⟩],
  [⟨19,204,8120,8120,157764626596,1,1⟩],
  [⟨19,204,8120,8120,162596743157,1,1⟩],
  [⟨19,204,8120,8120,167505345216,1,1⟩],
  [⟨20,204,8120,8120,172490314489,1,1⟩],
  [⟨20,204,8120,8120,177551520661,1,1⟩],
  [⟨20,204,8120,8120,182688822100,1,1⟩],
  [⟨21,204,8120,8120,187902066521,1,1⟩],
  [⟨21,204,8120,8120,193191091599,1,1⟩],
  [⟨21,204,8120,8120,198555725534,1,1⟩],
  [⟨22,204,8120,8120,203995787576,1,1⟩],
  [⟨22,204,8120,8120,209511088509,1,1⟩],
  [⟨22,204,8120,8120,215101431102,1,1⟩],
  [⟨23,204,8120,8120,220766610521,1,1⟩],
  [⟨23,204,8120,8120,226506414714,1,1⟩],
  [⟨23,204,8120,8120,232320624767,1,1⟩],
  [⟨24,204,8120,8120,238209015233,1,1⟩],
  [⟨24,204,8120,8120,244171354439,1,1⟩],
  [⟨24,204,8120,8120,250207404763,1,1⟩],
  [⟨25,204,8120,8120,256316922904,1,1⟩],
  [⟨25,204,8120,8120,262499660116,1,1⟩],
  [⟨25,204,8120,8120,268755362439,1,1⟩],
  [⟨26,204,8120,8120,275083770905,1,1⟩],
  [⟨26,204,8120,8120,281484621731,1,1⟩],
  [⟨26,204,8120,8120,287957646500,1,1⟩],
  [⟨27,204,8120,8120,294502572322,1,1⟩],
  [⟨27,204,8120,8120,301119121998,1,1⟩],
  [⟨27,204,8120,8120,307807014150,1,1⟩],
  [⟨28,204,8120,8120,314565963366,1,1⟩],
  [⟨28,204,8120,8120,321395680313,8,1⟩],
  [⟨28,204,8120,8120,328295871859,9,1⟩]]
def far : List (List Window) := [
  [⟨1,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨12,119,2145,4720,40288884558,4,1⟩],
  [⟨12,119,2211,4720,41869714630,4,1⟩],
  [⟨13,119,2277,4720,43479501518,4,1⟩],
  [⟨13,119,2343,4720,45118394792,4,1⟩],
  [⟨13,119,2409,4720,46786520623,4,1⟩],
  [⟨14,119,2475,4720,48483982918,4,1⟩],
  [⟨14,119,2541,4720,50210864402,4,1⟩],
  [⟨14,119,2607,4720,51967227657,4,1⟩],
  [⟨15,119,2673,4720,53753116101,4,1⟩],
  [⟨15,119,2739,4720,55568554934,4,1⟩],
  [⟨15,119,2805,4720,57413552021,4,1⟩],
  [⟨16,119,2871,4720,59288098741,4,1⟩],
  [⟨16,119,2937,4720,61192170782,4,1⟩],
  [⟨16,119,3003,4720,63125728897,4,1⟩],
  [⟨17,119,3069,4720,65088719616,4,1⟩],
  [⟨17,119,3135,4720,67081075912,4,1⟩]]
theorem valid : Trimmed firm5x8f22000 204 84 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x8f22000

def firm5x9f11800 : Trial := ⟨2386,9,5,13,[30, 27, 24, 20, 15, 8]⟩
namespace Passfirm5x9f11800
def home : List (List Window) := [
  [⟨31,76,1200,3000,1217316449,4,1⟩,⟨77,228,3040,9080,3798673841,1,1⟩],
  [⟨28,119,1080,4720,2136394373,4,1⟩,⟨120,228,4760,9080,5314272209,1,1⟩],
  [⟨25,125,960,4960,2817987306,4,1⟩,⟨126,228,5000,9080,6835818552,1,1⟩],
  [⟨21,94,800,3720,2986762129,4,1⟩,⟨95,228,3760,9080,8370914082,1,1⟩],
  [⟨16,76,600,3000,3176645291,4,1⟩,⟨77,228,3040,9080,9924970049,1,1⟩],
  [⟨9,17,363,640,2042041057,4,1⟩,⟨18,226,680,9000,6465819914,4,5⟩,⟨227,228,9040,9080,11502582281,1,1⟩],
  [⟨3,37,429,1440,3423153479,5,1⟩,⟨38,228,1480,9080,13107927739,1,1⟩],
  [⟨4,139,495,5520,7586159749,5,1⟩,⟨140,228,5560,9080,14744904271,1,1⟩],
  [⟨4,223,561,8880,19127400530,5,1⟩,⟨224,228,8920,9080,16417185849,1,1⟩],
  [⟨4,228,627,9080,21373302355,4,4⟩],
  [⟨5,228,693,9080,23440243038,4,4⟩],
  [⟨5,228,759,9080,25560428662,4,4⟩],
  [⟨5,228,825,9080,30162739044,4,1⟩],
  [⟨6,228,891,9080,32568958517,4,1⟩],
  [⟨6,228,957,9080,35038921119,4,1⟩],
  [⟨6,228,1023,9080,37575566512,4,1⟩],
  [⟨7,228,1089,9080,40181644769,4,1⟩],
  [⟨7,228,1155,9080,42859722074,4,1⟩],
  [⟨7,228,1221,9080,45612187093,4,1⟩],
  [⟨8,228,1287,9080,48441257923,4,1⟩],
  [⟨8,228,1353,9080,51348989459,4,1⟩],
  [⟨8,228,1419,9080,54337281071,4,1⟩],
  [⟨9,228,1485,9080,57407884465,4,1⟩],
  [⟨9,228,1551,9080,60562411605,4,1⟩],
  [⟨9,228,1617,9080,63802342620,4,1⟩],
  [⟨10,228,1683,9080,67129033590,4,1⟩],
  [⟨10,228,1749,9080,70543724162,4,1⟩],
  [⟨10,228,1815,9080,79291417174,4,1⟩],
  [⟨11,228,1881,9080,83082629643,4,1⟩],
  [⟨11,228,1947,9080,86967349461,4,1⟩],
  [⟨11,228,2013,9080,90946517794,4,1⟩],
  [⟨12,228,2079,9080,95020989271,4,1⟩],
  [⟨12,228,2145,9080,99191537707,4,1⟩],
  [⟨12,228,2211,9080,103458861527,4,1⟩],
  [⟨13,228,2277,9080,107823588881,4,1⟩],
  [⟨13,228,2343,9080,112286282464,4,1⟩],
  [⟨13,228,2409,9080,116847444037,5,1⟩],
  [⟨14,228,2475,9080,121507518664,5,1⟩],
  [⟨14,228,2541,9080,126266898669,5,1⟩],
  [⟨14,228,2607,9080,131125927332,5,1⟩],
  [⟨15,228,2673,9080,136084902324,5,1⟩],
  [⟨15,228,2739,9080,141144078913,5,1⟩],
  [⟨15,228,9080,9080,124090742833,1,1⟩],
  [⟨16,228,9080,9080,128552291523,1,1⟩],
  [⟨16,228,9080,9080,133099286492,1,1⟩],
  [⟨16,228,9080,9080,137731823835,1,1⟩],
  [⟨17,228,9080,9080,142449974587,1,1⟩],
  [⟨17,228,9080,9080,147253786438,1,1⟩],
  [⟨17,228,9080,9080,156793388973,1,1⟩],
  [⟨18,228,9080,9080,161889305133,1,1⟩],
  [⟨18,228,9080,9080,167072529379,1,1⟩],
  [⟨18,228,9080,9080,172343043161,1,1⟩],
  [⟨19,228,9080,9080,177700810464,1,1⟩],
  [⟨19,228,9080,9080,183145778927,1,1⟩],
  [⟨19,228,9080,9080,188677880889,1,1⟩],
  [⟨20,228,9080,9080,194297034343,1,1⟩],
  [⟨20,228,9080,9080,200003143832,1,1⟩],
  [⟨20,228,9080,9080,205796101273,1,1⟩],
  [⟨21,228,9080,9080,211675786718,1,1⟩],
  [⟨21,228,9080,9080,217642069064,1,1⟩],
  [⟨21,228,9080,9080,223694806702,1,1⟩],
  [⟨22,228,9080,9080,229833848128,1,1⟩],
  [⟨22,228,9080,9080,236059032500,1,1⟩],
  [⟨22,228,9080,9080,242370190162,1,1⟩],
  [⟨23,228,9080,9080,248767143121,1,1⟩],
  [⟨23,228,9080,9080,255249705498,1,1⟩],
  [⟨23,228,9080,9080,261817683940,1,1⟩],
  [⟨24,228,9080,9080,268470878003,1,1⟩],
  [⟨24,228,9080,9080,275209080510,1,1⟩],
  [⟨24,228,4587,9080,332517381525,7,1⟩],
  [⟨25,228,4653,9080,340661447813,7,1⟩],
  [⟨25,228,4719,9080,348904962857,8,1⟩],
  [⟨25,228,9080,9080,303007613573,1,1⟩],
  [⟨26,228,4851,9080,365689243369,8,1⟩],
  [⟨26,228,9080,9080,317411100887,1,1⟩],
  [⟨26,228,9080,9080,324738059605,1,1⟩],
  [⟨27,228,5049,9080,391604522203,8,1⟩],
  [⟨27,228,9080,9080,339641152615,1,1⟩],
  [⟨27,228,9080,9080,347216771736,1,1⟩],
  [⟨28,228,9080,9080,354874755455,1,1⟩],
  [⟨28,228,9080,9080,362614835868,1,1⟩],
  [⟨28,228,9080,9080,370436741200,1,1⟩],
  [⟨29,228,9080,9080,380939654062,1,1⟩],
  [⟨29,228,9080,9080,388972068987,1,1⟩],
  [⟨29,228,9080,9080,397085925180,1,1⟩],
  [⟨30,228,9080,9080,405280935618,1,1⟩],
  [⟨30,228,9080,9080,413556809912,1,1⟩],
  [⟨30,228,9080,9080,421913254398,9,1⟩],
  [⟨31,228,9080,9080,430349972222,9,1⟩],
  [⟨31,228,9080,9080,438866663419,9,1⟩],
  [⟨31,228,9080,9080,447463024983,10,1⟩],
  [⟨32,228,9080,9080,456138750940,10,1⟩],
  [⟨32,228,9080,9080,464893532410,11,1⟩]]
def far : List (List Window) := [
  [⟨1,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨12,119,0,0,0,0,0⟩],
  [⟨13,119,0,0,0,0,0⟩],
  [⟨13,119,2343,4720,47199914611,4,1⟩],
  [⟨13,119,2409,4720,48905580922,4,1⟩],
  [⟨14,119,2475,4720,50639780633,4,1⟩],
  [⟨14,119,2541,4720,52402620687,4,1⟩],
  [⟨14,119,2607,4720,54194187861,4,1⟩],
  [⟨15,119,2673,4720,56014549671,4,1⟩],
  [⟨15,119,2739,4720,57863755230,4,1⟩],
  [⟨15,119,2805,4720,59741836071,4,1⟩],
  [⟨16,119,2871,4720,61648806933,1,1⟩],
  [⟨16,119,2937,4720,63584666510,1,1⟩],
  [⟨16,119,3003,4720,65549398167,1,1⟩],
  [⟨17,119,3069,4720,67542970612,1,1⟩],
  [⟨17,119,3135,4720,69565338546,1,1⟩]]
theorem valid : Trimmed firm5x9f11800 228 95 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x9f11800

def firm5x9f23500 : Trial := ⟨1914,9,5,6,[30, 27, 24, 20, 14, 8]⟩
namespace Passfirm5x9f23500
def home : List (List Window) := [
  [⟨31,77,1200,3040,1097582688,4,1⟩,⟨78,204,3080,8120,3217693942,1,1⟩],
  [⟨28,113,1080,4480,1864990655,4,1⟩,⟨114,204,4520,8120,4502610688,1,1⟩],
  [⟨25,115,960,4560,2422111795,4,1⟩,⟨116,204,4600,8120,5793738946,1,1⟩],
  [⟨21,88,800,3480,2590618460,5,1⟩,⟨89,204,3520,8120,7097909286,1,1⟩],
  [⟨15,15,560,560,1257658209,4,4⟩,⟨16,72,600,2840,2772821044,4,1⟩,⟨73,204,2880,8120,8420075575,1,1⟩],
  [⟨9,20,363,760,1984046463,4,1⟩,⟨21,204,800,8120,9764477931,1,1⟩],
  [⟨3,34,429,1320,2942743741,4,1⟩,⟨35,204,1360,8120,11134976741,1,1⟩],
  [⟨4,152,495,6040,12653341316,4,1⟩,⟨153,204,6080,8120,12535169481,1,1⟩],
  [⟨4,203,561,8080,16425236753,5,4⟩,⟨204,204,8120,8120,13968436482,1,1⟩],
  [⟨4,204,627,8120,18201440622,4,4⟩],
  [⟨5,204,693,8120,19980293739,4,4⟩],
  [⟨5,204,759,8120,21808736130,4,4⟩],
  [⟨5,204,825,8120,25746554525,4,1⟩],
  [⟨6,204,891,8120,27827392776,4,1⟩],
  [⟨6,204,957,8120,29967308298,4,1⟩],
  [⟨6,204,1023,8120,32168908498,4,1⟩],
  [⟨7,204,1089,8120,34434615972,4,1⟩],
  [⟨7,204,1155,8120,36766675302,4,1⟩],
  [⟨7,204,1221,8120,39167160441,4,1⟩],
  [⟨8,204,1287,8120,41637982575,4,1⟩],
  [⟨8,204,1353,8120,44180898292,4,1⟩],
  [⟨8,204,1419,8120,46797517927,4,1⟩],
  [⟨9,204,1485,8120,49489313955,4,1⟩],
  [⟨9,204,1551,8120,52257629325,4,1⟩],
  [⟨9,204,1617,8120,55103685645,4,1⟩],
  [⟨10,204,1683,8120,58028591137,4,1⟩],
  [⟨10,204,1749,8120,61033348319,4,1⟩],
  [⟨10,204,1815,8120,68588416896,4,1⟩],
  [⟨11,204,1881,8120,71925958909,4,1⟩],
  [⟨11,204,1947,8120,75348086854,4,1⟩],
  [⟨11,204,2013,8120,78855533772,4,1⟩],
  [⟨12,204,2079,8120,82448955946,4,1⟩],
  [⟨12,204,2145,8120,86128938379,4,1⟩],
  [⟨12,204,2211,8120,89895999919,5,1⟩],
  [⟨13,204,2277,8120,93750598070,5,1⟩],
  [⟨13,204,2343,8120,97693133469,5,1⟩],
  [⟨13,204,2409,8120,101723954062,5,1⟩],
  [⟨14,204,2475,8120,105843358978,5,1⟩],
  [⟨14,204,8120,8120,93342735588,1,1⟩],
  [⟨14,204,8120,8120,96987581412,1,1⟩],
  [⟨15,204,8120,8120,100708104126,1,1⟩],
  [⟨15,204,8120,8120,104504420145,1,1⟩],
  [⟨15,204,8120,8120,108376617606,1,1⟩],
  [⟨16,204,8120,8120,112324758428,1,1⟩],
  [⟨16,204,8120,8120,116348880203,1,1⟩],
  [⟨16,204,8120,8120,120448997938,1,1⟩],
  [⟨17,204,8120,8120,124625105664,1,1⟩],
  [⟨17,204,8120,8120,128877177910,1,1⟩],
  [⟨17,204,8120,8120,137210217203,1,1⟩],
  [⟨18,204,8120,8120,141720034535,1,1⟩],
  [⟨18,204,8120,8120,146307106836,1,1⟩],
  [⟨18,204,8120,8120,150971351853,1,1⟩],
  [⟨19,204,8120,8120,155712672784,1,1⟩],
  [⟨19,204,8120,8120,160530959217,1,1⟩],
  [⟨19,204,8120,8120,165426087994,1,1⟩],
  [⟨20,204,8120,8120,170397924012,1,1⟩],
  [⟨20,204,8120,8120,175446320955,1,1⟩],
  [⟨20,204,8120,8120,180571121975,1,1⟩],
  [⟨21,204,8120,8120,185772160317,1,1⟩],
  [⟨21,204,8120,8120,191049259893,1,1⟩],
  [⟨21,204,8120,8120,196402235815,1,1⟩],
  [⟨22,204,8120,8120,201830894885,1,1⟩],
  [⟨22,204,8120,8120,207335036048,1,1⟩],
  [⟨22,204,8120,8120,212914450807,1,1⟩],
  [⟨23,204,8120,8120,218568923615,1,1⟩],
  [⟨23,204,8120,8120,224298232222,1,1⟩],
  [⟨23,204,8120,8120,230102148010,1,1⟩],
  [⟨24,204,8120,8120,235980436297,1,1⟩],
  [⟨24,204,8120,8120,241932856612,1,1⟩],
  [⟨24,204,8120,8120,247959162962,1,1⟩],
  [⟨25,204,8120,8120,254059104065,1,1⟩],
  [⟨25,204,8120,8120,260232423576,1,1⟩],
  [⟨25,204,8120,8120,266478860292,1,1⟩],
  [⟨26,204,8120,8120,272798148339,1,1⟩],
  [⟨26,204,8120,8120,279190017350,1,1⟩],
  [⟨26,204,8120,8120,285654192627,8,1⟩],
  [⟨27,204,8120,8120,292190395291,8,1⟩],
  [⟨27,204,8120,8120,298798342419,8,1⟩],
  [⟨27,204,8120,8120,305477747179,9,1⟩],
  [⟨28,204,8120,8120,312228318940,9,1⟩],
  [⟨28,204,8120,8120,319049763392,10,11⟩],
  [⟨28,204,8120,8120,325941782640,10,12⟩]]
def far : List (List Window) := [
  [⟨1,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨2,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨3,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨4,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨5,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨6,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨7,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨8,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨9,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨10,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨11,119,0,0,0,0,0⟩],
  [⟨12,119,2079,4720,37702903207,4,1⟩],
  [⟨12,119,2145,4720,39233637067,4,1⟩],
  [⟨12,119,2211,4720,40793655438,4,1⟩],
  [⟨13,119,2277,4720,42383117781,4,1⟩],
  [⟨13,119,2343,4720,44002158846,4,1⟩],
  [⟨13,119,2409,4720,45650889926,4,1⟩],
  [⟨14,119,2475,4720,47329400066,4,1⟩],
  [⟨14,119,2541,4720,49037757199,4,1⟩],
  [⟨14,119,2607,4720,50776009238,4,1⟩],
  [⟨15,119,2673,4720,52544185106,4,1⟩],
  [⟨15,119,2739,4720,54342295712,4,1⟩],
  [⟨15,119,2805,4720,56170334876,4,1⟩],
  [⟨16,119,2871,4720,58028280196,4,1⟩],
  [⟨16,119,2937,4720,59916093873,4,1⟩],
  [⟨16,119,3003,4720,61833723477,4,1⟩],
  [⟨17,119,3069,4720,63781102677,4,1⟩],
  [⟨17,119,3135,4720,65758151923,4,1⟩]]
theorem valid : Trimmed firm5x9f23500 204 84 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x9f23500

def firm5x10f11800 : Trial := ⟨2386,10,5,14,[29, 26, 23, 19, 14, 7]⟩
namespace Passfirm5x10f11800
def home : List (List Window) := [
  [⟨30,76,1160,3000,1217316449,4,1⟩,⟨77,227,3040,9040,3790297127,1,1⟩],
  [⟨27,120,1040,4760,2145427634,5,1⟩,⟨121,227,4800,9040,5302530201,1,1⟩],
  [⟨24,127,920,5040,2840706144,4,1⟩,⟨128,227,5080,9040,6820652758,1,1⟩],
  [⟨20,96,760,3800,3018801712,4,1⟩,⟨97,227,3840,9040,8352231028,1,1⟩],
  [⟨15,77,560,3040,3197782895,4,1⟩,⟨78,227,3080,9040,9902646600,1,1⟩],
  [⟨8,16,363,600,1981500003,4,1⟩,⟨17,226,640,9000,6465819914,4,5⟩,⟨227,227,9040,9040,11476468142,1,1⟩],
  [⟨3,55,429,2160,4181250958,4,1⟩,⟨56,227,2200,9040,13077847213,1,1⟩],
  [⟨4,155,495,6160,8039608230,5,1⟩,⟨156,227,6200,9040,14710657810,1,1⟩],
  [⟨4,227,561,9040,19310402985,4,1⟩],
  [⟨4,227,627,9040,21322292858,4,4⟩],
  [⟨5,227,693,9040,23383465098,4,4⟩],
  [⟨5,227,759,9040,25497552257,4,4⟩],
  [⟨5,227,825,9040,30088067485,4,1⟩],
  [⟨6,227,891,9040,32487085611,4,1⟩],
  [⟨6,227,957,9040,34949457304,4,1⟩],
  [⟨6,227,1023,9040,37478106798,4,1⟩],
  [⟨7,227,1089,9040,40075770198,4,1⟩],
  [⟨7,227,1155,9040,42745001095,4,1⟩],
  [⟨7,227,1221,9040,45488176857,4,1⟩],
  [⟨8,227,1287,9040,48307505479,4,1⟩],
  [⟨8,227,1353,9040,51205032867,4,1⟩],
  [⟨8,227,1419,9040,54182650422,4,1⟩],
  [⟨9,227,1485,9040,57242102807,4,1⟩],
  [⟨9,227,1551,9040,60384995791,4,1⟩],
  [⟨9,227,1617,9040,63612804070,4,1⟩],
  [⟨10,227,1683,9040,66926878975,4,1⟩],
  [⟨10,227,1749,9040,70328456019,4,1⟩],
  [⟨10,227,1815,9040,79050056777,4,1⟩],
  [⟨11,227,1881,9040,82826571740,4,1⟩],
  [⟨11,227,1947,9040,86696068992,4,1⟩],
  [⟨11,227,2013,9040,90659486893,4,1⟩],
  [⟨12,227,2079,9040,94717677643,4,1⟩],
  [⟨12,227,2145,9040,98871412959,4,1⟩],
  [⟨12,227,2211,9040,103121389457,4,1⟩],
  [⟨13,227,2277,9040,107468233733,4,1⟩],
  [⟨13,227,2343,9040,111912507152,4,1⟩],
  [⟨13,227,2409,9040,116454710340,4,1⟩],
  [⟨14,227,2475,9040,121095287395,4,1⟩],
  [⟨14,227,2541,9040,125834629819,5,1⟩],
  [⟨14,227,2607,9040,130673080195,5,1⟩],
  [⟨15,227,2673,9040,135610935608,5,1⟩],
  [⟨15,227,2739,9040,140648450830,5,1⟩],
  [⟨15,227,2805,9040,145785841274,5,1⟩],
  [⟨16,227,2871,9040,151023285746,5,1⟩],
  [⟨16,227,2937,9040,156360928993,5,1⟩],
  [⟨16,227,9040,9040,137233353816,1,1⟩],
  [⟨17,227,9040,9040,141930829980,1,1⟩],
  [⟨17,227,9040,9040,146713506241,1,1⟩],
  [⟨17,227,9040,9040,156218251550,1,1⟩],
  [⟨18,227,9040,9040,161291645492,1,1⟩],
  [⟨18,227,9040,9040,166451875773,1,1⟩],
  [⟨18,227,9040,9040,171698923709,1,1⟩],
  [⟨19,227,9040,9040,177032753154,1,1⟩],
  [⟨19,227,9040,9040,182453311624,1,1⟩],
  [⟨19,227,9040,9040,187960531332,1,1⟩],
  [⟨20,227,9040,9040,193554330145,1,1⟩],
  [⟨20,227,9040,9040,199234612480,1,1⟩],
  [⟨20,227,9040,9040,205001270119,1,1⟩],
  [⟨21,227,9040,9040,210854182976,1,1⟩],
  [⟨21,227,9040,9040,216793219798,1,1⟩],
  [⟨21,227,9040,9040,222818238821,1,1⟩],
  [⟨22,227,9040,9040,228929088377,1,1⟩],
  [⟨22,227,9040,9040,235125607449,1,1⟩],
  [⟨22,227,9040,9040,241407626192,1,1⟩],
  [⟨23,227,9040,9040,247774966417,1,1⟩],
  [⟨23,227,9040,9040,254227442034,1,1⟩],
  [⟨23,227,9040,9040,260764859469,1,1⟩],
  [⟨24,227,4455,9040,315250774882,7,1⟩],
  [⟨24,227,4521,9040,323158002224,7,1⟩],
  [⟨24,227,4587,9040,331164643161,7,1⟩],
  [⟨25,227,4653,9040,339270438366,7,1⟩],
  [⟨25,227,4719,9040,347475121647,7,1⟩],
  [⟨25,227,4785,9040,355778420251,7,1⟩],
  [⟨26,227,4851,9040,364180055160,8,1⟩],
  [⟨26,227,4917,9040,372679741354,8,1⟩],
  [⟨26,227,4983,9040,381277188064,8,1⟩],
  [⟨27,227,5049,9040,389972099005,8,1⟩],
  [⟨27,227,5115,9040,398764172589,8,1⟩],
  [⟨27,227,5181,9040,407653102126,9,1⟩],
  [⟨28,227,5247,9040,416638576012,9,1⟩],
  [⟨28,227,5313,9040,425720277904,9,1⟩],
  [⟨28,227,5379,9040,434897886876,10,1⟩],
  [⟨29,227,5445,9040,447224890535,10,1⟩],
  [⟨29,227,9040,9040,387317351848,1,1⟩],
  [⟨29,227,9040,9040,395391836263,1,1⟩],
  [⟨30,227,9040,9040,403546991096,1,1⟩],
  [⟨30,227,9040,9040,411782525464,1,1⟩],
  [⟨30,227,9040,9040,420098145198,1,1⟩],
  [⟨31,227,9040,9040,428493552922,8,1⟩],
  [⟨31,227,9040,9040,436968448137,9,1⟩],
  [⟨31,227,9040,9040,445522527292,9,1⟩],
  [⟨32,227,9040,9040,454155483850,9,1⟩],
  [⟨32,227,9040,9040,462867008356,10,1⟩]]
def far : List (List Window) := [
  [⟨1,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨13,118,0,0,0,0,0⟩],
  [⟨13,118,2343,4680,46930761371,4,1⟩],
  [⟨13,118,2409,4680,48623853962,4,1⟩],
  [⟨14,118,2475,4680,50345127410,4,1⟩],
  [⟨14,118,2541,4680,52094686213,4,1⟩],
  [⟨14,118,2607,4680,53872614854,4,1⟩],
  [⟨15,118,2673,4680,55678978685,4,1⟩],
  [⟨15,118,2739,4680,57513824774,4,1⟩],
  [⟨15,118,2805,4680,59377182719,4,1⟩],
  [⟨16,118,2871,4680,61269065420,1,1⟩],
  [⟨16,118,2937,4680,63189469819,1,1⟩],
  [⟨16,118,3003,4680,65138377603,1,1⟩],
  [⟨17,118,3069,4680,67115755870,1,1⟩],
  [⟨17,118,3135,4680,69121557768,1,1⟩]]
theorem valid : Trimmed firm5x10f11800 227 95 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x10f11800

def firm5x10f23500 : Trial := ⟨2133,10,5,7,[29, 26, 22, 19, 13, 7]⟩
namespace Passfirm5x10f23500
def home : List (List Window) := [
  [⟨30,80,1160,3160,1181243295,4,1⟩,⟨81,165,3200,6560,3053042936,1,1⟩],
  [⟨27,127,1040,5040,2087809465,4,1⟩,⟨128,165,5080,6560,4270809625,1,1⟩],
  [⟨23,26,880,1000,1204660519,4,1⟩,⟨27,165,1040,6560,3068669788,1,1⟩],
  [⟨20,102,760,4040,2945559338,4,1⟩,⟨103,165,4080,6560,6721780861,1,1⟩],
  [⟨14,21,520,800,1571317566,4,1⟩,⟨22,165,840,6560,7964164387,1,1⟩],
  [⟨8,22,363,840,2195774193,4,1⟩,⟨23,165,880,6560,9222128689,1,1⟩],
  [⟨3,55,429,2160,3957907311,4,1⟩,⟨56,165,2200,6560,10498438477,1,1⟩],
  [⟨4,165,495,6560,13907150640,4,1⟩],
  [⟨4,165,561,6560,15464093097,4,1⟩],
  [⟨4,165,627,6560,17051244553,4,1⟩],
  [⟨5,165,693,6560,18671164965,4,1⟩],
  [⟨5,165,759,6560,20326279944,4,1⟩],
  [⟨5,165,825,6560,23970138389,4,1⟩],
  [⟨6,165,891,6560,25838410856,4,1⟩],
  [⟨6,165,957,6560,27748874862,4,1⟩],
  [⟨6,165,1023,6560,29703511563,4,1⟩],
  [⟨7,165,1089,6560,31704184499,4,1⟩],
  [⟨7,165,1155,6560,33752642323,4,1⟩],
  [⟨7,165,1221,6560,35850521887,4,1⟩],
  [⟨8,165,1287,6560,37999351645,4,1⟩],
  [⟨8,165,1353,6560,40200555336,4,1⟩],
  [⟨8,165,1419,6560,42455455894,4,1⟩],
  [⟨9,165,1485,6560,44765279530,4,1⟩],
  [⟨9,165,1551,6560,47131159919,4,1⟩],
  [⟨9,165,1617,6560,49554142464,4,1⟩],
  [⟨10,165,1683,6560,52035188566,4,1⟩],
  [⟨10,165,1749,6560,54575179882,4,1⟩],
  [⟨10,165,1815,6560,61365619717,4,1⟩],
  [⟨11,165,1881,6560,64179775017,4,1⟩],
  [⟨11,165,1947,6560,67056555392,4,1⟩],
  [⟨11,165,2013,6560,69996627211,4,1⟩],
  [⟨12,165,2079,6560,73000594899,4,1⟩],
  [⟨12,165,2145,6560,76069004396,4,1⟩],
  [⟨12,165,2211,6560,79202346470,4,1⟩],
  [⟨13,165,2277,6560,82401059905,4,1⟩],
  [⟨13,165,2343,6560,85665534531,4,1⟩],
  [⟨13,165,2409,6560,88996114110,4,1⟩],
  [⟨14,165,2475,6560,92393099079,4,1⟩],
  [⟨14,165,2541,6560,95856749135,4,1⟩],
  [⟨14,165,2607,6560,99387285691,4,1⟩],
  [⟨15,165,2673,6560,102984894179,4,1⟩],
  [⟨15,165,2739,6560,106649726222,4,1⟩],
  [⟨15,165,2805,6560,110381901680,4,1⟩],
  [⟨16,165,2871,6560,114181510555,4,1⟩],
  [⟨16,165,2937,6560,118048614797,4,1⟩],
  [⟨16,165,3003,6560,121983249975,5,1⟩],
  [⟨17,165,3069,6560,125985426849,5,1⟩],
  [⟨17,165,3135,6560,130055132843,5,1⟩],
  [⟨17,165,3201,6560,138480109171,5,1⟩],
  [⟨18,165,3267,6560,142790628549,5,1⟩],
  [⟨18,165,3333,6560,147169726659,5,1⟩],
  [⟨18,165,3399,6560,151617320513,5,1⟩],
  [⟨19,165,3465,6560,156133308912,5,1⟩],
  [⟨19,165,3531,6560,160717573446,5,1⟩],
  [⟨19,165,3597,6560,165369979419,5,1⟩],
  [⟨20,165,3663,6560,170090376722,5,1⟩],
  [⟨20,165,3729,6560,174878600636,5,1⟩],
  [⟨20,165,3795,6560,179734472588,5,1⟩],
  [⟨21,165,3861,6560,184657800848,5,1⟩],
  [⟨21,165,3927,6560,189648381189,5,1⟩],
  [⟨21,165,3993,6560,194705997489,5,1⟩],
  [⟨22,165,4059,6560,199830422300,6,1⟩],
  [⟨22,165,4125,6560,205021417376,6,1⟩],
  [⟨22,165,4191,6560,210278734162,6,1⟩],
  [⟨23,165,4257,6560,215602114253,6,1⟩],
  [⟨23,165,4323,6560,220991289817,6,1⟩],
  [⟨23,165,4389,6560,226445983993,6,1⟩]]
def far : List (List Window) := [
  [⟨1,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,2211,4680,42009591418,4,1⟩],
  [⟨13,118,2277,4680,43614786735,4,1⟩],
  [⟨13,118,2343,4680,45248570898,4,1⟩],
  [⟨13,118,2409,4680,46911072499,4,1⟩],
  [⟨14,118,2475,4680,48602398049,4,1⟩],
  [⟨14,118,2541,4680,50322633026,4,1⟩],
  [⟨14,118,2607,4680,52071842873,4,1⟩],
  [⟨15,118,2673,4680,53850073955,4,1⟩],
  [⟨15,118,2739,4680,55657354470,4,1⟩],
  [⟨15,118,2805,4680,57493695313,4,1⟩],
  [⟨16,118,2871,4680,59359090902,4,1⟩],
  [⟨16,118,2937,4680,61253519950,4,1⟩],
  [⟨16,118,3003,4680,63176946211,4,1⟩],
  [⟨17,118,3069,4680,65129319170,1,1⟩],
  [⟨17,118,3135,4680,67110574705,1,1⟩]]
theorem valid : Trimmed firm5x10f23500 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x10f23500

def firm5x11f11800 : Trial := ⟨2386,11,5,16,[28, 25, 22, 18, 13, 6]⟩
namespace Passfirm5x11f11800
def home : List (List Window) := [
  [⟨29,74,1120,2920,1201007868,4,1⟩,⟨75,228,2960,9080,3798673841,1,1⟩],
  [⟨26,117,1000,4640,2118214015,4,1⟩,⟨118,228,4680,9080,5314272209,1,1⟩],
  [⟨23,126,880,5000,2829368722,4,1⟩,⟨127,228,5040,9080,6835818552,1,1⟩],
  [⟨19,95,720,3760,3002822648,4,1⟩,⟨96,228,3800,9080,8370914082,1,1⟩],
  [⟨14,74,520,2920,3133967388,4,1⟩,⟨75,228,2960,9080,9924970049,1,1⟩],
  [⟨7,13,363,480,1787848830,4,1⟩,⟨14,226,520,9000,6465819914,4,5⟩,⟨227,228,9040,9080,11502582281,1,1⟩],
  [⟨3,73,429,2880,4829663628,4,1⟩,⟨74,228,2920,9080,13107927739,1,1⟩],
  [⟨4,171,495,6800,8474715235,5,4⟩,⟨172,228,6840,9080,14744904271,1,1⟩],
  [⟨4,228,561,9080,19355953024,4,1⟩],
  [⟨4,228,627,9080,21373302355,4,4⟩],
  [⟨5,228,693,9080,23440243038,4,4⟩],
  [⟨5,228,759,9080,25560428662,4,4⟩],
  [⟨5,228,825,9080,30162739044,4,1⟩],
  [⟨6,228,891,9080,32568958517,4,1⟩],
  [⟨6,228,957,9080,35038921119,4,1⟩],
  [⟨6,228,1023,9080,37575566512,4,1⟩],
  [⟨7,228,1089,9080,40181644769,4,1⟩],
  [⟨7,228,1155,9080,42859722074,4,1⟩],
  [⟨7,228,1221,9080,45612187093,4,1⟩],
  [⟨8,228,1287,9080,48441257923,4,1⟩],
  [⟨8,228,1353,9080,51348989459,4,1⟩],
  [⟨8,228,1419,9080,54337281071,4,1⟩],
  [⟨9,228,1485,9080,57407884465,4,1⟩],
  [⟨9,228,1551,9080,60562411605,4,1⟩],
  [⟨9,228,1617,9080,63802342620,4,1⟩],
  [⟨10,228,1683,9080,67129033590,4,1⟩],
  [⟨10,228,1749,9080,70543724162,4,1⟩],
  [⟨10,228,1815,9080,79291417174,4,1⟩],
  [⟨11,228,1881,9080,83082629643,4,1⟩],
  [⟨11,228,1947,9080,86967349461,4,1⟩],
  [⟨11,228,2013,9080,90946517794,4,1⟩],
  [⟨12,228,2079,9080,95020989271,4,1⟩],
  [⟨12,228,2145,9080,99191537707,4,1⟩],
  [⟨12,228,2211,9080,103458861527,4,1⟩],
  [⟨13,228,2277,9080,107823588881,4,1⟩],
  [⟨13,228,2343,9080,112286282464,4,1⟩],
  [⟨13,228,2409,9080,116847444037,4,1⟩],
  [⟨14,228,2475,9080,121507518664,4,1⟩],
  [⟨14,228,2541,9080,126266898669,5,1⟩],
  [⟨14,228,2607,9080,131125927332,5,1⟩],
  [⟨15,228,2673,9080,136084902324,5,1⟩],
  [⟨15,228,2739,9080,141144078913,5,1⟩],
  [⟨15,228,2805,9080,146303672933,5,1⟩],
  [⟨16,228,2871,9080,151563863543,5,1⟩],
  [⟨16,228,2937,9080,156924795789,5,1⟩],
  [⟨16,228,3003,9080,162386582969,5,1⟩],
  [⟨17,228,3069,9080,167949308831,5,1⟩],
  [⟨17,228,9080,9080,147253786438,1,1⟩],
  [⟨17,228,3201,9080,184860273817,5,1⟩],
  [⟨18,228,3267,9080,190868387187,5,1⟩],
  [⟨18,228,9080,9080,167072529379,1,1⟩],
  [⟨18,228,9080,9080,172343043161,1,1⟩],
  [⟨19,228,9080,9080,177700810464,1,1⟩],
  [⟨19,228,9080,9080,183145778927,1,1⟩],
  [⟨19,228,9080,9080,188677880889,1,1⟩],
  [⟨20,228,9080,9080,194297034343,1,1⟩],
  [⟨20,228,9080,9080,200003143832,1,1⟩],
  [⟨20,228,9080,9080,205796101273,1,1⟩],
  [⟨21,228,9080,9080,211675786718,1,1⟩],
  [⟨21,228,9080,9080,217642069064,1,1⟩],
  [⟨21,228,9080,9080,223694806702,1,1⟩],
  [⟨22,228,9080,9080,229833848128,1,1⟩],
  [⟨22,228,9080,9080,236059032500,1,1⟩],
  [⟨22,228,9080,9080,242370190162,1,1⟩],
  [⟨23,228,9080,9080,248767143121,1,1⟩],
  [⟨23,228,9080,9080,255249705498,1,1⟩],
  [⟨23,228,4389,9080,308684499138,7,1⟩],
  [⟨24,228,4455,9080,316528651779,7,1⟩],
  [⟨24,228,4521,9080,324473029846,7,1⟩],
  [⟨24,228,4587,9080,332517381525,7,1⟩],
  [⟨25,228,4653,9080,340661447813,7,1⟩],
  [⟨25,228,4719,9080,348904962857,7,1⟩],
  [⟨25,228,4785,9080,357247654258,7,1⟩],
  [⟨26,228,4851,9080,365689243369,7,1⟩],
  [⟨26,228,4917,9080,374229445557,8,1⟩],
  [⟨26,228,4983,9080,382867970458,8,1⟩],
  [⟨27,228,5049,9080,391604522203,8,1⟩],
  [⟨27,228,5115,9080,400438799641,8,1⟩],
  [⟨27,228,5181,9080,409370496532,8,1⟩],
  [⟨28,228,5247,9080,418399301742,9,1⟩],
  [⟨28,228,5313,9080,427524899409,9,1⟩],
  [⟨28,228,5379,9080,436746969108,9,1⟩],
  [⟨29,228,5445,9080,449129961530,9,1⟩],
  [⟨29,228,5511,9080,458600223205,10,1⟩],
  [⟨29,228,5577,9080,468166504585,10,1⟩],
  [⟨30,228,5643,9080,477828467270,10,1⟩],
  [⟨30,228,5709,9080,487585768890,11,1⟩],
  [⟨30,228,9080,9080,421913254398,1,1⟩],
  [⟨31,228,9080,9080,430349972222,1,1⟩],
  [⟨31,228,9080,9080,438866663419,8,1⟩],
  [⟨31,228,9080,9080,447463024983,9,1⟩],
  [⟨32,228,9080,9080,456138750940,9,1⟩],
  [⟨32,228,9080,9080,464893532410,9,1⟩]]
def far : List (List Window) := [
  [⟨1,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨12,118,0,0,0,0,0⟩],
  [⟨13,118,0,0,0,0,0⟩],
  [⟨13,118,2343,4680,46930761371,4,1⟩],
  [⟨13,118,2409,4680,48623853962,4,1⟩],
  [⟨14,118,2475,4680,50345127410,4,1⟩],
  [⟨14,118,2541,4680,52094686213,4,1⟩],
  [⟨14,118,2607,4680,53872614854,4,1⟩],
  [⟨15,118,2673,4680,55678978685,4,1⟩],
  [⟨15,118,2739,4680,57513824774,4,1⟩],
  [⟨15,118,2805,4680,59377182719,1,1⟩],
  [⟨16,118,2871,4680,61269065420,1,1⟩],
  [⟨16,118,2937,4680,63189469819,1,1⟩],
  [⟨16,118,3003,4680,65138377603,1,1⟩],
  [⟨17,118,3069,4680,67115755870,1,1⟩],
  [⟨17,118,3135,4680,69121557768,1,1⟩]]
theorem valid : Trimmed firm5x11f11800 228 95 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x11f11800

def firm5x11f23500 : Trial := ⟨1937,11,5,8,[28, 25, 22, 18, 12, 6]⟩
namespace Passfirm5x11f23500
def home : List (List Window) := [
  [⟨29,77,1120,3040,1104153493,4,1⟩,⟨78,165,3080,6560,2909493609,1,1⟩],
  [⟨26,119,1000,4720,1925741206,4,1⟩,⟨120,165,4760,6560,4070525173,1,1⟩],
  [⟨23,124,880,4920,2531295618,5,1⟩,⟨125,165,4960,6560,5235424860,1,1⟩],
  [⟨19,95,720,3760,2709237836,4,1⟩,⟨96,165,3800,6560,6409656950,1,1⟩],
  [⟨13,17,480,640,1347064202,4,1⟩,⟨18,165,680,6560,4269008159,4,1⟩],
  [⟨7,19,363,720,1945486459,4,1⟩,⟨20,165,760,6560,8800645810,1,1⟩],
  [⟨3,68,429,2680,4208469149,4,1⟩,⟨69,165,2720,6560,10023428760,1,1⟩],
  [⟨4,165,495,6560,13285050253,4,1⟩],
  [⟨4,165,561,6560,14781074349,4,1⟩],
  [⟨4,165,627,6560,16308535633,4,1⟩],
  [⟨5,165,693,6560,17870067892,4,1⟩],
  [⟨5,165,759,6560,19468158839,4,1⟩],
  [⟨5,165,825,6560,22965237468,4,1⟩],
  [⟨6,165,891,6560,24773203174,4,1⟩],
  [⟨6,165,957,6560,26624884466,4,1⟩],
  [⟨6,165,1023,6560,28522287053,4,1⟩],
  [⟨7,165,1089,6560,30467289585,4,1⟩],
  [⟨7,165,1155,6560,32461647115,4,1⟩],
  [⟨7,165,1221,6560,34506994939,4,1⟩],
  [⟨8,165,1287,6560,36604852801,4,1⟩],
  [⟨8,165,1353,6560,38756629362,4,1⟩],
  [⟨8,165,1419,6560,40963626891,4,1⟩],
  [⟨9,165,1485,6560,43227046097,4,1⟩],
  [⟨9,165,1551,6560,45547991032,4,1⟩],
  [⟨9,165,1617,6560,47927474025,4,1⟩],
  [⟨10,165,1683,6560,50366420577,4,1⟩],
  [⟨10,165,1749,6560,52865674184,4,1⟩],
  [⟨10,165,1815,6560,59433451630,4,1⟩],
  [⟨11,165,1881,6560,62204195101,4,1⟩],
  [⟨11,165,1947,6560,65038901569,4,1⟩],
  [⟨11,165,2013,6560,67938195755,4,1⟩],
  [⟨12,165,2079,6560,70902639885,4,1⟩],
  [⟨12,165,2145,6560,73932737447,4,1⟩],
  [⟨12,165,2211,6560,77028936776,4,1⟩],
  [⟨13,165,2277,6560,80191634465,4,1⟩],
  [⟨13,165,2343,6560,83421178594,4,1⟩],
  [⟨13,165,2409,6560,86717871778,4,1⟩],
  [⟨14,165,2475,6560,90081974047,4,1⟩],
  [⟨14,165,2541,6560,93513705553,4,1⟩],
  [⟨14,165,2607,6560,97013249106,4,1⟩],
  [⟨15,165,2673,6560,100580752555,4,1⟩],
  [⟨15,165,2739,6560,104216331016,4,1⟩],
  [⟨15,165,2805,6560,107920068949,5,1⟩],
  [⟨16,165,2871,6560,111692022106,5,1⟩],
  [⟨16,165,2937,6560,115532219334,5,1⟩],
  [⟨16,165,3003,6560,119440664263,5,1⟩],
  [⟨17,165,3069,6560,123417336876,5,1⟩],
  [⟨17,165,3135,6560,127462194967,5,1⟩],
  [⟨17,165,3201,6560,135709314926,5,1⟩],
  [⟨18,165,3267,6560,139994275397,5,1⟩],
  [⟨18,165,3333,6560,144348428665,5,1⟩],
  [⟨18,165,3399,6560,148771665392,5,1⟩],
  [⟨19,165,3465,6560,153263859066,5,1⟩],
  [⟨19,165,3531,6560,157824866981,5,1⟩],
  [⟨19,165,3597,6560,162454531131,5,1⟩],
  [⟨20,165,3663,6560,167152679048,5,1⟩],
  [⟨20,165,3729,6560,171919124579,5,1⟩],
  [⟨20,165,3795,6560,176753668609,5,1⟩],
  [⟨21,165,3861,6560,181656099725,6,1⟩],
  [⟨21,165,3927,6560,186626194844,6,1⟩],
  [⟨21,165,3993,6560,191663719783,6,1⟩],
  [⟨22,165,4059,6560,196768429800,6,1⟩],
  [⟨22,165,4125,6560,201940070084,6,1⟩],
  [⟨22,165,4191,6560,207178376223,6,1⟩],
  [⟨23,165,4257,6560,212483074624,6,1⟩],
  [⟨23,165,4323,6560,217853882914,6,1⟩],
  [⟨23,165,4389,6560,223290510307,7,1⟩]]
def far : List (List Window) := [
  [⟨1,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨2,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨3,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨4,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨5,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨6,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨7,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨8,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨9,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨10,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨11,118,0,0,0,0,0⟩],
  [⟨12,118,2079,4680,37637178837,4,1⟩],
  [⟨12,118,2145,4680,39159713489,4,1⟩],
  [⟨12,118,2211,4680,40711107237,4,1⟩],
  [⟨13,118,2277,4680,42291519155,4,1⟩],
  [⟨13,118,2343,4680,43901083812,4,1⟩],
  [⟨13,118,2409,4680,45539912499,4,1⟩],
  [⟨14,118,2475,4680,47208094402,4,1⟩],
  [⟨14,118,2541,4680,48905697721,4,1⟩],
  [⟨14,118,2607,4680,50632770737,4,1⟩],
  [⟨15,118,2673,4680,52389342819,4,1⟩],
  [⟨15,118,2739,4680,54175425383,4,1⟩],
  [⟨15,118,2805,4680,55991012800,4,1⟩],
  [⟨16,118,2871,4680,57836083251,4,1⟩],
  [⟨16,118,2937,4680,59710599535,4,1⟩],
  [⟨16,118,3003,4680,61614509825,4,1⟩],
  [⟨17,118,3069,4680,63547748389,4,1⟩],
  [⟨17,118,3135,4680,65510236259,4,1⟩]]
theorem valid : Trimmed firm5x11f23500 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x11f23500

end Aster71.Tests
end
end UnitFirm5List1

section UnitFirm5List2
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm5x12f11800 : Trial := ⟨2313,12,5,17,[27, 24, 21, 17, 12, 5]⟩
namespace Passfirm5x12f11800
def home : List (List Window) := [
  [⟨28,72,1080,2840,1166223641,4,1⟩,⟨73,229,2880,9120,3748392025,1,1⟩],
  [⟨25,115,960,4560,2067623091,5,1⟩,⟨116,229,4600,9120,5244212973,1,1⟩],
  [⟨22,124,840,4920,2763674722,5,1⟩,⟨125,229,4960,9120,6746298058,1,1⟩],
  [⟨18,93,680,3680,2925350742,4,1⟩,⟨94,229,3720,9120,8262293984,1,1⟩],
  [⟨13,72,480,2840,3043736684,4,1⟩,⟨73,229,2880,9120,9797680835,1,1⟩],
  [⟨6,11,363,400,1621023527,4,1⟩,⟨12,219,440,8720,6710906244,4,4⟩,⟨220,229,8760,9120,11357127272,1,1⟩],
  [⟨3,91,429,3600,5327361757,5,1⟩,⟨92,229,3640,9120,12944880904,1,1⟩],
  [⟨4,185,495,7360,8717686609,5,4⟩,⟨186,229,7400,9120,14564905474,1,1⟩],
  [⟨4,229,561,9120,19124572015,4,4⟩],
  [⟨4,229,627,9120,21123647763,4,4⟩],
  [⟨5,229,693,9120,23173257426,4,4⟩],
  [⟨5,229,759,9120,25277101183,4,4⟩],
  [⟨5,229,825,9120,29832336721,4,1⟩],
  [⟨6,229,891,9120,32222213707,4,1⟩],
  [⟨6,229,957,9120,34676947963,4,1⟩],
  [⟨6,229,1023,9120,37199500701,4,1⟩],
  [⟨7,229,1089,9120,39792637413,4,1⟩],
  [⟨7,229,1155,9120,42458934112,4,1⟩],
  [⟨7,229,1221,9120,45200784270,4,1⟩],
  [⟨8,229,1287,9120,48020406324,4,1⟩],
  [⟨8,229,1353,9120,50919851593,4,1⟩],
  [⟨8,229,1419,9120,53901012493,4,1⟩],
  [⟨9,229,1485,9120,56965630891,4,1⟩],
  [⟨9,229,1551,9120,60115306499,4,1⟩],
  [⟨9,229,1617,9120,63351505204,4,1⟩],
  [⟨10,229,1683,9120,66675567252,4,1⟩],
  [⟨10,229,1749,9120,70088715207,4,1⟩],
  [⟨10,229,1815,9120,78775141351,4,1⟩],
  [⟨11,229,1881,9120,82565522856,4,1⟩],
  [⟨11,229,1947,9120,86450508925,4,1⟩],
  [⟨11,229,2013,9120,90431021831,4,1⟩],
  [⟨12,229,2079,9120,94507897056,4,1⟩],
  [⟨12,229,2145,9120,98681889180,4,1⟩],
  [⟨12,229,2211,9120,102953677444,4,1⟩],
  [⟨13,229,2277,9120,107323870990,4,1⟩],
  [⟨13,229,2343,9120,111793013783,4,1⟩],
  [⟨13,229,2409,9120,116361589208,4,1⟩],
  [⟨14,229,2475,9120,121030024379,4,1⟩],
  [⟨14,229,2541,9120,125798694147,5,1⟩],
  [⟨14,229,2607,9120,130667924835,5,1⟩],
  [⟨15,229,2673,9120,135637997706,5,1⟩],
  [⟨15,229,2739,9120,140709152188,5,1⟩],
  [⟨15,229,2805,9120,145881588855,5,1⟩],
  [⟨16,229,2871,9120,151155472199,5,1⟩],
  [⟨16,229,2937,9120,156530933181,5,1⟩],
  [⟨16,229,9120,9120,137410780932,1,1⟩],
  [⟨17,229,3069,9120,167586958314,5,1⟩],
  [⟨17,229,9120,9120,146960834104,1,1⟩],
  [⟨17,229,9120,9120,156478382784,1,1⟩],
  [⟨18,229,3267,9120,190515405614,5,1⟩],
  [⟨18,229,9120,9120,166789429201,1,1⟩],
  [⟨18,229,9120,9120,172076895054,1,1⟩],
  [⟨19,229,9120,9120,177452268753,1,1⟩],
  [⟨19,229,9120,9120,182915489666,1,1⟩],
  [⟨19,229,9120,9120,188466482252,1,1⟩],
  [⟨20,229,9120,9120,194105157011,1,1⟩],
  [⟨20,229,9120,9120,199831411358,1,1⟩],
  [⟨20,229,9120,9120,205645130432,1,1⟩],
  [⟨21,229,9120,9120,211546187848,1,1⟩],
  [⟨21,229,9120,9120,217534446384,1,1⟩],
  [⟨21,229,9120,9120,223609758628,1,1⟩],
  [⟨22,229,9120,9120,229771967563,1,1⟩],
  [⟨22,229,9120,9120,236020907122,1,1⟩],
  [⟨22,229,9120,9120,242356402688,1,1⟩],
  [⟨23,229,4257,9120,293310959750,6,1⟩],
  [⟨23,229,4323,9120,300983988935,6,1⟩],
  [⟨23,229,4389,9120,308758395393,7,1⟩],
  [⟨24,229,4455,9120,316633938088,7,1⟩],
  [⟨24,229,4521,9120,324610368295,7,1⟩],
  [⟨24,229,4587,9120,332687429980,7,1⟩],
  [⟨25,229,4653,9120,340864860147,7,1⟩],
  [⟨25,229,4719,9120,349142389167,7,1⟩],
  [⟨25,229,4785,9120,357519741075,7,1⟩],
  [⟨26,229,4851,9120,365996633852,8,1⟩],
  [⟨26,229,4917,9120,374572779683,8,1⟩],
  [⟨26,229,4983,9120,383247885202,8,1⟩],
  [⟨27,229,5049,9120,392021651709,8,1⟩],
  [⟨27,229,5115,9120,400893775385,8,1⟩],
  [⟨27,229,5181,9120,409863947480,9,1⟩],
  [⟨28,229,5247,9120,418931854494,9,1⟩],
  [⟨28,229,5313,9120,428097178347,9,1⟩],
  [⟨28,229,5379,9120,437359596526,9,1⟩],
  [⟨29,229,5445,9120,449774091892,9,1⟩],
  [⟨29,229,5511,9120,459286109476,10,1⟩],
  [⟨29,229,5577,9120,468894768191,10,1⟩],
  [⟨30,229,5643,9120,478599727987,10,1⟩],
  [⟨30,229,5709,9120,488400644957,11,1⟩],
  [⟨30,229,9120,9120,422641926319,8,1⟩],
  [⟨31,229,9120,9120,431116682677,8,1⟩],
  [⟨31,229,9120,9120,439671933394,9,1⟩],
  [⟨31,229,9120,9120,448307374500,9,1⟩],
  [⟨32,229,9120,9120,457022699129,9,1⟩],
  [⟨32,229,9120,9120,465817597582,10,1⟩],
  [⟨32,229,9120,9120,474691757381,10,11⟩],
  [⟨33,229,9120,9120,483644863321,11,12⟩],
  [⟨33,229,9120,9120,492676597522,11,13⟩]]
def far : List (List Window) := [
  [⟨1,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨13,117,0,0,0,0,0⟩],
  [⟨13,117,2343,4640,46183362666,4,1⟩],
  [⟨13,117,2409,4640,47855050919,4,1⟩],
  [⟨14,117,2475,4640,49554747460,4,1⟩],
  [⟨14,117,2541,4640,51282549242,4,1⟩],
  [⟨14,117,2607,4640,53038533327,4,1⟩],
  [⟨15,117,2673,4640,54822757772,1,1⟩],
  [⟨15,117,2739,4640,56635262490,1,1⟩],
  [⟨15,117,2805,4640,58476070058,1,1⟩],
  [⟨16,117,2871,4640,60345186497,1,1⟩],
  [⟨16,117,2937,4640,62242602012,1,1⟩],
  [⟨16,117,3003,4640,64168291697,1,1⟩],
  [⟨17,117,3069,4640,66122216198,1,1⟩],
  [⟨17,117,3135,4640,68104322353,1,1⟩]]
theorem valid : Trimmed firm5x12f11800 229 98 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x12f11800

def firm5x12f23500 : Trial := ⟨1740,12,5,8,[27, 24, 21, 17, 11, 5]⟩
namespace Passfirm5x12f23500
def home : List (List Window) := [
  [⟨28,75,1080,2960,1032699302,4,1⟩,⟨76,165,3000,6560,2757692517,1,1⟩],
  [⟨25,113,960,4480,1778589183,4,1⟩,⟨114,165,4520,6560,3858757811,1,1⟩],
  [⟨22,117,840,4640,2330846830,5,1⟩,⟨118,165,4680,6560,4964306273,1,1⟩],
  [⟨18,90,680,3560,2500128538,5,1⟩,⟨91,165,3600,6560,6079815382,1,1⟩],
  [⟨12,15,440,560,1199306616,4,1⟩,⟨16,165,600,6560,4054852987,4,4⟩],
  [⟨6,16,363,600,1693241091,4,1⟩,⟨17,165,640,6560,8355616027,1,1⟩],
  [⟨3,79,429,3120,4317047944,4,1⟩,⟨80,165,3160,6560,9522148006,1,1⟩],
  [⟨4,165,495,6560,12628934001,4,1⟩],
  [⟨4,165,561,6560,14061178631,4,1⟩],
  [⟨4,165,627,6560,15526278270,4,1⟩],
  [⟨5,165,693,6560,17026946271,4,1⟩],
  [⟨5,165,759,6560,18565735482,4,1⟩],
  [⟨5,165,825,6560,21908813061,4,1⟩],
  [⟨6,165,891,6560,23654273500,4,1⟩],
  [⟨6,165,957,6560,25445177841,4,1⟩],
  [⟨6,165,1023,6560,27283552030,4,1⟩],
  [⟨7,165,1089,6560,29171283993,4,1⟩],
  [⟨7,165,1155,6560,31110128072,4,1⟩],
  [⟨7,165,1221,6560,33101709898,4,1⟩],
  [⟨8,165,1287,6560,35147531613,4,1⟩],
  [⟨8,165,1353,6560,37248977362,4,1⟩],
  [⟨8,165,1419,6560,39407318956,4,1⟩],
  [⟨9,165,1485,6560,41623721626,4,1⟩],
  [⟨9,165,1551,6560,43899249800,4,1⟩],
  [⟨9,165,1617,6560,46234872830,4,1⟩],
  [⟨10,165,1683,6560,48631470619,4,1⟩],
  [⟨10,165,1749,6560,51089839098,4,1⟩],
  [⟨10,165,1815,6560,57425954279,4,1⟩],
  [⟨11,165,1881,6560,60153190848,4,1⟩],
  [⟨11,165,1947,6560,62945817993,4,1⟩],
  [⟨11,165,2013,6560,65804410527,4,1⟩],
  [⟨12,165,2079,6560,68729480652,4,1⟩],
  [⟨12,165,2145,6560,71721482039,4,1⟩],
  [⟨12,165,2211,6560,74780813676,4,1⟩],
  [⟨13,165,2277,6560,77907823510,4,1⟩],
  [⟨13,165,2343,6560,81102811863,4,1⟩],
  [⟨13,165,2409,6560,84366034637,4,1⟩],
  [⟨14,165,2475,6560,87697706313,4,1⟩],
  [⟨14,165,2541,6560,91098002755,4,1⟩],
  [⟨14,165,2607,6560,94567063818,5,1⟩],
  [⟨15,165,2673,6560,98104995785,5,1⟩],
  [⟨15,165,2739,6560,101711873623,5,1⟩],
  [⟨15,165,2805,6560,105387743082,5,1⟩],
  [⟨16,165,2871,6560,109132622645,5,1⟩],
  [⟨16,165,2937,6560,112946505331,5,1⟩],
  [⟨16,165,3003,6560,116829360364,5,1⟩],
  [⟨17,165,3069,6560,120781134724,5,1⟩],
  [⟨17,165,3135,6560,124801754575,5,1⟩],
  [⟨17,165,3201,6560,132866171557,5,1⟩],
  [⟨18,165,3267,6560,137126205240,5,1⟩],
  [⟨18,165,3333,6560,141456046350,5,1⟩],
  [⟨18,165,3399,6560,145855557745,5,1⟩],
  [⟨19,165,3465,6560,150324586312,5,1⟩],
  [⟨19,165,3531,6560,154862963896,5,1⟩],
  [⟨19,165,3597,6560,159470508164,6,1⟩],
  [⟨20,165,3663,6560,164147023391,6,1⟩],
  [⟨20,165,3729,6560,168892301202,6,1⟩],
  [⟨20,165,3795,6560,173706121250,6,1⟩],
  [⟨21,165,3861,6560,178588251841,6,1⟩],
  [⟨21,165,3927,6560,183538450518,6,1⟩],
  [⟨21,165,3993,6560,188556464595,6,1⟩],
  [⟨22,165,4059,6560,193642031658,6,1⟩],
  [⟨22,165,4125,6560,198794880019,6,1⟩],
  [⟨22,165,4191,6560,204014729144,7,1⟩],
  [⟨23,165,4257,6560,209301290042,7,1⟩],
  [⟨23,165,4323,6560,214654265632,7,1⟩],
  [⟨23,165,4389,6560,220073351073,7,1⟩]]
def far : List (List Window) := [
  [⟨1,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,2013,4640,34672155871,4,1⟩],
  [⟨12,117,2079,4640,36128296686,4,1⟩],
  [⟨12,117,2145,4640,37613419538,4,1⟩],
  [⟨12,117,2211,4640,39127686571,4,1⟩],
  [⟨13,117,2277,4640,40671234177,4,1⟩],
  [⟨13,117,2343,4640,42244174372,4,1⟩],
  [⟨13,117,2409,4640,43846596099,4,1⟩],
  [⟨14,117,2475,4640,45478566469,4,1⟩],
  [⟨14,117,2541,4640,47140131938,4,1⟩],
  [⟨14,117,2607,4640,48831319417,4,1⟩],
  [⟨15,117,2673,4640,50552137324,4,1⟩],
  [⟨15,117,2739,4640,52302576574,4,1⟩],
  [⟨15,117,2805,4640,54082611505,4,1⟩],
  [⟨16,117,2871,4640,55892200758,4,1⟩],
  [⟨16,117,2937,4640,57731288094,4,1⟩],
  [⟨16,117,3003,4640,59599803160,4,1⟩],
  [⟨17,117,3069,4640,61497662214,4,1⟩],
  [⟨17,117,3135,4640,63424768793,4,1⟩]]
theorem valid : Trimmed firm5x12f23500 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x12f23500

def firm5x13f11800 : Trial := ⟨2799,13,5,19,[26, 23, 20, 16, 11, 4]⟩
namespace Passfirm5x13f11800
def home : List (List Window) := [
  [⟨27,74,1040,2920,1300757588,4,1⟩,⟨75,193,2960,7680,3783695869,1,1⟩],
  [⟨24,127,920,5040,2390383456,4,1⟩,⟨128,193,5080,7680,5291556068,1,1⟩],
  [⟨21,141,800,5600,3241583764,4,1⟩,⟨142,193,5640,7680,6802387544,1,1⟩],
  [⟨17,108,640,4280,3467508474,4,1⟩,⟨109,193,4320,7680,8322611378,1,1⟩],
  [⟨12,80,440,3160,3527407085,4,1⟩,⟨81,193,3200,7680,9856499912,1,1⟩],
  [⟨5,13,480,480,1683618025,4,1⟩,⟨14,193,520,7680,6418840006,4,1⟩],
  [⟨3,123,429,4880,6824702600,4,1⟩,⟨124,193,4920,7680,12978915852,1,1⟩],
  [⟨4,193,495,7680,9736569499,4,4⟩],
  [⟨4,193,561,7680,19092859915,4,1⟩],
  [⟨4,193,627,7680,21037189334,4,1⟩],
  [⟨5,193,693,7680,23018152134,4,1⟩],
  [⟨5,193,759,7680,25038543847,1,1⟩],
  [⟨5,193,825,7680,29516294911,1,1⟩],
  [⟨6,193,891,7680,31791324919,1,1⟩],
  [⟨6,193,957,7680,34113877640,1,1⟩],
  [⟨6,193,1023,7680,36486286855,1,1⟩],
  [⟨7,193,1089,7680,38910762822,1,1⟩],
  [⟨7,193,1155,7680,41389394447,1,1⟩],
  [⟨7,193,1221,7680,43924151801,1,1⟩],
  [⟨8,193,1287,7680,46516889004,1,1⟩],
  [⟨8,193,1353,7680,49169347421,1,1⟩],
  [⟨8,193,1419,7680,51883159154,4,1⟩],
  [⟨9,193,1485,7680,54659850758,4,1⟩],
  [⟨9,193,1551,7680,57500847151,4,1⟩],
  [⟨9,193,1617,7680,60407475648,4,1⟩],
  [⟨10,193,1683,7680,63380970082,4,1⟩],
  [⟨10,193,1749,7680,66422474975,4,1⟩],
  [⟨10,193,1815,7680,74700323907,4,1⟩],
  [⟨11,193,1881,7680,78068713419,4,1⟩],
  [⟨11,193,1947,7680,81509662346,4,1⟩],
  [⟨11,193,2013,7680,85024074063,4,1⟩],
  [⟨12,193,2079,7680,88612781027,4,1⟩],
  [⟨12,193,2145,7680,92276548381,4,1⟩],
  [⟨12,193,2211,7680,96016077451,4,1⟩],
  [⟨13,193,2277,7680,99832009126,4,1⟩],
  [⟨13,193,2343,7680,103724927126,4,1⟩],
  [⟨13,193,2409,7680,107695361128,4,1⟩],
  [⟨14,193,2475,7680,111743789766,4,1⟩],
  [⟨14,193,2541,7680,115870643490,4,1⟩],
  [⟨14,193,2607,7680,120076307297,4,1⟩],
  [⟨15,193,2673,7680,124361123319,4,1⟩],
  [⟨15,193,2739,7680,128725393282,4,1⟩],
  [⟨15,193,2805,7680,133169380830,4,1⟩],
  [⟨16,193,2871,7680,137693313727,4,1⟩],
  [⟨16,193,2937,7680,142297385929,4,1⟩],
  [⟨16,193,3003,7680,146981759543,4,1⟩],
  [⟨17,193,3069,7680,151746566669,4,1⟩],
  [⟨17,193,3135,7680,156591911130,4,1⟩],
  [⟨17,193,3201,7680,166761462912,4,1⟩],
  [⟨18,193,3267,7680,171895427801,4,1⟩],
  [⟨18,193,3333,7680,177111499986,4,1⟩],
  [⟨18,193,3399,7680,182409700783,4,1⟩],
  [⟨19,193,3465,7680,187790029430,4,1⟩],
  [⟨19,193,3531,7680,193252464302,4,1⟩],
  [⟨19,193,3597,7680,198796964044,4,1⟩],
  [⟨20,193,3663,7680,204423468640,5,1⟩],
  [⟨20,193,3729,7680,210131900411,5,1⟩],
  [⟨20,193,3795,7680,215922164952,5,1⟩],
  [⟨21,193,3861,7680,221794152006,5,1⟩],
  [⟨21,193,3927,7680,227747736288,5,1⟩],
  [⟨21,193,3993,7680,233782778250,5,1⟩],
  [⟨22,193,4059,7680,239899124803,5,1⟩],
  [⟨22,193,4125,7680,246096609984,5,1⟩],
  [⟨22,193,4191,7680,252375055594,5,1⟩],
  [⟨23,193,4257,7680,258734271780,5,1⟩],
  [⟨23,193,4323,7680,265174057589,5,1⟩],
  [⟨23,193,4389,7680,271694201482,5,1⟩],
  [⟨24,193,4455,7680,278294481818,5,1⟩],
  [⟨24,193,4521,7680,284974667303,5,1⟩],
  [⟨24,193,4587,7680,291734517413,5,1⟩],
  [⟨25,193,4653,7680,298573782790,5,1⟩],
  [⟨25,193,4719,7680,305492205606,5,1⟩],
  [⟨25,193,4785,7680,312489519917,6,1⟩],
  [⟨26,193,4851,7680,319565451975,6,1⟩],
  [⟨26,193,4917,7680,326719720541,6,1⟩],
  [⟨26,193,4983,7680,333952037158,6,1⟩],
  [⟨27,193,5049,7680,341262106424,6,1⟩],
  [⟨27,193,5115,7680,348649626232,6,1⟩],
  [⟨27,193,5181,7680,356114288005,6,1⟩]]
def far : List (List Window) := [
  [⟨1,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨13,117,0,0,0,0,0⟩],
  [⟨13,117,0,0,0,0,0⟩],
  [⟨13,117,0,0,0,0,0⟩],
  [⟨14,117,0,0,0,0,0⟩],
  [⟨14,117,0,0,0,0,0⟩],
  [⟨14,117,2607,4640,56361340195,1,1⟩],
  [⟨15,117,2673,4640,58199861574,1,1⟩],
  [⟨15,117,2739,4640,60065651356,1,1⟩],
  [⟨15,117,2805,4640,61958762046,1,1⟩],
  [⟨16,117,2871,4640,63879229480,1,1⟩],
  [⟨16,117,2937,4640,65827073478,1,1⟩],
  [⟨16,117,3003,4640,67802298482,1,1⟩],
  [⟨17,117,3069,4640,69804894160,1,1⟩],
  [⟨17,117,3135,4640,71834835986,1,1⟩]]
theorem valid : Trimmed firm5x13f11800 193 81 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x13f11800

def firm5x13f23500 : Trial := ⟨1544,13,5,9,[26, 23, 20, 16, 10, 4]⟩
namespace Passfirm5x13f23500
def home : List (List Window) := [
  [⟨27,71,1040,2800,946229405,4,1⟩,⟨72,165,2840,6560,2597874114,1,1⟩],
  [⟨24,103,920,4080,1599291249,4,1⟩,⟨104,165,4120,6560,3635845456,1,1⟩],
  [⟨21,107,800,4240,2099775653,5,1⟩,⟨108,165,4280,6560,4678999608,1,1⟩],
  [⟨17,81,640,3200,2234228953,4,1⟩,⟨82,165,3240,6560,5732845659,1,1⟩],
  [⟨11,11,400,400,982783435,4,4⟩,⟨12,63,440,2480,2331169816,4,1⟩,⟨64,165,2520,6560,6801367812,1,1⟩],
  [⟨5,13,363,480,1439253623,5,1⟩,⟨14,165,520,6560,4461112932,4,4⟩],
  [⟨3,88,429,3480,4312572514,4,1⟩,⟨89,165,3520,6560,8995733228,1,1⟩],
  [⟨4,165,495,6560,11940422744,4,1⟩],
  [⟨4,165,561,6560,13306341650,4,1⟩],
  [⟨4,165,627,6560,14706757311,4,1⟩],
  [⟨5,165,693,6560,16144467307,4,1⟩],
  [⟨5,165,759,6560,17622090857,4,1⟩],
  [⟨5,165,825,6560,20804583325,4,1⟩],
  [⟨6,165,891,6560,22485834981,4,1⟩],
  [⟨6,165,957,6560,24214489300,4,1⟩],
  [⟨6,165,1023,6560,25992584921,4,1⟩],
  [⟨7,165,1089,6560,27822009808,4,1⟩],
  [⟨7,165,1155,6560,29704507037,4,1⟩],
  [⟨7,165,1221,6560,31641681028,4,1⟩],
  [⟨8,165,1287,6560,33635004112,4,1⟩],
  [⟨8,165,1353,6560,35685823301,4,1⟩],
  [⟨8,165,1419,6560,37795367179,4,1⟩],
  [⟨9,165,1485,6560,39964752781,4,1⟩],
  [⟨9,165,1551,6560,42194992413,4,1⟩],
  [⟨9,165,1617,6560,44487000312,4,1⟩],
  [⟨10,165,1683,6560,46841599110,4,1⟩],
  [⟨10,165,1749,6560,49259526052,4,1⟩],
  [⟨10,165,1815,6560,55356446005,4,1⟩],
  [⟨11,165,1881,6560,58040716192,4,1⟩],
  [⟨11,165,1947,6560,60791883496,4,1⟩],
  [⟨11,165,2013,6560,63610463497,4,1⟩],
  [⟨12,165,2079,6560,66496909686,4,1⟩],
  [⟨12,165,2145,6560,69451617854,4,1⟩],
  [⟨12,165,2211,6560,72474930207,4,1⟩],
  [⟨13,165,2277,6560,75567139213,4,1⟩],
  [⟨13,165,2343,6560,78728491181,4,1⟩],
  [⟨13,165,2409,6560,81959189596,5,1⟩],
  [⟨14,165,2475,6560,85259398212,5,1⟩],
  [⟨14,165,2541,6560,88629243918,5,1⟩],
  [⟨14,165,2607,6560,92068819392,5,1⟩],
  [⟨15,165,2673,6560,95578185553,5,1⟩],
  [⟨15,165,2739,6560,99157373820,5,1⟩],
  [⟨15,165,2805,6560,102806388204,5,1⟩],
  [⟨16,165,2871,6560,106525207228,5,1⟩],
  [⟨16,165,2937,6560,110313785698,5,1⟩],
  [⟨16,165,3003,6560,114172056337,5,1⟩],
  [⟨17,165,3069,6560,118099931280,5,1⟩],
  [⟨17,165,3135,6560,122097303459,5,1⟩],
  [⟨17,165,3201,6560,129975755685,5,1⟩],
  [⟨18,165,3267,6560,134211883624,5,1⟩],
  [⟨18,165,3333,6560,138518422826,5,1⟩],
  [⟨18,165,3399,6560,142895207299,6,1⟩],
  [⟨19,165,3465,6560,147342056432,6,1⟩],
  [⟨19,165,3531,6560,151858775875,6,1⟩],
  [⟨19,165,3597,6560,156445158333,6,1⟩],
  [⟨20,165,3663,6560,161100984316,6,1⟩],
  [⟨20,165,3729,6560,165826022810,6,1⟩],
  [⟨20,165,3795,6560,170620031913,6,1⟩],
  [⟨21,165,3861,6560,175482759407,6,1⟩],
  [⟨21,165,3927,6560,180413943288,7,1⟩],
  [⟨21,165,3993,6560,185413312261,7,1⟩],
  [⟨22,165,4059,6560,190480586186,7,1⟩],
  [⟨22,165,4125,6560,195615476496,7,1⟩],
  [⟨22,165,4191,6560,200817686575,7,1⟩],
  [⟨23,165,4257,6560,206086912115,8,1⟩],
  [⟨23,165,4323,6560,211422841434,8,1⟩],
  [⟨23,165,4389,6560,216825155781,8,1⟩]]
def far : List (List Window) := [
  [⟨1,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨11,117,1881,4640,30593683936,4,1⟩],
  [⟨11,117,1947,4640,31964294717,4,1⟩],
  [⟨11,117,2013,4640,33364227688,4,1⟩],
  [⟨12,117,2079,4640,34793677383,4,1⟩],
  [⟨12,117,2145,4640,36252809400,4,1⟩],
  [⟨12,117,2211,4640,37741762047,4,1⟩],
  [⟨13,117,2277,4640,39260647918,4,1⟩],
  [⟨13,117,2343,4640,40809555371,4,1⟩],
  [⟨13,117,2409,4640,42388549933,4,1⟩],
  [⟨14,117,2475,4640,43997675629,4,1⟩],
  [⟨14,117,2541,4640,45636956224,4,1⟩],
  [⟨14,117,2607,4640,47306396391,4,1⟩],
  [⟨15,117,2673,4640,49005982812,4,1⟩],
  [⟨15,117,2739,4640,50735685201,4,1⟩],
  [⟨15,117,2805,4640,52495457264,4,1⟩],
  [⟨16,117,2871,4640,54285237592,4,1⟩],
  [⟨16,117,2937,4640,56104950498,5,1⟩],
  [⟨16,117,3003,4640,57954506794,5,1⟩],
  [⟨17,117,3069,4640,59833804511,5,1⟩],
  [⟨17,117,3135,4640,61742729571,5,1⟩]]
theorem valid : Trimmed firm5x13f23500 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x13f23500

def firm5x14f11800 : Trial := ⟨3063,14,5,20,[25, 22, 19, 15, 10, 3]⟩
namespace Passfirm5x14f11800
def home : List (List Window) := [
  [⟨26,74,1000,2920,1360694384,4,1⟩,⟨75,177,2960,7040,3789580585,1,1⟩],
  [⟨23,132,880,5240,2549318275,4,1⟩,⟨133,177,5280,7040,5299140653,1,1⟩],
  [⟨20,149,760,5920,3485614162,4,1⟩,⟨150,177,5960,7040,6810463046,1,1⟩],
  [⟨16,115,600,4560,3742675379,4,1⟩,⟨116,177,4600,7040,8329493361,1,1⟩],
  [⟨11,82,400,3240,3793821670,4,1⟩,⟨83,177,3280,7040,9860035453,1,1⟩],
  [⟨4,13,480,480,1761054128,5,1⟩,⟨14,177,520,7040,6407433919,1,1⟩],
  [⟨3,151,429,6000,7927395437,4,1⟩,⟨152,177,6040,7040,12967495435,1,1⟩],
  [⟨4,177,495,7040,9695048218,4,1⟩],
  [⟨4,177,561,7040,19045438511,4,1⟩],
  [⟨4,177,627,7040,20965509091,1,1⟩],
  [⟨5,177,693,7040,22916793915,1,1⟩],
  [⟨5,177,759,7040,24901698985,1,1⟩],
  [⟨5,177,825,7040,29341891620,1,1⟩],
  [⟨6,177,891,7040,31568814491,1,1⟩],
  [⟨6,177,957,7040,33836355314,1,1⟩],
  [⟨6,177,1023,7040,36146552060,1,1⟩],
  [⟨7,177,1089,7040,38501344772,1,1⟩],
  [⟨7,177,1155,7040,40902576877,1,1⟩],
  [⟨7,177,1221,7040,43351996708,1,1⟩],
  [⟨8,177,1287,7040,45851259255,1,1⟩],
  [⟨8,177,1353,7040,48401928152,1,1⟩],
  [⟨8,177,1419,7040,51005477875,1,1⟩],
  [⟨9,177,1485,7040,53663296155,1,1⟩],
  [⟨9,177,1551,7040,56376686536,1,1⟩],
  [⟨9,177,1617,7040,59146871094,1,1⟩],
  [⟨10,177,1683,7040,61974993246,1,1⟩],
  [⟨10,177,1749,7040,64862120645,1,1⟩],
  [⟨10,177,1815,7040,72966201173,1,1⟩],
  [⟨11,177,1881,7040,76159126601,1,1⟩],
  [⟨11,177,1947,7040,79415120776,1,1⟩],
  [⟨11,177,2013,7040,82735040743,4,1⟩],
  [⟨12,177,2079,7040,86119681461,4,1⟩],
  [⟨12,177,2145,7040,89569778487,4,1⟩],
  [⟨12,177,2211,7040,93086010623,4,1⟩],
  [⟨13,177,2277,7040,96669002501,4,1⟩],
  [⟨13,177,2343,7040,100319327116,4,1⟩],
  [⟨13,177,2409,7040,104037508276,4,1⟩],
  [⟨14,177,2475,7040,107824022978,4,1⟩],
  [⟨14,177,2541,7040,111679303705,4,1⟩],
  [⟨14,177,2607,7040,115603740632,4,1⟩],
  [⟨15,177,2673,7040,119597683751,4,1⟩],
  [⟨15,177,2739,7040,123661444898,4,1⟩],
  [⟨15,177,2805,7040,127795299704,4,1⟩],
  [⟨16,177,2871,7040,131999489444,4,1⟩],
  [⟨16,177,2937,7040,136274222806,4,1⟩],
  [⟨16,177,3003,7040,140619677574,4,1⟩],
  [⟨17,177,3069,7040,145036002225,4,1⟩],
  [⟨17,177,3135,7040,149523317441,4,1⟩],
  [⟨17,177,3201,7040,159249291023,4,1⟩],
  [⟨18,177,3267,7040,164000362989,4,1⟩],
  [⟨18,177,3333,7040,168823815337,4,1⟩],
  [⟨18,177,3399,7040,173719686068,4,1⟩],
  [⟨19,177,3465,7040,178687990965,4,1⟩],
  [⟨19,177,3531,7040,183728724692,4,1⟩],
  [⟨19,177,3597,7040,188841861836,4,1⟩],
  [⟨20,177,3663,7040,194027357893,1,1⟩],
  [⟨20,177,3729,7040,199285150193,1,1⟩],
  [⟨20,177,3795,7040,204615158778,1,1⟩],
  [⟨21,177,3861,7040,210017287221,1,1⟩],
  [⟨21,177,3927,7040,215491423413,1,1⟩],
  [⟨21,177,3993,7040,221037440283,1,1⟩],
  [⟨22,177,4059,7040,226655196497,1,1⟩],
  [⟨22,177,4125,7040,232344537100,1,1⟩],
  [⟨22,177,4191,7040,238105294131,1,1⟩],
  [⟨23,177,4257,7040,243937287192,1,1⟩],
  [⟨23,177,4323,7040,249840323992,1,1⟩],
  [⟨23,177,4389,7040,255814200852,1,1⟩],
  [⟨24,177,4455,7040,261858703186,1,1⟩],
  [⟨24,177,4521,7040,267973605942,1,1⟩],
  [⟨24,177,4587,7040,274158674032,1,1⟩],
  [⟨25,177,4653,7040,280413662724,1,1⟩],
  [⟨25,177,4719,7040,286738318011,1,1⟩]]
def far : List (List Window) := [
  [⟨1,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨11,116,0,0,0,0,0⟩],
  [⟨11,116,0,0,0,0,0⟩],
  [⟨11,116,0,0,0,0,0⟩],
  [⟨12,116,0,0,0,0,0⟩],
  [⟨12,116,0,0,0,0,0⟩],
  [⟨12,116,0,0,0,0,0⟩],
  [⟨13,116,0,0,0,0,0⟩],
  [⟨13,116,0,0,0,0,0⟩],
  [⟨13,116,0,0,0,0,0⟩],
  [⟨14,116,0,0,0,0,0⟩],
  [⟨14,116,0,0,0,0,0⟩],
  [⟨14,116,0,0,0,0,0⟩],
  [⟨15,116,0,0,0,0,0⟩],
  [⟨15,116,2739,4600,61488764427,1,1⟩],
  [⟨15,116,2805,4600,63395756944,1,1⟩],
  [⟨16,116,2871,4600,65329274229,1,1⟩],
  [⟨16,116,2937,4600,67289346999,1,1⟩],
  [⟨16,116,3003,4600,69275990677,1,1⟩],
  [⟨17,116,3069,4600,71289205953,1,1⟩],
  [⟨17,116,3135,4600,73328979330,1,1⟩]]
theorem valid : Trimmed firm5x14f11800 177 74 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x14f11800

def firm5x14f23500 : Trial := ⟨1347,14,5,10,[25, 22, 19, 15, 10, 3]⟩
namespace Passfirm5x14f23500
def home : List (List Window) := [
  [⟨26,67,1000,2640,858275225,4,1⟩,⟨68,165,2680,6560,2426657139,1,1⟩],
  [⟨23,93,880,3680,1419124216,4,1⟩,⟨94,165,3720,6560,3397088289,1,1⟩],
  [⟨20,95,760,3760,1847792790,4,1⟩,⟨96,165,3800,6560,4373522681,1,1⟩],
  [⟨16,72,600,2840,1967475415,4,1⟩,⟨73,165,2880,6560,5361527042,1,1⟩],
  [⟨11,54,400,2120,2047565239,4,1⟩,⟨55,165,2160,6560,6365223280,1,1⟩],
  [⟨4,7,363,363,1138846888,4,1⟩,⟨8,102,363,4040,3825049973,5,1⟩,⟨103,165,4080,6560,7388164915,1,1⟩],
  [⟨3,94,429,3720,4185288617,4,1⟩,⟨95,165,3760,6560,8433587305,1,1⟩],
  [⟨4,165,495,6560,11205851556,4,1⟩],
  [⟨4,165,561,6560,12501812416,4,4⟩],
  [⟨4,165,627,6560,13834221809,4,1⟩],
  [⟨5,165,693,6560,15205965852,4,1⟩],
  [⟨5,165,759,6560,16619729588,4,1⟩],
  [⟨5,165,825,6560,19632234847,4,1⟩],
  [⟨6,165,891,6560,21246784088,4,1⟩],
  [⟨6,165,957,6560,22911003788,4,1⟩],
  [⟨6,165,1023,6560,24626932890,4,1⟩],
  [⟨7,165,1089,6560,26396444929,4,1⟩],
  [⟨7,165,1155,6560,28221255705,4,1⟩],
  [⟨7,165,1221,6560,30102931364,4,1⟩],
  [⟨8,165,1287,6560,32042896740,4,1⟩],
  [⟨8,165,1353,6560,34042443798,4,1⟩],
  [⟨8,165,1419,6560,36102740054,4,1⟩],
  [⟨9,165,1485,6560,38224836855,4,1⟩],
  [⟨9,165,1551,6560,40409677439,4,1⟩],
  [⟨9,165,1617,6560,42658104692,4,1⟩],
  [⟨10,165,1683,6560,44970868570,4,1⟩],
  [⟨10,165,1749,6560,47348633127,4,1⟩],
  [⟨10,165,1815,6560,53195311508,4,1⟩],
  [⟨11,165,1881,6560,55836987894,4,1⟩],
  [⟨11,165,1947,6560,58547163761,4,1⟩],
  [⟨11,165,2013,6560,61326283669,4,1⟩],
  [⟨12,165,2079,6560,64174731521,4,1⟩],
  [⟨12,165,2145,6560,67092835250,4,1⟩],
  [⟨12,165,2211,6560,70080871154,5,1⟩],
  [⟨13,165,2277,6560,73139067910,5,1⟩],
  [⟨13,165,2343,6560,76267610280,5,1⟩],
  [⟨13,165,2409,6560,79466642524,5,1⟩],
  [⟨14,165,2475,6560,82736271536,5,1⟩],
  [⟨14,165,2541,6560,86076569733,5,1⟩],
  [⟨14,165,2607,6560,89487577693,5,1⟩],
  [⟨15,165,2673,6560,92969306586,5,1⟩],
  [⟨15,165,6560,6560,81867079786,1,1⟩],
  [⟨15,165,6560,6560,84940091260,1,1⟩],
  [⟨16,165,6560,6560,88072983084,1,1⟩],
  [⟨16,165,6560,6560,91265682255,1,1⟩],
  [⟨16,165,6560,6560,94518098771,1,1⟩],
  [⟨17,165,6560,6560,97830126835,1,1⟩],
  [⟨17,165,6560,6560,101201645958,1,1⟩],
  [⟨17,165,6560,6560,107721567474,1,1⟩],
  [⟨18,165,6560,6560,111295055198,1,1⟩],
  [⟨18,165,6560,6560,114928766283,1,1⟩],
  [⟨18,165,6560,6560,118622534519,1,1⟩],
  [⟨19,165,6560,6560,122376182596,1,1⟩],
  [⟨19,165,6560,6560,126189522777,1,1⟩],
  [⟨19,165,6560,6560,130062357523,1,1⟩],
  [⟨20,165,3663,6560,157980233962,7,1⟩],
  [⟨20,165,3729,6560,162685874772,7,1⟩],
  [⟨20,165,3795,6560,167460898371,7,1⟩],
  [⟨21,165,3861,6560,172305031782,7,1⟩],
  [⟨21,165,3927,6560,177217993300,7,1⟩],
  [⟨21,165,3993,6560,182199492928,8,1⟩],
  [⟨22,165,4059,6560,187249232770,8,1⟩],
  [⟨22,165,4125,6560,192366907396,8,1⟩],
  [⟨22,165,6560,6560,167558334478,7,1⟩],
  [⟨23,165,4257,6560,202804803584,9,1⟩],
  [⟨23,165,6560,6560,176525362170,7,1⟩],
  [⟨23,165,6560,6560,181093805413,7,1⟩]]
def far : List (List Window) := [
  [⟨1,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨10,116,1749,4600,26531110517,4,1⟩],
  [⟨10,116,1815,4600,27804195660,4,1⟩],
  [⟨11,116,1881,4600,29106636349,4,1⟩],
  [⟨11,116,1947,4600,30438658748,4,1⟩],
  [⟨11,116,2013,4600,31800456464,4,1⟩],
  [⟨12,116,2079,4600,33192192540,4,1⟩],
  [⟨12,116,2145,4600,34614001339,4,1⟩],
  [⟨12,116,2211,4600,36065990329,4,1⟩],
  [⟨13,116,2277,4600,37548241761,4,1⟩],
  [⟨13,116,2343,4600,39060814245,4,1⟩],
  [⟨13,116,2409,4600,40603744230,4,1⟩],
  [⟨14,116,2475,4600,42177047385,4,1⟩],
  [⟨14,116,2541,4600,43780719889,4,1⟩],
  [⟨14,116,2607,4600,45414739632,4,1⟩],
  [⟨15,116,2673,4600,47079067331,4,1⟩],
  [⟨15,116,2739,4600,48773647574,5,1⟩],
  [⟨15,116,2805,4600,50498409777,5,1⟩],
  [⟨16,116,2871,4600,52253269081,5,1⟩],
  [⟨16,116,2937,4600,54038127176,5,1⟩],
  [⟨16,116,3003,4600,55852873067,5,1⟩],
  [⟨17,116,3069,4600,57697383780,5,1⟩],
  [⟨17,116,3135,4600,59571525017,5,1⟩]]
theorem valid : Trimmed firm5x14f23500 165 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x14f23500

def firm5x15f11800 : Trial := ⟨1585,15,5,22,[24, 21, 18, 14, 9, 3]⟩
namespace Passfirm5x15f11800
def home : List (List Window) := [
  [⟨25,57,960,2240,857707293,4,1⟩,⟨58,177,2280,7040,2726693809,1,1⟩],
  [⟨22,77,840,3040,1398792784,4,1⟩,⟨78,177,3080,7040,3816230518,1,1⟩],
  [⟨19,84,720,3320,1881565514,4,1⟩,⟨85,177,3360,7040,4911555145,1,1⟩],
  [⟨15,59,560,2320,1926884580,4,1⟩,⟨60,177,2360,7040,6018601214,1,1⟩],
  [⟨10,40,360,1560,2008357095,4,1⟩,⟨41,177,1600,7040,7141698484,1,1⟩],
  [⟨4,26,363,1000,2060131526,4,1⟩,⟨27,177,1040,7040,8284559300,1,1⟩],
  [⟨3,116,429,4600,5049993190,4,1⟩,⟨117,177,4640,7040,9450561434,1,1⟩],
  [⟨4,168,495,6680,6972582210,4,5⟩,⟨169,177,6720,7040,10642846843,1,1⟩],
  [⟨4,177,561,7040,13988146575,4,1⟩],
  [⟨4,177,627,7040,15466036963,4,1⟩],
  [⟨5,177,693,7040,16984702022,4,1⟩],
  [⟨5,177,759,7040,18546999347,4,1⟩],
  [⟨5,177,825,7040,21900237090,4,1⟩],
  [⟨6,177,891,7040,23680098900,4,1⟩],
  [⟨6,177,957,7040,25511759362,4,1⟩],
  [⟨6,177,1023,7040,27397434394,4,1⟩],
  [⟨7,177,1089,7040,29339173538,4,1⟩],
  [⟨7,177,1155,7040,31338866670,4,1⟩],
  [⟨7,177,1221,7040,33398251212,4,1⟩],
  [⟨8,177,1287,7040,35518919697,4,1⟩],
  [⟨8,177,1353,7040,37702327535,4,1⟩],
  [⟨8,177,1419,7040,39949800883,4,1⟩],
  [⟨9,177,1485,7040,42262544479,4,1⟩],
  [⟨9,177,1551,7040,44641649361,4,1⟩],
  [⟨9,177,1617,7040,47088100386,4,1⟩],
  [⟨10,177,1683,7040,49602783501,4,1⟩],
  [⟨10,177,1749,7040,52186492702,4,1⟩],
  [⟨10,177,1815,7040,58641094628,4,1⟩],
  [⟨11,177,1881,7040,61510707196,4,1⟩],
  [⟨11,177,1947,7040,64453251658,4,1⟩],
  [⟨11,177,2013,7040,67469286144,4,1⟩],
  [⟨12,177,2079,7040,70559302611,4,1⟩],
  [⟨12,177,2145,7040,73723731681,4,1⟩],
  [⟨12,177,2211,7040,76962947156,4,1⟩],
  [⟨13,177,2277,7040,80277270230,4,1⟩],
  [⟨13,177,2343,7040,83666973404,4,1⟩],
  [⟨13,177,2409,7040,87132284109,5,1⟩],
  [⟨14,177,2475,7040,90673388071,5,1⟩],
  [⟨14,177,2541,7040,94290432414,5,1⟩],
  [⟨14,177,2607,7040,97983528525,5,1⟩],
  [⟨15,177,2673,7040,101752754698,5,1⟩],
  [⟨15,177,2739,7040,105598158567,5,1⟩],
  [⟨15,177,2805,7040,109519759344,5,1⟩],
  [⟨16,177,2871,7040,113517549877,5,1⟩],
  [⟨16,177,2937,7040,117591498547,5,1⟩],
  [⟨16,177,3003,7040,121741551001,5,1⟩],
  [⟨17,177,3069,7040,125967631750,5,1⟩],
  [⟨17,177,3135,7040,130269645636,5,1⟩],
  [⟨17,177,3201,7040,138677513862,5,1⟩],
  [⟨18,177,3267,7040,143238148286,5,1⟩],
  [⟨18,177,3333,7040,147875802019,5,1⟩],
  [⟨18,177,3399,7040,152590320461,6,1⟩],
  [⟨19,177,3465,7040,157381534196,6,1⟩],
  [⟨19,177,3531,7040,162249259915,6,1⟩],
  [⟨19,177,3597,7040,167193301262,6,1⟩],
  [⟨20,177,3663,7040,172213449613,6,1⟩],
  [⟨20,177,3729,7040,177309484790,6,1⟩],
  [⟨20,177,3795,7040,182481175719,6,1⟩],
  [⟨21,177,3861,7040,187728281038,6,1⟩],
  [⟨21,177,3927,7040,193050549648,6,1⟩],
  [⟨21,177,3993,7040,198447721232,7,1⟩],
  [⟨22,177,4059,7040,203919526720,7,1⟩],
  [⟨22,177,4125,7040,209465688727,7,1⟩],
  [⟨22,177,4191,7040,215085921951,7,1⟩],
  [⟨23,177,4257,7040,220779933540,7,1⟩],
  [⟨23,177,4323,7040,226547423433,7,1⟩],
  [⟨23,177,4389,7040,232388084667,8,1⟩],
  [⟨24,177,4455,7040,238301603668,8,1⟩],
  [⟨24,177,4521,7040,244287660515,8,1⟩],
  [⟨24,177,4587,7040,250345929182,8,1⟩],
  [⟨25,177,4653,7040,256476077763,9,1⟩],
  [⟨25,177,4719,7040,262677768679,9,1⟩]]
def far : List (List Window) := [
  [⟨1,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨2,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨3,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨4,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨5,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨6,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨7,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨8,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨9,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨10,116,0,0,0,0,0⟩],
  [⟨11,116,1881,4600,30681640775,4,1⟩],
  [⟨11,116,1947,4600,32047900369,4,1⟩],
  [⟨11,116,2013,4600,33442968689,4,1⟩],
  [⟨12,116,2079,4600,34867042825,4,1⟩],
  [⟨12,116,2145,4600,36320291204,4,1⟩],
  [⟨12,116,2211,4600,37802855178,4,1⟩],
  [⟨13,116,2277,4600,39314850539,4,1⟩]]
theorem valid : Trimmed firm5x15f11800 177 74 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x15f11800

end Aster71.Tests
end
end UnitFirm5List2

section UnitFirm5List3
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm5x16f11800 : Trial := ⟨1930,16,5,24,[23, 20, 17, 13, 8]⟩
namespace Passfirm5x16f11800
def home : List (List Window) := [
  [⟨24,60,920,2360,971365315,4,1⟩,⟨61,168,2400,6680,2930669418,1,1⟩],
  [⟨21,89,800,3520,1660125167,4,1⟩,⟨90,168,3560,6680,4100218218,1,1⟩],
  [⟨18,99,680,3920,2254451649,4,1⟩,⟨100,168,3960,6680,5273815274,1,1⟩],
  [⟨14,71,520,2800,2332962881,4,1⟩,⟨72,168,2840,6680,6457027079,1,1⟩],
  [⟨9,43,320,1680,2435616245,4,1⟩,⟨44,168,1720,6680,7653728492,1,1⟩],
  [⟨3,30,363,1160,2440323030,4,1⟩,⟨31,168,1200,6680,8867169674,1,1⟩],
  [⟨3,151,429,6000,6370803120,4,1⟩,⟨152,168,6040,6680,10100285287,1,1⟩],
  [⟨4,168,495,6680,7617579607,4,4⟩],
  [⟨4,168,561,6680,14898262254,4,1⟩],
  [⟨4,168,627,6680,16440270147,4,1⟩],
  [⟨5,168,693,6680,18017283700,1,1⟩],
  [⟨5,168,759,6680,19631855222,1,1⟩],
  [⟨5,168,825,6680,23159945672,1,1⟩],
  [⟨6,168,891,6680,24987541056,1,1⟩],
  [⟨6,168,957,6680,26860033621,1,1⟩],
  [⟨6,168,1023,6680,28779476931,1,1⟩],
  [⟨7,168,1089,6680,30747793103,1,1⟩],
  [⟨7,168,1155,6680,32766776485,1,1⟩],
  [⟨7,168,1221,6680,34838097752,4,1⟩],
  [⟨8,168,1287,6680,36963308350,4,1⟩],
  [⟨8,168,1353,6680,39143845240,4,1⟩],
  [⟨8,168,1419,6680,41381035847,4,1⟩],
  [⟨9,168,1485,6680,43676103150,4,1⟩],
  [⟨9,168,1551,6680,46030170846,4,1⟩],
  [⟨9,168,1617,6680,48444268517,4,1⟩],
  [⟨10,168,1683,6680,50919336766,4,1⟩],
  [⟨10,168,1749,6680,53456232252,4,1⟩],
  [⟨10,168,1815,6680,60095049582,4,1⟩],
  [⟨11,168,1881,6680,62908045860,4,1⟩],
  [⟨11,168,1947,6680,65786610059,4,1⟩],
  [⟨11,168,2013,6680,68731375885,4,1⟩],
  [⟨12,168,2079,6680,71742913356,4,1⟩],
  [⟨12,168,2145,6680,74821732704,4,1⟩],
  [⟨12,168,2211,6680,77968288082,4,1⟩],
  [⟨13,168,2277,6680,81182981086,4,1⟩],
  [⟨13,168,2343,6680,84466164092,4,1⟩],
  [⟨13,168,2409,6680,87818143397,4,1⟩],
  [⟨14,168,2475,6680,91239182181,4,1⟩],
  [⟨14,168,2541,6680,94729503286,4,1⟩],
  [⟨14,168,2607,6680,98289291827,4,1⟩],
  [⟨15,168,2673,6680,101918697629,4,1⟩],
  [⟨15,168,2739,6680,105617837505,4,1⟩],
  [⟨15,168,2805,6680,109386797388,4,1⟩],
  [⟨16,168,2871,6680,113225634312,4,1⟩],
  [⟨16,168,2937,6680,117134378260,4,1⟩],
  [⟨16,168,3003,6680,121113033880,5,1⟩],
  [⟨17,168,3069,6680,125161582086,5,1⟩],
  [⟨17,168,3135,6680,129279981539,5,1⟩],
  [⟨17,168,3201,6680,137643890302,5,1⟩],
  [⟨18,168,3267,6680,142007269397,5,1⟩],
  [⟨18,168,3333,6680,146441547089,5,1⟩],
  [⟨18,168,3399,6680,150946614960,5,1⟩],
  [⟨19,168,3465,6680,155522347429,5,1⟩],
  [⟨19,168,3531,6680,160168602743,5,1⟩],
  [⟨19,168,3597,6680,164885223886,5,1⟩],
  [⟨20,168,3663,6680,169672039423,5,1⟩],
  [⟨20,168,3729,6680,174528864287,5,1⟩],
  [⟨20,168,3795,6680,179455500507,5,1⟩],
  [⟨21,168,3861,6680,184451737885,5,1⟩],
  [⟨21,168,3927,6680,189517354619,5,1⟩],
  [⟨21,168,3993,6680,194652117888,5,1⟩],
  [⟨22,168,4059,6680,199855784388,5,1⟩],
  [⟨22,168,4125,6680,205128100835,6,1⟩],
  [⟨22,168,4191,6680,210468804426,6,1⟩],
  [⟨23,168,4257,6680,215877623269,6,1⟩],
  [⟨23,168,4323,6680,221354276783,6,1⟩],
  [⟨23,168,4389,6680,226898476068,6,1⟩],
  [⟨24,168,4455,6680,232509924246,6,1⟩]]
def far : List (List Window) := [
  [⟨1,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨12,115,0,0,0,0,0⟩],
  [⟨12,115,2145,4560,38433249790,4,1⟩],
  [⟨12,115,2211,4560,39948972162,4,1⟩],
  [⟨13,115,2277,4560,41492671899,4,1⟩],
  [⟨13,115,2343,4560,43064475466,4,1⟩],
  [⟨13,115,2409,4560,44664486570,4,1⟩],
  [⟨14,115,2475,4560,46292787284,4,1⟩],
  [⟨14,115,2541,4560,47949439119,4,1⟩],
  [⟨14,115,2607,4560,49634484045,4,1⟩],
  [⟨15,115,2673,4560,51347945461,1,1⟩],
  [⟨15,115,2739,4560,53089829115,1,1⟩],
  [⟨15,115,2805,4560,54860123976,1,1⟩],
  [⟨16,115,2871,4560,56658803058,1,1⟩],
  [⟨16,115,2937,4560,58485824195,1,1⟩],
  [⟨16,115,3003,4560,60341130779,1,1⟩],
  [⟨17,115,3069,4560,62224652442,1,1⟩],
  [⟨17,115,3135,4560,64136305710,1,1⟩]]
theorem valid : Trimmed firm5x16f11800 168 70 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x16f11800

def firm5x17f11800 : Trial := ⟨1893,17,5,25,[22, 19, 16, 12, 7]⟩
namespace Passfirm5x17f11800
def home : List (List Window) := [
  [⟨23,58,880,2280,945611249,4,1⟩,⟨59,168,2320,6680,2902463521,1,1⟩],
  [⟨20,86,760,3400,1615968798,4,1⟩,⟨87,168,3440,6680,4060869396,1,1⟩],
  [⟨17,97,640,3840,2209976233,4,1⟩,⟨98,168,3880,6680,5223436309,1,1⟩],
  [⟨13,69,480,2720,2277521760,4,1⟩,⟨70,168,2760,6680,6395732649,1,1⟩],
  [⟨8,38,297,1480,2352603046,4,1⟩,⟨39,168,1520,6680,7581649264,1,1⟩],
  [⟨3,58,363,2280,3372179050,4,1⟩,⟨59,168,2320,6680,8784455757,1,1⟩],
  [⟨3,168,429,6680,6684401739,4,4⟩],
  [⟨4,168,495,6680,7551043938,4,4⟩],
  [⟨4,168,561,6680,14764412673,4,1⟩],
  [⟨4,168,627,6680,16294804739,4,1⟩],
  [⟨5,168,693,6680,17860476183,1,1⟩],
  [⟨5,168,759,6680,19463991496,1,1⟩],
  [⟨5,168,825,6680,22963423416,1,1⟩],
  [⟨6,168,891,6680,24779357769,1,1⟩],
  [⟨6,168,957,6680,26640506320,1,1⟩],
  [⟨6,168,1023,6680,28548926676,1,1⟩],
  [⟨7,168,1089,6680,30506542995,1,1⟩],
  [⟨7,168,1155,6680,32515149834,1,1⟩],
  [⟨7,168,1221,6680,34576416430,4,1⟩],
  [⟨8,168,1287,6680,36691891325,4,1⟩],
  [⟨8,168,1353,6680,38863007294,4,1⟩],
  [⟨8,168,1419,6680,41091086463,4,1⟩],
  [⟨9,168,1485,6680,43377345572,4,1⟩],
  [⟨9,168,1551,6680,45722901293,4,1⟩],
  [⟨9,168,1617,6680,48128775545,4,1⟩],
  [⟨10,168,1683,6680,50595900756,4,1⟩],
  [⟨10,168,1749,6680,53125125031,4,1⟩],
  [⟨10,168,1815,6680,59720769012,4,1⟩],
  [⟨11,168,1881,6680,62525601245,4,1⟩],
  [⟨11,168,1947,6680,65396266995,4,1⟩],
  [⟨11,168,2013,6680,68333390911,4,1⟩],
  [⟨12,168,2079,6680,71337533914,4,1⟩],
  [⟨12,168,2145,6680,74409197153,4,1⟩],
  [⟨12,168,2211,6680,77548825767,4,1⟩],
  [⟨13,168,2277,6680,80756812451,4,1⟩],
  [⟨13,168,2343,6680,84033500827,4,1⟩],
  [⟨13,168,2409,6680,87379188614,4,1⟩],
  [⟨14,168,2475,6680,90794130617,4,1⟩],
  [⟨14,168,2541,6680,94278541524,4,1⟩],
  [⟨14,168,2607,6680,97832598529,4,1⟩],
  [⟨15,168,2673,6680,101456443781,4,1⟩],
  [⟨15,168,2739,6680,105150186674,4,1⟩],
  [⟨15,168,2805,6680,108913905976,4,1⟩],
  [⟨16,168,2871,6680,112747651818,4,1⟩],
  [⟨16,168,2937,6680,116651447536,4,1⟩],
  [⟨16,168,3003,6680,120625291394,5,1⟩],
  [⟨17,168,3069,6680,124669158172,5,1⟩],
  [⟨17,168,3135,6680,128783000649,5,1⟩],
  [⟨17,168,3201,6680,137112801847,5,1⟩],
  [⟨18,168,3267,6680,141471495916,5,1⟩],
  [⟨18,168,3333,6680,145901204625,5,1⟩],
  [⟨18,168,3399,6680,150401814371,5,1⟩],
  [⟨19,168,3465,6680,154973194614,5,1⟩],
  [⟨19,168,3531,6680,159615198849,5,1⟩],
  [⟨19,168,3597,6680,164327665515,5,1⟩],
  [⟨20,168,3663,6680,169110418830,5,1⟩],
  [⟨20,168,3729,6680,173963269571,5,1⟩],
  [⟨20,168,3795,6680,178886015795,5,1⟩],
  [⟨21,168,3861,6680,183878443505,5,1⟩],
  [⟨21,168,3927,6680,188940327271,5,1⟩],
  [⟨21,168,3993,6680,194071430802,5,1⟩],
  [⟨22,168,4059,6680,199271507483,5,1⟩],
  [⟨22,168,4125,6680,204540300861,6,1⟩],
  [⟨22,168,4191,6680,209877545107,6,1⟩],
  [⟨23,168,4257,6680,215282965441,6,1⟩],
  [⟨23,168,4323,6680,220756278517,6,1⟩],
  [⟨23,168,4389,6680,226297192795,6,1⟩],
  [⟨24,168,4455,6680,231905408872,6,1⟩]]
def far : List (List Window) := [
  [⟨1,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨2,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨3,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨4,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨5,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨6,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨7,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨8,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨9,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨10,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨11,115,0,0,0,0,0⟩],
  [⟨12,115,0,0,0,0,0⟩],
  [⟨12,115,2145,4560,38189719250,4,1⟩],
  [⟨12,115,2211,4560,39700629271,4,1⟩],
  [⟨13,115,2277,4560,41239628056,4,1⟩],
  [⟨13,115,2343,4560,42806838629,4,1⟩],
  [⟨13,115,2409,4560,44402361243,4,1⟩],
  [⟨14,115,2475,4560,46026274525,4,1⟩],
  [⟨14,115,2541,4560,47678636559,4,1⟩],
  [⟨14,115,2607,4560,49359485915,4,1⟩],
  [⟨15,115,2673,4560,51068842637,1,1⟩],
  [⟨15,115,2739,4560,52806709167,1,1⟩],
  [⟨15,115,2805,4560,54573071224,1,1⟩],
  [⟨16,115,2871,4560,56367898636,1,1⟩],
  [⟨16,115,2937,4560,58191146119,1,1⟩],
  [⟨16,115,3003,4560,60042754018,1,1⟩],
  [⟨17,115,3069,4560,61922648995,1,1⟩],
  [⟨17,115,3135,4560,63830744682,1,1⟩]]
theorem valid : Trimmed firm5x17f11800 168 70 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x17f11800

def firm5x18f11800 : Trial := ⟨1877,18,5,27,[21, 18, 15, 11, 6]⟩
namespace Passfirm5x18f11800
def home : List (List Window) := [
  [⟨22,55,840,2160,916564123,4,1⟩,⟨56,167,2200,6640,2881517525,1,1⟩],
  [⟨19,80,720,3160,1551437158,4,1⟩,⟨81,167,3200,6640,4031597238,1,1⟩],
  [⟨16,92,600,3640,2142535104,4,1⟩,⟨93,167,3680,6640,5185832875,1,1⟩],
  [⟨12,64,440,2520,2183193718,4,1⟩,⟨65,167,2560,6640,6349759513,1,1⟩],
  [⟨7,33,297,1280,2181910914,4,1⟩,⟨34,167,1320,6640,7527246215,1,1⟩],
  [⟨3,84,363,3320,4057932397,4,1⟩,⟨85,167,3360,6640,8721544757,1,1⟩],
  [⟨3,167,429,6640,6636881413,4,4⟩],
  [⟨4,167,495,6640,7497557122,4,4⟩],
  [⟨4,167,561,6640,8386318398,4,4⟩],
  [⟨4,167,627,6640,16179223969,1,1⟩],
  [⟨5,167,693,6640,17734137802,1,1⟩],
  [⟨5,167,759,6640,19326701453,1,1⟩],
  [⟨5,167,825,6640,22801666841,1,1⟩],
  [⟨6,167,891,6640,24605297963,1,1⟩],
  [⟨6,167,957,6640,26453903750,1,1⟩],
  [⟨6,167,1023,6640,28349527904,1,1⟩],
  [⟨7,167,1089,6640,30294081163,1,1⟩],
  [⟨7,167,1155,6640,32289345172,1,1⟩],
  [⟨7,167,1221,6640,34336976755,1,1⟩],
  [⟨8,167,1287,6640,36438512552,4,1⟩],
  [⟨8,167,1353,6640,38595373940,4,1⟩],
  [⟨8,167,1419,6640,40808872158,4,1⟩],
  [⟨9,167,1485,6640,43080213551,4,1⟩],
  [⟨9,167,1551,6640,45410504887,4,1⟩],
  [⟨9,167,1617,6640,47800758661,4,1⟩],
  [⟨10,167,1683,6640,50251898341,4,1⟩],
  [⟨10,167,1749,6640,52764763525,4,1⟩],
  [⟨10,167,1815,6640,59315407366,4,1⟩],
  [⟨11,167,1881,6640,62102096837,4,1⟩],
  [⟨11,167,1947,6640,64954215060,4,1⟩],
  [⟨11,167,2013,6640,67872379312,4,1⟩],
  [⟨12,167,2079,6640,70857143511,4,1⟩],
  [⟨12,167,2145,6640,73909002159,4,1⟩],
  [⟨12,167,2211,6640,77028394087,4,1⟩],
  [⟨13,167,2277,6640,80215705999,4,1⟩],
  [⟨13,167,2343,6640,83471275833,4,1⟩],
  [⟨13,167,2409,6640,86795395910,4,1⟩],
  [⟨14,167,2475,6640,90188315909,4,1⟩],
  [⟨14,167,2541,6640,93650245651,4,1⟩],
  [⟨14,167,2607,6640,97181357702,4,1⟩],
  [⟨15,167,2673,6640,100781789810,4,1⟩],
  [⟨15,167,2739,6640,104451647183,4,1⟩],
  [⟨15,167,2805,6640,108191004601,4,1⟩],
  [⟨16,167,2871,6640,111999908394,4,1⟩],
  [⟨16,167,2937,6640,115878378275,4,1⟩],
  [⟨16,167,3003,6640,119826409043,4,1⟩],
  [⟨17,167,3069,6640,123843972171,5,1⟩],
  [⟨17,167,3135,6640,127931017268,5,1⟩],
  [⟨17,167,3201,6640,136204995501,5,1⟩],
  [⟨18,167,3267,6640,140535201356,5,1⟩],
  [⟨18,167,3333,6640,144935910667,5,1⟩],
  [⟨18,167,3399,6640,149407006987,5,1⟩],
  [⟨19,167,3465,6640,153948357034,5,1⟩],
  [⟨19,167,3531,6640,158559811657,5,1⟩],
  [⟨19,167,3597,6640,163241206740,5,1⟩],
  [⟨20,167,3663,6640,167992364026,5,1⟩],
  [⟨20,167,3729,6640,172813091893,5,1⟩],
  [⟨20,167,3795,6640,177703186068,5,1⟩],
  [⟨21,167,3861,6640,182662430288,5,1⟩],
  [⟨21,167,3927,6640,187690596916,5,1⟩],
  [⟨21,167,3993,6640,192787447509,5,1⟩],
  [⟨22,167,4059,6640,197952733345,5,1⟩],
  [⟨22,167,4125,6640,203186195914,5,1⟩],
  [⟨22,167,4191,6640,208487567367,6,1⟩],
  [⟨23,167,4257,6640,213856570939,6,1⟩],
  [⟨23,167,4323,6640,219292921335,6,1⟩],
  [⟨23,167,4389,6640,224796325092,6,1⟩],
  [⟨24,167,4455,6640,230366480914,6,1⟩]]
def far : List (List Window) := [
  [⟨1,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨12,114,0,0,0,0,0⟩],
  [⟨12,114,2145,4520,37857581481,4,1⟩],
  [⟨12,114,2211,4520,39354822722,4,1⟩],
  [⟨13,114,2277,4520,40879846772,4,1⟩],
  [⟨13,114,2343,4520,42432772658,4,1⟩],
  [⟨13,114,2409,4520,44013696806,4,1⟩],
  [⟨14,114,2475,4520,45622694173,1,1⟩],
  [⟨14,114,2541,4520,47259819315,1,1⟩],
  [⟨14,114,2607,4520,48925107421,1,1⟩],
  [⟨15,114,2673,4520,50618575271,1,1⟩],
  [⟨15,114,2739,4520,52340222167,1,1⟩],
  [⟨15,114,2805,4520,54090030795,1,1⟩],
  [⟨16,114,2871,4520,55867968050,1,1⟩],
  [⟨16,114,2937,4520,57673985808,1,1⟩],
  [⟨16,114,3003,4520,59508021656,1,1⟩],
  [⟨17,114,3069,4520,61369999578,1,1⟩],
  [⟨17,114,3135,4520,63259830598,1,1⟩]]
theorem valid : Trimmed firm5x18f11800 167 70 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x18f11800

def firm5x19f11800 : Trial := ⟨1783,19,5,28,[20, 17, 14, 10, 5]⟩
namespace Passfirm5x19f11800
def home : List (List Window) := [
  [⟨21,53,800,2080,876679321,4,1⟩,⟨54,142,2120,5640,2588478231,1,1⟩],
  [⟨18,75,680,2960,1463702843,4,1⟩,⟨76,142,3000,5640,3621547126,1,1⟩],
  [⟨15,88,560,3480,2042173686,5,1⟩,⟨89,142,3520,5640,4657744598,1,1⟩],
  [⟨11,59,400,2320,2042477674,4,1⟩,⟨60,142,2360,5640,5701762996,1,1⟩],
  [⟨6,29,297,1120,1992979998,4,1⟩,⟨30,142,1160,5640,6756801130,1,1⟩],
  [⟨3,107,363,4240,4485011603,4,1⟩,⟨108,142,4280,5640,7825510733,1,1⟩],
  [⟨3,142,429,5640,5941704656,4,1⟩],
  [⟨4,142,495,5640,6705234956,4,1⟩],
  [⟨4,142,561,5640,7491527122,4,4⟩],
  [⟨4,142,627,5640,14480875979,1,1⟩],
  [⟨5,142,693,5640,15860053044,1,1⟩],
  [⟨5,142,759,5640,17269753650,1,1⟩],
  [⟨5,142,825,5640,20368104520,1,1⟩],
  [⟨6,142,891,5640,21960183265,1,1⟩],
  [⟨6,142,957,5640,23588722301,1,1⟩],
  [⟨6,142,1023,5640,25255383321,1,1⟩],
  [⟨7,142,1089,5640,26961723168,1,1⟩],
  [⟨7,142,1155,5640,28709196547,1,1⟩],
  [⟨7,142,1221,5640,30499159034,1,1⟩],
  [⟨8,142,1287,5640,32332870345,1,1⟩],
  [⟨8,142,1353,5640,34211497833,1,1⟩],
  [⟨8,142,1419,5640,36136120147,1,1⟩],
  [⟨9,142,1485,5640,38107731022,1,1⟩],
  [⟨9,142,1551,5640,40127243139,4,1⟩],
  [⟨9,142,1617,5640,42195492008,4,1⟩],
  [⟨10,142,1683,5640,44313239854,4,1⟩],
  [⟨10,142,1749,5640,46481179448,4,1⟩],
  [⟨10,142,1815,5640,52262329664,4,1⟩],
  [⟨11,142,1881,5640,54663694601,4,1⟩],
  [⟨11,142,1947,5640,57118219483,4,1⟩],
  [⟨11,142,2013,5640,59626407157,4,1⟩],
  [⟨12,142,2079,5640,62188706761,4,1⟩],
  [⟨12,142,2145,5640,64805516774,4,1⟩],
  [⟨12,142,2211,5640,67477187924,4,1⟩],
  [⟨13,142,2277,5640,70204025974,4,1⟩],
  [⟨13,142,2343,5640,72986294364,4,1⟩],
  [⟨13,142,2409,5640,75824216716,4,1⟩],
  [⟨14,142,2475,5640,78717979209,4,1⟩],
  [⟨14,142,2541,5640,81667732811,4,1⟩],
  [⟨14,142,2607,5640,84673595392,4,1⟩],
  [⟨15,142,2673,5640,87735653700,4,1⟩],
  [⟨15,142,2739,5640,90853965222,4,1⟩],
  [⟨15,142,2805,5640,94028559928,4,1⟩],
  [⟨16,142,2871,5640,97259441897,4,1⟩],
  [⟨16,142,2937,5640,100546590844,4,1⟩],
  [⟨16,142,3003,5640,103889963542,4,1⟩],
  [⟨17,142,3069,5640,107289495152,4,1⟩],
  [⟨17,142,3135,5640,110745100456,4,1⟩],
  [⟨17,142,3201,5640,117906110151,4,1⟩],
  [⟨18,142,3267,5640,121563658325,4,1⟩],
  [⟨18,142,3333,5640,125277923407,4,1⟩],
  [⟨18,142,3399,5640,129048756193,4,1⟩],
  [⟨19,142,3465,5640,132875991375,4,1⟩],
  [⟨19,142,3531,5640,136759448373,5,1⟩],
  [⟨19,142,3597,5640,140698932105,5,1⟩],
  [⟨20,142,3663,5640,144694233707,5,1⟩],
  [⟨20,142,3729,5640,148745131200,5,1⟩]]
def far : List (List Window) := [
  [⟨1,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨2,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨3,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨4,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨5,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨6,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨7,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨8,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨9,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨10,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨11,114,0,0,0,0,0⟩],
  [⟨12,114,2079,4520,35774472577,4,1⟩],
  [⟨12,114,2145,4520,37231530491,4,1⟩],
  [⟨12,114,2211,4520,38716525949,4,1⟩],
  [⟨13,114,2277,4520,40229592558,4,1⟩],
  [⟨13,114,2343,4520,41770840099,4,1⟩],
  [⟨13,114,2409,4520,43340355750,4,1⟩],
  [⟨14,114,2475,4520,44938205259,4,1⟩],
  [⟨14,114,2541,4520,46564434050,1,1⟩],
  [⟨14,114,2607,4520,48219068277,1,1⟩],
  [⟨15,114,2673,4520,49902115821,1,1⟩],
  [⟨15,114,2739,4520,51613567230,1,1⟩],
  [⟨15,114,2805,4520,53353396607,1,1⟩],
  [⟨16,114,2871,4520,55121562447,1,1⟩],
  [⟨16,114,2937,4520,56918008421,1,1⟩],
  [⟨16,114,3003,4520,58742664114,1,1⟩],
  [⟨17,114,3069,4520,60595445716,1,1⟩],
  [⟨17,114,3135,4520,62476256674,1,1⟩]]
theorem valid : Trimmed firm5x19f11800 142 59 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x19f11800

def firm5x20f11800 : Trial := ⟨4782,20,5,30,[19, 16, 13, 9, 4]⟩
namespace Passfirm5x20f11800
def home : List (List Window) := [
  [⟨20,53,760,2080,1435510230,1,1⟩],
  [⟨17,53,640,2080,2009654133,1,1⟩],
  [⟨14,53,520,2080,2583836247,1,1⟩],
  [⟨10,53,360,2080,3159696224,4,1⟩],
  [⟨5,52,297,2040,4365204305,4,1⟩,⟨53,53,2080,2080,6701840362,1,1⟩],
  [⟨3,53,363,2080,5092599828,1,1⟩],
  [⟨3,53,429,2080,5782046450,1,1⟩],
  [⟨4,53,495,2080,6475906697,1,1⟩],
  [⟨4,53,561,2080,7174525325,1,1⟩],
  [⟨4,53,627,2080,14082559396,1,1⟩],
  [⟨5,53,693,2080,15337913483,1,1⟩],
  [⟨5,53,759,2080,16600378744,1,1⟩],
  [⟨5,53,825,2080,19537100129,1,1⟩],
  [⟨6,53,891,2080,20931521656,1,1⟩],
  [⟨6,53,957,2080,22334088212,1,1⟩],
  [⟨6,53,1023,2080,23745003111,1,1⟩],
  [⟨7,53,1089,2080,25164453032,1,1⟩],
  [⟨7,53,1155,2080,26592608564,1,1⟩],
  [⟨7,53,1221,2080,28029624587,1,1⟩],
  [⟨8,53,1287,2080,29475640547,1,1⟩]]
def far : List (List Window) := [
  [⟨1,113,0,0,0,0,0⟩],
  [⟨2,113,0,0,0,0,0⟩],
  [⟨2,113,0,0,0,0,0⟩],
  [⟨2,113,0,0,0,0,0⟩],
  [⟨3,113,0,0,0,0,0⟩],
  [⟨3,113,0,0,0,0,0⟩],
  [⟨3,113,0,0,0,0,0⟩],
  [⟨4,113,0,0,0,0,0⟩],
  [⟨4,113,0,0,0,0,0⟩],
  [⟨4,113,0,0,0,0,0⟩],
  [⟨5,113,0,0,0,0,0⟩],
  [⟨5,113,0,0,0,0,0⟩],
  [⟨5,113,0,0,0,0,0⟩],
  [⟨6,113,0,0,0,0,0⟩],
  [⟨6,113,0,0,0,0,0⟩],
  [⟨6,113,0,0,0,0,0⟩],
  [⟨7,113,0,0,0,0,0⟩],
  [⟨7,113,0,0,0,0,0⟩],
  [⟨7,113,0,0,0,0,0⟩],
  [⟨8,113,0,0,0,0,0⟩],
  [⟨8,113,0,0,0,0,0⟩],
  [⟨8,113,0,0,0,0,0⟩],
  [⟨9,113,0,0,0,0,0⟩],
  [⟨9,113,0,0,0,0,0⟩],
  [⟨9,113,0,0,0,0,0⟩],
  [⟨10,113,0,0,0,0,0⟩],
  [⟨10,113,0,0,0,0,0⟩],
  [⟨10,113,0,0,0,0,0⟩],
  [⟨11,113,0,0,0,0,0⟩],
  [⟨11,113,0,0,0,0,0⟩],
  [⟨11,113,0,0,0,0,0⟩],
  [⟨12,113,0,0,0,0,0⟩],
  [⟨12,113,0,0,0,0,0⟩],
  [⟨12,113,0,0,0,0,0⟩],
  [⟨13,113,0,0,0,0,0⟩],
  [⟨13,113,0,0,0,0,0⟩],
  [⟨13,113,0,0,0,0,0⟩],
  [⟨14,113,0,0,0,0,0⟩],
  [⟨14,113,0,0,0,0,0⟩],
  [⟨14,113,0,0,0,0,0⟩],
  [⟨15,113,0,0,0,0,0⟩],
  [⟨15,113,0,0,0,0,0⟩],
  [⟨15,113,0,0,0,0,0⟩],
  [⟨16,113,0,0,0,0,0⟩],
  [⟨16,113,0,0,0,0,0⟩],
  [⟨16,113,0,0,0,0,0⟩],
  [⟨17,113,0,0,0,0,0⟩],
  [⟨17,113,0,0,0,0,0⟩]]
theorem valid : Trimmed firm5x20f11800 53 22 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm5x20f11800

end Aster71.Tests
end
end UnitFirm5List3

section UnitFirm6List0
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm6x2f14160 : Trial := ⟨2550,2,6,12,[34, 31, 27, 22, 15, 8]⟩
namespace Passfirm6x2f14160
def home : List (List Window) := [
  [⟨35,59,1360,2320,1106996842,4,1⟩,⟨60,175,2360,6960,3438187507,1,1⟩],
  [⟨32,135,1240,5360,2353317742,4,1⟩,⟨136,175,5400,6960,4808668898,1,1⟩],
  [⟨28,109,1080,4320,2717623403,4,1⟩,⟨110,175,4360,6960,6181909658,1,1⟩],
  [⟨23,90,880,3560,3019344496,4,1⟩,⟨91,175,3600,6960,7563727578,1,1⟩],
  [⟨16,29,600,1120,2019449508,4,1⟩,⟨30,175,1160,6960,8957983727,1,1⟩],
  [⟨9,29,363,1120,2754729551,4,1⟩,⟨30,175,1160,6960,10367837662,1,1⟩],
  [⟨3,46,429,1800,3946832066,4,1⟩,⟨47,175,1840,6960,11796113603,1,1⟩],
  [⟨4,123,495,4880,7337800500,5,1⟩,⟨124,175,4920,6960,13245432399,1,1⟩],
  [⟨4,175,561,6960,17352916696,4,1⟩],
  [⟨4,175,627,6960,19119885348,4,1⟩],
  [⟨5,175,693,6960,20919976265,4,1⟩],
  [⟨5,175,759,6960,22755693938,4,1⟩],
  [⟨5,175,825,6960,26825342577,4,1⟩],
  [⟨6,175,891,6960,28892095588,4,1⟩],
  [⟨6,175,957,6960,31001725492,4,1⟩],
  [⟨6,175,1023,6960,33156314426,4,1⟩],
  [⟨7,175,1089,6960,35357832114,4,1⟩],
  [⟨7,175,1155,6960,37608137929,4,1⟩],
  [⟨7,175,1221,6960,39908983270,4,1⟩],
  [⟨8,175,1287,6960,42262014241,4,1⟩],
  [⟨8,175,1353,6960,44668774611,4,1⟩],
  [⟨8,175,1419,6960,47130709031,4,1⟩],
  [⟨9,175,1485,6960,49649166436,4,1⟩],
  [⟨9,175,1551,6960,52225403615,4,1⟩],
  [⟨9,175,1617,6960,54860588892,4,1⟩],
  [⟨10,175,1683,6960,57555805873,4,1⟩],
  [⟨10,175,1749,6960,60312057224,4,1⟩],
  [⟨10,175,1815,6960,67829513925,4,1⟩],
  [⟨11,175,1881,6960,70881259174,4,1⟩],
  [⟨11,175,1947,6960,73998041444,4,1⟩],
  [⟨11,175,2013,6960,77180642897,4,1⟩],
  [⟨12,175,2079,6960,80429781381,4,1⟩],
  [⟨12,175,2145,6960,83746113685,4,1⟩],
  [⟨12,175,2211,6960,87130238696,4,1⟩],
  [⟨13,175,2277,6960,90582700446,4,1⟩],
  [⟨13,175,2343,6960,94103991053,4,1⟩],
  [⟨13,175,2409,6960,97694553544,4,1⟩],
  [⟨14,175,2475,6960,101354784547,4,1⟩],
  [⟨14,175,2541,6960,105085036873,4,1⟩],
  [⟨14,175,2607,6960,108885621968,4,1⟩],
  [⟨15,175,2673,6960,112756812241,4,1⟩],
  [⟨15,175,2739,6960,116698843275,4,1⟩],
  [⟨15,175,2805,6960,120711915917,4,1⟩],
  [⟨16,175,2871,6960,124796198256,4,1⟩],
  [⟨16,175,2937,6960,128951827488,5,1⟩],
  [⟨16,175,3003,6960,133178911671,5,1⟩],
  [⟨17,175,3069,6960,137477531383,5,1⟩],
  [⟨17,175,3135,6960,141847741273,5,1⟩],
  [⟨17,175,3201,6960,151054423875,5,1⟩],
  [⟨18,175,3267,6960,155683219756,5,1⟩],
  [⟨18,175,3333,6960,160384878788,5,1⟩],
  [⟨18,175,3399,6960,165159378506,5,1⟩],
  [⟨19,175,3465,6960,170006676073,5,1⟩],
  [⟨19,175,3531,6960,174926709368,5,1⟩],
  [⟨19,175,3597,6960,179919398006,5,1⟩],
  [⟨20,175,3663,6960,184984644296,5,1⟩],
  [⟨20,175,3729,6960,190122334130,5,1⟩],
  [⟨20,175,3795,6960,195332337830,5,1⟩],
  [⟨21,175,3861,6960,200614510926,5,1⟩],
  [⟨21,175,3927,6960,205968694895,5,1⟩],
  [⟨21,175,3993,6960,211394717846,6,1⟩],
  [⟨22,175,4059,6960,216892395166,6,1⟩],
  [⟨22,175,4125,6960,222461530120,6,1⟩],
  [⟨22,175,4191,6960,228101914413,6,1⟩],
  [⟨23,175,4257,6960,233813328717,6,1⟩],
  [⟨23,175,4323,6960,239595543164,6,1⟩],
  [⟨23,175,4389,6960,245448317805,6,1⟩],
  [⟨24,175,4455,6960,251371403038,6,1⟩],
  [⟨24,175,4521,6960,257364540014,6,1⟩],
  [⟨24,175,4587,6960,263427461011,6,1⟩],
  [⟨25,175,4653,6960,269559889781,7,1⟩]]
def far : List (List Window) := [
  [⟨1,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨12,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,0,0,0,0,0⟩],
  [⟨13,122,2409,4840,50837998288,4,1⟩],
  [⟨14,122,2475,4840,52630304023,4,1⟩],
  [⟨14,122,2541,4840,54451921529,4,1⟩],
  [⟨14,122,2607,4840,56302955630,4,1⟩],
  [⟨15,122,2673,4840,58183491503,4,1⟩],
  [⟨15,122,2739,4840,60093595542,4,1⟩],
  [⟨15,122,2805,4840,62033316171,4,1⟩],
  [⟨16,122,2871,4840,64002684646,4,1⟩],
  [⟨16,122,2937,4840,66001715795,4,1⟩],
  [⟨16,122,3003,4840,68030408750,4,1⟩],
  [⟨17,122,3069,4840,70088747619,4,1⟩],
  [⟨17,122,3135,4840,72176702145,4,1⟩]]
theorem valid : Trimmed firm6x2f14160 175 73 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x2f14160

def firm6x3f14160 : Trial := ⟨1695,3,6,12,[33, 30, 26, 21, 15, 7]⟩
namespace Passfirm6x3f14160
def home : List (List Window) := [
  [⟨34,45,1320,1760,786505749,4,1⟩,⟨46,157,1800,6240,2654633330,1,1⟩],
  [⟨31,91,1200,3600,1573710112,4,1⟩,⟨92,157,3640,6240,3714566377,1,1⟩],
  [⟨27,64,1040,2520,1695123173,4,1⟩,⟨65,157,2560,6240,4778676067,1,1⟩],
  [⟨22,52,840,2040,1868545111,4,1⟩,⟨53,157,2080,6240,5852166622,1,1⟩],
  [⟨16,57,600,2240,2319536268,4,1⟩,⟨58,157,2280,6240,6938700087,1,1⟩],
  [⟨8,17,363,640,1722473242,4,1⟩,⟨18,157,680,6240,4539152755,4,1⟩],
  [⟨3,42,429,1640,3084221029,4,1⟩,⟨43,157,1680,6240,9162944656,1,1⟩],
  [⟨4,101,495,4000,5455965401,4,1⟩,⟨102,157,4040,6240,10306038778,1,1⟩],
  [⟨4,157,561,6240,13526825741,4,1⟩],
  [⟨4,157,627,6240,14933715866,4,1⟩],
  [⟨5,157,693,6240,16374098153,4,1⟩],
  [⟨5,157,759,6240,17850373255,4,1⟩],
  [⟨5,157,825,6240,21063026816,4,1⟩],
  [⟨6,157,891,6240,22736492938,4,1⟩],
  [⟨6,157,957,6240,24452739785,4,1⟩],
  [⟨6,157,1023,6240,26213673725,4,1⟩],
  [⟨7,157,1089,6240,28021071780,4,1⟩],
  [⟨7,157,1155,6240,29876585694,4,1⟩],
  [⟨7,157,1221,6240,31781746401,4,1⟩],
  [⟨8,157,1287,6240,33737968813,4,1⟩],
  [⟨8,157,1353,6240,35746556866,4,1⟩],
  [⟨8,157,1419,6240,37808708723,4,1⟩],
  [⟨9,157,1485,6240,39925522083,4,1⟩],
  [⟨9,157,1551,6240,42097999500,4,1⟩],
  [⟨9,157,1617,6240,44327053683,4,1⟩],
  [⟨10,157,1683,6240,46613512698,4,1⟩],
  [⟨10,157,1749,6240,48958125053,4,1⟩],
  [⟨10,157,1815,6240,55032214820,4,1⟩],
  [⟨11,157,1881,6240,57632505889,4,1⟩],
  [⟨11,157,1947,6240,60294335817,4,1⟩],
  [⟨11,157,2013,6240,63018241931,4,1⟩],
  [⟨12,157,2079,6240,65804701916,4,1⟩],
  [⟨12,157,2145,6240,68654137626,4,1⟩],
  [⟨12,157,2211,6240,71566918684,5,1⟩],
  [⟨13,157,2277,6240,74543365896,5,1⟩],
  [⟨13,157,2343,6240,77583754449,5,1⟩],
  [⟨13,157,2409,6240,80688316929,5,1⟩],
  [⟨14,157,2475,6240,83857246137,5,1⟩],
  [⟨14,157,6240,6240,73867929344,1,1⟩],
  [⟨14,157,6240,6240,76665282576,1,1⟩],
  [⟨15,157,6240,6240,79517539659,1,1⟩],
  [⟨15,157,6240,6240,82424750076,1,1⟩],
  [⟨15,157,6240,6240,85386939330,1,1⟩],
  [⟨16,157,6240,6240,88404110522,1,1⟩],
  [⟨16,157,6240,6240,91476245790,1,1⟩],
  [⟨16,157,6240,6240,94603307663,1,1⟩],
  [⟨17,157,6240,6240,97785240302,1,1⟩],
  [⟨17,157,6240,6240,101021970658,1,1⟩],
  [⟨17,157,6240,6240,107548316043,1,1⟩],
  [⟨18,157,6240,6240,110976853352,1,1⟩],
  [⟨18,157,6240,6240,114460900798,1,1⟩],
  [⟨18,157,6240,6240,118000332359,1,1⟩],
  [⟨19,157,6240,6240,121595008717,1,1⟩],
  [⟨19,157,6240,6240,125244778003,1,1⟩],
  [⟨19,157,6240,6240,128949476500,1,1⟩],
  [⟨20,157,6240,6240,132708929282,1,1⟩],
  [⟨20,157,6240,6240,136522950813,1,1⟩],
  [⟨20,157,6240,6240,140391345494,1,1⟩],
  [⟨21,157,6240,6240,144313908179,1,1⟩],
  [⟨21,157,6240,6240,148290424638,1,1⟩],
  [⟨21,157,6240,6240,152320672000,1,1⟩],
  [⟨22,157,6240,6240,156404419154,1,1⟩],
  [⟨22,157,6240,6240,160541427119,1,1⟩]]
def far : List (List Window) := [
  [⟨1,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨2,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨3,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨4,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨5,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨6,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨7,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨8,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨9,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨10,122,0,0,0,0,0⟩],
  [⟨11,122,0,0,0,0,0⟩],
  [⟨11,122,1947,4840,33903406134,4,1⟩],
  [⟨11,122,2013,4840,35377413513,4,1⟩],
  [⟨12,122,2079,4840,36882141255,4,1⟩],
  [⟨12,122,2145,4840,38417786791,4,1⟩],
  [⟨12,122,2211,4840,39984519228,4,1⟩],
  [⟨13,122,2277,4840,41582480926,4,1⟩],
  [⟨13,122,2343,4840,43211789005,4,1⟩],
  [⟨13,122,2409,4840,44872536771,4,1⟩],
  [⟨14,122,2475,4840,46564795064,4,1⟩],
  [⟨14,122,2541,4840,48288613540,4,1⟩],
  [⟨14,122,2607,4840,50044021865,5,1⟩],
  [⟨15,122,2673,4840,51831030853,5,1⟩],
  [⟨15,122,2739,4840,53649633520,5,1⟩],
  [⟨15,122,2805,4840,55499806088,5,1⟩],
  [⟨16,122,2871,4840,57381508909,5,1⟩],
  [⟨16,122,2937,4840,59294687343,5,1⟩],
  [⟨16,122,3003,4840,61239272571,5,1⟩],
  [⟨17,122,3069,4840,63215182351,5,1⟩],
  [⟨17,122,3135,4840,65222321733,5,1⟩]]
theorem valid : Trimmed firm6x3f14160 157 65 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x3f14160

def firm6x4f14160 : Trial := ⟨1618,4,6,13,[32, 29, 25, 20, 14, 6]⟩
namespace Passfirm6x4f14160
def home : List (List Window) := [
  [⟨33,44,1280,1720,759691489,4,1⟩,⟨45,157,1760,6240,2593686351,1,1⟩],
  [⟨30,89,1160,3520,1520528420,5,1⟩,⟨90,157,3560,6240,3629546673,1,1⟩],
  [⟨26,62,1000,2440,1630019168,4,1⟩,⟨63,157,2480,6240,4669838449,1,1⟩],
  [⟨21,50,800,1960,1790094315,4,1⟩,⟨51,157,2000,6240,5719774159,1,1⟩],
  [⟨15,55,560,2160,2226288187,4,1⟩,⟨56,157,2200,6240,6783054087,1,1⟩],
  [⟨7,16,600,600,1385150560,4,1⟩,⟨17,157,640,6240,4440990440,4,4⟩],
  [⟨3,51,429,2000,3327997601,4,1⟩,⟨52,157,2040,6240,8961875820,1,1⟩],
  [⟨4,109,495,4320,5560508834,5,1⟩,⟨110,157,4360,6240,10082887319,1,1⟩],
  [⟨4,157,561,6240,13238248132,4,1⟩],
  [⟨4,157,627,6240,14620250337,4,1⟩],
  [⟨5,157,693,6240,16036369526,4,1⟩],
  [⟨5,157,759,6240,17489032041,4,1⟩],
  [⟨5,157,825,6240,20640083988,4,1⟩],
  [⟨6,157,891,6240,22288701124,4,1⟩],
  [⟨6,157,957,6240,23980814241,4,1⟩],
  [⟨6,157,1023,6240,25718336300,4,1⟩],
  [⟨7,157,1089,6240,27503046328,4,1⟩],
  [⟨7,157,1155,6240,29336593943,4,1⟩],
  [⟨7,157,1221,6240,31220504270,4,1⟩],
  [⟨8,157,1287,6240,33156183198,4,1⟩],
  [⟨8,157,1353,6240,35144922857,4,1⟩],
  [⟨8,157,1419,6240,37187907257,4,1⟩],
  [⟨9,157,1485,6240,39286217983,4,1⟩],
  [⟨9,157,1551,6240,41440839895,4,1⟩],
  [⟨9,157,1617,6240,43652666757,4,1⟩],
  [⟨10,157,1683,6240,45922506744,4,1⟩],
  [⟨10,157,1749,6240,48251087799,4,1⟩],
  [⟨10,157,1815,6240,54232828357,4,1⟩],
  [⟨11,157,1881,6240,56816063538,4,1⟩],
  [⟨11,157,1947,6240,59461408316,4,1⟩],
  [⟨11,157,2013,6240,62169378854,4,1⟩],
  [⟨12,157,2079,6240,64940431737,4,1⟩],
  [⟨12,157,2145,6240,67774967910,4,1⟩],
  [⟨12,157,2211,6240,70673336383,5,1⟩],
  [⟨13,157,2277,6240,73635837726,5,1⟩],
  [⟨13,157,2343,6240,76662727341,5,1⟩],
  [⟨13,157,2409,6240,79754218531,5,1⟩],
  [⟨14,157,2475,6240,82910485366,5,1⟩],
  [⟨14,157,6240,6240,73054504513,1,1⟩],
  [⟨14,157,6240,6240,75841765852,1,1⟩],
  [⟨15,157,6240,6240,78684233231,1,1⟩],
  [⟨15,157,6240,6240,81581942298,1,1⟩],
  [⟨15,157,6240,6240,84534905258,1,1⟩],
  [⟨16,157,6240,6240,87543112440,1,1⟩],
  [⟨16,157,6240,6240,90606533735,1,1⟩],
  [⟨16,157,6240,6240,93725119939,1,1⟩],
  [⟨17,157,6240,6240,96898803983,1,1⟩],
  [⟨17,157,6240,6240,100127502079,1,1⟩],
  [⟨17,157,6240,6240,106592310736,1,1⟩],
  [⟨18,157,6240,6240,110012580214,1,1⟩],
  [⟨18,157,6240,6240,113488560600,1,1⟩],
  [⟨18,157,6240,6240,117020116486,1,1⟩],
  [⟨19,157,6240,6240,120607099585,1,1⟩],
  [⟨19,157,6240,6240,124249349467,1,1⟩],
  [⟨19,157,6240,6240,127946694241,1,1⟩],
  [⟨20,157,6240,6240,131698951182,1,1⟩],
  [⟨20,157,6240,6240,135505927310,1,1⟩],
  [⟨20,157,6240,6240,139367419924,1,1⟩],
  [⟨21,157,6240,6240,143283217101,1,1⟩],
  [⟨21,157,6240,6240,147253098151,1,1⟩],
  [⟨21,157,6240,6240,151276834036,1,1⟩],
  [⟨22,157,6240,6240,155354187761,1,1⟩],
  [⟨22,157,6240,6240,159484914735,1,1⟩]]
def far : List (List Window) := [
  [⟨1,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨11,121,1881,4800,31785512816,4,1⟩],
  [⟨11,121,1947,4800,33207765422,4,1⟩],
  [⟨11,121,2013,4800,34660460503,4,1⟩],
  [⟨12,121,2079,4800,36143813025,4,1⟩],
  [⟨12,121,2145,4800,37658008132,4,1⟩],
  [⟨12,121,2211,4800,39203202840,4,1⟩],
  [⟨13,121,2277,4800,40779527643,4,1⟩],
  [⟨13,121,2343,4800,42387088047,4,1⟩],
  [⟨13,121,2409,4800,44025966010,4,1⟩],
  [⟨14,121,2475,4800,45696221310,4,1⟩],
  [⟨14,121,2541,4800,47397892835,4,1⟩],
  [⟨14,121,2607,4800,49130999784,5,1⟩],
  [⟨15,121,2673,4800,50895542808,5,1⟩],
  [⟨15,121,2739,4800,52691505071,5,1⟩],
  [⟨15,121,2805,4800,54518853245,5,1⟩],
  [⟨16,121,2871,4800,56377538438,5,1⟩],
  [⟨16,121,2937,4800,58267497062,5,1⟩],
  [⟨16,121,3003,4800,60188651644,5,1⟩],
  [⟨17,121,3069,4800,62140911575,5,1⟩],
  [⟨17,121,3135,4800,64124173811,5,1⟩]]
theorem valid : Trimmed firm6x4f14160 157 65 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x4f14160

def firm6x5f14160 : Trial := ⟨1669,5,6,13,[31, 28, 24, 19, 12, 5]⟩
namespace Passfirm6x5f14160
def home : List (List Window) := [
  [⟨32,47,1240,1840,797929001,4,1⟩,⟨48,166,1880,6600,2709111739,1,1⟩],
  [⟨29,97,1120,3840,1612826055,4,1⟩,⟨98,166,3880,6600,3791049808,1,1⟩],
  [⟨25,71,960,2800,1772862685,4,1⟩,⟨72,166,2840,6600,4877772472,1,1⟩],
  [⟨20,58,760,2280,1959705135,4,1⟩,⟨59,166,2320,6600,5974801461,1,1⟩],
  [⟨13,14,480,520,1134744668,4,1⟩,⟨15,102,560,4040,3098411383,4,1⟩,⟨103,166,4080,6600,7086078621,1,1⟩],
  [⟨6,17,640,640,1449766777,4,1⟩,⟨18,166,680,6600,4641467338,4,4⟩],
  [⟨3,65,429,2560,3825834553,4,1⟩,⟨66,166,2600,6600,9364448402,1,1⟩],
  [⟨4,156,495,6200,12022049928,4,1⟩,⟨157,166,6240,6600,10537395756,1,1⟩],
  [⟨4,166,561,6600,13837328439,4,1⟩],
  [⟨4,166,627,6600,15284717741,4,1⟩],
  [⟨5,166,693,6600,16768581958,4,1⟩],
  [⟨5,166,759,6600,18291518868,4,1⟩],
  [⟨5,166,825,6600,21588967831,4,1⟩],
  [⟨6,166,891,6600,23318554361,4,1⟩],
  [⟨6,166,957,6600,25094655918,4,1⟩],
  [⟨6,166,1023,6600,26919319379,4,1⟩],
  [⟨7,166,1089,6600,28794447762,4,1⟩],
  [⟨7,166,1155,6600,30721805194,4,1⟩],
  [⟨7,166,1221,6600,32703022319,4,1⟩],
  [⟨8,166,1287,6600,34739602065,4,1⟩],
  [⟨8,166,1353,6600,36832925657,4,1⟩],
  [⟨8,166,1419,6600,38984258783,4,1⟩],
  [⟨9,166,1485,6600,41194757827,4,1⟩],
  [⟨9,166,1551,6600,43465476087,4,1⟩],
  [⟨9,166,1617,6600,45797369903,4,1⟩],
  [⟨10,166,1683,6600,48191304657,4,1⟩],
  [⟨10,166,1749,6600,50648060578,4,1⟩],
  [⟨10,166,1815,6600,56924427143,4,1⟩],
  [⟨11,166,1881,6600,59650705226,4,1⟩],
  [⟨11,166,1947,6600,62443435521,4,1⟩],
  [⟨11,166,2013,6600,65303175442,4,1⟩],
  [⟨12,166,2079,6600,68230419545,4,1⟩],
  [⟨12,166,2145,6600,71225603758,4,1⟩],
  [⟨12,166,2211,6600,74289109377,5,1⟩],
  [⟨13,166,2277,6600,77421266809,5,1⟩],
  [⟨13,166,2343,6600,80622359087,5,1⟩],
  [⟨13,166,2409,6600,83892625154,5,1⟩],
  [⟨14,166,2475,6600,87232262926,5,1⟩],
  [⟨14,166,6600,6600,76879564404,1,1⟩],
  [⟨14,166,6600,6600,79830207772,1,1⟩],
  [⟨15,166,6600,6600,82840008454,1,1⟩],
  [⟨15,166,6600,6600,85909017650,1,1⟩],
  [⟨15,166,6600,6600,89037262236,1,1⟩],
  [⟨16,166,6600,6600,92224746431,1,1⟩],
  [⟨16,166,6600,6600,95471453323,1,1⟩],
  [⟨16,166,6600,6600,98777346284,1,1⟩],
  [⟨17,166,6600,6600,102142370283,1,1⟩],
  [⟨17,166,6600,6600,105566453089,1,1⟩],
  [⟨17,166,6600,6600,112384451199,1,1⟩],
  [⟨18,166,6600,6600,116012785422,1,1⟩],
  [⟨18,166,6600,6600,119700991514,1,1⟩],
  [⟨18,166,6600,6600,123448944855,1,1⟩],
  [⟨19,166,6600,6600,127256507679,1,1⟩],
  [⟨19,166,6600,6600,131123529855,1,1⟩],
  [⟨19,166,6600,6600,135049849599,1,1⟩],
  [⟨20,166,6600,6600,139035294136,1,1⟩],
  [⟨20,166,6600,6600,143079680311,1,1⟩],
  [⟨20,166,6600,6600,147182815150,1,1⟩],
  [⟨21,166,6600,6600,151344496382,1,1⟩],
  [⟨21,166,6600,6600,155564512915,1,1⟩],
  [⟨21,166,6600,6600,159842645282,1,1⟩],
  [⟨22,166,6600,6600,164178666051,1,1⟩],
  [⟨22,166,6600,6600,168572340198,1,1⟩],
  [⟨22,166,6600,6600,173023425458,1,1⟩],
  [⟨23,166,6600,6600,177531672646,1,1⟩],
  [⟨23,166,6600,6600,182096825956,1,1⟩],
  [⟨23,166,6600,6600,186718623231,1,1⟩]]
def far : List (List Window) := [
  [⟨1,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨2,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨3,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨4,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨5,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨6,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨7,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨8,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨9,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨10,121,0,0,0,0,0⟩],
  [⟨11,121,0,0,0,0,0⟩],
  [⟨11,121,1947,4800,33544023244,4,1⟩],
  [⟨11,121,2013,4800,35003813134,4,1⟩],
  [⟨12,121,2079,4800,36494066766,4,1⟩],
  [⟨12,121,2145,4800,38014975812,4,1⟩],
  [⟨12,121,2211,4800,39566703823,4,1⟩],
  [⟨13,121,2277,4800,41149387804,4,1⟩],
  [⟨13,121,2343,4800,42763139717,4,1⟩],
  [⟨13,121,2409,4800,44408047895,4,1⟩],
  [⟨14,121,2475,4800,46084178391,4,1⟩],
  [⟨14,121,2541,4800,47791576243,4,1⟩],
  [⟨14,121,2607,4800,49530266669,4,1⟩],
  [⟨15,121,2673,4800,51300256191,4,1⟩],
  [⟨15,121,2739,4800,53101533689,5,1⟩],
  [⟨15,121,2805,4800,54934071387,5,1⟩],
  [⟨16,121,2871,4800,56797825780,5,1⟩],
  [⟨16,121,2937,4800,58692738496,5,1⟩],
  [⟨16,121,3003,4800,60618737105,5,1⟩],
  [⟨17,121,3069,4800,62575735871,5,1⟩],
  [⟨17,121,3135,4800,64563636452,5,1⟩]]
theorem valid : Trimmed firm6x5f14160 166 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x5f14160

def firm6x6f14160 : Trial := ⟨1524,6,6,14,[30, 27, 23, 18, 12, 4]⟩
namespace Passfirm6x6f14160
def home : List (List Window) := [
  [⟨31,44,1200,1720,737303301,5,1⟩,⟨45,166,1760,6600,2588865580,1,1⟩],
  [⟨28,89,1080,3520,1475884402,4,1⟩,⟨90,166,3560,6600,3623342466,1,1⟩],
  [⟨24,64,920,2520,1607907507,4,1⟩,⟨65,166,2560,6600,4663143036,1,1⟩],
  [⟨19,52,720,2040,1772662517,4,1⟩,⟨53,166,2080,6600,5713817028,1,1⟩],
  [⟨13,53,480,2080,2121352890,4,1⟩,⟨54,166,2120,6600,6779392125,1,1⟩],
  [⟨5,15,560,560,1302073632,4,1⟩,⟨16,166,600,6600,4448391919,4,4⟩],
  [⟨3,72,429,2840,3860528435,4,1⟩,⟨73,166,2880,6600,8968706096,1,1⟩],
  [⟨4,162,495,6440,11752612237,4,1⟩,⟨163,166,6480,6600,10098483308,1,1⟩],
  [⟨4,166,561,6600,13270143372,4,1⟩],
  [⟨4,166,627,6600,14669098294,4,1⟩],
  [⟨5,166,693,6600,16105861923,4,1⟩],
  [⟨5,166,759,6600,17583081277,4,1⟩],
  [⟨5,166,825,6600,20760081230,4,1⟩],
  [⟨6,166,891,6600,22441738346,4,1⟩],
  [⟨6,166,957,6600,24171416423,4,1⟩],
  [⟨6,166,1023,6600,25951169703,4,1⟩],
  [⟨7,166,1089,6600,27782898811,4,1⟩],
  [⟨7,166,1155,6600,29668356809,4,1⟩],
  [⟨7,166,1221,6600,31609155698,4,1⟩],
  [⟨8,166,1287,6600,33606773257,4,1⟩],
  [⟨8,166,1353,6600,35662560071,4,1⟩],
  [⟨8,166,1419,6600,37777746665,4,1⟩],
  [⟨9,166,1485,6600,39953450619,4,1⟩],
  [⟨9,166,1551,6600,42190683595,4,1⟩],
  [⟨9,166,1617,6600,44490358190,4,1⟩],
  [⟨10,166,1683,6600,46853294581,4,1⟩],
  [⟨10,166,1749,6600,49280226889,4,1⟩],
  [⟨10,166,1815,6600,55377749826,4,1⟩],
  [⟨11,166,1881,6600,58072359687,4,1⟩],
  [⟨11,166,1947,6600,60834555328,4,1⟩],
  [⟨11,166,2013,6600,63664848119,4,1⟩],
  [⟨12,166,2079,6600,66563687115,5,1⟩],
  [⟨12,166,2145,6600,69531463525,5,1⟩],
  [⟨12,166,2211,6600,72568514883,5,1⟩],
  [⟨13,166,2277,6600,75675128950,5,1⟩],
  [⟨13,166,6600,6600,66879709080,1,1⟩],
  [⟨13,166,6600,6600,69633234359,1,1⟩],
  [⟨14,166,6600,6600,72446269408,1,1⟩],
  [⟨14,166,6600,6600,75318918063,1,1⟩],
  [⟨14,166,6600,6600,78251255249,1,1⟩],
  [⟨15,166,6600,6600,81243329073,1,1⟩],
  [⟨15,166,6600,6600,84295162746,1,1⟩],
  [⟨15,166,6600,6600,87406756371,1,1⟩],
  [⟨16,166,6600,6600,90578088571,1,1⟩],
  [⟨16,166,6600,6600,93809118000,1,1⟩],
  [⟨16,166,6600,6600,97099784724,1,1⟩],
  [⟨17,166,6600,6600,100450011495,1,1⟩],
  [⟨17,166,6600,6600,103859704923,1,1⟩],
  [⟨17,166,6600,6600,110560315060,1,1⟩],
  [⟨18,166,6600,6600,114173854422,1,1⟩],
  [⟨18,166,6600,6600,117847642989,1,1⟩],
  [⟨18,166,6600,6600,121581537841,1,1⟩],
  [⟨19,166,6600,6600,125375383791,1,1⟩],
  [⟨19,166,6600,6600,129229014126,1,1⟩],
  [⟨19,166,6600,6600,133142251286,1,1⟩],
  [⟨20,166,6600,6600,137114907485,1,1⟩],
  [⟨20,166,6600,6600,141146785285,1,1⟩],
  [⟨20,166,6600,6600,145237678129,1,1⟩],
  [⟨21,166,6600,6600,149387370821,1,1⟩],
  [⟨21,166,6600,6600,153595639976,1,1⟩],
  [⟨21,166,6600,6600,157862254430,1,1⟩],
  [⟨22,166,6600,6600,162186975618,1,1⟩],
  [⟨22,166,6600,6600,166569557928,1,1⟩],
  [⟨22,166,6600,6600,171009749012,1,1⟩],
  [⟨23,166,6600,6600,175507290091,1,1⟩],
  [⟨23,166,6600,6600,180061916219,1,1⟩],
  [⟨23,166,6600,6600,184673356539,7,1⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,1815,4760,29625286669,4,1⟩],
  [⟨11,120,1881,4760,30993586207,4,1⟩],
  [⟨11,120,1947,4760,32392120933,4,1⟩],
  [⟨11,120,2013,4760,33821121891,4,1⟩],
  [⟨12,120,2079,4760,35280788658,4,1⟩],
  [⟨12,120,2145,4760,36771291173,4,1⟩],
  [⟨12,120,2211,4760,38292771482,4,1⟩],
  [⟨13,120,2277,4760,39845345384,4,1⟩],
  [⟨13,120,2343,4760,41429104002,4,1⟩],
  [⟨13,120,2409,4760,43044115248,4,1⟩],
  [⟨14,120,2475,4760,44690425213,4,1⟩],
  [⟨14,120,2541,4760,46368059470,4,1⟩],
  [⟨14,120,2607,4760,48077024286,5,1⟩],
  [⟨15,120,2673,4760,49817307772,5,1⟩],
  [⟨15,120,2739,4760,51588880943,5,1⟩],
  [⟨15,120,2805,4760,53391698712,5,1⟩],
  [⟨16,120,2871,4760,55225700819,5,1⟩],
  [⟨16,120,2937,4760,57090812687,5,1⟩],
  [⟨16,120,3003,4760,58986946231,5,1⟩],
  [⟨17,120,3069,4760,60914000597,5,1⟩],
  [⟨17,120,3135,4760,62871862852,5,1⟩]]
theorem valid : Trimmed firm6x6f14160 166 69 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x6f14160

def firm6x7f14160 : Trial := ⟨1539,7,6,15,[29, 26, 22, 17, 11, 3]⟩
namespace Passfirm6x7f14160
def home : List (List Window) := [
  [⟨30,44,1160,1720,740921248,4,1⟩,⟨45,174,1760,6920,2663878025,1,1⟩],
  [⟨27,92,1040,3640,1508151731,4,1⟩,⟨93,174,3680,6920,3728446831,1,1⟩],
  [⟨23,68,880,2680,1666105275,5,1⟩,⟨69,174,2720,6920,4798796087,1,1⟩],
  [⟨18,55,680,2160,1832628121,4,1⟩,⟨56,174,2200,6920,5880762490,1,1⟩],
  [⟨12,54,440,2120,2151940715,4,1⟩,⟨55,174,2160,6920,6978613150,1,1⟩],
  [⟨4,15,560,560,1308433327,4,1⟩,⟨16,174,600,6920,4582607558,4,4⟩],
  [⟨3,85,429,3360,4228555303,4,1⟩,⟨86,174,3400,6920,9236281713,1,1⟩],
  [⟨4,141,495,5600,6247220130,5,4⟩,⟨142,174,5640,6920,10402528552,1,1⟩],
  [⟨4,174,561,6920,13673695472,4,1⟩],
  [⟨4,174,627,6920,15120007025,4,1⟩],
  [⟨5,174,693,6920,16606580460,4,1⟩],
  [⟨5,174,759,6920,18136225896,4,1⟩],
  [⟨5,174,825,6920,21416307493,4,1⟩],
  [⟨6,174,891,6920,23159509624,4,1⟩],
  [⟨6,174,957,6920,24953810808,4,1⟩],
  [⟨6,174,1023,6920,26801383369,4,1⟩],
  [⟨7,174,1089,6920,28704234584,4,1⟩],
  [⟨7,174,1155,6920,30664213482,4,1⟩],
  [⟨7,174,1221,6920,32683018124,4,1⟩],
  [⟨8,174,1287,6920,34762203216,4,1⟩],
  [⟨8,174,1353,6920,36903187925,4,1⟩],
  [⟨8,174,1419,6920,39107263756,4,1⟩],
  [⟨9,174,1485,6920,41375602401,4,1⟩],
  [⟨9,174,1551,6920,43709263444,4,1⟩],
  [⟨9,174,1617,6920,46109201865,4,1⟩],
  [⟨10,174,1683,6920,48576275275,4,1⟩],
  [⟨10,174,1749,6920,51111250838,4,1⟩],
  [⟨10,174,1815,6920,57431482789,4,1⟩],
  [⟨11,174,1881,6920,60247030701,4,1⟩],
  [⟨11,174,1947,6920,63134290649,4,1⟩],
  [⟨11,174,2013,6920,66093797752,4,1⟩],
  [⟨12,174,2079,6920,69126022197,5,1⟩],
  [⟨12,174,2145,6920,72231374021,5,1⟩],
  [⟨12,174,2211,6920,75410207568,5,1⟩],
  [⟨13,174,2277,6920,78662825643,5,1⟩],
  [⟨13,174,6920,6920,69541219926,1,1⟩],
  [⟨13,174,6920,6920,72425776674,1,1⟩],
  [⟨14,174,6920,6920,75373455140,1,1⟩],
  [⟨14,174,6920,6920,78384367656,1,1⟩],
  [⟨14,174,6920,6920,81458596917,1,1⟩],
  [⟨15,174,6920,6920,84596198176,1,1⟩],
  [⟨15,174,6920,6920,87797201270,1,1⟩],
  [⟨15,174,6920,6920,91061612478,1,1⟩],
  [⟨16,174,6920,6920,94389416233,1,1⟩],
  [⟨16,174,6920,6920,97780576687,1,1⟩],
  [⟨16,174,6920,6920,101235039159,1,1⟩],
  [⟨17,174,6920,6920,104752731452,1,1⟩],
  [⟨17,174,6920,6920,108333565066,1,1⟩],
  [⟨17,174,6920,6920,115323424439,1,1⟩],
  [⟨18,174,6920,6920,119119309012,1,1⟩],
  [⟨18,174,6920,6920,122979212266,1,1⟩],
  [⟨18,174,6920,6920,126902996163,1,1⟩],
  [⟨19,174,6920,6920,130890510374,1,1⟩],
  [⟨19,174,6920,6920,134941593043,1,1⟩],
  [⟨19,174,6920,6920,139056071482,1,1⟩],
  [⟨20,174,6920,6920,143233762812,1,1⟩],
  [⟨20,174,6920,6920,147474474555,1,1⟩],
  [⟨20,174,6920,6920,151778005175,1,1⟩],
  [⟨21,174,6920,6920,156144144575,1,1⟩],
  [⟨21,174,6920,6920,160572674557,1,1⟩],
  [⟨21,174,6920,6920,165063369243,1,1⟩],
  [⟨22,174,6920,6920,169615995459,1,1⟩],
  [⟨22,174,6920,6920,174230313097,1,1⟩],
  [⟨22,174,6920,6920,178906075437,1,1⟩],
  [⟨23,174,6920,6920,183643029452,1,1⟩],
  [⟨23,174,6920,6920,188440916086,1,1⟩],
  [⟨23,174,6920,6920,193299470507,1,1⟩],
  [⟨24,174,6920,6920,198218422342,7,1⟩],
  [⟨24,174,6920,6920,203197495895,7,1⟩],
  [⟨24,174,6920,6920,208236410347,8,1⟩],
  [⟨25,174,6920,6920,213334879936,8,1⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨9,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,0,0,0,0,0⟩],
  [⟨10,120,1815,4760,29721858981,4,1⟩],
  [⟨11,120,1881,4760,31092369074,4,1⟩],
  [⟨11,120,1947,4760,32493051228,4,1⟩],
  [⟨11,120,2013,4760,33924138581,4,1⟩],
  [⟨12,120,2079,4760,35385832824,4,1⟩],
  [⟨12,120,2145,4760,36878306011,4,1⟩],
  [⟨12,120,2211,4760,38401702295,4,1⟩],
  [⟨13,120,2277,4760,39956139566,4,1⟩],
  [⟨13,120,2343,4760,41541711007,4,1⟩],
  [⟨13,120,2409,4760,43158486556,4,1⟩],
  [⟨14,120,2475,4760,44806514290,4,1⟩],
  [⟨14,120,2541,4760,46485821719,4,1⟩],
  [⟨14,120,2607,4760,48196417003,4,1⟩],
  [⟨15,120,2673,4760,49938290087,5,1⟩],
  [⟨15,120,2739,4760,51711413769,5,1⟩],
  [⟨15,120,2805,4760,53515744688,5,1⟩],
  [⟨16,120,2871,4760,55351224251,5,1⟩],
  [⟨16,120,2937,4760,57217779493,5,1⟩],
  [⟨16,120,3003,4760,59115323883,5,1⟩],
  [⟨17,120,3069,4760,61043758062,5,1⟩],
  [⟨17,120,3135,4760,63002970537,5,1⟩]]
theorem valid : Trimmed firm6x7f14160 174 73 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x7f14160

def firm6x7f137800 : Trial := ⟨957,7,6,1,[29, 26, 22, 17, 10, 3]⟩
namespace Passfirm6x7f137800
def home : List (List Window) := [
  [⟨30,42,1160,1640,570641070,4,1⟩,⟨43,99,1680,3920,1581601206,1,1⟩],
  [⟨27,73,1040,2880,1059174286,4,1⟩,⟨74,99,2920,3920,2214572520,1,1⟩],
  [⟨23,52,880,2040,1148934734,5,1⟩,⟨53,99,2080,3920,2850844122,1,1⟩],
  [⟨18,45,680,1760,1308804597,4,1⟩,⟨46,99,1800,3920,3493681244,1,1⟩],
  [⟨11,16,400,600,934647061,4,1⟩,⟨17,99,640,3920,4145403795,1,1⟩],
  [⟨4,14,520,520,998433825,4,1⟩,⟨15,99,560,3920,4807966750,1,1⟩],
  [⟨3,87,429,3440,6043031992,4,1⟩,⟨88,99,3480,3920,5483127755,1,1⟩],
  [⟨4,99,495,3920,7277419528,4,1⟩],
  [⟨4,99,561,3920,8108739862,4,1⟩],
  [⟨4,99,627,3920,8960253677,4,1⟩],
  [⟨5,99,693,3920,9833501208,4,1⟩],
  [⟨5,99,759,3920,10729912471,4,1⟩],
  [⟨5,99,825,3920,12666999156,4,1⟩],
  [⟨6,99,891,3920,13685110453,4,1⟩],
  [⟨6,99,957,3920,14730449071,4,1⟩],
  [⟨6,99,1023,3920,15804084060,4,1⟩],
  [⟨7,99,1089,3920,16906993271,4,1⟩],
  [⟨7,99,1155,3920,18040067106,4,1⟩],
  [⟨7,99,1221,3920,19204112456,4,1⟩],
  [⟨8,99,1287,3920,20399856752,4,1⟩],
  [⟨8,99,1353,3920,21627952090,4,1⟩],
  [⟨8,99,1419,3920,22888979357,4,1⟩],
  [⟨9,99,1485,3920,24183452324,4,1⟩],
  [⟨9,99,1551,3920,25511821657,4,1⟩],
  [⟨9,99,1617,3920,26874478807,4,1⟩],
  [⟨10,99,1683,3920,28271759775,4,1⟩],
  [⟨10,99,1749,3920,29703948696,4,1⟩],
  [⟨10,99,1815,3920,33381266352,4,1⟩],
  [⟨11,99,1881,3920,34967557815,4,1⟩],
  [⟨11,99,1947,3920,36590308548,4,1⟩],
  [⟨11,99,2013,3920,38249657011,4,1⟩],
  [⟨12,99,2079,3920,39945703068,4,1⟩],
  [⟨12,99,2145,3920,41678510484,5,1⟩],
  [⟨12,99,2211,3920,43448109252,5,1⟩],
  [⟨13,99,2277,3920,45254497772,5,1⟩],
  [⟨13,99,2343,3920,47097644864,5,1⟩],
  [⟨13,99,2409,3920,48977491652,5,1⟩],
  [⟨14,99,2475,3920,50893953296,5,1⟩],
  [⟨14,99,2541,3920,52846920597,5,1⟩],
  [⟨14,99,2607,3920,54836261485,5,1⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨2,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨3,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨4,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨5,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨6,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨7,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,0,0,0,0,0⟩],
  [⟨8,120,1419,4760,18676872040,4,1⟩],
  [⟨9,120,1485,4760,19769449531,4,1⟩],
  [⟨9,120,1551,4760,20893453751,4,1⟩],
  [⟨9,120,1617,4760,22049243407,4,1⟩],
  [⟨10,120,1683,4760,23237128848,4,1⟩],
  [⟨10,120,1749,4760,24457375695,5,1⟩],
  [⟨10,120,1815,4760,25710208253,5,1⟩],
  [⟨11,120,1881,4760,26995812696,5,1⟩],
  [⟨11,120,1947,4760,28314340034,5,1⟩],
  [⟨11,120,4760,4760,25161806222,1,1⟩],
  [⟨12,120,4760,4760,26336269786,1,1⟩],
  [⟨12,120,4760,4760,27538885387,1,1⟩],
  [⟨12,120,4760,4760,28769683396,1,1⟩],
  [⟨13,120,4760,4760,30028674332,1,1⟩],
  [⟨13,120,4760,4760,31315850394,1,1⟩],
  [⟨13,120,4760,4760,32631186859,1,1⟩],
  [⟨14,120,4760,4760,33974643367,1,1⟩],
  [⟨14,120,4760,4760,35346165078,1,1⟩],
  [⟨14,120,4760,4760,36745683744,1,1⟩],
  [⟨15,120,4760,4760,38173118672,1,1⟩],
  [⟨15,120,4760,4760,39628377603,1,1⟩],
  [⟨15,120,4760,4760,41111357514,1,1⟩],
  [⟨16,120,4760,4760,42621945343,1,1⟩],
  [⟨16,120,4760,4760,44160018652,1,1⟩],
  [⟨16,120,4760,4760,45725446224,1,1⟩],
  [⟨17,120,4760,4760,47318088608,6,1⟩],
  [⟨17,120,4760,4760,48937798616,6,1⟩]]
theorem valid : Trimmed firm6x7f137800 99 42 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm6x7f137800

end Aster71.Tests
end
end UnitFirm6List0
