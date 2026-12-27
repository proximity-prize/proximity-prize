import ProximityPrize.SubmissionLower.Arc032
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section Arc033
set_option Elab.async false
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
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨2557,0,0,0,List.replicate 96 229⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home : List (List Window) := List.replicate 96 []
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
  [⟨12,114,0,0,0,0,0⟩],
  [⟨12,114,0,0,0,0,0⟩],
  [⟨13,114,0,0,0,0,0⟩],
  [⟨13,114,0,0,0,0,0⟩],
  [⟨13,114,0,0,0,0,0⟩],
  [⟨14,114,0,0,0,0,0⟩],
  [⟨14,109,0,0,0,0,0⟩,⟨110,114,4360,4520,44180004318,1,1⟩],
  [⟨14,105,0,0,0,0,0⟩,⟨106,114,4200,4520,45659928634,1,1⟩],
  [⟨15,102,0,0,0,0,0⟩,⟨103,114,4080,4520,47162447950,1,1⟩],
  [⟨15,98,0,0,0,0,0⟩,⟨99,114,3920,4520,48687604334,1,1⟩],
  [⟨15,95,0,0,0,0,0⟩,⟨96,114,3800,4520,50886263612,1,1⟩],
  [⟨16,92,0,0,0,0,0⟩,⟨93,114,3680,4520,53949566910,1,1⟩],
  [⟨16,92,2937,3640,54112246837,1,1⟩,⟨93,114,3680,4520,56244216441,1,1⟩],
  [⟨16,94,3003,3720,56515391340,1,1⟩,⟨95,114,3760,4520,57966929005,1,1⟩],
  [⟨17,99,3069,3920,60304938701,1,1⟩,⟨100,114,3960,4520,58802113563,1,1⟩]]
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

def broad : Trial := ⟨2557,0,0,0,[45,42,40,38,36,33,30,26,21,15]⟩

end Aster71.Tests
end
end Arc034

section TrimTrial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable {b u v i j a r t : ℕ} {W : Trial}

def limitA (W : Trial) (a : ℕ) := if a=0 then 229-W.r else a
def limitU (W : Trial) (v : ℕ) := if v=0 then 98-W.t else v
def flood (W : Trial) : Trial := ⟨W.c,W.r,W.t,W.z,List.replicate 96 229⟩

structure Trimmed (W : Trial) (a v : ℕ) : Prop where
  globalCheck : (flood W).Checked
  charge : ∀ b u, 3≤u → u≤3*b → b≤limitA W a → u≤limitU W v → W.limit u<b →
    Afford b u W.r W.t W.z (W.price u)

theorem Trimmed.checked (h : Trimmed W 0 0) : W.Checked := by
  refine ⟨h.globalCheck.rate,h.globalCheck.project,?_,h.globalCheck.foreign⟩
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

def trimTest (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && scanHere W a v 3 M && scanI W true 3 N

theorem trimTest.sound {M N : List (List Window)} (h : trimTest W a v M N = true) :
    Trimmed W a v := by
  simp only [trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤229 at hb
    change u+W.t≤98 at ht
    have hh : u-3 < 96 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤229 at hb;omega)
  exact fun _ _ hu => scanHere.sound hs hu hu

end Aster71.Tests
end
end TrimTrial
