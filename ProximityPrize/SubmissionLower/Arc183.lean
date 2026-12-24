import ProximityPrize.SubmissionLower.Arc178
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastCorners71 -/
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Bank
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ i' h' k' : ℕ}

def level (b u : ℕ) : ℕ := min 940 <|
  if b=7 ∧ u=6 then 930 else
  if b=8 ∧ u=6 then 880 else
  if b=9 ∧ u=6 then 880 else
  if b=10 ∧ u=5 then 570 else
  if b=10 ∧ u=6 then 825 else
  if b=11 ∧ u=5 then 640 else
  if b=11 ∧ u=6 then 860 else
  if b=12 ∧ u=5 then 710 else
  if b=12 ∧ u=6 then 820 else
  if b=13 ∧ u=5 then 830 else
  if b=13 ∧ u=6 then 850 else
  if b=14 ∧ u=6 then 900 else
  940

theorem level_le (b u : ℕ) : level b u ≤ 940 := Nat.min_le_left .. 
theorem lower_line (hh : h≤level b u) (hline : OnLine p q 0 h (level b u)) (hi : i=131071*b ∨ (131071+level b u)*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i ((131071+level b u)*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by omega : 131071≤(131071+level b u)))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤(131071+level b u) by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

end Aster71.Swell.Bank
end
end

/- AsterCoastTrapezoid71 -/
section
/-! Four verified corners imply all integer heights on each step. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Bank
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

theorem trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ (131071+level b u)*b≤ i) (hj : max i ((131071+level b u)*b)≤j)
    (h₀ : Good b u a w l m e δ c i 0) (h₁ : Good b u a w l m e δ c (max i ((131071+level b u)*b)) (level b u))
    (h₂ : Good b u a w l m e δ c j 0) (h₃ : Good b u a w l m e δ c j (level b u))
    (hh : h≤(level b u)) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Good b u a w l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) (hh.trans (level_le ..))
  have hy := allowed_down hs le_rfl (hh.trans (level_le ..))
  have hA := Good.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj (level_le ..)) h₀ h₁
  have hB := Good.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl (level_le ..)) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Good.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr (hh.trans (level_le ..))) hy hA hB

end Aster71.Swell.Bank
end
end
/- AsterCoastFinance71 -/
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Bank
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

structure Block where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ

def Block.passes (b u a w l d c i : ℕ) (x : Block) :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (d≤e ∧ (i=131071*b ∨ (131071+level b u)*b≤ i) ∧ max i ((131071+level b u)*b)≤j ∧
    e*(j+178460-131071)+j+131071*(a-b)≤m*178460) &&
    corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i ((131071+level b u)*b)) (level b u) &&
    corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j (level b u) &&
    meterTest b u a w m e δ

def Funds (b u a w l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funding b u L h l a w m e δ c

theorem Block.sound {x : Block} (p : Page b u a w l d c)
    (hx : x.passes b u a w l d c i=true) (hh : h≤(level b u)) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    Funds b u a w l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178460-(131071+h)≤j+178460-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr (hh.trans (level_le ..)),meter_sound hm,p.large,p.residual,p.labels,hw,
    trapezoid ha hi hj (corner_sound p.large p.residual h₀)
      (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
      (corner_sound p.large p.residual h₃) hh hl hr hd⟩

def finance (b u a w l d c : ℕ) : ℕ → List Block → Bool
  | i,[] => decide ((b+u)*178460< i)
  | i,x::xs => x.passes b u a w l d c i && finance b u a w l d c (x.top+1) xs

theorem finance_sound {xs : List Block} (p : Page b u a w l d c)
    (hx : finance b u a w l d c i xs=true) (hh : h≤(level b u)) (hl : i≤L) (hr : L≤(b+u)*178460)
    (hd : (131071+h)*b≤L) : Funds b u a w l d c L h := by
  induction xs generalizing i with
  | nil =>
    rw [finance,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    rw [finance,Bool.and_eq_true] at hx
    by_cases h : L≤x.top
    · exact x.sound p hx.1 hh hl h hd
    exact ih hx.2 (by omega)

def Plan (b u : ℕ) := ∃ a w l d c,Page b u a w l d c ∧
  ∀ h L,h≤(level b u) → (131071+h)*b≤L → L≤(b+u)*178460 → Funds b u a w l d c L h

theorem plan {xs : List Block} (p : Page b u a w l d c)
    (hx : finance b u a w l d c (131071*b) xs=true) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => finance_sound p hx hh ?_ hr hd⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Swell.Bank
end
end
/- AsterCoastGroups71 -/
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Bank
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Coverage (b u a w l d c i j : ℕ) :=
  ∀ h L,h≤(level b u) → (131071+h)*b≤L → i≤L → L<j → Funds b u a w l d c L h

def pack (b u a w l d c j : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.passes b u a w l d c i && pack b u a w l d c j (x.top+1) xs

theorem agree {xs : List Block} (p : Page b u a w l d c)
    (hx : pack b u a w l d c j i xs=true) : Coverage b u a w l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.sound p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem Coverage.join (h₀ : Coverage b u a w l d c i j) (h₁ : Coverage b u a w l d c j k) :
    Coverage b u a w l d c i k := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with he|he
  · exact h₀ h L hh hd hl he
  exact h₁ h L hh hd he hr

theorem assemble (p : Page b u a w l d c)
    (hg : Coverage b u a w l d c (131071*b) ((b+u)*178460+1)) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Swell.Bank
end
end
