import ProximityPrize.SubmissionLower.ThinDef
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2.Thin
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def mix (t seed valY valP valQ : R) (g : K) (i l d a b c e f : ℕ) : R :=
  let v := valY - algebraMap K R g * seed
  t^i * seed^l * v^d * valY^a * valP^b * valQ^c *
    (t*valP-v)^e * (t^2*valQ-(t*valP-v))^f

def cut (B J C l a k : ℕ) := B+J-min l a-min k (C-l)

section
variable (t seed valY valP valQ : R) (g : K)
local notation "M" => mix t seed valY valP valQ g

open Classical in
def basisTerm (B i l a b c : ℕ) : R :=
  if g = 0 then M i l a 0 b c 0 0
  else M i (l-a) (min l a) (B-(a+b+c)) b c 0 0

private theorem seedStep (i l d a b c : ℕ) :
    g • M i (l+1) d a b c 0 0 =
        M i l d (a+1) b c 0 0 - M i l (d+1) a b c 0 0 := by
  simp only [mix, Algebra.smul_def,pow_succ]
  ring

private theorem pStep (i l d a b c e f : ℕ) :
    M (i+1) l d a (b+1) c e f =
      M i l d a b c (e+1) f + M i l (d+1) a b c e f := by
  simp only [mix,pow_succ]
  ring

private theorem qStep (i l d a b c e f : ℕ) :
    M (i+2) l d a b (c+1) e f =
      M i l d a b c e (f+1) + M i l d a b c (e+1) f := by
  simp only [mix,pow_succ]
  ring

variable {t seed valY valP valQ g} {W : Submodule K R} {B J C N : ℕ}

private theorem expand
    (prev : ∀ i l d a b c : ℕ, l ≤ C → (g = 0 ∨ l+d ≤ C) →
       d+a+b+c ≤ B → b+2*c ≤ J → b+2*c < N → M i l d a b c 0 0 ∈ W)
    (i l d a b c e f : ℕ) (hl : l ≤ C) (hs : g = 0 ∨ l+d+e+f ≤ C)
    (hq : d+a+b+c+e+f ≤ B) (hj : b+2*c+e+2*f ≤ J) (hn : b+2*c+e+2*f < N) :
    M i l d a b c e f ∈ W := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e+2*f ≤ m := ⟨_,le_rfl⟩
  induction m generalizing i l d a b c e f with
  | zero =>
    have he : e = 0 := by omega
    have hf : f = 0 := by omega
    subst e f
    exact prev _ _ _ _ _ _ hl (hs.imp_right (by omega)) (by omega) (by omega) (by omega)
  | succ m ih =>
    cases f with
    | succ f =>
      rw [eq_sub_of_add_eq (qStep t seed valY valP valQ g i l d a b c e f).symm]
      apply W.sub_mem
      · apply ih <;> first | omega | exact hs.imp_right (by omega)
      · apply ih <;> first | omega | exact hs.imp_right (by omega)
    | zero =>
      cases e with
      | zero => exact prev _ _ _ _ _ _ hl (hs.imp_right (by omega)) (by omega) (by omega) (by omega)
      | succ e =>
        rw [eq_sub_of_add_eq (pStep t seed valY valP valQ g i l d a b c e 0).symm]
        apply W.sub_mem
        · apply ih <;> first | omega | exact hs.imp_right (by omega)
        · apply ih <;> first | omega | exact hs.imp_right (by omega)

private theorem fade (ht : t^(B+J) = 0)
    (hy : ∃ y, valY - algebraMap K R g * seed = t*y)
    (hp : ∃ y, t*valP - valY + algebraMap K R g * seed = t^2*y)
    (hc : ∃ y, t^2*valQ - t*valP + valY - algebraMap K R g * seed = t^3*y)
    (prev : ∀ i l d a b c : ℕ, l ≤ C → (g = 0 ∨ l+d ≤ C) →
       d+a+b+c ≤ B → b+2*c ≤ J → b+2*c < N → M i l d a b c 0 0 ∈ W)
    (r i l d a b c e f : ℕ) (hl : l ≤ C) (hs : g = 0 ∨ l+d+e+f+r ≤ C)
    (hq : d+a+b+c+e+f ≤ B) (hj : b+2*c+e+2*f ≤ J) (hn : b+2*c+e+2*f ≤ N)
    (hi : b+2*c ≤ i) (hr : r ≤ b+c) (hz : B+J ≤ i+d+2*e+3*f+r) :
    M i l d a b c e f ∈ W := by
  induction r generalizing i l d a b c e f with
  | zero =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hp
    obtain ⟨w, hw⟩ := hc
    have hv' : t*valP-(valY-algebraMap K R g*seed) = t^2*v := by rw [← hv]; ring
    have hw' : t^2*valQ-(t*valP-(valY-algebraMap K R g*seed)) = t^3*w := by rw [← hw]; ring
    have hz' : t^(i+d+2*e+3*f) = 0 := pow_eq_zero_of_le (by omega) ht
    have H : M i l d a b c e f =
        t^(i+d+2*e+3*f) * (seed^l * valY^a * valP^b * valQ^c * u^d * v^e * w^f) := by
      unfold mix
      dsimp only
      rw [hw',hv',hu]
      simp only [mul_pow, pow_add, pow_mul]
      ring
    rw [H,hz',zero_mul]
    exact W.zero_mem
  | succ r ih =>
    cases b with
    | succ b =>
      cases i with
      | zero => omega
      | succ i =>
        rw [pStep]
        apply W.add_mem
        · apply ih <;> first | omega | exact hs.imp_right (by omega)
        · apply expand prev <;> first | omega | exact hs.imp_right (by omega)
    | zero =>
      cases c with
      | zero => omega
      | succ c =>
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i-2,by omega⟩
        rw [qStep]
        apply W.add_mem
        · apply ih <;> first | omega | exact hs.imp_right (by omega)
        · apply expand prev <;> first | omega | exact hs.imp_right (by omega)

def jetTerm (t seed valY valP valQ : R) (i l a b c : ℕ) : R :=
  t^i * seed^l * valY^a * valP^b * valQ^c

theorem diagonal (ht : t^(B+J) = 0)
    (hy : ∃ y, valY - algebraMap K R g * seed = t*y)
    (hp : ∃ y, t*valP - valY + algebraMap K R g * seed = t^2*y)
    (hc : ∃ y, t^2*valQ - t*valP + valY - algebraMap K R g * seed = t^3*y)
    (base : ∀ i l a b c : ℕ, l ≤ C → a+b+c ≤ B → b+2*c ≤ J →
      i < cut B J C l a (b+c) → basisTerm t seed valY valP valQ g B i l a b c ∈ W)
    (i l a b c : ℕ) (hl : l ≤ C) (hq : a+b+c ≤ B) (hj : b+2*c ≤ J) :
    jetTerm t seed valY valP valQ i l a b c ∈ W := by
  classical
  suffices ∀ i l d a b c : ℕ, l ≤ C → (g = 0 ∨ l+d ≤ C) →
       d+a+b+c ≤ B → b+2*c ≤ J → M i l d a b c 0 0 ∈ W by
    simpa only [jetTerm,mix,pow_zero,mul_one] using this i l 0 a b c hl (.inr (by omega))
      (by omega) hj
  intro i l d a b c hl hs hq hj
  generalize hn : b+2*c = N
  induction N using Nat.strong_induction_on generalizing i l d a b c with
  | ind N ih =>
    have prev : ∀ i l d a b c : ℕ, l ≤ C → (g = 0 ∨ l+d ≤ C) →
        d+a+b+c ≤ B → b+2*c ≤ J → b+2*c < N → M i l d a b c 0 0 ∈ W :=
      fun i l d a b c hl hs hq hj hn => ih _ hn i l d a b c hl hs hq hj rfl
    have doneB (i l a b c : ℕ) (hl : l ≤ C) (hq : a+b+c ≤ B) (hj : b+2*c ≤ J)
        (hn : b+2*c = N) : basisTerm t seed valY valP valQ g B i l a b c ∈ W := by
      by_cases low : i < cut B J C l a (b+c)
      · exact base i l a b c hl hq hj low
      unfold basisTerm
      unfold cut at low
      split
      · apply fade ht hy hp hc prev (min (b+c) (C-l)) <;> first | omega | exact .inl (by assumption)
      · apply fade ht hy hp hc prev (min (b+c) (C-l)) <;> omega
    by_cases hg : g = 0
    · have hh := doneB i l (d+a) b c hl hq hj hn
      simp only [basisTerm,hg,ite_true,mix,map_zero,zero_mul,sub_zero,pow_zero,mul_one,pow_add] at *
      convert hh using 1
      ring
    have hld := hs.resolve_left hg
    clear hs
    induction l generalizing d a with
    | zero =>
      have hh := doneB i d (B-(a+b+c)) b c (by omega) (by omega) hj hn
      rw [basisTerm,ite_eq_right hg, show d-(B-(a+b+c)) = 0 by omega,
        show min d (B-(a+b+c)) = d by omega, show B-(B-(a+b+c)+b+c) = a by omega] at hh
      exact hh
    | succ l ihl =>
      by_cases hbig : d+a+b+c = B
      · have hh := doneB i (l+1+d) d b c (by omega) (by omega) hj hn
        rw [basisTerm,ite_eq_right hg, Nat.add_sub_cancel,
          show min (l+1+d) d = d by omega, show B-(d+b+c) = a by omega] at hh
        exact hh
      have hh : g • M i (l+1) d a b c 0 0 ∈ W := by
        rw [seedStep]
        apply W.sub_mem
        · apply ihl <;> omega
        · apply ihl <;> omega
      simpa only [inv_smul_smul₀ hg] using W.smul_mem g⁻¹ hh

end
end
end Koala6971.Order2.Thin
