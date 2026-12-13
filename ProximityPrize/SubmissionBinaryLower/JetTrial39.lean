import ProximityPrize.SubmissionBinaryLower.JetNative
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false

inductive Trial where
  | psi
  | aux
  | skip

def Trial.Local (d : Trial) (m b ν T : ℤ) : Prop :=
  match d with
  | .psi => min 0 b - 6 ≤ T ∧ (2 ≤ m → min 0 b - 2 ≤ T) ∧
      (m=0 → (b=0 → 0 ≤ T) ∧ (b= -1 → -2 ≤ T) ∧ (b=1 → -3 ≤ T)) ∧
      (m=1 → (b=3 → -4 ≤ T) ∧ (b=4 → -2 ≤ T) ∧ (b=5 → 0 ≤ T) ∧ (b=6 → -3 ≤ T) ∧
        (b=0 → (1 ≤ ν → -4 ≤ T) ∧ (2 ≤ ν → 0 ≤ T) ∧ (4 ≤ ν → 6 ≤ T)))
  | .aux => -4 ≤ T ∧ (2 ≤ m → -2 ≤ T) ∧
      (m=0 → (b=0 → 0 ≤ T) ∧ (b= -1 → -2 ≤ T) ∧ (b=1 → -2 ≤ T)) ∧
      (m=1 → (b=3 → 2 ≤ T) ∧ (b=4 → 4 ≤ T) ∧ (b=5 → -2 ≤ T) ∧ (b=0 → (1 ≤ ν → 0 ≤ T) ∧ (4 ≤ ν → 12 ≤ T)))
  | .skip => T=0 ∧ (m=1 → b≠6)

def Trial.price2 (d : Trial) (Z Y δ : ℤ) : ℤ :=
  match d with
  | .psi => 28*Z+5*Y+2*max 0 δ
  | .aux => 24*Z+3*Y
  | .skip => 0

theorem Trial.Local.forget {k : Trial} {m b ν T : ℤ}
    (h : Trial.Local k m b ν T) : Trial.Local k m b 0 T := by
  cases k <;> simp only [Trial.Local] at h ⊢
  · exact ⟨h.1,h.2.1,h.2.2.1,fun p => ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
      (h.2.2.2 p).2.2.1,(h.2.2.2 p).2.2.2.1,fun _ => by omega⟩⟩
  · exact ⟨h.1,h.2.1,h.2.2.1,fun p => ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
      (h.2.2.2 p).2.2.1,fun _ => by omega⟩⟩
  · exact h

end ProximityPrize.SubmissionBinaryLower.FifthJet
