import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32Psi39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32Aux39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH64Psi39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH64Aux39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH64Skip39
import ProximityPrize.SubmissionBinaryLower.AlphaApply39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH16E39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH16D39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32E39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH32D39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH128Psi39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH128Aux39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH128Skip39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH512Psi39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH512Aux39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceH512Skip39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceSpPsi39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceSpAux39
import ProximityPrize.SubmissionBinaryLower.AlphaPriceSpSkip39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
open Point39
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary


private theorem chargeV (P : Point39.Weight) (h : P.S=0) (V S H G L z K r w e c χ v i bc J : ℤ) :
    P.score K r w G e c L χ (H*V) z v i bc J (H*S) =
    P.localPrice K r w G e c L χ (H*V) z v i bc J := by
  simp [Weight.score,Weight.localPrice,h]

private theorem chargeS (P : Point39.Weight) (h : P.V=0) (V S H G L z K r w e c χ v i bc J : ℤ) :
    P.score K r w G e c L χ (H*V) z v i bc J (H*S) =
    P.localPrice K r w G e c L χ (H*S) z v i bc J := by
  simp [Weight.score,Weight.localPrice,h] <;> ring

theorem Point39.ready (t : Point39.Window) (d : FifthJet.Branch) (m : Method)
    (k : FifthJet.Trial) (used : m.uses k) : Ready t d m k := by
  cases t <;> cases d <;> cases m
  · right
    refine ⟨eSpec,validH16E,?_⟩
    intro V S H G b L z pole strong
    exact ⟨V,chargeV (table .h16 .e .simple) rfl V S H G L z,
      fun _ h _ => eInfo h pole⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    refine ⟨dSpec,validH16D,?_⟩
    intro V S H G b L z pole strong
    exact ⟨V,chargeV (table .h16 .d .simple) rfl V S H G L z,
      fun _ h _ => dInfo h pole⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    refine ⟨eSpec,validH32E,?_⟩
    intro V S H G b L z pole strong
    exact ⟨V,chargeV (table .h32 .e .simple) rfl V S H G L z,
      fun _ h _ => eInfo h pole⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH32Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .e .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH32Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .e .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH32Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .e .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · exact Or.inl rfl
  · right
    refine ⟨dSpec,validH32D,?_⟩
    intro V S H G b L z pole strong
    exact ⟨V,chargeV (table .h32 .d .simple) rfl V S H G L z,
      fun _ h _ => dInfo h pole⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH32Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .d .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH32Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .d .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH32Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h32 .d .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH64Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .e .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH64Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .e .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH64Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .e .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH64Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .e .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH64Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .d .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH64Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .d .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH64Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .d .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH64Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h64 .d .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH128Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .e .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH128Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .e .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH128Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .e .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH128Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .e .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH128Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .d .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH128Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .d .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH128Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .d .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH128Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h128 .d .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH512Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .e .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH512Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .e .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH512Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .e .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH512Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .e .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH512Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .d .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validH512Psi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .d .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validH512Aux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .d .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validH512Skip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .h512 .d .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validSpPsi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .e .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validSpPsi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .e .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validSpAux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .e .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validSpSkip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .e .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validSpPsi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .d .psi0) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.psi at used
    subst k
    right
    refine ⟨psiSpec,validSpPsi,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .d .psi1) rfl V S H G L z,
      fun _ _ h => psiInfo h (strong rfl)⟩
  · change k=.aux at used
    subst k
    right
    refine ⟨auxSpec,validSpAux,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .d .aux) rfl V S H G L z,
      fun _ _ h => auxInfo h⟩
  · change k=.skip at used
    subst k
    right
    refine ⟨skipSpec,validSpSkip,?_⟩
    intro V S H G b L z pole strong
    exact ⟨S,chargeS (table .sp .d .skip) rfl V S H G L z,
      fun _ _ h => skipInfo h⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem local_wall1_I_6439 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : Point39.Window) (bc : ℤ) (d : FifthJet.Branch) (V : ℤ)
    (m : Point39.Method) (k : FifthJet.Trial) (S : ℤ) (used : m.uses k)
    (range : t.bound ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t=.sp → n.secondDenominator=0) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    (G = 0 → b = -1 → -1 ≤ h) →
    FifthJet.Local d (G/H) b 0 (Λ/H) V →
    (0 < n.secondDenominator → 0 ≤ V) →
    FifthJet.Trial.Higher42 k (G/H) b 0 S →
    (k=.psi → G/H=0 → 0<n.secondDenominator → min 0 b≤S) →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Local d (G/H) b ν (Λ/H) V ∧ FifthJet.Trial.Higher42 k (G/H) b ν S) →
    0 ≤ (Point39.table t d m).score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0<G then e else 0) (H*S) :=
  Point39.apply39 pr j hj b Λ h c t bc d V m k S (Point39.ready t d m k used) range bc0 bci so hsp

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
