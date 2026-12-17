import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1609, 3375]`) for KoalaBear `70.12` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across the ten middle windows
`win0`..`win9` covering every overhead `1609 ≤ M.overhead ≤ 3375`, strips static
content from the two-pole donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`,
covers the static and moving caps of the second donor by finite inequalities, and
exports `middle_window_3215 : IsolatedJet22JSpec → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

/-- Pure-`Nat` verifier for one certificate box: checks static-weight bounds `< p7000`,
all 10-stage ladder guards (`ladderGuardsBool`), and `ladderBoundNat ≤ midBudget7000`. -/
def boxCertOK (W : WindowCert) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : Bool :=
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  ladderGuardsBool W.hi W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 &&
  decide (ladderBoundNat (b7000 + W.hi) W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade ≤ midBudget7000)


/-- Static and moving caps for the second donor, with both admissible applications of
the ladder. The first child uses the two different donors. The second reuses the
second donor and accounts for its static contribution only once. -/
def CoverAt (W : WindowCert) (S H : Cap3) : Prop :=
  ∃ s m : Cap3, leCap3 S s ∧ leCap3 H m ∧
    (boxCertOK W (W.h0.D, W.h0.t, W.h0.u) m (W.h0.D, W.h0.t, W.h0.u) s
       W.h0.A W.h0.g W.h1.A W.h1.g false = true ∨
     boxCertOK W m m s s W.h1.A W.h1.g W.h1.A W.h1.g true = true)

namespace Slices
/-- The indicated box bounds the static contribution S. The other summand H
and both chamber conditions are retained when the box is subdivided. -/
def Region (W : WindowCert) (lo hi : Cap3) : Prop :=
  ∀ S H, Chamber3 S → Chamber3 H →
    leCap3 (addCap3 S H) (W.h1.D, W.h1.t, W.h1.u) →
    leCap3 lo S → leCap3 S hi → CoverAt W S H

theorem D {W : WindowCert} {l h : Cap3} (n : ℕ)
    (a : Region W l (n, h.2)) (b : Region W (n+1, l.2) h) : Region W l h := by
  intro S H hs hm hc hl hh
  by_cases e : S.1 ≤ n
  · exact a S H hs hm hc hl ⟨e, hh.2⟩
  · exact b S H hs hm hc ⟨Nat.lt_of_not_ge e, hl.2⟩ hh

theorem T {W : WindowCert} {l h : Cap3} (n : ℕ)
    (a : Region W l (h.1, n, h.2.2)) (b : Region W (l.1, n+1, l.2.2) h) : Region W l h := by
  intro S H hs hm hc hl hh
  by_cases e : S.2.1 ≤ n
  · exact a S H hs hm hc hl ⟨hh.1, e, hh.2.2⟩
  · exact b S H hs hm hc ⟨hl.1, Nat.lt_of_not_ge e, hl.2.2⟩ hh

theorem U {W : WindowCert} {l h : Cap3} (n : ℕ)
    (a : Region W l (h.1, h.2.1, n)) (b : Region W (l.1, l.2.1, n+1) h) : Region W l h := by
  intro S H hs hm hc hl hh
  by_cases e : S.2.2 ≤ n
  · exact a S H hs hm hc hl ⟨hh.1, hh.2.1, e⟩
  · exact b S H hs hm hc ⟨hl.1, hl.2.1, Nat.lt_of_not_ge e⟩ hh

def upper (x : Cap3) : Cap3 :=
  (x.1, min x.1 x.2.1, min (min x.1 x.2.1) x.2.2)

theorem upper_le {s h : Cap3} (hs : Chamber3 s) (hh : leCap3 s h) :
    leCap3 s (upper h) := by
  have t := le_min (hs.2.trans hh.1) hh.2.1
  exact ⟨hh.1, t, le_min (hs.1.trans t) hh.2.2⟩

def remCap (W : WindowCert) (l : Cap3) : Cap3 :=
  let x := upper (W.h1.D - max l.1 (max l.2.1 l.2.2), W.h1.t - max l.2.1 l.2.2, W.h1.u - l.2.2)
  (max 2 x.1, max 1 x.2.1, x.2.2)

def check (W : WindowCert) (l h : Cap3) (b : Bool) : Bool :=
  let c := (W.h0.D, W.h0.t, W.h0.u)
  let s := upper h
  let m := remCap W l
  if b then boxCertOK W m m s s W.h1.A W.h1.g W.h1.A W.h1.g true
  else boxCertOK W c m c s W.h0.A W.h0.g W.h1.A W.h1.g false

theorem leaf {W : WindowCert} {l h : Cap3} (b : Bool)
    (ok : check W l h b = true) : Region W l h := by
  intro S H hs hm hc hl hh
  refine ⟨upper h, remCap W l, upper_le hs hh, ?_, ?_⟩
  · have hsub : leCap3 H
        (W.h1.D - max l.1 (max l.2.1 l.2.2), W.h1.t - max l.2.1 l.2.2, W.h1.u - l.2.2) := by
      simp only [Chamber3, leCap3, addCap3] at hs hl hc ⊢
      omega
    have hle := upper_le hm hsub
    exact ⟨hle.1.trans (le_max_right _ _), hle.2.1.trans (le_max_right _ _), hle.2.2⟩
  · cases b
    · exact Or.inl ok
    · exact Or.inr ok

theorem useRegion {W : WindowCert}
    (p : Region W (0,0,0) (W.h1.D, W.h1.t, W.h1.u)) (S H : Cap3)
    (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (W.h1.D, W.h1.t, W.h1.u)) : CoverAt W S H := by
  refine p S H hs hm hc ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ?_
  simp only [leCap3, addCap3] at hc ⊢
  omega

end Slices

end

end Koala7000.MiddleWindow7000
