import ProximityPrize.SubmissionLower.SliceScore7049
import ProximityPrize.SubmissionLower.Plucker25P
import ProximityPrize.SubmissionLower.Far7000Chart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks

structure BankRow where
  S : ℕ
  D : ℕ
  w : ℕ
  t : ℕ
  u : ℕ
  g : ℕ
  A : ℕ

structure WindowCert where
  lo : ℕ
  hi : ℕ
  ones : Fin 10 → BankRow
  h0 : BankRow
  h1 : BankRow
  mI : ℕ
  mT : ℕ
  mU : ℕ
  skI : BankRow
  skT : BankRow
  skU : BankRow
  residual : Bool := false

def T7000 : ℕ := 178953
def b7000 : ℕ := 131071
def n7000 : ℕ := 262144
def p7000 : ℕ := 2130706433


open Koala7000.TriNodeRank (triCount triDegreeSum triIndexSum triRank)
open Koala7000.Plucker.Sliced (total)
open K1 (I)
noncomputable section

def saved (r : BankRow) (A m : ℕ) := total A (r.D+r.w) r.D r.w r.t r.u m

def margin (r : BankRow) (n z h : ℕ) : ℤ :=
  (n : ℤ) * ((r.S : ℤ)*T7000*triCount r.D r.w r.t r.u -
    ((b7000+h : ℕ) : ℤ)*triDegreeSum r.D r.w r.t r.u + triIndexSum r.D r.w r.t r.u -
    (n7000 : ℤ)*triRank r.S r.D r.w r.t r.u) + (h : ℤ)*z

def passes (lo hi l A n z : ℕ) (r : BankRow) : Prop :=
  ∀ h : ℕ, lo ≤ h → h ≤ hi → A < K1.p ∧
    0 < r.S*T7000 + l*h*(r.D+r.w) ∧ r.S*T7000 + l*h*(r.D+r.w) < K1.p ∧ 0 < margin r n z h

def rowCheck (lo hi l : ℕ) (r : BankRow) : Prop :=
  passes lo hi l r.A (r.A+1) (l * saved r r.A r.g) r

def skewCheck (lo hi M m : ℕ) (r : BankRow) : Prop :=
  passes lo hi 2 M ((M+1)*(r.A+1)) ((r.A+1)*saved r M m + (M+1)*saved r r.A r.g) r

def windowCheck (W : WindowCert) : Prop :=
  0 < W.lo ∧ W.lo ≤ W.hi ∧ W.hi < p7000 ∧
    (∀ idx : Fin 10, rowCheck W.lo W.hi 1 (W.ones idx)) ∧ rowCheck W.lo W.hi 2 W.h0

theorem rowCheck_implies {lo hi l h : ℕ} {r : BankRow}
    (hok : rowCheck lo hi l r) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    r.A < K1.p ∧
    0 < r.S * T7000 + l * h * (r.D + r.w) ∧
    r.S * T7000 + l * h * (r.D + r.w) < K1.p ∧
    0 < ((r.A + 1 : ℤ) * ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
          ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
          triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u) +
        (l : ℤ) * (h : ℤ) * total r.A (r.D+r.w) r.D r.w r.t r.u r.g) := by
  obtain ⟨ha,hb,hc,he⟩ := hok h hlo hhi
  refine ⟨ha,hb,hc,?_⟩
  unfold margin saved at he
  rw [show n7000 = Fintype.card I from ProximityPrize.Benchmark.IRSProfile.card_index.symm] at he
  push_cast at he ⊢
  linarith only [he]

theorem skewCheck_implies {lo hi A m h : ℕ} {r : BankRow}
    (hok : skewCheck lo hi A m r) (hlo : lo ≤ h) (hhi : h ≤ hi) :
    A < K1.p ∧
    0 < r.S*T7000 + 2*h*(r.D+r.w) ∧
    r.S*T7000 + 2*h*(r.D+r.w) < K1.p ∧
    0 < ((A + 1 : ℤ) * (r.A + 1 : ℤ) *
        ((r.S : ℤ) * T7000 * triCount r.D r.w r.t r.u -
        ((b7000 + h : ℕ) : ℤ) * triDegreeSum r.D r.w r.t r.u +
        triIndexSum r.D r.w r.t r.u - (Fintype.card I : ℤ) * triRank r.S r.D r.w r.t r.u) +
      (r.A + 1 : ℤ) * (h : ℤ) * total A (r.D+r.w) r.D r.w r.t r.u m +
      (A + 1 : ℤ) * (h : ℤ) * total r.A (r.D+r.w) r.D r.w r.t r.u r.g) := by
  obtain ⟨ha,hb,hc,he⟩ := hok h hlo hhi
  refine ⟨ha,hb,hc,?_⟩
  unfold margin saved at he
  rw [show n7000 = Fintype.card I from ProximityPrize.Benchmark.IRSProfile.card_index.symm] at he
  push_cast at he ⊢
  linarith only [he]

end
end Koala7000.MiddleBanks
