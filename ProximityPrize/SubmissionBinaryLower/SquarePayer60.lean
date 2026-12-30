import ProximityPrize.SubmissionBinaryLower.SquareLarge67
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ udR
open ucF (cut)
open udH (diagonalTop udb)
open uld (finiteOnes uAAl)
open ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open ueS uzs
open scoped BigOperators Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

structure SqFam {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) where
  Fset : Finset I
  S1 : Finset I
  S2 : Finset I
  S4 : Finset I
  S14 : Finset I
  eq_F : Fset = S2 ∪ S14
  card_F : Fset.card = S2.card + S14.card
  card_S14 : S14.card = S1.card + S4.card
  sdiff_S1 : ∀ {i}, i ∈ S14 → i ∉ S4 → i ∈ S1
  mem_S2 : ∀ {i}, i ∈ S2 → f.k i = 2 ∧ evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  mem_S14 : ∀ {i}, i ∈ S14 → f.k i = 1
  van_S1 : ∀ {i}, i ∈ S1 → evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  van_S4 : ∀ {i}, i ∈ S4 → evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  tail1 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S1,
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 3 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 1 * L
  tail2 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S2,
    ∃ r : ℕ, r ≤ 5 ∧ ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 1 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ r * L
  tail4 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S4,
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 1 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 1 * L

structure Cfg where
  b : ℕ
  s : ℕ
  r : ℕ
  t : ℕ
  f : ℕ
  J : ℕ
  pDeg : ℕ
  pWt : ℕ
  pGap : ℕ
  aux1 : ℕ
  pSeed1 : ℕ
  pBud1 : ℕ
  wfHi : ℕ
  threeCap : ℕ
  finCap : ℕ
  r4K : ℤ
  q1 : CapWitness
  q2 : CapWitness
  mS0 : ℕ
  mS1 : ℕ
  mS2 : ℕ
  mS3 : ℕ
  mS4 : ℕ
  mS5 : ℕ
  mS6 : ℕ
  mS7 : ℕ
  mC0 : ℕ
  mC1 : ℕ
  mC2 : ℕ
  mC3 : ℕ
  mC4 : ℕ
  mC5 : ℕ
  mC6 : ℕ
  mC7 : ℕ
  ttA : ℕ
  ttB : ℕ
  rkB2 : ℕ
  lmB2 : ℕ
  rkB1 : ℕ
  lmB1 : ℕ
  rkB0c : ℕ
  lmB0c : ℕ
  rkB0s : ℕ
  lmB0s : ℕ
  rkR2 : ℕ
  lmR2 : ℕ
  rkR0s : ℕ
  lmR0s : ℕ
  rkT0s : ℕ
  lmT0s : ℕ
  rkT3c : ℕ
  lmT3c : ℕ
  rkF0s : ℕ
  lmF0s : ℕ
  rkF2c : ℕ
  lmF2c : ℕ
  rkF1c : ℕ
  lmF1c : ℕ

def Cfg.usQ (c : Cfg) (q : ℕ) : CapWitness := if q = 1 then c.q1 else c.q2
def Cfg.auxSeed (c : Cfg) (q : ℕ) : ℕ := c.aux1 * q
def Cfg.priceSeed (c : Cfg) (q : ℕ) : ℕ := c.pSeed1 * q
def Cfg.priceBudget (c : Cfg) (q : ℕ) : ℕ := c.pBud1 * q
def Cfg.ufrV (c : Cfg) : ℤ := (c.f : ℤ) * (c.s + c.f)
def Cfg.uf7V (c : Cfg) : ℤ :=
  let s : ℤ := c.s; let J : ℤ := c.J; let f : ℤ := c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 8 * (s + 1)) * (f * (f - 1)) * 3 +
   16 * (f * (f - 1) * (2 * f - 1))) / 6
def Cfg.uzaV (c : Cfg) : ℤ :=
  let s : ℤ := c.s; let J : ℤ := c.J; let f : ℤ := c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 6 * (s + 1)) * (f * (f - 1)) * 3 +
   12 * (f * (f - 1) * (2 * f - 1))) / 6

def Cfg.sourceWeight (c : Cfg) (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (c.b * A6430 + (c.r * nReg + c.t * nThree) + c.f * nFinite) - 1

noncomputable def Cfg.primary (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : SqFam f) (i : I) (_marks : Bool := true) : ℕ :=
  c.b + (if i ∈ regular f then c.r else 0) + (if i ∈ three f then c.t else 0) + (if i ∈ F.Fset then c.f else 0)

noncomputable def Cfg.missed (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : SqFam f) (i : I) (_marks : Bool := true) : ℕ :=
  (if i ∈ regular f then c.r else 0) + (if i ∈ F.Fset then c.f else 0)

noncomputable def Cfg.W (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : SqFam f) (_marks : Bool := true) : ℕ :=
  c.sourceWeight (regular f).card (three f).card F.Fset.card

abbrev Site46 (n₁ n₂ n₄ : ℕ) := Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄ : ℕ} : Site46 n₁ n₂ n₄ → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

def Cfg.SurplusAt (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : SqFam f) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (Seeds (c.primary f F i marks) s q T)) +
   (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) s c.r J q (T + s * H)) +
   Fintype.card (ud2 (Site46 F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f)) +
   Fintype.card (GradedSlots wY (c.W f F marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (c.W f F marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i, Fintype.card (Seeds (c.primary f F i marks - f.k i) (s - 1) q (T - H))) +
   Fintype.card (ud7 (Site46 F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f) ui7)

def Cfg.NativeSurplus (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : SqFam f) (d : K[X][X]) (marks : Bool := true) : Prop :=
  c.SurplusAt f F d c.s c.J (c.auxSeed q) (mixed q f.F) marks

def Cfg.primaryCost (c : Cfg) (q T H m k : ℕ) : ℤ :=
  (rankKerD m c.s : ℤ) * (T + 1) - q * localMoment m c.s -
   ((rankKerD (m - k) (c.s - 1) : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) (c.s - 1))

def Cfg.pcVal (rkS lmS rkC lmC : ℕ) (q T H : ℤ) : ℤ :=
  (rkS : ℤ) * (T + 1) - q * lmS - ((rkC : ℤ) * (T - H + 1) - q * lmC)

def Cfg.affineWeight (c : Cfg) (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  (2 * (c.b * A6430 + c.r * 2097152) - 1 : ℕ) - 2 * (c.r : ℤ) * (n₀ + n₁ + E) +
   (2 * (c.t : ℤ) - 2 * c.r) * n₃ + 2 * (c.f : ℤ) * f

def Cfg.sourcePart (c : Cfg) (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  (W + 1) * ((T + 1) * c.mS0 - q * c.mS1 - h * c.mS2) -
   (T + 1) * c.mS3 + q * c.mS4 + h * c.mS5 -
   tau * ((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7)

def Cfg.cofactorPart (c : Cfg) (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  (W - WF + 2) * ((T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2) -
   (T - H + 1) * c.mC3 + q * c.mC4 + h * c.mC5 -
   tau * ((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7)

def Cfg.affineDebtVal (c : Cfg) (q H : ℕ) (n₀ n₁ n₃ nReg f r₄ : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  let pcC := Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
  let pcA := Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
  let pc0 := Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
  let pc3 := Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
  let pcR := Cfg.pcVal c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
  let pcF1 := Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
  2097152 * pcC + n₀ * (pc0 - pcC) + n₁ * (pcA - pcC) +
   n₃ * (pc3 - pcC) + nReg * (pcR - pcC) + f * (pcF1 - pcA) +
   nReg * ((c.ttA : ℤ) * (T + c.s * H + 1) - c.ttB * q) +
   f * (3 * c.ufrV * (T + 1) + c.uf7V * H) - r₄ * (c.r4K * (T + 1))

def Cfg.rawMargin (c : Cfg) (q H h : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) : ℤ :=
  let W := c.affineWeight n₀ n₁ n₃ E f
  c.sourcePart q h W tau - c.cofactorPart q H h W (t + 5242874) tau -
   2 * c.affineDebtVal q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f r₄

def Cfg.AffinePass (c : Cfg) (q : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) : Prop :=
  (1048575 * ((c.J : ℤ) + c.s) + c.s * tau ≤ c.affineWeight n₀ n₁ n₃ E f) ∧
  (1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau ≤ c.affineWeight n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
  0 < c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
  0 < c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau

def Cfg.rmCoeffs (c : Cfg) (q H h : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let T : ℤ := c.aux1 * q
  let sA : ℤ := (T + 1) * c.mS0 - q * c.mS1 - h * c.mS2
  let sB : ℤ := -((T + 1) * c.mS3) + q * c.mS4 + h * c.mS5
  let sTau : ℤ := -((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7)
  let cA : ℤ := (T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2
  let cB : ℤ := -((T - H + 1) * c.mC3) + q * c.mC4 + h * c.mC5
  let cTau : ℤ := -((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7)
  let w0 : ℤ := (2 * (c.b * A6430 + c.r * 2097152) - 1 : ℕ)
  let wR : ℤ := -(2 * (c.r : ℤ))
  let w3 : ℤ := 2 * (c.t : ℤ) - 2 * c.r
  let wF : ℤ := 2 * (c.f : ℤ)
  let dA : ℤ := sA - cA
  let pcC := Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
  let pcA := Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
  let pc0 := Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
  let pc3 := Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
  let pcR := Cfg.pcVal c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
  let pcF1 := Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
  let regK : ℤ := (pcR - pcC) + ((c.ttA : ℤ) * (T + c.s * H + 1) - c.ttB * q)
  let fK : ℤ := (pcF1 - pcA) + (3 * c.ufrV * (T + 1) + c.uf7V * H)
  let r4Term : ℤ := -(c.r4K * (T + 1))
  let kC := sA + sB - cA * (2 - 5242874) - cB + dA * w0 - 2 * (2097152 * pcC + 2097152 * regK)
  let kT := cA
  let kN0 := dA * wR - 2 * ((pc0 - pcC) - regK)
  let kN1 := dA * wR - 2 * ((pcA - pcC) - regK)
  let kN3 := dA * w3 - 2 * ((pc3 - pcC) - regK)
  let kE := dA * wR - 2 * (-regK)
  let kF := dA * wF - 2 * fK
  let kR4 := -(2 * r4Term)
  let kTau := sTau - cTau
  (kC, kT, kN0, kN1, kN3, kE, kF, kR4, kTau)

theorem rawMargin_eq_coeffs (c : Cfg) (q H h : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) :
    let v := c.rmCoeffs q H h
    c.rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
      v.1 + v.2.1 * t + v.2.2.1 * n₀ + v.2.2.2.1 * n₁ + v.2.2.2.2.1 * n₃ +
      v.2.2.2.2.2.1 * E + v.2.2.2.2.2.2.1 * f + v.2.2.2.2.2.2.2.1 * r₄ + v.2.2.2.2.2.2.2.2 * tau := by
  dsimp only [Cfg.rawMargin, Cfg.sourcePart, Cfg.cofactorPart, Cfg.affineDebtVal, Cfg.affineWeight, Cfg.rmCoeffs]
  ring

def Cfg.checkRM (c : Cfg) (q H h : ℕ) (kC kT k0 k1 k3 kE kF kR kTau : ℤ) : Bool :=
  let v := c.rmCoeffs q H h
  v.1 == kC && v.2.1 == kT && v.2.2.1 == k0 && v.2.2.2.1 == k1 && v.2.2.2.2.1 == k3 &&
  v.2.2.2.2.2.1 == kE && v.2.2.2.2.2.2.1 == kF && v.2.2.2.2.2.2.2.1 == kR && v.2.2.2.2.2.2.2.2 == kTau

theorem rawMargin_of_check {c : Cfg} {q H h : ℕ} {kC kT k0 k1 k3 kE kF kR kTau : ℤ}
    (hchk : c.checkRM q H h kC kT k0 k1 k3 kE kF kR kTau = true)
    (t n₀ n₁ n₃ E f r₄ tau : ℤ) :
    c.rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
      kC + kT * t + k0 * n₀ + k1 * n₁ + k3 * n₃ + kE * E + kF * f + kR * r₄ + kTau * tau := by
  unfold Cfg.checkRM at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hchk
  have heq := rawMargin_eq_coeffs c q H h t n₀ n₁ n₃ E f r₄ tau
  dsimp only at heq
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at heq
  exact heq

def Cfg.awCoeffs (c : Cfg) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let w0 : ℤ := (2 * (c.b * A6430 + c.r * 2097152) - 1 : ℕ)
  (1048575 * ((c.J : ℤ) + c.s), c.s, 1048575 * ((c.J : ℤ) + c.s - 5), (c.s : ℤ) - 1,
   w0, -(2 * (c.r : ℤ)), 2 * (c.t : ℤ) - 2 * c.r, 2 * (c.f : ℤ))

def Cfg.checkAW (c : Cfg) (l1 s1 l2 s2 w0 wR w3 wF : ℤ) : Bool :=
  let v := c.awCoeffs
  v.1 == l1 && v.2.1 == s1 && v.2.2.1 == l2 && v.2.2.2.1 == s2 &&
  v.2.2.2.2.1 == w0 && v.2.2.2.2.2.1 == wR && v.2.2.2.2.2.2.1 == w3 && v.2.2.2.2.2.2.2 == wF

theorem aw1_of_check {c : Cfg} {l1 s1 l2 s2 w0 wR w3 wF : ℤ}
    (hchk : c.checkAW l1 s1 l2 s2 w0 wR w3 wF = true) {n₀ n₁ n₃ E f tau : ℤ}
    (h : l1 + s1 * tau ≤ w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f) :
    1048575 * ((c.J : ℤ) + c.s) + c.s * tau ≤ c.affineWeight n₀ n₁ n₃ E f := by
  unfold Cfg.checkAW at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hchk
  have h1' : 1048575 * ((c.J : ℤ) + c.s) + c.s * tau - c.affineWeight n₀ n₁ n₃ E f =
      c.awCoeffs.1 + c.awCoeffs.2.1 * tau -
      (c.awCoeffs.2.2.2.2.1 + c.awCoeffs.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.awCoeffs.2.2.2.2.2.2.1 * n₃ + c.awCoeffs.2.2.2.2.2.2.2 * f) := by
    dsimp only [Cfg.awCoeffs, Cfg.affineWeight]; ring
  rw [h1, h2, h5, h6, h7, h8] at h1'; linarith

theorem aw2_of_check {c : Cfg} {l1 s1 l2 s2 w0 wR w3 wF : ℤ}
    (hchk : c.checkAW l1 s1 l2 s2 w0 wR w3 wF = true) {t n₀ n₁ n₃ E f tau : ℤ}
    (h : l2 + s2 * tau ≤ w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f - (t + 5242874)) :
    1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau ≤ c.affineWeight n₀ n₁ n₃ E f - (t + 5242874) := by
  unfold Cfg.checkAW at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hchk
  have h1' : 1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau - (c.affineWeight n₀ n₁ n₃ E f - (t + 5242874)) =
      c.awCoeffs.2.2.1 + c.awCoeffs.2.2.2.1 * tau -
      (c.awCoeffs.2.2.2.2.1 + c.awCoeffs.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.awCoeffs.2.2.2.2.2.2.1 * n₃ + c.awCoeffs.2.2.2.2.2.2.2 * f - (t + 5242874)) := by
    dsimp only [Cfg.awCoeffs, Cfg.affineWeight]; ring
  rw [h3, h4, h5, h6, h7, h8] at h1'; linarith

def Cfg.checksOk (c : Cfg) : Bool :=
  decide (1 ≤ c.b ∧ 2 ≤ c.s ∧ 5 ≤ c.J ∧ 5 ≤ c.J + c.s ∧
    c.b + c.r + c.t + c.f ≤ 12000 ∧
    30000 ≤ c.aux1 ∧ c.aux1 + c.s * 42 ≤ c.pSeed1 ∧
    c.J + 43 * c.s ≤ c.aux1 ∧ c.s + 24000 ≤ c.aux1 ∧ c.J + 4 * c.s ≤ c.pDeg ∧
    2 * (c.b + c.r) ≤ c.J + c.s ∧ c.r ≤ c.b + c.r ∧
    2 * (c.J + 4 * c.s) ≤ c.aux1 + 1 ∧
    c.ttA = c.r * (c.J + c.s - 2 * (c.b + c.r) + 1) + c.r * (c.r - 1) ∧
    2 * (c.b * A6430 + c.t * c.threeCap + c.f * c.finCap) - 1 + c.s * (c.wfHi - 1048574) ≤ c.pWt ∧
    2097152 * 42 + c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000 ∧
    (c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000) ∧
    (2 : ℕ) * (2097152 * 42 + c.pBud1) ≤ 2 * 5940000000000000000 - 2 * 500000000 - 160000000000000 - 8000000000000 ∧
    (let checkUzh (q H : ℕ) : Prop :=
       let T : ℤ := c.aux1 * q
       Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
         (c.ufrV * (T + 1) + c.uzaV * H) + c.r4K * (T + 1) ≤
       Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
         (3 * c.ufrV * (T + 1) + c.uf7V * H)
     checkUzh 1 0 ∧ checkUzh 1 42 ∧ checkUzh 2 0 ∧ checkUzh 2 84) ∧
    (2 ≤ c.b ∧ 3 ≤ c.b + c.t ∧ 2 ≤ c.b + c.f ∧ 2 ≤ c.b + c.r))

structure Cert (c : Cfg) where
  hufc : affineMoments 1048575 c.s c.J (c.s + c.J + 1) = ![c.mS0, c.mS1, c.mS2, c.mS3, c.mS4, c.mS5, c.mS6, c.mS7]
  hufa : affineMoments 1048575 (c.s - 1) (c.J - 4) (c.s - 1 + (c.J - 4) + 1) = ![c.mC0, c.mC1, c.mC2, c.mC3, c.mC4, c.mC5, c.mC6, c.mC7]
  hallow1 : uhe.allowance c.b c.pDeg c.pWt c.pGap 1 (c.priceSeed 1) (c.priceBudget 1) c.q1 = true
  hallow2 : uhe.allowance c.b c.pDeg c.pWt c.pGap 2 (c.priceSeed 2) (c.priceBudget 2) c.q2 = true
  husd : ubo.usd (c.b + c.r) c.s c.r c.J = 6 * c.ttB
  hok : c.checksOk = true
  hrkB2 : rankKerD (c.b - 2) (c.s - 1) = c.rkB2 ∧ localMoment (c.b - 2) (c.s - 1) = c.lmB2
  hrkB1 : rankKerD (c.b - 1) (c.s - 1) = c.rkB1 ∧ localMoment (c.b - 1) (c.s - 1) = c.lmB1
  hrkB0c : rankKerD c.b (c.s - 1) = c.rkB0c ∧ localMoment c.b (c.s - 1) = c.lmB0c
  hrkB0s : rankKerD c.b c.s = c.rkB0s ∧ localMoment c.b c.s = c.lmB0s
  hrkR2 : rankKerD (c.b + c.r - 2) (c.s - 1) = c.rkR2 ∧ localMoment (c.b + c.r - 2) (c.s - 1) = c.lmR2
  hrkR0s : rankKerD (c.b + c.r) c.s = c.rkR0s ∧ localMoment (c.b + c.r) c.s = c.lmR0s
  hrkT0s : rankKerD (c.b + c.t) c.s = c.rkT0s ∧ localMoment (c.b + c.t) c.s = c.lmT0s
  hrkT3c : rankKerD (c.b + c.t - 3) (c.s - 1) = c.rkT3c ∧ localMoment (c.b + c.t - 3) (c.s - 1) = c.lmT3c
  hrkF0s : rankKerD (c.b + c.f) c.s = c.rkF0s ∧ localMoment (c.b + c.f) c.s = c.lmF0s
  hrkF2c : rankKerD (c.b + c.f - 2) (c.s - 1) = c.rkF2c ∧ localMoment (c.b + c.f - 2) (c.s - 1) = c.lmF2c
  hrkF1c : rankKerD (c.b + c.f - 1) (c.s - 1) = c.rkF1c ∧ localMoment (c.b + c.f - 1) (c.s - 1) = c.lmF1c

private theorem sum_ufr (s f : ℕ) :
    (∑ i ∈ Finset.range f, ((s : ℤ) + 2 * i + 1)) = (f : ℤ) * (s + f) := by
  induction f with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_uf_poly (s J f a : ℕ) :
    6 * (∑ i ∈ Finset.range f, ((s : ℤ) + 2 * i + 1) * ((a : ℤ) * i + ((J : ℤ) + s) + 1)) =
      (s + 1) * (J + s + 1) * f * 6 +
      (2 * (J + s + 1) + a * (s + 1)) * (f * ((f : ℤ) - 1)) * 3 +
      (2 * (a : ℤ)) * (f * ((f : ℤ) - 1) * (2 * f - 1)) := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem sum_uf7 (c : Cfg) :
    (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) = c.uf7V := by
  have h := sum_uf_poly c.s c.J c.f 8
  have heq : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) =
      (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * ((8 : ℕ) * (i : ℤ) + ((c.J : ℤ) + c.s) + 1)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [heq]; unfold Cfg.uf7V; dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6 : ℤ) ≠ 0) (by rw [mul_comm, h]; push_cast; ring)).symm

private theorem sum_uza (c : Cfg) :
    (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) = c.uzaV := by
  have h := sum_uf_poly c.s c.J c.f 6
  have heq : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) =
      (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * ((6 : ℕ) * (i : ℤ) + ((c.J : ℤ) + c.s) + 1)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [heq]; unfold Cfg.uzaV; dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6 : ℤ) ≠ 0) (by rw [mul_comm, h]; push_cast; ring)).symm

private theorem tail_single (c : Cfg) (k n T H : ℕ) (B : ℤ) (ht : H ≤ T) (hk : k ≤ c.J + c.s)
    (hsum : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (k * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) = B) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f) (fun _ => k)) ≤ (n : ℤ) * B := by
  have single : (∑ i : Fin c.f, (((ugH c.s (c.J + c.s) T H i.val).card : ℤ) - (ugN c.s (c.J + c.s) T H k i.val).card)) ≤ B := by
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold ugH ugN; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : k ≤ c.J + c.s + 5 * i.val := hk.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((c.s : ℤ) + 3 * (i : ℕ) + 1) * ((k : ℤ) * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.f, ((ugH c.s (c.J + c.s) T H i.val).card : ℤ)) := by
    simp only [ud2, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f) (fun _ => k)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.f, ((ugN c.s (c.J + c.s) T H k i.val).card : ℤ)) := by
    simp only [ud7, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

private theorem tail_debt (c : Cfg) (hJs : 4 ≤ c.J + c.s) (n₁ n₂ n₄ T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ud2 (Site46 n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (Site46 n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f) ui7) ≤
     n₁ * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
     n₂ * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) +
     n₄ * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) := by
  have hs3 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (3 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, sum_ufr, sum_uf7]; unfold Cfg.ufrV; ring
  have hs1 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      c.ufrV * ((T : ℤ) + 1) + c.uzaV * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (1 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, sum_ufr, sum_uza]; unfold Cfg.ufrV; ring
  have a := tail_single c 3 n₁ T H _ ht (by omega) hs3
  have b := tail_single c 1 n₂ T H _ ht (by omega) hs1
  have d := tail_single c 1 n₄ T H _ ht (by omega) hs1
  conv_lhs => rhs; rw [Fintype.card_sigma]
  conv_lhs => lhs; rw [Fintype.card_sigma]
  rw [Fintype.card_sigma, Fintype.card_sigma] at a b d
  simp only [Site46, Fintype.sum_sum_type, ui7, Sum.elim_inl, Sum.elim_inr, Nat.cast_add] at a b d ⊢
  rw [add_sub_add_comm, add_sub_add_comm, ← add_assoc]
  exact add_le_add (add_le_add a b) d

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem hApos : 0 < A6430 := by decide +kernel

private theorem uxb (c : Cfg) (hb : 1 ≤ c.b) {J : Type} [Fintype J] [DecidableEq J]
    (R F B A M : Finset J) (all : B ⊆ A) (full : ∀ i, i ∉ A → (i ∈ F ↔ i ∈ M)) (many : A6430 ≤ A.card) :
    c.sourceWeight R.card B.card F.card <
     ∑ i, if i ∈ A then 2 * (c.b + (if i ∈ R then c.r else 0) + (if i ∈ B then c.t else 0) + (if i ∈ F then c.f else 0))
      else 2 * ((if i ∈ R then c.r else 0) + (if i ∈ M then c.f else 0)) := by
  have h (i : J) :
      (if i ∈ A then 2 * (c.b + (if i ∈ R then c.r else 0) + (if i ∈ B then c.t else 0) + (if i ∈ F then c.f else 0))
       else 2 * ((if i ∈ R then c.r else 0) + (if i ∈ M then c.f else 0))) =
      ((if i ∈ A then 2 * c.b else 0) + (if i ∈ R then 2 * c.r else 0) +
       (if i ∈ B then 2 * c.t else 0) + (if i ∈ F then 2 * c.f else 0)) := by
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]; split_ifs <;> omega
    · have nb : i ∉ B := fun h => hi (all h)
      have nf := full i hi
      simp only [ite_eq_right hi, ite_eq_right nb, nf, zero_add, add_zero]
      split_ifs <;> omega
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, Cfg.sourceWeight]
  have hba : c.b * A6430 ≤ c.b * A.card := Nat.mul_le_mul_left c.b many
  have hpos : 1 ≤ c.b * A6430 := Nat.mul_pos hb hApos
  have hmA : A.card * (2 * c.b) = 2 * (c.b * A.card) := by ring
  have hmR : R.card * (2 * c.r) = 2 * (c.r * R.card) := by ring
  have hmB : B.card * (2 * c.t) = 2 * (c.t * B.card) := by ring
  have hmF : F.card * (2 * c.f) = 2 * (c.f * F.card) := by ring
  omega

private theorem order_at (b s k r t f l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (b + r + t + f) k s ≤ l + 2 * r) :
    (2 * (b : ℤ)) + 2 * t + 2 * f + s * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq ⊢ <;> omega

private theorem order_sum (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q} {F : SqFam f}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i ≤ 3)
    (L : I → ℕ) (low : ∀ i, resultantOrder (c.primary f F i marks) (f.k i) c.s ≤
     L i + (if i ∈ regular f then 2 * c.r else 0)) :
    (2 * (c.b : ℤ)) * Az.card + 2 * c.t * (three f).card +
     2 * c.f * (Az ∩ F.Fset).card + c.s * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤
     ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * (c.b : ℤ)) + (if i ∈ three f then (2 * (c.t : ℤ)) else 0) +
       (if i ∈ F.Fset then (2 * (c.f : ℤ)) else 0) + c.s * (2 * (f.k i : ℤ) - 1) ≤ L i := by
    have h := order_at c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ F.Fset then c.f else 0) (L i) (cap i)
      (by simpa only [Cfg.primary, mul_ite, mul_zero] using low i)
    push_cast [mul_ite, mul_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have h := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum] at h
  simpa only [nsmul_eq_mul, mul_comm] using h

private theorem ueH (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : SqFam f)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 ∧
     evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ c.primary f F i marks = c.b + c.r ∧ c.missed f F i marks = c.r := by
  obtain ⟨k2, nz⟩ := (Finset.mem_filter.mp hit).2
  have nt : i ∉ three f := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have nf : i ∉ F.Fset := by
    intro h; rw [F.eq_F] at h
    rcases Finset.mem_union.mp h with h₂ | h₁
    · exact nz (F.mem_S2 h₂).2
    · have := F.mem_S14 h₁; omega
  refine ⟨k2, nz, ?_, ?_⟩ <;> simp [Cfg.primary, Cfg.missed, hit, nt, nf]

private theorem uyf (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : SqFam f)
    (i : I) (hit : i ∈ F.Fset) : c.missed f F i marks = c.f := by
  have nr : i ∉ regular f := by
    intro h
    obtain ⟨k2, nz⟩ := (Finset.mem_filter.mp h).2
    rw [F.eq_F] at hit
    rcases Finset.mem_union.mp hit with h₂ | h₁
    · exact nz (F.mem_S2 h₂).2
    · have := F.mem_S14 h₁; omega
  simp [Cfg.missed, nr, hit]

private theorem uzc {T : Type*} [Fintype T] {a : T → ℕ} {s c_r J q t : ℕ}
    (r : ℕ) (h : ∀ i, a i = r) :
    (∑ i : T, Fintype.card (ubo.TightTests (a i) s c_r J q t)) =
      Fintype.card T * Fintype.card (ubo.TightTests r s c_r J q t) := by
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem uy5 (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : SqFam f)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 ≤ s) (hH : H ≤ T) (room : 4 ≤ J + s)
    (height : mixed q f.F ≤ H) (wf : wY - 1 ≤ f.WF) (surplus : c.SurplusAt f F d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
     E.card ≤ (regular f).card * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
     ubm Q wY + 2 * c.r * (regular f).card ≤ c.W f F marks + s * (f.WF - (wY - 1)) ∧
     (∀ i, resultantOrder (c.primary f F i marks) (f.k i) s ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
      (if i ∈ regular f then 2 * c.r else 0)) ∧
     ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (ubu f.F z) P = 0 →
      (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
      c.W f F marks < (∑ i, if i ∈ fits then 2 * c.primary f F i marks else 2 * c.missed f F i marks) →
      BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e₁, mem₁, onto₁⟩ := enum F.S1
  obtain ⟨e₄, mem₄, onto₄⟩ := enum F.S4
  obtain ⟨e₂, mem₂, onto₂⟩ := enum F.S2
  let e : Site46 F.S1.card F.S2.card F.S4.card → I := Sum.elim e₁ (Sum.elim e₂ e₄)
  have tails (i : Site46 F.S1.card F.S2.card F.S4.card) :
      ∃ r : ℕ, r ≤ 5 ∧ ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 (ui7 i) H ∧
       (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 = (X : Fibre K) ^ r * L := by
    cases i with
    | inl a => exact ⟨1, by decide, F.tail1 height (e₁ a) (mem₁ a)⟩
    | inr t => cases t with
      | inr cc => exact ⟨1, by decide, F.tail4 height (e₄ cc) (mem₄ cc)⟩
      | inl bb => exact F.tail2 height (e₂ bb) (mem₂ bb)
  choose er erle L Ln Lb Lf using tails
  have budget :
      (∑ i, Fintype.card (Seeds (c.primary f F i marks) s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primary f F (r j) marks) s c.r J q (T + s * H))) +
       Fintype.card (ud2 (Site46 F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f)) +
       Fintype.card (GradedSlots wY (c.W f F marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (c.W f F marks) s q T J d.natDegree (seedDegree d)) +
       (∑ i, Fintype.card (Seeds (c.primary f F i marks - f.k i) (s - 1) q (T - H))) +
       Fintype.card (ud7 (Site46 F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f) ui7) := by
    rw [uzc (c.b + c.r) (fun i => (ueH c (marks := marks) f F _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missed f F i marks ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missed f F i marks) ∨ (∃ j, e j = i ∧ c.f = c.missed f F i marks) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr
      exact Or.inl ⟨j, hj, (ueH c (marks := marks) f F i hr).2.2.2.symm⟩
    by_cases hf : i ∈ F.Fset
    · have hmiss := (uyf c (marks := marks) f F i hf).symm
      rw [F.eq_F] at hf
      rcases Finset.mem_union.mp hf with h₂ | h₁
      · obtain ⟨j, hj⟩ := onto₂ i h₂
        exact Or.inr ⟨Sum.inr (Sum.inl j), hj, hmiss⟩
      · by_cases t : i ∈ F.S4
        · obtain ⟨j, hj⟩ := onto₄ i t
          exact Or.inr ⟨Sum.inr (Sum.inr j), hj, hmiss⟩
        obtain ⟨j, hj⟩ := onto₁ i (F.sdiff_S1 h₁ t)
        exact Or.inr ⟨Sum.inl j, hj, hmiss⟩
    · simp [Cfg.missed, hr, hf] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩ := uAFu
    (J := J) (JB := J + s) (by decide : 1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k
    (fun i => c.primary f F i marks) (fun i => c.missed f F i marks)
    (fun _ => c.r) (fun _ => c.f) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (ueH c (marks := marks) f F _ (rmem i)).1)
    (fun i => (ueH c (marks := marks) f F _ (rmem i)).2.1)
    L ui7 (fun i => by cases i <;> simp [ui7] <;> omega) Ln erle Lb Lf
    (fun j => by cases j with
      | inl a => exact F.van_S1 (mem₁ a)
      | inr t => cases t with
        | inl bb => exact (F.mem_S2 (mem₂ bb)).2
        | inr cc => exact F.van_S4 (mem₄ cc))
    budget
  refine ⟨Q, E, qn, qd, ?_, seed, ?_, ord, van⟩
  · simpa only [Fintype.card_fin] using loss
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, f.fw,
      mul_comm (regular f).card, mul_assoc] using wt

private theorem uzF (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : SqFam f)
    (T H : ℕ) (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, c.primaryCost q T H (c.primary f F i marks) (f.k i)) =
      let cc := c.primaryCost q T H c.b 2
      let aa := c.primaryCost q T H c.b 1
      2097152 * cc + (count f.k 0 : ℤ) * (c.primaryCost q T H c.b 0 - cc) +
       (count f.k 1 : ℤ) * (aa - cc) +
       (count f.k 3 : ℤ) * (c.primaryCost q T H (c.b + c.t) 3 - cc) +
       ((regular f).card : ℤ) * (c.primaryCost q T H (c.b + c.r) 2 - cc) +
       (F.S2.card : ℤ) * (c.primaryCost q T H (c.b + c.f) 2 - cc) +
       (F.S14.card : ℤ) * (c.primaryCost q T H (c.b + c.f) 1 - aa) := by
  let cc := c.primaryCost q T H c.b 2
  let aa := c.primaryCost q T H c.b 1
  have term (i : I) :
      c.primaryCost q T H (c.primary f F i marks) (f.k i) =
      cc + (if f.k i = 0 then c.primaryCost q T H c.b 0 - cc else 0) +
       (if f.k i = 1 then aa - cc else 0) + (if f.k i = 3 then c.primaryCost q T H (c.b + c.t) 3 - cc else 0) +
       (if i ∈ regular f then c.primaryCost q T H (c.b + c.r) 2 - cc else 0) +
       (if i ∈ F.S2 then c.primaryCost q T H (c.b + c.f) 2 - cc else 0) +
       (if i ∈ F.S14 then c.primaryCost q T H (c.b + c.f) 1 - aa else 0) := by
    have hi := cap i
    by_cases deep : i ∈ F.S2
    · obtain ⟨kd, ex⟩ := F.mem_S2 deep
      have nr : i ∉ regular f := fun h => (Finset.mem_filter.mp h).2.2 ex
      have ns : i ∉ F.S14 := fun h => (by decide : (2 : ℕ) ≠ 1) (kd.symm.trans (F.mem_S14 h))
      simp [Cfg.primary, F.eq_F, three, kd, nr, deep, ns, cc]
    by_cases sh : i ∈ F.S14
    · have kd := F.mem_S14 sh
      simp [Cfg.primary, F.eq_F, three, regular, kd, deep, sh, cc, aa] <;> ring
    interval_cases k : f.k i <;>
      simp [Cfg.primary, F.eq_F, regular, three, deep, sh, k, cc, aa] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count]
  rfl

private theorem uzH {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} (cap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card; intro i hi
    obtain ⟨hu, hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hok.1⟩
  have part := ucg.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  unfold exceptionalCount; omega

private theorem uzJ (c : Cfg) (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 42 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f r₄ tau : ℤ) (positive : c.AffinePass q t n₀ n₁ n₃ E f r₄ tau) :
    0 < c.rawMargin q H h t n₀ n₁ n₃ E f r₄ tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 37 * (q : ℤ) * c.rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
      (42 * (q : ℤ) - H) * c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
      ((H : ℤ) - 5 * q - h) * c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
      h * c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau := by
    unfold Cfg.rawMargin Cfg.sourcePart Cfg.cofactorPart Cfg.affineDebtVal Cfg.pcVal
    push_cast; ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 42 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have cc : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p₀; have bp := mul_nonneg b p₁.le; have cp := mul_nonneg cc p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_pos e p₁; have cp := mul_nonneg cc p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_nonneg b p₁.le; have cp := mul_pos e p₂; omega

private theorem weight_eq (A b r t f n0 n1 n3 nE nF nR : ℕ) (hA : 0 < A) (hb : 1 ≤ b)
    (hp : n0 + n1 + n3 + nR + nE = 2097152) :
    ((2 * (b * A + (r * nR + t * n3) + f * nF) - 1 : ℕ) : ℤ) =
    ((2 * (b * A + r * 2097152) - 1 : ℕ) : ℤ) - 2 * (r : ℤ) * ((n0 : ℤ) + n1 + nE) +
     (2 * (t : ℤ) - 2 * r) * n3 + 2 * (f : ℤ) * nF := by
  have hba : 1 ≤ b * A := Nat.mul_pos hb hA
  have hpos : 1 ≤ 2 * (b * A + (r * nR + t * n3) + f * nF) := by omega
  have hpos2 : 1 ≤ 2 * (b * A + r * 2097152) := by omega
  rw [Nat.cast_sub hpos, Nat.cast_sub hpos2]
  have hR : (nR : ℤ) = 2097152 - n0 - n1 - n3 - nE := by omega
  push_cast; rw [hR]; ring

private theorem uzh_interp (c : Cfg) (q T H M : ℤ) (hM : 0 < M) (h0 : 0 ≤ H) (hH : H ≤ M)
    (hl : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.ufrV * (T + 1) + c.uzaV * 0) + c.r4K * (T + 1) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.ufrV * (T + 1) + c.uf7V * 0))
    (hr : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.ufrV * (T + 1) + c.uzaV * M) + c.r4K * (T + 1) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.ufrV * (T + 1) + c.uf7V * M)) :
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H) + c.r4K * (T + 1) ≤
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H) := by
  have h1 := mul_nonneg (show 0 ≤ M - H by omega) (sub_nonneg.mpr hl)
  have h2 := mul_nonneg h0 (sub_nonneg.mpr hr)
  have hsum : M * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H) + c.r4K * (T + 1))) =
      (M - H) * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.ufrV * (T + 1) + c.uf7V * 0)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.ufrV * (T + 1) + c.uzaV * 0) + c.r4K * (T + 1))) +
      H * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.ufrV * (T + 1) + c.uf7V * M)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.ufrV * (T + 1) + c.uzaV * M) + c.r4K * (T + 1))) := by
    unfold Cfg.pcVal; ring
  have hnn : 0 ≤ M * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H) + c.r4K * (T + 1))) := by
    rw [hsum]; exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)

theorem uzX {c : Cfg} (P : Cert c) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (F : SqFam f) (r4Val : ℤ) (hr4 : r4Val * c.r4K = (F.S2.card : ℤ) * c.r4K)
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 42 * q)
    (cap : ∀ i, f.k i ≤ 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : c.AffinePass q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
      (exceptionalCount f) F.Fset.card r4Val d.natDegree) : c.NativeSurplus f F d marks := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, hsum12, haux30, _, hJ43s, hs24k, _, h2br, hrle, hcapT, httA, _, _, _, _, huzhAll, hsub2⟩ := hok
  have hs1 : 1 ≤ c.s := by omega
  have hJ4 : 4 ≤ c.J := by omega
  have hJs4 : 4 ≤ c.J + c.s := by omega
  let H := mixed q f.F
  let h := seedDegree d
  let T := c.auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF : ℤ) - 5242874
  let n₀ := count f.k 0; let n₁ := count f.k 1; let n₃ := count f.k 3
  let nR := (regular f).card; let nF := F.Fset.card
  let nE := exceptionalCount f; let wt := c.W f F marks
  have part : n₀ + n₁ + n₃ + nR + nE = 2097152 := uzH cap
  have intPart : (n₀ : ℤ) + n₁ + n₃ + nR + nE = 2097152 := by exact_mod_cast part
  have weight : (wt : ℤ) = c.affineWeight n₀ n₁ n₃ nE nF :=
    weight_eq A6430 c.b c.r c.t c.f n₀ n₁ n₃ nE nF nR hApos hb1 part
  have sr0 := pass.1
  have cr0 := pass.2.1
  rw [← weight] at sr0 cr0
  have sr : 1048575 * (c.J + c.s) + c.s * tau ≤ wt := by zify; linarith only [sr0]
  have hW : f.WF ≤ wt := by
    zify
    have hnn1 : (0 : ℤ) ≤ 1048575 * ((c.J : ℤ) + c.s - 5) := by
      have : (0 : ℤ) ≤ (c.J : ℤ) + c.s - 5 := by omega
      positivity
    have hnn2 : (0 : ℤ) ≤ ((c.s : ℤ) - 1) * tau := by
      have : (0 : ℤ) ≤ (c.s : ℤ) - 1 := by omega
      positivity
    linarith only [cr0, hnn1, hnn2]
  have cr : 1048575 * (c.J - 4 + (c.s - 1)) + (c.s - 1) * tau ≤ wt - f.WF := by
    zify [hJ4, hs1, hW]; linarith only [cr0]
  have seed := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H ≤ 42 * q := height
  have hT : H ≤ T := Hhi.trans (Nat.mul_le_mul_right q (by omega))
  have sT : q * (c.J + c.s) + h * c.s ≤ T + 1 := by
    have hh : h ≤ 42 * q := by omega
    have h1 : h * c.s ≤ 42 * q * c.s := Nat.mul_le_mul_right c.s hh
    have h2 : q * (c.J + c.s) + 42 * q * c.s = (c.J + 43 * c.s) * q := by ring
    have h3 : (c.J + 43 * c.s) * q ≤ c.aux1 * q := Nat.mul_le_mul_right q hJ43s
    dsimp only [T, Cfg.auxSeed]; omega
  have cT : q * (c.J - 4 + (c.s - 1)) + h * (c.s - 1) ≤ T - H + 1 := by
    have h1 : q * (c.J - 4 + (c.s - 1)) ≤ q * (c.J + c.s) := Nat.mul_le_mul_left q (by omega)
    have h2 : h * (c.s - 1) + H ≤ 42 * q * c.s := by
      have hhs : h * (c.s - 1) ≤ (42 * q) * (c.s - 1) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (42 * q) * (c.s - 1) + 42 * q = 42 * q * c.s := by
        cases hcs : c.s with | zero => omega | succ n => simp [Nat.mul_succ]
      omega
    have h3 : q * (c.J + c.s) + 42 * q * c.s = (c.J + 43 * c.s) * q := by ring
    have h4 : (c.J + 43 * c.s) * q ≤ c.aux1 * q := Nat.mul_le_mul_right q hJ43s
    dsimp only [T, Cfg.auxSeed]; omega
  have src := (ufl 1048575 wt c.s q T c.J tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (ufl 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  have hupv : rectangleDimension 1048575 wt c.s q T c.J tau h 1 = c.sourcePart q h wt tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s + c.J + 1 = c.J + c.s + 1 := by omega
    rw [← hidx, P.hufc]
    dsimp only [Cfg.sourcePart, T, Cfg.auxSeed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  have hupn : rectangleDimension 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h 2 = c.cofactorPart q H h wt f.WF tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s - 1 + (c.J - 4) + 1 = c.J - 4 + (c.s - 1) + 1 := by omega
    rw [← hidx, P.hufa]
    dsimp only [Cfg.cofactorPart]
    rw [Nat.cast_sub hW, Nat.cast_sub hT]
    dsimp only [T, Cfg.auxSeed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  rw [hupv] at src; rw [hupn] at cof
  have hseedEq (i : I) : (Fintype.card (Seeds (c.primary f F i marks) c.s q T) : ℤ) -
      Fintype.card (Seeds (c.primary f F i marks - f.k i) (c.s - 1) q (T - H)) =
      c.primaryCost q T H (c.primary f F i marks) (f.k i) := by
    have hm : c.primary f F i marks ≤ 12000 := by unfold Cfg.primary; split_ifs <;> omega
    have hsub := Nat.sub_le (c.primary f F i marks) (f.k i)
    have hp1 : q * (c.s + 2 * c.primary f F i marks) ≤ T + 1 := by
      have h1 : q * (c.s + 2 * c.primary f F i marks) ≤ q * (c.s + 24000) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * (c.s + 24000) ≤ q * c.aux1 := Nat.mul_le_mul_left q hs24k
      dsimp only [T, Cfg.auxSeed]; rw [Nat.mul_comm c.aux1 q]; omega
    have hp2 : q * (c.s - 1 + 2 * (c.primary f F i marks - f.k i)) ≤ T - H + 1 := by
      have h1 : q * (c.s - 1 + 2 * (c.primary f F i marks - f.k i)) + 42 * q ≤ q * (c.s + 24000) + 42 * q := by
        have := Nat.mul_le_mul_left q (show c.s - 1 + 2 * (c.primary f F i marks - f.k i) ≤ c.s + 24000 by omega)
        omega
      have h2 : q * (c.s + 24000) + 42 * q ≤ c.aux1 * q := by
        have h3 : (c.s + 24000 + 42) * q ≤ c.aux1 * q := by
          have : c.s + 24000 + 42 ≤ c.aux1 := by omega
          exact Nat.mul_le_mul_right q this
        have h4 : q * (c.s + 24000) + 42 * q = (c.s + 24000 + 42) * q := by ring
        omega
      dsimp only [T, Cfg.auxSeed]; omega
    have a := udb (c.primary f F i marks) c.s q T hp1
    have b := udb (c.primary f F i marks - f.k i) (c.s - 1) q (T - H) hp2
    unfold Cfg.primaryCost; zify [hT] at a b; omega
  have p := uzF c (marks := marks) f F T H cap
  have hpSum : ((∑ i, Fintype.card (Seeds (c.primary f F i marks) c.s q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (c.primary f F i marks - f.k i) (c.s - 1) q (T - H)) : ℕ) : ℤ) =
      ∑ i, c.primaryCost q T H (c.primary f F i marks) (f.k i) := by
    simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, hseedEq]
  rw [← hpSum] at p
  have ex := tail_debt c hJs4 F.S1.card F.S2.card F.S4.card T H hT
  have rr : (Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) =
      (c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1) - c.ttB * q := by
    have hcap2 : q * (c.J + 4 * c.s) ≤ T + c.s * H + 1 := by
      rcases hq with rfl | rfl <;> dsimp only [T, Cfg.auxSeed] <;> omega
    have rcpt := ubo.uvV (c.b + c.r) c.s c.r c.J q (T + c.s * H) h2br hrle hcap2
    rw [P.husd, ← httA] at rcpt
    have hrcpt : (6 : ℤ) * (Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) +
        (q : ℤ) * (6 * (c.ttB : ℤ)) = 6 * ((c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1)) := by
      exact_mod_cast rcpt
    linarith only [hrcpt]
  have positive := uzJ c q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF r4Val tau pass
  have hpcC : c.primaryCost q T H c.b 2 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB2.1, P.hrkB2.2]
  have hpcA : c.primaryCost q T H c.b 1 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB1.1, P.hrkB1.2]
  have hpc0 : c.primaryCost q T H c.b 0 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; simp only [Nat.sub_zero]; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB0c.1, P.hrkB0c.2]
  have hpc3 : c.primaryCost q T H (c.b + c.t) 3 = Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkT0s.1, P.hrkT0s.2, P.hrkT3c.1, P.hrkT3c.2]
  have hpcR : c.primaryCost q T H (c.b + c.r) 2 = Cfg.pcVal c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkR0s.1, P.hrkR0s.2, P.hrkR2.1, P.hrkR2.2]
  have hpcF2 : c.primaryCost q T H (c.b + c.f) 2 = Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkF0s.1, P.hrkF0s.2, P.hrkF2c.1, P.hrkF2c.2]
  have hpcF1 : c.primaryCost q T H (c.b + c.f) 1 = Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H := by
    unfold Cfg.primaryCost Cfg.pcVal; rw [P.hrkF0s.1, P.hrkF0s.2, P.hrkF1c.1, P.hrkF1c.2]
  rw [hpcC, hpcA, hpc0, hpc3, hpcR, hpcF2, hpcF1] at p
  have huzh : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) + c.r4K * ((T : ℤ) + 1) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := by
    obtain ⟨u10, u142, u20, u284⟩ := huzhAll
    rcases hq with rfl | rfl
    · dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 1 (c.aux1 * 1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 u142
    · dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 2 (c.aux1 * 2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 u284
  have deepBound := mul_le_mul_of_nonneg_left huzh (Int.natCast_nonneg F.S2.card)
  have huf7_ge : c.uzaV ≤ c.uf7V := by
    have h1 := sum_uf7 c; have h2 := sum_uza c
    rw [← h1, ← h2]
    apply Finset.sum_le_sum; intro i _
    have hs0 : (0 : ℤ) ≤ (c.s : ℤ) + 2 * i + 1 := by positivity
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    nlinarith only [hs0, hi0]
  have hufr_nn : 0 ≤ c.ufrV := by unfold Cfg.ufrV; positivity
  have hn := mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (sub_nonneg.mpr huf7_ge) (Int.natCast_nonneg H))
  have ht4 := mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (by linarith only [hufr_nn] : 0 ≤ 2 * c.ufrV) (by positivity : (0 : ℤ) ≤ (T : ℤ) + 1))
  unfold Cfg.NativeSurplus Cfg.SurplusAt
  rw [← Int.ofNat_lt, ← sub_pos]
  simp only [Nat.cast_add, Nat.cast_mul, uf2 _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
  rw [rr]
  unfold Cfg.rawMargin Cfg.affineDebtVal at positive
  have hRegEq : (2097152 : ℤ) - n₀ - n₁ - n₃ - nE = nR := by omega
  have htEq : t + 5242874 = (f.WF : ℤ) := by dsimp only [t]; ring
  rw [← weight, hRegEq, htEq] at positive
  have hFsplit : (nF : ℤ) = F.S2.card + F.S14.card := by dsimp only [nF]; rw [F.card_F, Nat.cast_add]
  have hSsplit : (F.S14.card : ℤ) = F.S1.card + F.S4.card := by rw [F.card_S14, Nat.cast_add]
  rw [hFsplit] at positive
  have hpos_r4 : r4Val * (c.r4K * ((T : ℤ) + 1)) = (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) := by
    have : r4Val * (c.r4K * ((T : ℤ) + 1)) = (r4Val * c.r4K) * ((T : ℤ) + 1) := by ring
    rw [this, hr4]; ring
  have hpos_rw : (F.S2.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      (F.S14.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) -
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) =
      (F.S2.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) -
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) +
      (F.S1.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      (F.S4.card : ℤ) * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) +
      (F.S4.card : ℤ) * ((2 * c.ufrV) * ((T : ℤ) + 1)) +
      (F.S4.card : ℤ) * ((c.uf7V - c.uzaV) * H) := by
    rw [hSsplit]; ring
  have hpos_f1 : ((F.S2.card : ℤ) + F.S14.card) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) =
      (F.S2.card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      (F.S14.card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) := add_mul ..
  have hpos_f2 : ((F.S2.card : ℤ) + F.S14.card) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) =
      (F.S2.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      (F.S14.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := add_mul ..
  have hdb_l : (F.S2.card : ℤ) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
        (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) + c.r4K * ((T : ℤ) + 1)) =
      (F.S2.card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H) +
      (F.S2.card : ℤ) * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) +
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) := by ring
  have hdb_r : (F.S2.card : ℤ) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
        (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) =
      (F.S2.card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      (F.S2.card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := mul_add ..
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, Cfg.auxSeed, wY] at src cof p ex positive deepBound hn ht4 hpos_r4 hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  push_cast at src cof p ex positive deepBound hn ht4 hpos_r4 hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  linarith only [src, cof, p, ex, positive, deepBound, hn, ht4, hpos_r4, hpos_rw, hpos_f1, hpos_f2, hdb_l, hdb_r]

theorem uzB_gap {c : Cfg} (P : Cert c) (gb : ℤ)
    (hgb : (c.s : ℤ) * (gb - 1) + 2 * (c.f : ℤ) * c.finCap ≤ c.pGap + 1)
    {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (F : SqFam f) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ c.wfHi)
    (height : mixed q f.F ≤ 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (threeCap : (three f).card ≤ c.threeCap) (finCap : F.Fset.card ≤ c.finCap)
    (S : Finset K) (P_ : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P_ z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < gb)
    (surplus : c.NativeSurplus f F den marks) :
    FamilyPayment u₀ u₁ q S P_ Az
     (5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, _, haux30, hseed, _, _, hpDeg, _, _, _, _, hwtB, hbud1, _, hbud2, _, _⟩ := hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs4 : 4 ≤ c.J + c.s := by omega
  have many : ∀ z ∈ S, A6430 ≤ (Az z).card := by
    intro z hz; obtain ⟨d⟩ := native z hz
    exact (by decide : A6430 ≤ ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H := mixed q f.F
  have hT : H ≤ c.auxSeed q := height.trans (Nat.mul_le_mul_right q (by omega))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := uy5 c f F den red
    c.s c.J (c.auxSeed q) H hs1 hT hJs4 le_rfl wf surplus
  have qw' : ubm Q' wY ≤ c.pWt := by
    have raw' := weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right wfHi 1048574)) _)
    have hpos : 1 ≤ 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * F.Fset.card) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hpos2 : 1 ≤ 2 * (c.b * A6430 + c.t * c.threeCap + c.f * c.finCap) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hmt : c.t * (three f).card ≤ c.t * c.threeCap := Nat.mul_le_mul_left c.t threeCap
    have hmf : c.f * F.Fset.card ≤ c.f * c.finCap := Nat.mul_le_mul_left c.f finCap
    have hregc : 2 * c.r * (regular f).card = 2 * (c.r * (regular f).card) := by ring
    unfold Cfg.W Cfg.sourceWeight at raw'; omega
  have zc' (j a : ℕ) : ((Q'.coeff j).coeff a).natDegree ≤ c.priceSeed q := by
    refine (zcap' j a).trans ?_
    unfold Cfg.auxSeed Cfg.priceSeed
    have h1 : c.s * H ≤ c.s * (42 * q) := Nat.mul_le_mul_left c.s height
    have h2 : c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q := by ring
    exact (Nat.add_le_add_left h1 _).trans (h2 ▸ Nat.mul_le_mul_right q hseed)
  have van' (z : K) (hz : z ∈ S) (he : z ∉ E') : BCHKSSubstitutionVanish.triEval Q' z (P_ z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P_ z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (ubu f.F z) (P_ z) = 0 := by
      rw [← d.message, ← d.contact]; unfold ubY.ubN.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P_ z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [ubx.udz, ← d.fitSet, d.fullFits, d.message, d.received]
    have hup : three f ⊆ Az z := by
      intro i hi; rw [← d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    exact root' z he (P_ z) (Az z) pd onF fit (uxb c hb1 (regular f) F.Fset (three f) (Az z) F.Fset hup (fun _ _ => Iff.rfl) (many z hz))
  have credit (z : K) (hz : z ∈ S) :
      (c.s : ℤ) * G_val f.WF f.k (Az z) + 2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) ≤ c.pGap + 1 := by
    have hg1 : G_val f.WF f.k (Az z) ≤ gb - 1 := by have := gap z hz; omega
    have h1 : (c.s : ℤ) * G_val f.WF f.k (Az z) ≤ (c.s : ℤ) * (gb - 1) :=
      mul_le_mul_of_nonneg_left hg1 (Int.natCast_nonneg c.s)
    have h2 : 2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) ≤ 2 * (c.f : ℤ) * c.finCap := by
      have hf1 : (F.Fset.card : ℤ) - (Az z ∩ F.Fset).card ≤ (c.finCap : ℤ) := by omega
      exact mul_le_mul_of_nonneg_left hf1 (by positivity)
    linarith only [h1, h2, hgb]
  have deficit' (z : K) (hz : z ∈ S) :
      (ubm Q' wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (ubx.A : ℤ)) ≤ c.pGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) := uld.uz9 d cap
    have forced : three f ⊆ Az z := by
      intro i hi; rw [← d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have hord := order_sum c (marks := marks) (F := F) forced cap (fun i => lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order'
    have hsp : 1 ≤ 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * F.Fset.card) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hraw : ubm Q' wY + 2 * c.r * (regular f).card ≤ c.W f F marks + c.s * (f.WF - 1048574) := weight'
    unfold Cfg.W Cfg.sourceWeight at hraw
    have hwf1 : 1048574 ≤ f.WF := wf
    zify [hsp, hwf1] at hraw
    have hcr := credit z hz
    have hraw_ex : ((2 * ((c.b : ℤ) * 1476660 + ((c.r : ℤ) * (regular f).card + (c.t : ℤ) * (three f).card) + (c.f : ℤ) * F.Fset.card) - 1) : ℤ) =
        2 * (c.b : ℤ) * 1476660 + 2 * (c.r : ℤ) * (regular f).card + 2 * (c.t : ℤ) * (three f).card + 2 * (c.f : ℤ) * F.Fset.card - 1 := by ring
    have h2b : 2 * (c.b : ℤ) * (Az z).card - 2 * (c.b : ℤ) * 1476660 = 2 * (c.b : ℤ) * ((Az z).card - (A6430 : ℤ)) := by
      have : (A6430 : ℤ) = 1476660 := rfl; rw [this]; ring
    have h2f : 2 * (c.f : ℤ) * F.Fset.card - 2 * (c.f : ℤ) * (Az z ∩ F.Fset).card =
        2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) := by ring
    have hsc : (c.s : ℤ) * ((f.WF : ℤ) - 1048574) - (c.s : ℤ) * (∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1)) =
        (c.s : ℤ) * G_val f.WF f.k (Az z) := by rw [ch]; ring
    have hdef : (ubm Q' wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (c.b : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ c.pGap := by
      linarith only [hraw, hraw_ex, h2b, h2f, hsc, hcr, hord]
    have hA : (A6430 : ℤ) ≤ (ubx.A : ℤ) := by decide
    have hbase : (0 : ℤ) ≤ 2 * (c.b : ℤ) := by positivity
    nlinarith only [hdef, hA, hbase]
  have hallow : uhe.allowance c.b c.pDeg c.pWt c.pGap q (c.priceSeed q) (c.priceBudget q) (c.usQ q) = true := by
    rcases hq with rfl | rfl
    · exact P.hallow1
    · exact P.hallow2
  have ticket : SliceTicket u₀ u₁ q (S \ E') P_ Az (c.priceBudget q) :=
    SliceTicket.lineOrder Q' c.b c.pDeg (c.priceSeed q) c.pWt c.pGap (c.usQ q) hallow qn' (qd'.trans hpDeg) zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => c.priceBudget q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E'
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hreg : (regular f).card ≤ 2097152 := (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
    have hlos : E'.card ≤ 2097152 * (42 * q) := loss'.trans (Nat.mul_le_mul hreg height)
    have huzL : 2097152 * (42 * q) + c.priceBudget q ≤
        5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
      unfold escapeReserve denominatorReserve Cfg.priceBudget
      rcases hq with rfl | rfl <;> omega
    exact (Nat.add_le_add_right hlos _).trans huzL

theorem uyg {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ shallowOnes f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 3 H ∧
     (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 1 * L := by
  have k := (uir.mp hi).1
  obtain ⟨L, n, b, e⟩ := uABz f height i hi
  rw [k] at e
  exact ⟨L, n, b, e⟩

noncomputable def famPayer {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : SqFam f where
  Fset := uoD f
  S1 := uzf f
  S2 := upS f
  S4 := usc f
  S14 := uy4 f
  eq_F := uAEX
  card_F := uBjL
  card_S14 := uD1l
  sdiff_S1 h₁ t := Finset.mem_sdiff.mpr ⟨h₁, t⟩
  mem_S2 h := let ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp h).2; ⟨kd, ex⟩
  mem_S14 h := (uir.mp (Finset.mem_inter.mp h).2).1
  van_S1 h := (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  van_S4 h := (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  tail1 height i hi := uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  tail2 height i hi := uxN f height i (Finset.mem_inter.mp hi).2
  tail4 height i hi := by
    have h2 := (Finset.mem_inter.mp hi).2
    obtain ⟨L, n, b, h⟩ := uACU f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L, n, b, h⟩

end ProximityPrize.SubmissionBinaryLower.ufn.SqCore

namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVLow
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 2725 5454 2726 =
 ![3716901,6752370150,0,7080363153851175,14472262286471801700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2725 5454 5454 =
 ![11152065,37158474010,0,38963433380298175,149693092041699356500,0,0,0]:=by
 apply udB 1048575 2725 5454 2726 1364 0 2725 0 2726 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2725 5454 5455 =
 ![11154790,37173336160,0,38979017455522975,149778087587975415700,0,0,0]:=by
 rw[show (5455:ℕ)=5454+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc3:
 affineMoments 1048575 2725 5454 8179 =
 ![14867602,60797338752,3374325944,63750549228487575,309001267988073514475,24119246110349170375,23001934059276,4598360360700]:=by
 apply udB 1048575 2725 5454 5455 1362 1 2725 2 2723 2 (-2) (by decide) _ _ ufc2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc4:
 affineMoments 1048575 2725 5454 8180 =
 ![14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325]:=by
 rw[show (8180:ℕ)=8179+1 by decide,momentsNext,ufc3]
 decide +kernel
theorem ufc:
 affineMoments 1048575 2725 5454 8180 =
 ![14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325]:=
 ufc4
private theorem ufaPrefix:
 affineMoments 1048575 2724 5450 2725 =
 ![3714175,6744941800,0,7072573975464100,14451036775367022325,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2724 5450 5451 =
 ![11141162,37102751844,0,38905004528651512,149388714235232941219,0,0,0]:=by
 apply udB 1048575 2724 5450 2725 1363 0 2724 0 2725 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2724 5450 8175 =
 ![14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800]:=by
 apply udB 1048575 2724 5450 5451 1362 1 2723 2 2723 2 (-2) (by decide) _ _ ufa1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
 affineMoments 1048575 2724 5450 8175 =
 ![14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800]:=
 ufa2
private abbrev cfg : SqCore.Cfg :=
 ⟨1692,2725,1033,302,230,5454,16354,17317981222,216442685,829564950,829679400,5939900000000000000,5556493,34317,35124,317179,
  ⟨true,697,10657081187,104,170,427915,7158696745,17813680780,0,0⟩,⟨true,697,10657081187,104,170,427915,7158696745,32049094794,0,0⟩,
  14867603,60797346931,3374328669,63750557804779775,309001338133567418275,24119269480745415375,23001956347051,4598367786325,
  14851250,60693347300,3370615856,63641506421406450,308279475776908101750,24076826226160748431,22961479257000,4591622841800,
  3886146,56062417147,
  4698206760,10706883131295,4704243630,10723361503545,4710284916,10739857091571,4711717194,10745374703853,13471329074,38974869874227,13497311950,39072608443850,6743423855,16567099987480,6719186980,16492528677570,6220994099,15020554831978,6204983680,14971690323360,6212062565,14992411478010⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uoD f).card (upS f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPayer f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPayer f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8576294925 2725 8571052050 2724 9329733471 (-2066) (-1462) 460 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3234353736782658722904) 12320015710935200 19153111597024940 9129866399479880 (-10488788246565450) (-886052114893660) 438379776176650 526241163186458 (-3079995910406392) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3235318720336845720956) 12320015161438950 19153408296381032 9130163545891136 (-10488308310227094) (-885754521754024) 438062290262220 526241163186458 (-3080120623193064) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3235683836780901371916) 12319890448652278 19153692111232378 9130447360742482 (-10488107469320672) (-885470706902678) 437999098184960 526241163186458 (-3079871060245639) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6468707469666524730661) 24640031407019150 38306223170961690 18259732787954142 (-20977576480487108) (-1772104228719198) 876759551824760 1052482325738558 (-6159991817099971) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6470637436774898726765) 24640030308026650 38306816569673874 18260327080776654 (-20976616607810396) (-1771509042439926) 876124579995900 1052482325738558 (-6160241242673315) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6471367669663010028685) 24639780882453306 38307384199376566 18260894710479346 (-20976214925997552) (-1770941412737234) 875998195841380 1052482325738558 (-6159742116778465) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (first : 6*v ≤ k+e+4*(n+m))
 (pair : 4*v+2*z ≤ k+e+6*(n+m))
 (third : 6*v ≤ e+2*t+2*(n+m))
 (odd : 5*v+z ≤ e+2*t+3*(n+m))
 (nf : 0 ≤ f)
 (cash : exc ≤ f)
 (kcap : k+5 ≤ 2*t)
 (rdom : e ≤ 2*t-1048576)
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 274031000000)
 (fc : f ≤ exc+m)
 (ehi : exc ≤ 3000)
 (ghi : t+4*n+2*m-2*v-235680 ≤ 72480)
 (ratio : (t < 240000) ∨ (9*(t+z) ≤ 2097152+120*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 313619 ∧
 v ≤ 34317 ∧
 f ≤ 35124 ∧
 t+4*n+2*m-2*v-235680 ≤ 72480 ∧
 cfg.AffinePass q t n m v exc f exc z := by
 rcases ratio with tlo|gate
 · exfalso
   linarith only[hn,hv,third,rdom,ghi,tlo]
 · refine ⟨?_,?_,?_,?_,?_⟩
   · linarith only[hn,hm,first,pair,kcap,rdom,ef]
   · linarith only[hn,first,pair,odd,kcap,rdom,ef]
   · linarith only[hn,third,odd,rdom,ef,fc,ehi,ghi]
   · linarith only[ghi]
   · rcases hq with rfl|rfl
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,gate]
       · rw [SqCore.rawMargin_of_check _rm10]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
       · rw [SqCore.rawMargin_of_check _rm11]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
       · rw [SqCore.rawMargin_of_check _rm12]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,gate]
       · rw [SqCore.rawMargin_of_check _rm20]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
       · rw [SqCore.rawMargin_of_check _rm21]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
       · rw [SqCore.rawMargin_of_check _rm22]
         linarith only[hn,hv,nf,third,cash,rdom,gate,ghi]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556493)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤34317) (finiteCap:(uoD f).card≤35124)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72481)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 72481 (by decide) hq f (SqCore.famPayer f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARVLow


namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVHigh
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 2590 5487 2591 =
 ![3357936,5798036160,0,6079672867453920,11811284463246103080,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2590 5487 5487 =
 ![10860024,36095219272,0,37848531935790520,145607732904853112320,0,0,0]:=by
 apply udB 1048575 2590 5487 2591 1448 0 2590 0 2591 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2590 5487 5488 =
 ![10862614,36109430602,0,37863433577792515,145689498214518058885,0,0,0]:=by
 rw[show (5488:ℕ)=5487+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc3:
 affineMoments 1048575 2590 5487 8078 =
 ![14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560]:=by
 apply udB 1048575 2590 5487 5488 1295 1 2590 2 2588 2 (-2) (by decide) _ _ ufc2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 2590 5487 8078 =
 ![14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560]:=
 ufc3
private theorem ufaPrefix:
 affineMoments 1048575 2589 5483 2590 =
 ![3355345,5791325470,0,6072636209042515,11793059517960564130,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2589 5483 5484 =
 ![10849358,36040909668,0,37791584260333678,145311003647220632863,0,0,0]:=by
 apply udB 1048575 2589 5483 2590 1447 0 2589 0 2590 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2589 5483 8072 =
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=by
 apply udB 1048575 2589 5483 5484 1294 1 2588 2 2588 2 (-2) (by decide) _ _ ufa1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa3:
 affineMoments 1048575 2589 5483 8073 =
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=by
 rw[show (8073:ℕ)=8072+1 by decide,momentsNext,ufa2]
 decide +kernel
theorem ufa:
 affineMoments 1048575 2589 5483 8073 =
 ![14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090]:=
 ufa3
private abbrev cfg : SqCore.Cfg :=
 ⟨1732,2590,858,50,147,5487,15847,16674776973,222158775,808281235,808390015,5939900000000000000,5507171,4339,38866,158656,
  ⟨true,715,11116478464,96,165,427920,7347229262,18461610574,0,0⟩,⟨true,715,11116478464,96,165,427920,7347229262,33250686898,0,0⟩,
  14216664,57410442712,2897339760,60199136559709000,288850499187548341960,20604998711254529880,19650482167680,3752778904560,
  14200818,57310950558,2893985710,60094811601945468,288167089367115360288,20567490205837282855,19614711227020,3746987579090,
  3221790,44903134991,
  4740998395,10609473986790,4746979000,10625624052345,4752963926,10641790930911,4754464704,10647409843743,11565889754,31803124162917,11589361630,31887041393165,5059330254,11477802397743,5039147960,11420791066125,5682058420,13213663947170,5667034646,13169390690946,5673661169,13188125148507⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uoD f).card (upS f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPayer f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPayer f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8469340275 2590 8464097400 2589 8713863071 (-1716) (-1616) 294 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3033804419362351772324) 11478197343296400 18747261375265730 9072286999575050 (-10171676789645390) (-595702243343350) 340723106718820 256477335557632 (-2710994378593690) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3034542023260687429498) 11478196817866134 18747481381711946 9072507448905790 (-10171425417791090) (-595481351447840) 340550800863154 256477335557632 (-2711101456064960) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3034796991243434787483) 11478089740394864 18747694337054546 9072720404248390 (-10171224872433490) (-595268396105240) 340514315507254 256477335557632 (-2710887177022570) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6067608834971355211678) 22956394672391982 37494522727337420 18144573987925912 (-20343353566706388) (-1191404485949678) 681446213016044 512954670797952 (-5421988753833330) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6069084042768026526026) 22956393621531450 37494962740229852 18145014886587392 (-20342850822997788) (-1190962702158658) 681101601304712 512954670797952 (-5422202908775870) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6069593978733521241996) 22956179466588910 37495388650915052 18145440797272592 (-20342449732282588) (-1190536791473458) 681028630592912 512954670797952 (-5421774350691090) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
 (hn : 0 ≤ n)
 (hv : 0 ≤ v)
 (third : 6*v ≤ e+2*t+2*(n+m))
 (odd : 5*v+z ≤ e+2*t+3*(n+m))
 (nf : 0 ≤ f)
 (cash : exc ≤ f)
 (rdom : e ≤ 2*t-1048576)
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 274031000000)
 (fc : f ≤ exc+m)
 (ehi : exc ≤ 3000)
 (glo : 72480 ≤ t+4*n+2*m-2*v-235680)
 (ratio : (t < 240000) ∨ (9*(t+z) ≤ 2097152+120*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 264297 ∧
 v ≤ 4339 ∧
 f ≤ 38866 ∧
 t+4*n+2*m-2*v-235680 ≤ 80263 ∧
 cfg.AffinePass q t n m v exc f exc z := by
 rcases ratio with tlo|gate
 · exfalso
   linarith only[hn,hv,third,odd,rdom,ef,tlo]
 · refine ⟨?_,?_,?_,?_,?_⟩
   · linarith only[hn,hv,ef,glo,gate]
   · linarith only[hn,third,odd,rdom,ef,glo]
   · linarith only[hn,hv,third,rdom,ef,fc,ehi,gate]
   · linarith only[hn,hv,third,rdom,ef,gate]
   · rcases hq with rfl|rfl
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,hv,cash,ef,ehi,glo,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,hv,cash,ef,ehi,glo,gate]
       · rw [SqCore.rawMargin_of_check _rm10]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
       · rw [SqCore.rawMargin_of_check _rm11]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
       · rw [SqCore.rawMargin_of_check _rm12]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,hv,cash,ef,ehi,glo,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,hv,cash,ef,ehi,glo,gate]
       · rw [SqCore.rawMargin_of_check _rm20]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
       · rw [SqCore.rawMargin_of_check _rm21]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
       · rw [SqCore.rawMargin_of_check _rm22]
         linarith only[hn,hv,nf,third,cash,rdom,gate,glo]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5507171)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤4339) (finiteCap:(uoD f).card≤38866)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80264)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 80264 (by decide) hq f (SqCore.famPayer f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARVHigh


namespace ProximityPrize.SubmissionBinaryLower.ufn.uARVExc
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 2607 5217 2608 =
 ![3402136,5912912368,0,6200129129819416,12124352513361867988,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2607 5217 5218 =
 ![10207711,32539725208,0,34120330534156471,125413159837021087108,0,0,0]:=by
 apply udB 1048575 2607 5217 2608 1305 0 2607 0 2608 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2607 5217 7824 =
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=by
 apply udB 1048575 2607 5217 5218 1303 1 2606 2 2606 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc3:
 affineMoments 1048575 2607 5217 7825 =
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=by
 rw[show (7825:ℕ)=7824+1 by decide,momentsNext,ufc2]
 decide +kernel
theorem ufc:
 affineMoments 1048575 2607 5217 7825 =
 ![13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752]:=
 ufc3
private theorem ufaPrefix:
 affineMoments 1048575 2606 5213 2607 =
 ![3399528,5906113312,0,6192999813073744,12105766384605901084,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2606 5213 5213 =
 ![10192067,32461545184,0,34038352939275636,124998050449102133899,0,0,0]:=by
 apply udB 1048575 2606 5213 2607 1303 0 2606 0 2607 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2606 5213 5214 =
 ![10194673,32475130262,0,34052597909045171,125072309476510719854,0,0,0]:=by
 rw[show (5214:ℕ)=5213+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 2606 5213 7820 =
 ![13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440]:=by
 apply udB 1048575 2606 5213 5214 1303 1 2606 2 2604 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
 affineMoments 1048575 2606 5213 7820 =
 ![13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440]:=
 ufa3
private abbrev cfg : SqCore.Cfg :=
 ⟨1619,2607,1197,250,494,5217,15645,16685057880,348041585,516370995,516480489,5939900000000000000,5556493,34317,135961,854749,
  ⟨true,1119,11123294208,96,110,427975,11499611990,22620809046,0,0⟩,⟨true,1119,11123294208,96,110,427975,11499611990,39492892496,0,0⟩,
  13605935,53223015584,2954755768,55808305834057359,258762449818434930104,20203122841830910300,19267223249408,3852262407752,
  13590291,53127844440,2951357544,55708511778920748,258130549750970970711,20165961270798867956,19231783171312,3846356294440,
  4056633,56308241787,
  4115013287,8972003542733,4120539566,8986435754054,4126070070,9000883724625,4127381460,9005717071035,14037879206,40650085742609,14064428048,40750554488468,5645638460,13141083875535,5624049982,13078272433096,7397156592,18284967056664,7379448032,18228972083696,7387183232,18252475388048⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uoD f).card (upS f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPayer f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPayer f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8204050800 2607 8198807925 2606 9802006967 (-2394) (-1894) 988 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-1842439230718480055186) 7017578903803941 10914207627634928 5202652861157142 (-5987651328183930) (-504538601965194) 835523269594 882735184920008 (-1754723628220728) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-1843393987165092171373) 7017578400963174 10914519898239888 5202965541019398 (-5987198487708958) (-504225513158292) (-31885723506) 882735184920008 (-1754832828449856) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-1843823980336888128173) 7017469200734046 10914820906125360 5203266548904870 (-5986960346967486) (-503924505272820) (-156111200050) 882735184920008 (-1754614302257312) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-3684878457869005512796) 14035157794017591 21828415234133422 10405305712238858 (-11975302644772118) (-1009077202953256) 1671046537212 1765470368130518 (-3509447253043232) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-3686787970762229745170) 14035156788336057 21829039775343342 10405931071963370 (-11974396963822174) (-1008451025339452) (-63771448988) 1765470368130518 (-3509665653501488) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-3687647957105821658770) 14034938387877801 21829641791114286 10406533087734314 (-11973920682339230) (-1007849009568508) (-312222402076) 1765470368130518 (-3509228601116400) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (first : 6*v ≤ k+e+4*(n+m))
 (pair : 4*v+2*z ≤ k+e+6*(n+m))
 (third : 6*v ≤ e+2*t+2*(n+m))
 (odd : 5*v+z ≤ e+2*t+3*(n+m))
 (strong : 4*exc ≤ t+2*(k+e+4*(n+m)-6*v))
 (cash : exc ≤ f)
 (kcap : k+5 ≤ 2*t)
 (rdom : e ≤ 2*t-1048576)
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 274031000000)
 (fc : f ≤ exc+m)
 (sz : 0 ≤ z) (elo : 3000 ≤ exc)
 (ratio : (t < 240000) ∨ (9*(t+z) ≤ 2097152+120*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 313619 ∧
 v ≤ 34317 ∧
 f ≤ 135961 ∧
 t+4*n+2*m-2*v-235680 ≤ 80263 ∧
 cfg.AffinePass q t n m v exc f exc z := by
 rcases ratio with tlo|gate
 · exfalso
   linarith only[hn,hv,third,odd,rdom,ef,tlo]
 · refine ⟨?_,?_,?_,?_,?_⟩
   · linarith only[hn,hm,first,pair,kcap,rdom,ef]
   · linarith only[hn,first,pair,odd,kcap,rdom,ef]
   · linarith only[hn,hv,third,kcap,rdom,ef,fc,strong,gate]
   · linarith only[hn,hv,third,rdom,ef,gate]
   · rcases hq with rfl|rfl
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,strong,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,strong,gate]
       · rw [SqCore.rawMargin_of_check _rm10]
         linarith only[hn,hv,third,cash,rdom,gate,elo,sz]
       · rw [SqCore.rawMargin_of_check _rm11]
         linarith only[hn,hv,third,rdom,fc,gate,elo,sz]
       · rw [SqCore.rawMargin_of_check _rm12]
         linarith only[hn,hv,third,rdom,fc,gate,elo,sz]
     · unfold SqCore.Cfg.AffinePass
       refine ⟨?_,?_,?_,?_,?_⟩
       · apply SqCore.aw1_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,strong,gate]
       · apply SqCore.aw2_of_check _aw
         linarith only[hn,pair,odd,cash,kcap,rdom,ef,strong,gate]
       · rw [SqCore.rawMargin_of_check _rm20]
         linarith only[hn,hv,third,cash,rdom,gate,elo,sz]
       · rw [SqCore.rawMargin_of_check _rm21]
         linarith only[hn,hv,third,rdom,fc,gate,elo,sz]
       · rw [SqCore.rawMargin_of_check _rm22]
         linarith only[hn,hv,third,rdom,fc,gate,elo,sz]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556493)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤34317) (finiteCap:(uoD f).card≤135961)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80264)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 80264 (by decide) hq f (SqCore.famPayer f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARVExc

