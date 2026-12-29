import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.BP76Core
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

noncomputable def Cfg.primary (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) : ℕ :=
  c.b + (if i ∈ regular f then c.r else 0) + (if i ∈ three f then c.t else 0) + (if i ∈ uhD f then c.f else 0)

noncomputable def Cfg.missed (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) : ℕ :=
  (if i ∈ regular f then c.r else 0) + (if i ∈ uhD f then c.f else 0)

noncomputable def Cfg.W (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (_marks : Bool := true) : ℕ :=
  c.sourceWeight (regular f).card (three f).card (uhD f).card

abbrev Site46 (n₁ n₂ n₄ : ℕ) := Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄ : ℕ} : Site46 n₁ n₂ n₄ → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

def Cfg.SurplusAt (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (Seeds (c.primary f i marks) s q T)) +
   (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) s c.r J q (T + s * H)) +
   Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f)) +
   Fintype.card (GradedSlots wY (c.W f marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (c.W f marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i, Fintype.card (Seeds (c.primary f i marks - f.k i) (s - 1) q (T - H))) +
   Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f) ui7)

def Cfg.NativeSurplus (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
  c.SurplusAt f d c.s c.J (c.auxSeed q) (mixed q f.F) marks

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
   f * (3 * c.ufrV * (T + 1) + c.uf7V * H) - r₄ * (2 * c.ufrV * (T + 1))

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

def Cfg.AffinePassFor (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (_marks : Bool := true) : Prop :=
  c.AffinePass q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
   (exceptionalCount f) (uhD f).card (uh6 f).card tau

-- Closed-form linear coefficients of rawMargin for instant `decide +kernel` expansion in paid*!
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
  let r4K : ℤ := -(2 * c.ufrV * (T + 1))
  let kC := sA + sB - cA * (2 - 5242874) - cB + dA * w0 - 2 * (2097152 * pcC + 2097152 * regK)
  let kT := cA
  let kN0 := dA * wR - 2 * ((pc0 - pcC) - regK)
  let kN1 := dA * wR - 2 * ((pcA - pcC) - regK)
  let kN3 := dA * w3 - 2 * ((pc3 - pcC) - regK)
  let kE := dA * wR - 2 * (-regK)
  let kF := dA * wF - 2 * fK
  let kR4 := -(2 * r4K)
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
    (hchk : c.checkAW l1 s1 l2 s2 w0 wR w3 wF = true) (n₀ n₁ n₃ E f tau : ℤ)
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
    (hchk : c.checkAW l1 s1 l2 s2 w0 wR w3 wF = true) (t n₀ n₁ n₃ E f tau : ℤ)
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
    2 * (c.b * A6430 + c.t * 94168 + c.f * 45000) - 1 + c.s * (5667430 - 1048574) ≤ c.pWt ∧
    2097152 * 42 + c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000 ∧
    (c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000) ∧
    (2 : ℕ) * (2097152 * 42 + c.pBud1) ≤ 2 * 5940000000000000000 - 2 * 500000000 - 160000000000000 - 8000000000000 ∧
    -- uzh at H=0 and H=42*q for q=1,2 (linear in H, so endpoints suffice!)
    (let checkUzh (q H : ℕ) : Prop :=
       let T : ℤ := c.aux1 * q
       Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
         (c.ufrV * (T + 1) + c.uzaV * H) ≤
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

private theorem order_sum (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i ≤ 3)
    (L : I → ℕ) (low : ∀ i, resultantOrder (c.primary f i marks) (f.k i) c.s ≤
     L i + (if i ∈ regular f then 2 * c.r else 0)) :
    (2 * (c.b : ℤ)) * Az.card + 2 * c.t * (three f).card +
     2 * c.f * (Az ∩ uhD f).card + c.s * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤
     ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * (c.b : ℤ)) + (if i ∈ three f then (2 * (c.t : ℤ)) else 0) +
       (if i ∈ uhD f then (2 * (c.f : ℤ)) else 0) + c.s * (2 * (f.k i : ℤ) - 1) ≤ L i := by
    have h := order_at c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ uhD f then c.f else 0) (L i) (cap i)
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

private theorem ueH (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 ∧
     evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ c.primary f i marks = c.b + c.r ∧ c.missed f i marks = c.r := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i ∉ three f := fun m => (by decide : (2 : ℕ) ≠ 3) (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hs : i ∉ uhD f := by
    intro hi
    rcases Finset.mem_union.mp (u2y hi) with ht | h₁
    · exact h.2 (ukj.mp ht).2.1
    · exact (by decide : (2 : ℕ) ≠ 1) (h.1.symm.trans (uir.mp h₁).1)
  exact ⟨h.1, h.2, by simp [Cfg.primary, hit, hn, hs], by simp [Cfg.missed, hit, hs]⟩

private theorem uyf (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ uhD f) : c.missed f i marks = c.f := by
  have ex : exceptional f i := by
    rcases Finset.mem_union.mp (u2y hit) with ht | h₁
    · exact (ukj.mp ht).2.1
    · exact (uir.mp h₁).2.1
  have hr : i ∉ regular f := fun m => (Finset.mem_filter.mp m).2.2 ex
  simp [Cfg.missed, hr, hit]

private theorem uyg {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ shallowOnes f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 3 H ∧
     (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 1 * L := by
  have k := (uir.mp hi).1
  obtain ⟨L, n, b, e⟩ := uABz f height i hi
  rw [k] at e
  exact ⟨L, n, b, e⟩

private theorem uy5 (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 ≤ s) (hH : H ≤ T) (room : 4 ≤ J + s)
    (height : mixed q f.F ≤ H) (wf : wY - 1 ≤ f.WF) (surplus : c.SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
     E.card ≤ (regular f).card * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
     ubm Q wY + 2 * c.r * (regular f).card ≤ c.W f marks + s * (f.WF - (wY - 1)) ∧
     (∀ i, resultantOrder (c.primary f i marks) (f.k i) s ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
      (if i ∈ regular f then 2 * c.r else 0)) ∧
     ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (ubu f.F z) P = 0 →
      (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
      c.W f marks < (∑ i, if i ∈ fits then 2 * c.primary f i marks else 2 * c.missed f i marks) →
      BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e₁, mem₁, onto₁⟩ := enum (ukc f)
  obtain ⟨e₄, mem₄, onto₄⟩ := enum (uh6 f)
  obtain ⟨e₂, mem₂, onto₂⟩ := enum (uiB f)
  let e : Site46 (ukc f).card (uiB f).card (uh6 f).card → I := Sum.elim e₁ (Sum.elim e₂ e₄)
  have tails (i : Site46 (ukc f).card (uiB f).card (uh6 f).card) :
      ∃ rr : ℕ, rr ≤ 5 ∧ ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 (ui7 i) H ∧
       (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 = (X : Fibre K) ^ rr * L := by
    cases i with
    | inl a => exact ⟨1, by decide, uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
    | inr t => cases t with
      | inr cc =>
        have hi := (Finset.mem_inter.mp (mem₄ cc)).2
        obtain ⟨L, n, b, h⟩ := uACU f height (e₄ cc) hi
        rw [(uir.mp (Finset.mem_filter.mp hi).1).1] at h
        exact ⟨1, by decide, L, n, b, h⟩
      | inl bb => exact uxN f height (e₂ bb) (Finset.mem_inter.mp (mem₂ bb)).2
  choose er erle L Ln Lb Lf using tails
  have hsumr : (∑ j : Fin (regular f).card, Fintype.card (ubo.TightTests (c.primary f (r j) marks) s c.r J q (T + s * H))) =
      (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) s c.r J q (T + s * H)) := by
    simp only [fun i => (ueH c (marks := marks) f _ (rmem i)).2.2.1, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have budget :
      (∑ i, Fintype.card (Seeds (c.primary f i marks) s q T)) +
       (∑ j, Fintype.card (ubo.TightTests (c.primary f (r j) marks) s c.r J q (T + s * H))) +
       Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f)) +
       Fintype.card (GradedSlots wY (c.W f marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (c.W f marks) s q T J d.natDegree (seedDegree d)) +
       (∑ i, Fintype.card (Seeds (c.primary f i marks - f.k i) (s - 1) q (T - H))) +
       Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f) ui7) := by
    rw [hsumr, f.fw]; exact surplus
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missed f i marks ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missed f i marks) ∨ (∃ j, e j = i ∧ c.f = c.missed f i marks) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c (marks := marks) f i hr).2.2.2.symm⟩
    by_cases hf : i ∈ uhD f
    · have hmiss := (uyf c (marks := marks) f i hf).symm
      rw [ur5] at hf
      rcases Finset.mem_union.mp hf with h₂ | h₁
      · obtain ⟨j, hj⟩ := onto₂ i h₂; exact Or.inr ⟨Sum.inr (Sum.inl j), hj, hmiss⟩
      · by_cases tt : i ∈ uh6 f
        · obtain ⟨j, hj⟩ := onto₄ i tt; exact Or.inr ⟨Sum.inr (Sum.inr j), hj, hmiss⟩
        obtain ⟨j, hj⟩ := onto₁ i (Finset.mem_sdiff.mpr ⟨h₁, tt⟩); exact Or.inr ⟨Sum.inl j, hj, hmiss⟩
    · simp [Cfg.missed, hr, hf] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, qn, qd, loss, seed, wt, ord, van⟩ := uCPK (W := c.W f marks)
    (J := J) (JB := J + s) (by decide : 1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k
    (fun i => c.primary f i marks) (fun i => c.missed f i marks)
    (fun _ => c.r) (fun _ => c.f) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (ueH c (marks := marks) f _ (rmem i)).1)
    (fun i => (ueH c (marks := marks) f _ (rmem i)).2.1)
    L ui7 (fun i => by cases i <;> simp [ui7] <;> omega) Ln erle Lb Lf (1 : K[X]) one_ne_zero (fun _ => by simp) 0 (c.W f marks) (by simp)
    (by intro u h₁ h₂; simp) (by
      intro i
      cases i with
      | inl a => exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
      | inr tt => cases tt with
        | inr cc => exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ cc)).2).1).2.1
        | inl bb => exact (ukj.mp (Finset.mem_inter.mp (mem₂ bb)).2).2.1)
    (by
      have empty : Fintype.card (uwS 0 J s (T + s * H) (1 : K[X]).natDegree) = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun y => Fin.elim0 y.1⟩
      simpa only [empty, add_zero] using budget)
  rw [Fintype.card_fin] at loss
  refine ⟨Q, E, qn, qd, loss, seed, wt, ord, ?_⟩
  intro z hz P fits hp hf hit load
  exact van z hz P fits hp hf hit isCoprime_one_left load

private theorem uzF (c : Cfg) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, c.primaryCost q T H (c.primary f i marks) (f.k i)) =
      let cc := c.primaryCost q T H c.b 2
      let aa := c.primaryCost q T H c.b 1
      2097152 * cc + (count f.k 0 : ℤ) * (c.primaryCost q T H c.b 0 - cc) + (count f.k 1 : ℤ) * (aa - cc) +
       (count f.k 3 : ℤ) * (c.primaryCost q T H (c.b + c.t) 3 - cc) +
       ((regular f).card : ℤ) * (c.primaryCost q T H (c.b + c.r) 2 - cc) +
       ((uiB f).card : ℤ) * (c.primaryCost q T H (c.b + c.f) 2 - cc) +
       ((uno f).card : ℤ) * (c.primaryCost q T H (c.b + c.f) 1 - aa) := by
  let cc := c.primaryCost q T H c.b 2
  let aa := c.primaryCost q T H c.b 1
  have term (i : I) :
      c.primaryCost q T H (c.primary f i marks) (f.k i) =
      cc + (if f.k i = 0 then c.primaryCost q T H c.b 0 - cc else 0) +
       (if f.k i = 1 then aa - cc else 0) + (if f.k i = 3 then c.primaryCost q T H (c.b + c.t) 3 - cc else 0) +
       (if i ∈ regular f then c.primaryCost q T H (c.b + c.r) 2 - cc else 0) +
       (if i ∈ uiB f then c.primaryCost q T H (c.b + c.f) 2 - cc else 0) +
       (if i ∈ uno f then c.primaryCost q T H (c.b + c.f) 1 - aa else 0) := by
    have hi := cap i
    by_cases deep : i ∈ uiB f
    · obtain ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp deep).2
      have nr : i ∉ regular f := fun h => (Finset.mem_filter.mp h).2.2 ex
      have ns : i ∉ uno f := fun h => (by decide : (2 : ℕ) ≠ 1) (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
      simp [Cfg.primary, ur5, three, kd, nr, deep, ns, cc]
    by_cases sh : i ∈ uno f
    · obtain ⟨kd, ex, _⟩ := uir.mp (Finset.mem_inter.mp sh).2
      simp [Cfg.primary, ur5, three, regular, kd, deep, sh, cc, aa] <;> ring
    interval_cases k : f.k i <;>
      simp [Cfg.primary, ur5, regular, three, deep, sh, k, cc, aa] <;>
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
      (c.ufrV * (T + 1) + c.uzaV * 0) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.ufrV * (T + 1) + c.uf7V * 0))
    (hr : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.ufrV * (T + 1) + c.uzaV * M) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.ufrV * (T + 1) + c.uf7V * M)) :
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H) ≤
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H) := by
  have h1 := mul_nonneg (show 0 ≤ M - H by omega) (sub_nonneg.mpr hl)
  have h2 := mul_nonneg h0 (sub_nonneg.mpr hr)
  have hsum : M * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H))) =
      (M - H) * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.ufrV * (T + 1) + c.uf7V * 0)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.ufrV * (T + 1) + c.uzaV * 0))) +
      H * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.ufrV * (T + 1) + c.uf7V * M)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.ufrV * (T + 1) + c.uzaV * M))) := by
    unfold Cfg.pcVal; ring
  have hnn : 0 ≤ M * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H))) := by
    rw [hsum]; exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)

theorem uzX {c : Cfg} (P : Cert c) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 42 * q)
    (cap : ∀ i, f.k i ≤ 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : c.AffinePassFor f d.natDegree marks) : c.NativeSurplus f d marks := by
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
  let nR := (regular f).card; let n₄ := (uh6 f).card; let nF := (uhD f).card
  let nE := exceptionalCount f; let wt := c.W f marks
  have part : n₀ + n₁ + n₃ + nR + nE = 2097152 := uzH cap
  have intPart : (n₀ : ℤ) + n₁ + n₃ + nR + nE = 2097152 := by exact_mod_cast part
  have weight : (wt : ℤ) = c.affineWeight n₀ n₁ n₃ nE nF :=
    weight_eq A6430 c.b c.r c.t c.f n₀ n₁ n₃ nE nF nR hApos hb1 part
  have sr0 := pass.1
  have cr0 := pass.2.1
  rw [← weight] at sr0 cr0
  have sr : 1048575 * (c.J + c.s) + c.s * tau ≤ wt := by
    zify; linarith only [sr0]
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
    have hh : h + 42 ≤ h + 42 := le_rfl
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
  have hseedEq (i : I) : (Fintype.card (Seeds (c.primary f i marks) c.s q T) : ℤ) -
      Fintype.card (Seeds (c.primary f i marks - f.k i) (c.s - 1) q (T - H)) =
      c.primaryCost q T H (c.primary f i marks) (f.k i) := by
    have hm : c.primary f i marks ≤ 12000 := by unfold Cfg.primary; split_ifs <;> omega
    have hsub := Nat.sub_le (c.primary f i marks) (f.k i)
    have hp1 : q * (c.s + 2 * c.primary f i marks) ≤ T + 1 := by
      have h1 : q * (c.s + 2 * c.primary f i marks) ≤ q * (c.s + 24000) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * (c.s + 24000) ≤ q * c.aux1 := Nat.mul_le_mul_left q hs24k
      dsimp only [T, Cfg.auxSeed]; rw [Nat.mul_comm c.aux1 q]; omega
    have hp2 : q * (c.s - 1 + 2 * (c.primary f i marks - f.k i)) ≤ T - H + 1 := by
      have h1 : q * (c.s - 1 + 2 * (c.primary f i marks - f.k i)) + 42 * q ≤ q * (c.s + 24000) + 42 * q := by
        have := Nat.mul_le_mul_left q (show c.s - 1 + 2 * (c.primary f i marks - f.k i) ≤ c.s + 24000 by omega)
        omega
      have h2 : q * (c.s + 24000) + 42 * q ≤ c.aux1 * q := by
        have h3 : (c.s + 24000 + 42) * q ≤ c.aux1 * q := by
          have : c.s + 24000 + 42 ≤ c.aux1 := by omega
          exact Nat.mul_le_mul_right q this
        have h4 : q * (c.s + 24000) + 42 * q = (c.s + 24000 + 42) * q := by ring
        omega
      dsimp only [T, Cfg.auxSeed]; omega
    have a := udb (c.primary f i marks) c.s q T hp1
    have b := udb (c.primary f i marks - f.k i) (c.s - 1) q (T - H) hp2
    unfold Cfg.primaryCost; zify [hT] at a b; omega
  have p := uzF c (marks := marks) f T H cap
  have hpSum : ((∑ i, Fintype.card (Seeds (c.primary f i marks) c.s q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (Seeds (c.primary f i marks - f.k i) (c.s - 1) q (T - H)) : ℕ) : ℤ) =
      ∑ i, c.primaryCost q T H (c.primary f i marks) (f.k i) := by
    simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, hseedEq]
  rw [← hpSum] at p
  have ex := tail_debt c hJs4 (ukc f).card (uiB f).card (uh6 f).card T H hT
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
  have positive := uzJ c q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
  -- Link primaryCost to pcVal using P.hrk*!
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
      (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) ≤
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := by
    obtain ⟨u10, u142, u20, u284⟩ := huzhAll
    rcases hq with rfl | rfl
    · dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 1 (c.aux1 * 1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 u142
    · dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 2 (c.aux1 * 2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 u284
  have deepBound := mul_le_mul_of_nonneg_left huzh (Int.natCast_nonneg (uiB f).card)
  have huf7_ge : c.uzaV ≤ c.uf7V := by
    have h1 := sum_uf7 c; have h2 := sum_uza c
    rw [← h1, ← h2]
    apply Finset.sum_le_sum; intro i _
    have hs0 : (0 : ℤ) ≤ (c.s : ℤ) + 2 * i + 1 := by positivity
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    nlinarith only [hs0, hi0]
  have hn := mul_nonneg (Int.natCast_nonneg (uh6 f).card) (mul_nonneg (sub_nonneg.mpr huf7_ge) (Int.natCast_nonneg H))
  unfold Cfg.NativeSurplus Cfg.SurplusAt
  rw [← Int.ofNat_lt, ← sub_pos]
  simp only [Nat.cast_add, Nat.cast_mul, uf2 _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
  rw [rr]
  unfold Cfg.rawMargin Cfg.affineDebtVal at positive
  have hRegEq : (2097152 : ℤ) - n₀ - n₁ - n₃ - nE = nR := by omega
  have htEq : t + 5242874 = (f.WF : ℤ) := by dsimp only [t]; ring
  rw [← weight, hRegEq, htEq] at positive
  have hFsplit : (nF : ℤ) = (uiB f).card + (uno f).card := by
    dsimp only [nF]; rw [uASu, Nat.cast_add]
  have hSsplit : ((uno f).card : ℤ) = (ukc f).card + (uh6 f).card := by
    rw [uAX7, Nat.cast_add]
  rw [hFsplit] at positive
  have hpos_rw : ((uiB f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      ((uno f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) -
      ((uh6 f).card : ℤ) * (2 * c.ufrV * ((T : ℤ) + 1)) =
      ((uiB f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      ((ukc f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      ((uh6 f).card : ℤ) * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) +
      ((uh6 f).card : ℤ) * ((c.uf7V - c.uzaV) * H) := by
    rw [hSsplit]; ring
  have hpos_f1 : (((uiB f).card : ℤ) + (uno f).card) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) =
      ((uiB f).card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      ((uno f).card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) := add_mul ..
  have hpos_f2 : (((uiB f).card : ℤ) + (uno f).card) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) =
      ((uiB f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
      ((uno f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := add_mul ..
  have hdb_l : ((uiB f).card : ℤ) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
        (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H)) =
      ((uiB f).card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H) +
      ((uiB f).card : ℤ) * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) := mul_add ..
  have hdb_r : ((uiB f).card : ℤ) *
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
        (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H)) =
      ((uiB f).card : ℤ) * (Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      ((uiB f).card : ℤ) * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := mul_add ..
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, n₄, nE, wt, Cfg.auxSeed, wY] at src cof p ex positive deepBound hn hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  push_cast at src cof p ex positive deepBound hn hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  linarith only [src, cof, p, ex, positive, deepBound, hn, hpos_rw, hpos_f1, hpos_f2, hdb_l, hdb_r]

theorem uzB_credit {c : Cfg} (P : Cert c) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5667430)
    (height : mixed q f.F ≤ 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (ev : exceptionalCount f + 3 * (three f).card ≤ 282504)
    (_smallOnes : count f.k 1 ≤ 262535)
    (S : Finset K) (P_ : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P_ z) (Az z)))
    (credit : ∀ z ∈ S, (c.s : ℤ) * G_val f.WF f.k (Az z) +
      2 * (c.f : ℤ) * (((uhD f).card : ℤ) - (Az z ∩ uhD f).card) ≤ c.pGap + 1)
    (surplus : c.NativeSurplus f den marks) :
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
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := uy5 c f den red
    c.s c.J (c.auxSeed q) H hs1 hT hJs4 le_rfl wf surplus
  have comb : (uhD f).card ≤ 45000 := by rw [u2x]; exact min_le_left _ _
  have qw' : ubm Q' wY ≤ c.pWt := by
    have raw' := weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right wfHi 1048574)) _)
    have hpos : 1 ≤ 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hpos2 : 1 ≤ 2 * (c.b * A6430 + c.t * 94168 + c.f * 45000) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have h3 : (three f).card ≤ 94168 := by omega
    have hmt : c.t * (three f).card ≤ c.t * 94168 := Nat.mul_le_mul_left c.t h3
    have hmf : c.f * (uhD f).card ≤ c.f * 45000 := Nat.mul_le_mul_left c.f comb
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
    exact root' z he (P_ z) (Az z) pd onF fit (uxb c hb1 (regular f) (uhD f) (three f) (Az z) (uhD f) hup (fun _ _ => Iff.rfl) (many z hz))
  have deficit' (z : K) (hz : z ∈ S) :
      (ubm Q' wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (ubx.A : ℤ)) ≤ c.pGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) := uld.uz9 d cap
    have forced : three f ⊆ Az z := by
      intro i hi; rw [← d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have hord := order_sum c (marks := marks) forced cap (fun i => lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order'
    have hsp : 1 ≤ 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card) := by
      have : 1 ≤ c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hraw : ubm Q' wY + 2 * c.r * (regular f).card ≤ c.W f marks + c.s * (f.WF - 1048574) := weight'
    unfold Cfg.W Cfg.sourceWeight at hraw
    have hwf1 : 1048574 ≤ f.WF := wf
    zify [hsp, hwf1] at hraw
    have hcr := credit z hz
    have hraw_ex : ((2 * ((c.b : ℤ) * 1476820 + ((c.r : ℤ) * (regular f).card + (c.t : ℤ) * (three f).card) + (c.f : ℤ) * (uhD f).card) - 1) : ℤ) =
        2 * (c.b : ℤ) * 1476820 + 2 * (c.r : ℤ) * (regular f).card + 2 * (c.t : ℤ) * (three f).card + 2 * (c.f : ℤ) * (uhD f).card - 1 := by ring
    have h2b : 2 * (c.b : ℤ) * (Az z).card - 2 * (c.b : ℤ) * 1476820 = 2 * (c.b : ℤ) * ((Az z).card - (A6430 : ℤ)) := by
      have : (A6430 : ℤ) = 1476820 := rfl; rw [this]; ring
    have h2f : 2 * (c.f : ℤ) * (uhD f).card - 2 * (c.f : ℤ) * (Az z ∩ uhD f).card =
        2 * (c.f : ℤ) * (((uhD f).card : ℤ) - (Az z ∩ uhD f).card) := by ring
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

theorem uzB_gap {c : Cfg} (P : Cert c) (gb : ℤ) (hgb : (c.s : ℤ) * (gb - 1) + 2 * (c.f : ℤ) * 45000 ≤ c.pGap + 1)
    {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5667430)
    (height : mixed q f.F ≤ 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (ev : exceptionalCount f + 3 * (three f).card ≤ 282504)
    (smallOnes : count f.k 1 ≤ 262535)
    (S : Finset K) (P_ : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P_ z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < gb)
    (surplus : c.NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P_ Az
     (5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have comb : (uhD f).card ≤ 45000 := by rw [u2x]; exact min_le_left _ _
  refine uzB_credit P hq f wfLo wfHi height den red cap ev smallOnes S P_ Az native ?_ surplus
  intro z hz
  have hg : G_val f.WF f.k (Az z) ≤ gb - 1 := by have := gap z hz; omega
  have hf1 : ((uhD f).card : ℤ) - (Az z ∩ uhD f).card ≤ 45000 := by
    have : (uhD f).card ≤ 45000 := comb; omega
  have hs0 : (0 : ℤ) ≤ c.s := Int.natCast_nonneg c.s
  have hf0 : (0 : ℤ) ≤ 2 * (c.f : ℤ) := by positivity
  nlinarith only [hg, hf1, hs0, hf0, hgb]

end ProximityPrize.SubmissionBinaryLower.ufn.BP76Core

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfLow76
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
private theorem ufcStep0:
  affineMoments 1048575 3316 6519 3317 = ![5502903,12165084232,0,12755997116027284,31727353826838862129,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3316 6519 6519 = ![16122336,64386146810,0,67513680204388178,310512243686234967191,0,0,0]:=by
 apply udB 1048575 3316 6519 3317 1601 0 3316 0 3317 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3316 6519 6520 = ![16125652,64407763814,0,67536347248861208,310660010149154649761,0,0,0]:=by
 rw[show (6520:ℕ)=6519+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 3316 6519 9836 = ![21623580,106328547940,6079791494,111493421309694940,649347088590649748400,52130912638919999731,49715974306656,10081813557270]:=by
 apply udB 1048575 3316 6519 6520 1658 1 3316 2 3314 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3316 6519 9836 = ![21623580,106328547940,6079791494,111493421309694940,649347088590649748400,52130912638919999731,49715974306656,10081813557270]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 3315 6515 3316 = ![5499586,12154085060,0,12744463664746970,31689108902393340905,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3315 6515 6516 = ![16109186,64305574660,0,67429194289306970,309985205810151588905,0,0,0]:=by
 apply udB 1048575 3315 6515 3316 1600 0 3315 0 3316 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3315 6515 9830 = ![21603798,106177265406,6074293566,111334790270201400,648085272434732417670,52055108809053617315,49643682054700,10069659472210]:=by
 apply udB 1048575 3315 6515 6516 1657 1 3314 2 3314 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3315 6515 9831 = ![21603798,106177265406,6074293566,111334790270201400,648085272434732417670,52055108809053617315,49643682054700,10069659472210]:=by
 rw[show (9831:ℕ)=9830+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3315 6515 9831 = ![21603798,106177265406,6074293566,111334790270201400,648085272434732417670,52055108809053617315,49643682054700,10069659472210]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨2015,3316,1405,437,253,6519,19783,21372783927,122249999,1234372983,1234512255,5939900000000000000,
  ⟨true,468,11211855906,122,249,427996,4811100724,16020859478,0,0⟩,⟨true,468,11211855906,122,249,427996,4811100724,29637257935,0,0⟩,
  21623580,106328547940,6079791494,111493421309694940,649347088590649748400,52130912638919999731,49715974306656,10081813557270,
  21603798,106177265406,6074293566,111334790270201400,648085272434732417670,52055108809053617315,49643682054700,10069659472210,
  6182000,108238946380,
  8081336120,22209488071485,8090041635,22238081760960,8098752480,22266700386840,8100783600,22276162697880,26030699201,93309574299383,26070911440,93497362926605,12432500652,37356502201293,12396103300,37219396159050,10479158676,30355998634899,10456408281,30272920135425,10466494164,30308234790393⟩
private theorem cert : BP76Core.Cert cfg :=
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
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10312735125 3316 10307492250 3315 11844581719 (-2810) (-1936) 506 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-6970722557144880416138) 26667038317708836 40905594415513638 19400788268250888 (-22594075561289676) (-2090859512928532) 921774446697522 4458342906054752 (-6786451870393026) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-6972599269528989021264) 26667037518368310 40906192196580932 19401386693920712 (-22593097160563338) (-2090260443050598) 921276874443772 4458342906054752 (-6786676619254968) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-6973382321890996329158) 26666812769506368 40906763816155092 19401958313494872 (-22592703332984842) (-2089688823476438) 921173942235756 4458342906054752 (-6786226918107748) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-13941445108642663940774) 53334076613813874 81811188797888458 38801576520784648 (-45188151104275174) (-4181719024163162) 1843548892648188 8916685808497676 (-13572903735288124) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-13945198533410881151026) 53334075015132822 81812384360023046 38802773372124296 (-45186194302822498) (-4180520884407294) 1842553748140688 8916685808497676 (-13573353233012008) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-13946764638134895766814) 53333625517408938 81813527599171366 38803916611272616 (-45185406647665506) (-4179377645258974) 1842347883724656 8916685808497676 (-13572453830717568) = true := by decide +kernel
theorem paidLow76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤424556)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤527181) (ev47:E+3*n₃≤282504) (htau_le:tau≤t)
  (hf:0≤ f) (hr:0≤ r₄) (hr_le:r₄≤ f) (hfhi:f≤45000)
  (mid47:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau≤284084999999)
  (hG:t+4*n₀+2*n₁-2*n₃≤266160)
  (hineq:3997610*262144+10000000+1003588*tau≤4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by omega)
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by omega)
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<30001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 30001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfLow76


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfMid76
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
private theorem ufcStep0:
  affineMoments 1048575 2862 5292 2863 = ![4099816,7822448928,0,8202420473453136,17608546151385519708,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2862 5292 5293 = ![11055691,36185029848,0,37942703809523676,142463628736588436643,0,0,0]:=by
 apply udB 1048575 2862 5292 2863 1215 0 2862 0 2863 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2862 5292 8155 = ![15151213,61767708975,3909176703,64768053760861248,311982412401064393632,27559031721997525965,26282373804981,5595010692705]:=by
 apply udB 1048575 2862 5292 5293 1431 1 2861 2 2861 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2862 5292 8155 = ![15151213,61767708975,3909176703,64768053760861248,311982412401064393632,27559031721997525965,26282373804981,5595010692705]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2861 5288 2862 = ![4096953,7814255022,0,8193828552566139,17583956073806934294,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2861 5288 5288 = ![11038952,36099430554,0,37852946557238666,142000167347775585459,0,0,0]:=by
 apply udB 1048575 2861 5288 2862 1213 0 2861 0 2862 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2861 5288 5289 = ![11041813,36114559522,0,37868810410768036,142084055405238894019,0,0,0]:=by
 rw[show (5289:ℕ)=5288+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2861 5288 8149 = ![15134473,61661623922,3905078320,64656815657931196,311250735228919715444,27511708076682031345,26237242405660,5587188249500]:=by
 apply udB 1048575 2861 5288 5289 1430 1 2861 2 2859 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2861 5288 8150 = ![15134474,61661632071,3905081181,64656824202766010,311250804860778614730,27511732523454434199,26237265719949,5587196434821]:=by
 rw[show (8150:ℕ)=8149+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2861 5288 8150 = ![15134474,61661632071,3905081181,64656824202766010,311250804860778614730,27511732523454434199,26237265719949,5587196434821]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1628,2862,1365,428,183,5292,16740,18124769599,159569999,946675946,946796150,5939900000000000000,
  ⟨true,611,11261909847,103,192,428053,6273177357,17532990052,0,0⟩,⟨true,611,11261909847,103,192,428053,6273177357,31930474571,0,0⟩,
  15151213,61767708975,3909176703,64768053760861248,311982412401064393632,27559031721997525965,26282373804981,5595010692705,
  15134474,61661632071,3905081181,64656824202766010,311250804860778614730,27511732523454434199,26237265719949,5587196434821,
  4822545,71788905370,
  4502203487,10390053902216,4508182712,10406437208123,4514166426,10422837890949,4515492432,10428071194629,17265376767,53846759155606,17295929907,53971018559494,7502586608,19190361530538,7476496326,19106926420374,5687441878,13734549464673,5672161710,13688368530975,5678979075,13708111448970⟩
private theorem cert : BP76Core.Cert cfg :=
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
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8550080550 2862 8544837675 2861 10533750879 (-2730) (-1874) 366 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3723676604076552970401) 14327380768992437 21207295444695910 9878052070844386 (-12115566842040922) (-1442692081153700) 451405056911956 2110083885306180 (-3877106585130207) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3724994541685178591141) 14327380209016899 21207731658202864 9878488727146176 (-12114870501886040) (-1442254982389260) 451156470399304 2110083885306180 (-3877251073133904) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3725598228305938793600) 14327235721013202 21208145346880084 9878902415823396 (-12114586526581604) (-1441841293712040) 451101008840380 2110083885306180 (-3876961945592196) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7447353204219751831446) 28654761522850400 42414590866989932 19756104131254312 (-24231133671283764) (-2885384160783410) 902810113347014 4220167768383420 (-7754213166164892) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7449989079437003072926) 28654760402899324 42415463294003840 19756977443857892 (-24229740990974000) (-2884509963254530) 902312940321710 4220167768383420 (-7754502142172286) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7451196452678523477844) 28654471426891930 42416290671358280 19757804821212332 (-24229173040365128) (-2883682585900090) 902202017203862 4220167768383420 (-7753923887088870) = true := by decide +kernel
theorem paidMid76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤n₀) (hn1:0≤n₁) (hn3:0≤n₃) (hE:0≤E) (hf:0≤f) (hr:0≤r₄)
  (hr_le:r₄≤f) (hfhi:f≤45000) (hMark:f≤n₁+E)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau≤284084999999)
  (hG:t+4*n₀+2*n₁-2*n₃≤286160)
  (hGeo:2097176+E+16*n₃≤8*t+12*n₀+7*n₁)
  (hInvoice:3999926*262144+10000000+1003588*tau≤4000146*t+
    6251389*n₀+3014636*n₁-3936928*n₃+56791*f+224671*r₄-383376*E):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGeo,hInvoice,hn0,hn1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGeo,hInvoice,hn0,hn1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hInvoice,hn0,hn1,hn3,hE,hf,hr]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<50001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 50001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfMid76


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1076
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
private theorem ufcStep0:
  affineMoments 1048575 2880 5672 2881 = ![4151521,7970920320,0,8358103789083840,18055593710368365360,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2880 5672 5673 = ![12193877,42364056452,0,44421874929713340,177760443928960135320,0,0,0]:=by
 apply udB 1048575 2880 5672 2881 1396 0 2880 0 2881 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2880 5672 8553 = ![16341077,69870361412,3983386560,73264290690520860,371061630818056422120,29707004693796033360,28330842617280,5737074048960]:=by
 apply udB 1048575 2880 5672 5673 1440 1 2879 2 2879 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2880 5672 8553 = ![16341077,69870361412,3983386560,73264290690520860,371061630818056422120,29707004693796033360,28330842617280,5737074048960]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2879 5668 2880 = ![4148640,7962623040,0,8349403472856480,18030536799633568560,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2879 5668 5668 = ![12176686,42270478318,0,44323751266619776,177219640132695834178,0,0,0]:=by
 apply udB 1048575 2879 5668 2880 1394 0 2879 0 2880 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2879 5668 5669 = ![12179565,42286796490,0,44340862089681795,177316624277811357870,0,0,0]:=by
 rw[show (5669:ℕ)=5668+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2879 5668 8547 = ![16323885,69756038731,3979236481,73144414818206850,370232434968465621976,29657273825374252366,28283415508707,5729103134399]:=by
 apply udB 1048575 2879 5668 5669 1439 1 2879 2 2877 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2879 5668 8548 = ![16323886,69756047278,3979239360,73144423780374496,370232511568112492338,29657299627454905200,28283440115520,5729111423040]:=by
 rw[show (8548:ℕ)=8547+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2879 5668 8548 = ![16323886,69756047278,3979239360,73144423780374496,370232511568112492338,29657299627454905200,28283440115520,5729111423040]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1750,2880,1131,850,140,5672,17192,18643860879,179639999,841213311,841334271,5939900000000000000,
  ⟨true,687,10946748642,109,173,428072,7059494667,18004146157,0,0⟩,⟨true,687,10946748642,109,173,428072,7059494667,32479629116,0,0⟩,
  16341077,69870361412,3983386560,73264290690520860,371061630818056422120,29707004693796033360,28330842617280,5737074048960,
  16323886,69756047278,3979239360,73144423780374496,370232511568112492338,29657299627454905200,28283440115520,5729111423040,
  4434651,67307482372,
  5292612754,12631262619877,5299178500,12649990478125,5305748875,12668737144000,5307281000,12674936121750,15916954560,48681507339600,15945992161,48796977834000,12670858200,36617347090350,12634893236,36484773419801,6273543780,15491490033915,6257304944,15441133934792,6264528480,15462603311400⟩
private theorem cert : BP76Core.Cert cfg :=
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
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8967413400 2880 8962170525 2879 9912627823 (-2262) (-562) 280 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3590078062339178609310) 13731800369103724 21025418484778198 9971282214149698 (-12320976032575750) (-1075066141297850) 379405025481020 1422659953254400 (-3488652341221440) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3591252691638271622100) 13731799765119942 21025782615505124 9971646831084374 (-12320127486102138) (-1074701038497970) 379217439209140 1422659953254400 (-3488799573077760) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3591706579162022521140) 13731652533263622 21026129711261924 9971993926841174 (-12320041249225338) (-1074353942741170) 379174474217140 1422659953254400 (-3488504955918720) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7180156120410692706510) 27463600721883562 42050836944562184 19942564416445934 (-24641952050504734) (-2150132281317670) 758810050510960 2845319904817600 (-6977304678295680) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7182505379008878732090) 27463599513915998 42051565206016036 19943293650315286 (-24640254957557510) (-2149402075717910) 758434877967200 2845319904817600 (-6977599142008320) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7183413154056380530170) 27463305050203358 42052259397529636 19943987841828886 (-24640082483803910) (-2148707884204310) 758348947983200 2845319904817600 (-6977009907690240) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hSites:2*E≤t+tau)
  (hG:t+4*n₀+2*n₁≤2*n₃+294160)
  (hThi:tau≤0+75000)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6251389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hSites,hn0,hn1,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hSites,hn0,hn1,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hThi,hn3,hE,hf,hr,hInvoice,hTilt]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<58001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 58001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1176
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
private theorem ufcStep0:
  affineMoments 1048575 2968 6018 2969 = ![4408965,8723872080,0,9147629804349960,20364910851934098450,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2968 6018 6019 = ![13462890,49407684830,0,51807645324919610,219417303793732133250,0,0,0]:=by
 apply udB 1048575 2968 6018 2969 1525 0 2968 0 2969 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2968 6018 8987 = ![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=by
 apply udB 1048575 2968 6018 6019 1484 1 2967 2 2967 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2968 6018 8987 = ![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2967 6014 2968 = ![4405996,8715060088,0,9138389774244556,20337486442581259378,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2967 6014 6014 = ![13445001,49304712802,0,51699671461722559,218787147674745288004,0,0,0]:=by
 apply udB 1048575 2967 6014 2968 1523 0 2967 0 2968 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2967 6014 6015 = ![13447968,49322556340,0,51718381745180848,218899671319463438050,0,0,0]:=by
 rw[show (6015:ℕ)=6014+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2967 6014 8981 = ![17849512,80148768261,4355326305,84041968203989391,447535079316026264418,34241359033288248766,32655145053461,6462212655191]:=by
 apply udB 1048575 2967 6014 6015 1483 1 2967 2 2965 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2967 6014 8982 = ![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=by
 rw[show (8982:ℕ)=8981+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2967 6014 8982 = ![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1862,2968,1106,647,80,6018,17890,19337495679,179343999,842589814,842714470,5939900000000000000,
  ⟨true,686,10761635787,115,174,428071,7047912789,17807451424,0,0⟩,⟨true,686,10761635787,115,174,428071,7047912789,32092031913,0,0⟩,
  17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336,
  17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280,
  4596536,72457242515,
  6209282330,15482235695985,6216536508,15503922502173,6223795515,15525629952336,6225529968,15532929686862,17408108003,54859203737508,17438932168,54985497266210,11981164975,34456914168755,11946253613,34329546610863,6822137248,17338178817842,6804958370,17283366379965,6812602028,17306741353833⟩
private theorem cert : BP76Core.Cert cfg :=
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
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9422494950 2968 9417252075 2967 10138577903 (-2212) (-918) 160 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3943052694128992729874) 15039737618485288 23425650067799674 11192962824862660 (-12978687085453716) (-1031586726977324) 265959241918160 821828401958400 (-3711166085158280) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3944288592203253825974) 15039736958053307 23426026377776566 11193339672006070 (-12977879638392662) (-1031209343024742) 265852886856720 821828401958400 (-3711327232341344) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3944743325356571801450) 15039575810870243 23426386860656694 11193700154886198 (-12977730034738070) (-1030848860144614) 265826812145680 821828401958400 (-3711004775008272) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7886105383578382823610) 30079475219121063 46851300107797320 22385925636441306 (-25957374155504008) (-2063173452730306) 531918483520640 1643656802941440 (-7422332165912048) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7888577179726905015810) 30079473898257101 46852052727751104 22386679330728126 (-25955759261381900) (-2062418684825142) 531705773397760 1643656802941440 (-7422654460278176) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7889486646033540966762) 30079151603890973 46852773693511360 22387400296488382 (-25955460054072716) (-2061697719064886) 531653623975680 1643656802941440 (-7422009545612032) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hfhi:f≤0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hMark:f≤n₁+E)
  (hG:t+4*n₀+2*n₁≤2*n₃+294160)
  (hTlo:0+75000≤tau)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344≤4000146*t+6251389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344≤4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hMark,hn0,hn1,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hMark,hn0,hn1,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hG,hTlo,hn0,hn3,hE,hInvoice,hTilt]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<58001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 58001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1176

