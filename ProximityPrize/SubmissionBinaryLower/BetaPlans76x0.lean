import ProximityPrize.SubmissionBinaryLower.BPFix77c
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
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
noncomputable def Cfg.primary (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) : ℕ :=
  c.b + (if i ∈ regular f then c.r else 0) + (if i ∈ three f then c.t else 0) + (if i ∈ uhD f then c.f else 0)
noncomputable def Cfg.missed (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (_marks : Bool := true) : ℕ :=
  (if i ∈ regular f then c.r else 0) + (if i ∈ uhD f then c.f else 0)
noncomputable def Cfg.W (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (_marks : Bool := true) : ℕ :=
  c.sourceWeight (regular f).card (three f).card (uhD f).card
abbrev Site46 (n₁ n₂ n₄ : ℕ) := Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄ : ℕ} : Site46 n₁ n₂ n₄ -> ℕ := Sum.elim (fun _ => 3) (fun _ => 1)
def Cfg.SurplusAt (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (Seeds (c.primary f i marks) s q T)) +
   (regular f).card * Fintype.card (ubo.TightTests (c.b + c.r) s c.r J q (T + s * H)) +
   Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f)) +
   Fintype.card (GradedSlots wY (c.W f marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (c.W f marks) s q T J d.natDegree (seedDegree d)) +
   (∑ i, Fintype.card (Seeds (c.primary f i marks - f.k i) (s - 1) q (T - H))) +
   Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J + s) T H (fun _ => c.f) ui7)
def Cfg.NativeSurplus (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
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
  (1048575 * ((c.J : ℤ) + c.s) + c.s * tau <= c.affineWeight n₀ n₁ n₃ E f) /\
  (1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau <= c.affineWeight n₀ n₁ n₃ E f - (t + 5242874)) /\
  0 < c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau /\
  0 < c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau /\
  0 < c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau
def Cfg.AffinePassFor (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (_marks : Bool := true) : Prop :=
  c.AffinePass q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
   (exceptionalCount f) (uhD f).card (uh6 f).card tau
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
    (h : l1 + s1 * tau <= w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f) :
    1048575 * ((c.J : ℤ) + c.s) + c.s * tau <= c.affineWeight n₀ n₁ n₃ E f := by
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
    (h : l2 + s2 * tau <= w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f - (t + 5242874)) :
    1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau <= c.affineWeight n₀ n₁ n₃ E f - (t + 5242874) := by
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
  decide (1 <= c.b /\ 2 <= c.s /\ 5 <= c.J /\ 5 <= c.J + c.s /\
    c.b + c.r + c.t + c.f <= 12000 /\
    30000 <= c.aux1 /\ c.aux1 + c.s * 42 <= c.pSeed1 /\
    c.J + 43 * c.s <= c.aux1 /\ c.s + 24000 <= c.aux1 /\ c.J + 4 * c.s <= c.pDeg /\
    2 * (c.b + c.r) <= c.J + c.s /\ c.r <= c.b + c.r /\
    2 * (c.J + 4 * c.s) <= c.aux1 + 1 /\
    c.ttA = c.r * (c.J + c.s - 2 * (c.b + c.r) + 1) + c.r * (c.r - 1) /\
    2 * (c.b * A6430 + c.t * 96471 + c.f * 45000) - 1 + c.s * (5671510 - 1048574) <= c.pWt /\
    2097152 * 42 + c.pBud1 <= 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000 /\
    (c.pBud1 <= 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000) /\
    (2 : ℕ) * (2097152 * 42 + c.pBud1) <= 2 * 5940000000000000000 - 2 * 500000000 - 160000000000000 - 8000000000000 /\
    (let checkUzh (q H : ℕ) : Prop :=
       let T : ℤ := c.aux1 * q
       Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
         (c.ufrV * (T + 1) + c.uzaV * H) <=
       Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
         (3 * c.ufrV * (T + 1) + c.uf7V * H)
     checkUzh 1 0 /\ checkUzh 1 42 /\ checkUzh 2 0 /\ checkUzh 2 84) /\
    (2 <= c.b /\ 3 <= c.b + c.t /\ 2 <= c.b + c.f /\ 2 <= c.b + c.r))
structure Cert (c : Cfg) where
  hufc : affineMoments 1048575 c.s c.J (c.s + c.J + 1) = ![c.mS0, c.mS1, c.mS2, c.mS3, c.mS4, c.mS5, c.mS6, c.mS7]
  hufa : affineMoments 1048575 (c.s - 1) (c.J - 4) (c.s - 1 + (c.J - 4) + 1) = ![c.mC0, c.mC1, c.mC2, c.mC3, c.mC4, c.mC5, c.mC6, c.mC7]
  hallow1 : uhe.allowance c.b c.pDeg c.pWt c.pGap 1 (c.priceSeed 1) (c.priceBudget 1) c.q1 = true
  hallow2 : uhe.allowance c.b c.pDeg c.pWt c.pGap 2 (c.priceSeed 2) (c.priceBudget 2) c.q2 = true
  husd : ubo.usd (c.b + c.r) c.s c.r c.J = 6 * c.ttB
  hok : c.checksOk = true
  hrkB2 : rankKerD (c.b - 2) (c.s - 1) = c.rkB2 /\ localMoment (c.b - 2) (c.s - 1) = c.lmB2
  hrkB1 : rankKerD (c.b - 1) (c.s - 1) = c.rkB1 /\ localMoment (c.b - 1) (c.s - 1) = c.lmB1
  hrkB0c : rankKerD c.b (c.s - 1) = c.rkB0c /\ localMoment c.b (c.s - 1) = c.lmB0c
  hrkB0s : rankKerD c.b c.s = c.rkB0s /\ localMoment c.b c.s = c.lmB0s
  hrkR2 : rankKerD (c.b + c.r - 2) (c.s - 1) = c.rkR2 /\ localMoment (c.b + c.r - 2) (c.s - 1) = c.lmR2
  hrkR0s : rankKerD (c.b + c.r) c.s = c.rkR0s /\ localMoment (c.b + c.r) c.s = c.lmR0s
  hrkT0s : rankKerD (c.b + c.t) c.s = c.rkT0s /\ localMoment (c.b + c.t) c.s = c.lmT0s
  hrkT3c : rankKerD (c.b + c.t - 3) (c.s - 1) = c.rkT3c /\ localMoment (c.b + c.t - 3) (c.s - 1) = c.lmT3c
  hrkF0s : rankKerD (c.b + c.f) c.s = c.rkF0s /\ localMoment (c.b + c.f) c.s = c.lmF0s
  hrkF2c : rankKerD (c.b + c.f - 2) (c.s - 1) = c.rkF2c /\ localMoment (c.b + c.f - 2) (c.s - 1) = c.lmF2c
  hrkF1c : rankKerD (c.b + c.f - 1) (c.s - 1) = c.rkF1c /\ localMoment (c.b + c.f - 1) (c.s - 1) = c.lmF1c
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
private theorem tail_single (c : Cfg) (k n T H : ℕ) (B : ℤ) (ht : H <= T) (hk : k <= c.J + c.s)
    (hsum : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (k * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) = B) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f) (fun _ => k)) <= (n : ℤ) * B := by
  have single : (∑ i : Fin c.f, (((ugH c.s (c.J + c.s) T H i.val).card : ℤ) - (ugN c.s (c.J + c.s) T H k i.val).card)) <= B := by
    rw [<- hsum, <- Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold ugH ugN; rw [card_box, card_box]
    have h1 : H <= T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : k <= c.J + c.s + 5 * i.val := hk.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 <= ((c.s : ℤ) + 3 * (i : ℕ) + 1) * ((k : ℤ) * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.f, ((ugH c.s (c.J + c.s) T H i.val).card : ℤ)) := by
    simp only [ud2, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f) (fun _ => k)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.f, ((ugN c.s (c.J + c.s) T H k i.val).card : ℤ)) := by
    simp only [ud7, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, <- mul_sub, <- Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (c : Cfg) (hJs : 4 <= c.J + c.s) (n₁ n₂ n₄ T H : ℕ) (ht : H <= T) :
    (Fintype.card (ud2 (Site46 n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (Site46 n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f) ui7) <=
     n₁ * (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) +
     n₂ * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) +
     n₄ * (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) := by
  have hs3 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (3 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, sum_ufr, sum_uf7]; unfold Cfg.ufrV; ring
  have hs1 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      c.ufrV * ((T : ℤ) + 1) + c.uzaV * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (1 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, sum_ufr, sum_uza]; unfold Cfg.ufrV; ring
  have a := tail_single c 3 n₁ T H _ ht (by omega) hs3
  have b := tail_single c 1 n₂ T H _ ht (by omega) hs1
  have d := tail_single c 1 n₄ T H _ ht (by omega) hs1
  conv_lhs => rhs; rw [Fintype.card_sigma]
  conv_lhs => lhs; rw [Fintype.card_sigma]
  rw [Fintype.card_sigma, Fintype.card_sigma] at a b d
  simp only [Site46, Fintype.sum_sum_type, ui7, Sum.elim_inl, Sum.elim_inr, Nat.cast_add] at a b d ⊢
  rw [add_sub_add_comm, add_sub_add_comm, <- add_assoc]
  exact add_le_add (add_le_add a b) d
private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card -> J, (∀ r, reg r ∈ S) /\ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
private theorem hApos : 0 < A6430 := by decide +kernel
private theorem uxb (c : Cfg) (hb : 1 <= c.b) {J : Type} [Fintype J] [DecidableEq J]
    (R F B A M : Finset J) (all : B ⊆ A) (full : ∀ i, i ∉ A -> (i ∈ F ↔ i ∈ M)) (many : A6430 <= A.card) :
    c.sourceWeight R.card B.card F.card <
     ∑ i, if i ∈ A then 2 * (c.b + (if i ∈ R then c.r else 0) + (if i ∈ B then c.t else 0) + (if i ∈ F then c.f else 0))
      else 2 * ((if i ∈ R then c.r else 0) + (if i ∈ M then c.f else 0)) := by
  have h (i : J) :
      (if i ∈ A then 2 * (c.b + (if i ∈ R then c.r else 0) + (if i ∈ B then c.t else 0) + (if i ∈ F then c.f else 0))
       else 2 * ((if i ∈ R then c.r else 0) + (if i ∈ M then c.f else 0))) =
      ((if i ∈ A then 2 * c.b else 0) + (if i ∈ R then 2 * c.r else 0) +
       (if i ∈ B then 2 * c.t else 0) + (if i ∈ F then 2 * c.f else 0)) := by
    by_cases hi : i ∈ A
    . simp only [ite_eq_left hi]; split_ifs <;> omega
    . have nb : i ∉ B := fun h => hi (all h)
      have nf := full i hi
      simp only [ite_eq_right hi, ite_eq_right nb, nf, zero_add, add_zero]
      split_ifs <;> omega
  simp only [h, Finset.sum_add_distrib, <- Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, Cfg.sourceWeight]
  have hba : c.b * A6430 <= c.b * A.card := Nat.mul_le_mul_left c.b many
  have hpos : 1 <= c.b * A6430 := Nat.mul_pos hb hApos
  have hmA : A.card * (2 * c.b) = 2 * (c.b * A.card) := by ring
  have hmR : R.card * (2 * c.r) = 2 * (c.r * R.card) := by ring
  have hmB : B.card * (2 * c.t) = 2 * (c.t * B.card) := by ring
  have hmF : F.card * (2 * c.f) = 2 * (c.f * F.card) := by ring
  omega
private theorem order_at (b s k r t f l : ℕ) (hk : k <= 3)
    (eq : resultantOrder (b + r + t + f) k s <= l + 2 * r) :
    (2 * (b : ℤ)) + 2 * t + 2 * f + s * (2 * (k : ℤ) - 1) <= l := by
  interval_cases k <;> simp [resultantOrder] at eq ⊢ <;> omega
private theorem order_sum (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i <= 3)
    (L : I -> ℕ) (low : ∀ i, resultantOrder (c.primary f i marks) (f.k i) c.s <=
     L i + (if i ∈ regular f then 2 * c.r else 0)) :
    (2 * (c.b : ℤ)) * Az.card + 2 * c.t * (three f).card +
     2 * c.f * (Az ∩ uhD f).card + c.s * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) <=
     ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * (c.b : ℤ)) + (if i ∈ three f then (2 * (c.t : ℤ)) else 0) +
       (if i ∈ uhD f then (2 * (c.f : ℤ)) else 0) + c.s * (2 * (f.k i : ℤ) - 1) <= L i := by
    have h := order_at c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ uhD f then c.f else 0) (L i) (cap i)
      (by simpa only [Cfg.primary, mul_ite, mul_zero] using low i)
    push_cast [mul_ite, mul_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have h := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [<- Finset.sum_filter, <- Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    <- Finset.mul_sum] at h
  simpa only [nsmul_eq_mul, mul_comm] using h
private theorem ueH (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 /\
     evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 /\ c.primary f i marks = c.b + c.r /\ c.missed f i marks = c.r := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i ∉ three f := fun m => (by decide : (2 : ℕ) ≠ 3) (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hs : i ∉ uhD f := by
    intro hi
    rcases Finset.mem_union.mp (u2y hi) with ht | h₁
    . exact h.2 (ukj.mp ht).2.1
    . exact (by decide : (2 : ℕ) ≠ 1) (h.1.symm.trans (uir.mp h₁).1)
  exact ⟨h.1, h.2, by simp [Cfg.primary, hit, hn, hs], by simp [Cfg.missed, hit, hs]⟩
private theorem uyf (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i ∈ uhD f) : c.missed f i marks = c.f := by
  have ex : exceptional f i := by
    rcases Finset.mem_union.mp (u2y hit) with ht | h₁
    . exact (ukj.mp ht).2.1
    . exact (uir.mp h₁).2.1
  have hr : i ∉ regular f := fun m => (Finset.mem_filter.mp m).2.2 ex
  simp [Cfg.missed, hr, hit]
private theorem uyg {u₀ u₁ : I -> K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F <= H) (i : I) (hi : i ∈ shallowOnes f) :
    ∃ L : Fibre K, L ≠ 0 /\ Bounds L 0 3 H /\
     (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 1 * L := by
  have k := (uir.mp hi).1
  obtain ⟨L, n, b, e⟩ := uABz f height i hi
  rw [k] at e
  exact ⟨L, n, b, e⟩
private theorem uy5 (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 <= s) (hH : H <= T) (room : 4 <= J + s)
    (height : mixed q f.F <= H) (wf : wY - 1 <= f.WF) (surplus : c.SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 /\ Q.natDegree <= J + 4 * s /\
     E.card <= (regular f).card * H /\ (∀ j a, ((Q.coeff j).coeff a).natDegree <= T + s * H) /\
     ubm Q wY + 2 * c.r * (regular f).card <= c.W f marks + s * (f.WF - (wY - 1)) /\
     (∀ i, resultantOrder (c.primary f i marks) (f.k i) s <= lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
      (if i ∈ regular f then 2 * c.r else 0)) /\
     ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree <= wY -> evalContact (ubu f.F z) P = 0 ->
      (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) ->
      c.W f marks < (∑ i, if i ∈ fits then 2 * c.primary f i marks else 2 * c.missed f i marks) ->
      BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e₁, mem₁, onto₁⟩ := enum (ukc f)
  obtain ⟨e₄, mem₄, onto₄⟩ := enum (uh6 f)
  obtain ⟨e₂, mem₂, onto₂⟩ := enum (uiB f)
  let e : Site46 (ukc f).card (uiB f).card (uh6 f).card -> I := Sum.elim e₁ (Sum.elim e₂ e₄)
  have tails (i : Site46 (ukc f).card (uiB f).card (uh6 f).card) :
      ∃ rr : ℕ, rr <= 5 /\ ∃ L : Fibre K, L ≠ 0 /\ Bounds L 0 (ui7 i) H /\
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
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i /\ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missed f i marks ≠ 0) :
      (∃ j, r j = i /\ c.r = c.missed f i marks) \/ (∃ j, e j = i /\ c.f = c.missed f i marks) := by
    by_cases hr : i ∈ regular f
    . obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c (marks := marks) f i hr).2.2.2.symm⟩
    by_cases hf : i ∈ uhD f
    . have hmiss := (uyf c (marks := marks) f i hf).symm
      rw [ur5] at hf
      rcases Finset.mem_union.mp hf with h₂ | h₁
      . obtain ⟨j, hj⟩ := onto₂ i h₂; exact Or.inr ⟨Sum.inr (Sum.inl j), hj, hmiss⟩
      . by_cases tt : i ∈ uh6 f
        . obtain ⟨j, hj⟩ := onto₄ i tt; exact Or.inr ⟨Sum.inr (Sum.inr j), hj, hmiss⟩
        obtain ⟨j, hj⟩ := onto₁ i (Finset.mem_sdiff.mpr ⟨h₁, tt⟩); exact Or.inr ⟨Sum.inl j, hj, hmiss⟩
    . simp [Cfg.missed, hr, hf] at non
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
private theorem uzF (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i, f.k i <= 3) :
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
    . obtain ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp deep).2
      have nr : i ∉ regular f := fun h => (Finset.mem_filter.mp h).2.2 ex
      have ns : i ∉ uno f := fun h => (by decide : (2 : ℕ) ≠ 1) (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
      simp [Cfg.primary, ur5, three, kd, nr, deep, ns, cc]
    by_cases sh : i ∈ uno f
    . obtain ⟨kd, ex, _⟩ := uir.mp (Finset.mem_inter.mp sh).2
      simp [Cfg.primary, ur5, three, regular, kd, deep, sh, cc, aa] <;> ring
    interval_cases k : f.k i <;>
      simp [Cfg.primary, ur5, regular, three, deep, sh, k, cc, aa] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, <- Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count]
  rfl
private theorem uzH {u₀ u₁ : I -> K} {q : ℕ} {f : Model u₀ u₁ q} (cap : ∀ i, f.k i <= 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
  have regs : (regular f).card <= count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card; intro i hi
    obtain ⟨hu, hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hok.1⟩
  have part := ucg.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  unfold exceptionalCount; omega
private theorem uzJ (c : Cfg) (q H h : ℕ) (hq : q = 1 \/ q = 2)
    (_lo : 5 * q <= H) (hi : H <= 42 * q) (seed : h + 5 * q <= H)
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
  have a : 0 <= 42 * (q : ℤ) - H := by omega
  have b : 0 <= (H : ℤ) - 5 * q - h := by omega
  have cc : 0 <= (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 <= 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H \/ 0 < (H : ℤ) - 5 * q - h \/ 0 < (h : ℤ) by omega) with e | e | e
  . have ap := mul_pos e p₀; have bp := mul_nonneg b p₁.le; have cp := mul_nonneg cc p₂.le; omega
  . have ap := mul_nonneg a p₀.le; have bp := mul_pos e p₁; have cp := mul_nonneg cc p₂.le; omega
  . have ap := mul_nonneg a p₀.le; have bp := mul_nonneg b p₁.le; have cp := mul_pos e p₂; omega
private theorem weight_eq (A b r t f n0 n1 n3 nE nF nR : ℕ) (hA : 0 < A) (hb : 1 <= b)
    (hp : n0 + n1 + n3 + nR + nE = 2097152) :
    ((2 * (b * A + (r * nR + t * n3) + f * nF) - 1 : ℕ) : ℤ) =
    ((2 * (b * A + r * 2097152) - 1 : ℕ) : ℤ) - 2 * (r : ℤ) * ((n0 : ℤ) + n1 + nE) +
     (2 * (t : ℤ) - 2 * r) * n3 + 2 * (f : ℤ) * nF := by
  have hba : 1 <= b * A := Nat.mul_pos hb hA
  have hpos : 1 <= 2 * (b * A + (r * nR + t * n3) + f * nF) := by omega
  have hpos2 : 1 <= 2 * (b * A + r * 2097152) := by omega
  rw [Nat.cast_sub hpos, Nat.cast_sub hpos2]
  have hR : (nR : ℤ) = 2097152 - n0 - n1 - n3 - nE := by omega
  push_cast; rw [hR]; ring
private theorem uzh_interp (c : Cfg) (q T H M : ℤ) (hM : 0 < M) (h0 : 0 <= H) (hH : H <= M)
    (hl : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.ufrV * (T + 1) + c.uzaV * 0) <=
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.ufrV * (T + 1) + c.uf7V * 0))
    (hr : Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.ufrV * (T + 1) + c.uzaV * M) <=
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.ufrV * (T + 1) + c.uf7V * M)) :
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H) <=
    Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H) := by
  have h1 := mul_nonneg (show 0 <= M - H by omega) (sub_nonneg.mpr hl)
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
  have hnn : 0 <= M * ((Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * (T + 1) + c.uf7V * H)) -
      (Cfg.pcVal c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.ufrV * (T + 1) + c.uzaV * H))) := by
    rw [hsum]; exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)
theorem uzX {c : Cfg} (P : Cert c) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (height : mixed q f.F <= 42 * q)
    (cap : ∀ i, f.k i <= 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : c.AffinePassFor f d.natDegree marks) : c.NativeSurplus f d marks := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, hsum12, haux30, _, hJ43s, hs24k, _, h2br, hrle, hcapT, httA, _, _, _, _, huzhAll, hsub2⟩ := hok
  have hs1 : 1 <= c.s := by omega
  have hJ4 : 4 <= c.J := by omega
  have hJs4 : 4 <= c.J + c.s := by omega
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
  rw [<- weight] at sr0 cr0
  have sr : 1048575 * (c.J + c.s) + c.s * tau <= wt := by
    zify; linarith only [sr0]
  have hW : f.WF <= wt := by
    zify
    have hnn1 : (0 : ℤ) <= 1048575 * ((c.J : ℤ) + c.s - 5) := by
      have : (0 : ℤ) <= (c.J : ℤ) + c.s - 5 := by omega
      positivity
    have hnn2 : (0 : ℤ) <= ((c.s : ℤ) - 1) * tau := by
      have : (0 : ℤ) <= (c.s : ℤ) - 1 := by omega
      positivity
    linarith only [cr0, hnn1, hnn2]
  have cr : 1048575 * (c.J - 4 + (c.s - 1)) + (c.s - 1) * tau <= wt - f.WF := by
    zify [hJ4, hs1, hW]; linarith only [cr0]
  have seed := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H <= 42 * q := height
  have hT : H <= T := Hhi.trans (Nat.mul_le_mul_right q (by omega))
  have sT : q * (c.J + c.s) + h * c.s <= T + 1 := by
    have hh : h <= 42 * q := by omega
    have h1 : h * c.s <= 42 * q * c.s := Nat.mul_le_mul_right c.s hh
    have h2 : q * (c.J + c.s) + 42 * q * c.s = (c.J + 43 * c.s) * q := by ring
    have h3 : (c.J + 43 * c.s) * q <= c.aux1 * q := Nat.mul_le_mul_right q hJ43s
    dsimp only [T, Cfg.auxSeed]; omega
  have cT : q * (c.J - 4 + (c.s - 1)) + h * (c.s - 1) <= T - H + 1 := by
    have hh : h + 42 <= h + 42 := le_rfl
    have h1 : q * (c.J - 4 + (c.s - 1)) <= q * (c.J + c.s) := Nat.mul_le_mul_left q (by omega)
    have h2 : h * (c.s - 1) + H <= 42 * q * c.s := by
      have hhs : h * (c.s - 1) <= (42 * q) * (c.s - 1) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (42 * q) * (c.s - 1) + 42 * q = 42 * q * c.s := by
        cases hcs : c.s with | zero => omega | succ n => simp [Nat.mul_succ]
      omega
    have h3 : q * (c.J + c.s) + 42 * q * c.s = (c.J + 43 * c.s) * q := by ring
    have h4 : (c.J + 43 * c.s) * q <= c.aux1 * q := Nat.mul_le_mul_right q hJ43s
    dsimp only [T, Cfg.auxSeed]; omega
  have src := (ufl 1048575 wt c.s q T c.J tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (ufl 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  have hupv : rectangleDimension 1048575 wt c.s q T c.J tau h 1 = c.sourcePart q h wt tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s + c.J + 1 = c.J + c.s + 1 := by omega
    rw [<- hidx, P.hufc]
    dsimp only [Cfg.sourcePart, T, Cfg.auxSeed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  have hupn : rectangleDimension 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h 2 = c.cofactorPart q H h wt f.WF tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s - 1 + (c.J - 4) + 1 = c.J - 4 + (c.s - 1) + 1 := by omega
    rw [<- hidx, P.hufa]
    dsimp only [Cfg.cofactorPart]
    rw [Nat.cast_sub hW, Nat.cast_sub hT]
    dsimp only [T, Cfg.auxSeed]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  rw [hupv] at src; rw [hupn] at cof
  have hseedEq (i : I) : (Fintype.card (Seeds (c.primary f i marks) c.s q T) : ℤ) -
      Fintype.card (Seeds (c.primary f i marks - f.k i) (c.s - 1) q (T - H)) =
      c.primaryCost q T H (c.primary f i marks) (f.k i) := by
    have hm : c.primary f i marks <= 12000 := by unfold Cfg.primary; split_ifs <;> omega
    have hsub := Nat.sub_le (c.primary f i marks) (f.k i)
    have hp1 : q * (c.s + 2 * c.primary f i marks) <= T + 1 := by
      have h1 : q * (c.s + 2 * c.primary f i marks) <= q * (c.s + 24000) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * (c.s + 24000) <= q * c.aux1 := Nat.mul_le_mul_left q hs24k
      dsimp only [T, Cfg.auxSeed]; rw [Nat.mul_comm c.aux1 q]; omega
    have hp2 : q * (c.s - 1 + 2 * (c.primary f i marks - f.k i)) <= T - H + 1 := by
      have h1 : q * (c.s - 1 + 2 * (c.primary f i marks - f.k i)) + 42 * q <= q * (c.s + 24000) + 42 * q := by
        have := Nat.mul_le_mul_left q (show c.s - 1 + 2 * (c.primary f i marks - f.k i) <= c.s + 24000 by omega)
        omega
      have h2 : q * (c.s + 24000) + 42 * q <= c.aux1 * q := by
        have h3 : (c.s + 24000 + 42) * q <= c.aux1 * q := by
          have : c.s + 24000 + 42 <= c.aux1 := by omega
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
    simp only [Nat.cast_sum, <- Finset.sum_sub_distrib, hseedEq]
  rw [<- hpSum] at p
  have ex := tail_debt c hJs4 (ukc f).card (uiB f).card (uh6 f).card T H hT
  have rr : (Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) =
      (c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1) - c.ttB * q := by
    have hcap2 : q * (c.J + 4 * c.s) <= T + c.s * H + 1 := by
      rcases hq with rfl | rfl <;> dsimp only [T, Cfg.auxSeed] <;> omega
    have rcpt := ubo.uvV (c.b + c.r) c.s c.r c.J q (T + c.s * H) h2br hrle hcap2
    rw [P.husd, <- httA] at rcpt
    have hrcpt : (6 : ℤ) * (Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) +
        (q : ℤ) * (6 * (c.ttB : ℤ)) = 6 * ((c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1)) := by
      exact_mod_cast rcpt
    linarith only [hrcpt]
  have positive := uzJ c q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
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
      (c.ufrV * ((T : ℤ) + 1) + c.uzaV * H) <=
      Cfg.pcVal c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - Cfg.pcVal c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := by
    obtain ⟨u10, u142, u20, u284⟩ := huzhAll
    rcases hq with rfl | rfl
    . dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 1 (c.aux1 * 1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 u142
    . dsimp only [T, Cfg.auxSeed] at *; push_cast at *
      exact uzh_interp c 2 (c.aux1 * 2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 u284
  have deepBound := mul_le_mul_of_nonneg_left huzh (Int.natCast_nonneg (uiB f).card)
  have huf7_ge : c.uzaV <= c.uf7V := by
    have h1 := sum_uf7 c; have h2 := sum_uza c
    rw [<- h1, <- h2]
    apply Finset.sum_le_sum; intro i _
    have hs0 : (0 : ℤ) <= (c.s : ℤ) + 2 * i + 1 := by positivity
    have hi0 : (0 : ℤ) <= (i : ℤ) := Int.natCast_nonneg i
    nlinarith only [hs0, hi0]
  have hn := mul_nonneg (Int.natCast_nonneg (uh6 f).card) (mul_nonneg (sub_nonneg.mpr huf7_ge) (Int.natCast_nonneg H))
  unfold Cfg.NativeSurplus Cfg.SurplusAt
  rw [<- Int.ofNat_lt, <- sub_pos]
  simp only [Nat.cast_add, Nat.cast_mul, uf2 _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
  rw [rr]
  unfold Cfg.rawMargin Cfg.affineDebtVal at positive
  have hRegEq : (2097152 : ℤ) - n₀ - n₁ - n₃ - nE = nR := by omega
  have htEq : t + 5242874 = (f.WF : ℤ) := by dsimp only [t]; ring
  rw [<- weight, hRegEq, htEq] at positive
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
theorem uzB_credit {c : Cfg} (P : Cert c) {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5671510)
    (height : mixed q f.F <= 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i <= 3) (ev : exceptionalCount f + 3 * (three f).card <= 289413)
    (_smallOnes : count f.k 1 <= 262535)
    (S : Finset K) (P_ : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P_ z) (Az z)))
    (credit : ∀ z ∈ S, (c.s : ℤ) * G_val f.WF f.k (Az z) +
      2 * (c.f : ℤ) * (((uhD f).card : ℤ) - (Az z ∩ uhD f).card) <= c.pGap + 1)
    (surplus : c.NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P_ Az
     (5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, _, haux30, hseed, _, _, hpDeg, _, _, _, _, hwtB, hbud1, _, hbud2, _, _⟩ := hok
  have hs1 : 1 <= c.s := by omega
  have hJs4 : 4 <= c.J + c.s := by omega
  have many : ∀ z ∈ S, A6430 <= (Az z).card := by
    intro z hz; obtain ⟨d⟩ := native z hz
    exact (by decide : A6430 <= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H := mixed q f.F
  have hT : H <= c.auxSeed q := height.trans (Nat.mul_le_mul_right q (by omega))
  have wf : wY - 1 <= f.WF := (by decide : wY - 1 <= 5242874).trans wfLo
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := uy5 c f den red
    c.s c.J (c.auxSeed q) H hs1 hT hJs4 le_rfl wf surplus
  have comb : (uhD f).card <= 45000 := by rw [u2x]; exact min_le_left _ _
  have qw' : ubm Q' wY <= c.pWt := by
    have raw' := weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right wfHi 1048574)) _)
    have hpos : 1 <= 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card) := by
      have : 1 <= c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hpos2 : 1 <= 2 * (c.b * A6430 + c.t * 96471 + c.f * 45000) := by
      have : 1 <= c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have h3 : (three f).card <= 96471 := by omega
    have hmt : c.t * (three f).card <= c.t * 96471 := Nat.mul_le_mul_left c.t h3
    have hmf : c.f * (uhD f).card <= c.f * 45000 := Nat.mul_le_mul_left c.f comb
    have hregc : 2 * c.r * (regular f).card = 2 * (c.r * (regular f).card) := by ring
    unfold Cfg.W Cfg.sourceWeight at raw'; omega
  have zc' (j a : ℕ) : ((Q'.coeff j).coeff a).natDegree <= c.priceSeed q := by
    refine (zcap' j a).trans ?_
    unfold Cfg.auxSeed Cfg.priceSeed
    have h1 : c.s * H <= c.s * (42 * q) := Nat.mul_le_mul_left c.s height
    have h2 : c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q := by ring
    exact (Nat.add_le_add_left h1 _).trans (h2 ▸ Nat.mul_le_mul_right q hseed)
  have van' (z : K) (hz : z ∈ S) (he : z ∉ E') : BCHKSSubstitutionVanish.triEval Q' z (P_ z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P_ z).natDegree <= wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (ubu f.F z) (P_ z) = 0 := by
      rw [<- d.message, <- d.contact]; unfold ubY.ubN.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P_ z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [ubx.udz, <- d.fitSet, d.fullFits, d.message, d.received]
    have hup : three f ⊆ Az z := by
      intro i hi; rw [<- d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    exact root' z he (P_ z) (Az z) pd onF fit (uxb c hb1 (regular f) (uhD f) (three f) (Az z) (uhD f) hup (fun _ _ => Iff.rfl) (many z hz))
  have deficit' (z : K) (hz : z ∈ S) :
      (ubm Q' wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (ubx.A : ℤ)) <= c.pGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) := uld.uz9 d cap
    have forced : three f ⊆ Az z := by
      intro i hi; rw [<- d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have hord := order_sum c (marks := marks) forced cap (fun i => lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order'
    have hsp : 1 <= 2 * (c.b * A6430 + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card) := by
      have : 1 <= c.b * A6430 := Nat.mul_pos hb1 hApos; omega
    have hraw : ubm Q' wY + 2 * c.r * (regular f).card <= c.W f marks + c.s * (f.WF - 1048574) := weight'
    unfold Cfg.W Cfg.sourceWeight at hraw
    have hwf1 : 1048574 <= f.WF := wf
    zify [hsp, hwf1] at hraw
    have hcr := credit z hz
    have hraw_ex : ((2 * ((c.b : ℤ) * 1476660 + ((c.r : ℤ) * (regular f).card + (c.t : ℤ) * (three f).card) + (c.f : ℤ) * (uhD f).card) - 1) : ℤ) =
        2 * (c.b : ℤ) * 1476660 + 2 * (c.r : ℤ) * (regular f).card + 2 * (c.t : ℤ) * (three f).card + 2 * (c.f : ℤ) * (uhD f).card - 1 := by ring
    have h2b : 2 * (c.b : ℤ) * (Az z).card - 2 * (c.b : ℤ) * 1476660 = 2 * (c.b : ℤ) * ((Az z).card - (A6430 : ℤ)) := by
      have : (A6430 : ℤ) = 1476660 := rfl; rw [this]; ring
    have h2f : 2 * (c.f : ℤ) * (uhD f).card - 2 * (c.f : ℤ) * (Az z ∩ uhD f).card =
        2 * (c.f : ℤ) * (((uhD f).card : ℤ) - (Az z ∩ uhD f).card) := by ring
    have hsc : (c.s : ℤ) * ((f.WF : ℤ) - 1048574) - (c.s : ℤ) * (∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1)) =
        (c.s : ℤ) * G_val f.WF f.k (Az z) := by rw [ch]; ring
    have hdef : (ubm Q' wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (c.b : ℤ) * ((Az z).card - (A6430 : ℤ)) <= c.pGap := by
      linarith only [hraw, hraw_ex, h2b, h2f, hsc, hcr, hord]
    have hA : (A6430 : ℤ) <= (ubx.A : ℤ) := by decide
    have hbase : (0 : ℤ) <= 2 * (c.b : ℤ) := by positivity
    nlinarith only [hdef, hA, hbase]
  have hallow : uhe.allowance c.b c.pDeg c.pWt c.pGap q (c.priceSeed q) (c.priceBudget q) (c.usQ q) = true := by
    rcases hq with rfl | rfl
    . exact P.hallow1
    . exact P.hallow2
  have ticket : SliceTicket u₀ u₁ q (S \ E') P_ Az (c.priceBudget q) :=
    SliceTicket.lineOrder Q' c.b c.pDeg (c.priceSeed q) c.pWt c.pGap (c.usQ q) hallow qn' (qd'.trans hpDeg) zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => c.priceBudget q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  . intro z hz
    by_cases zz : z ∈ E'
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  . rw [Fin.sum_univ_one]
    have hreg : (regular f).card <= 2097152 := (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
    have hlos : E'.card <= 2097152 * (42 * q) := loss'.trans (Nat.mul_le_mul hreg height)
    have huzL : 2097152 * (42 * q) + c.priceBudget q <=
        5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
      unfold escapeReserve denominatorReserve Cfg.priceBudget
      rcases hq with rfl | rfl <;> omega
    exact (Nat.add_le_add_right hlos _).trans huzL
theorem uzB_gap {c : Cfg} (P : Cert c) (gb : ℤ) (hgb : (c.s : ℤ) * (gb - 1) + 2 * (c.f : ℤ) * 45000 <= c.pGap + 1)
    {u₀ u₁ : I -> K} {q : ℕ} {marks : Bool} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5671510)
    (height : mixed q f.F <= 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i <= 3) (ev : exceptionalCount f + 3 * (three f).card <= 289413)
    (smallOnes : count f.k 1 <= 262535)
    (S : Finset K) (P_ : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P_ z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < gb)
    (surplus : c.NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P_ Az
     (5940000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have comb : (uhD f).card <= 45000 := by rw [u2x]; exact min_le_left _ _
  refine uzB_credit P hq f wfLo wfHi height den red cap ev smallOnes S P_ Az native ?_ surplus
  intro z hz
  have hg : G_val f.WF f.k (Az z) <= gb - 1 := by have := gap z hz; omega
  have hf1 : ((uhD f).card : ℤ) - (Az z ∩ uhD f).card <= 45000 := by
    have : (uhD f).card <= 45000 := comb; omega
  have hs0 : (0 : ℤ) <= c.s := Int.natCast_nonneg c.s
  have hf0 : (0 : ℤ) <= 2 * (c.f : ℤ) := by positivity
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
  affineMoments 1048575 3316 6440 3317 = ![5502903,12165084232,0,12755997116027284,31727353826838862129,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3316 6440 6441 = ![15863649,62709984374,0,65756098606897862,299123856090283649681,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 3316 6440 9757 = ![21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 3316 6440 9757 = ![21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3315 6436 3316 = ![5499586,12154085060,0,12744463664746970,31689108902393340905,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3315 6436 6436 = ![15843946,62588013020,0,65628202532212970,298322735241647912705,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 3315 6436 6437 = ![15847261,62609348360,0,65650574230860515,298466719494143512325,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 3315 6436 9751 = ![21341873,104046963101,6074291909,109101008964812070,629665630470960278000,51551913029104557695,49163796705579,10069653979255]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 3315 6436 9752 = ![21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 3315 6436 9752 = ![21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1990,3316,1327,1,253,6440,19704,21229725517,122249999,1289675574,1289814846,5939915999411919616,
  ⟨true,140,763745272,1779,1000,427085,4604994013,5366642133,0,0⟩,⟨true,140,763745272,1779,1000,427085,4604994013,8431876327,0,0⟩,
  21361577,104196433846,6079793152,109257740207913544,630901723330748204564,51627295329923562803,49235686955736,10081819056856,
  21341874,104046972852,6074295224,109101019189463580,629665730171537152010,51551946923824313345,49163829030144,10069664968480,
  5903823,102809367464,
  7865427570,21502713153285,7874000160,21530687543235,7882578055,21558686553690,7884559100,21567882564580,24297177580,85567824825015,24335671367,85744075573723,7893144292,21595916772386,7865427570,21502713153285,10228488226,29480552875499,10206072756,29399192142750,10216019389,29433805184643⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10229897700 3316 10224654825 3315 11442948207 (-2654) (-2652) 506 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-7202865653885410926966) 27523989468845328 41967741138052062 19842393889022672 (-24362617871000014) (-2269269951450028) 944153875438268 4658086352701100 (-7090501968259128) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-7204679427734782885900) 27523988679195990 41968308792776892 19842962178511732 (-24362047367840618) (-2268701027589308) 943659226194212 4658086352701100 (-7090726717182416) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-7205397629468942964266) 27523763930272702 41968848678310636 19843502064045476 (-24361507889153546) (-2268161142055564) 943556293986196 4658086352701100 (-7090277015912504) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-14405731302185873696754) 55047978916348782 83935482243562756 39684787762659766 (-48725235723109448) (-4538539901140454) 1888307750144354 9316172701790372 (-14181003931020328) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-14409358849884617614622) 55047977337050106 83936617553012416 39685924341637886 (-48724094716790656) (-4537402053419014) 1887318451656242 9316172701790372 (-14181453428866904) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-14410795253352937771354) 55047527839203530 83937697324079904 39687004112705374 (-48723015759416512) (-4536322282351526) 1887112587240210 9316172701790372 (-14180554026327080) = true := by decide +kernel
theorem paidLow76Four (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=428636)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=531401) (ev47:E+3*n₃<=289413) (htau_le:tau<=t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f) (hfhi:f<=45000)
  (mid47:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=265920)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX0:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6231389*n₀+3014636*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+273582*f+609342*r₄)
  (hX2:3936928*n₃+383376*E+1013588*tau+1048566601344<=4000146*t+6241389*n₀+3024636*n₁+113582*f+449342*r₄)
  (hB0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+215806*f+853750*r₄)
  (hB1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄)
  (hB2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+215806*f+853750*r₄)
  (hB3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+11358*f+44934*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hB0,hB1,hB2,hB3]
theorem paidLow76One (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=428636)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=531401) (ev47:E+3*n₃<=289413) (htau_le:tau<=t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f) (hfhi:f<=45000)
  (mid47:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=265920)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX0:3936928*n₃+279000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hF0:393693*n₃+38338*E+1250056*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+11358*f+853750*r₄)
  (hF1:393693*n₃+728414*E+700141*tau+1101014800000<=4000000*t+11839362*n₀+3071589*n₁+11358*f+853750*r₄)
  (hMark:f<=n₁+E) (hFourth:r₄<=n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1,hMark,hFourth])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1,hMark,hFourth])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hF0,hF1]
theorem paidLow76Zero (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=428636)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=531401) (ev47:E+3*n₃<=289413) (htau_le:tau<=t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f) (hfhi:f<=45000)
  (mid47:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=265920)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX0:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hB0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+215806*f+853750*r₄)
  (hB1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+11358*f+44934*r₄)
  (hB2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄)
  (hMark:f<=n₁+E) (hFourth:r₄<=n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2,hMark,hFourth])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2,hMark,hFourth])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hB0,hB1,hB2]
theorem paidLow76J1 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=428636)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=531401) (ev47:E+3*n₃<=289413) (htau_le:tau<=t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f) (hfhi:f<=45000)
  (mid47:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=265920)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX0:3936928*n₃+274000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+344000*E+913588*tau+1049008051840<=4000250*t+6291493*n₀+2984740*n₁+153582*f+489342*r₄)
  (hX2:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hX3:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+113582*f+449342*r₄)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (hF0:39369*n₃+72841*E+611755*tau+1101014013568<=4000000*t+13816017*n₀+1850983*n₁+1136*f+85374*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hF0]
theorem paidLow76Deep (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=428636)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=531401) (ev47:E+3*n₃<=289413) (htau_le:tau<=t)
  (hf:0<= f) (hr:0<= r₄) (hr_le:r₄<= f) (hfhi:f<=45000)
  (mid47:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=265920)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX0:3936928*n₃+283376*E+1003588*tau+1048483763840<=4000125*t+6226368*n₀+3014615*n₁+113582*f+449342*r₄)
  (hX1:3936928*n₃+348376*E+933588*tau+1048483763840<=4000125*t+6226368*n₀+2964615*n₁+153582*f+489342*r₄)
  (hX2:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+153582*f+489342*r₄)
  (hX3:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+113582*f+449342*r₄)
  (hB0:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+215806*f+853750*r₄)
  (hB1:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130273*n₁+215806*f+44934*r₄)
  (hF0:39369*n₃+1383987*E+190682*tau+1048583640704<=4000000*t+13184858*n₀+2103729*n₁+21580*f+85374*r₄)
  (hF1:39369*n₃+1383987*E+190682*tau+1048583640704<=4000000*t+5059036*n₀+2103729*n₁+21580*f+85374*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,mid47,hNo,hG,hineq,hX0,hX1,hX2,hX3,hB0,hB1,hF0,hF1]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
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
  affineMoments 1048575 2862 5320 2863 = ![4099816,7822448928,0,8202420473453136,17608546151385519708,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2862 5320 5321 = ![11135841,36610345830,0,38388679400674710,144830203733805649005,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2862 5320 8183 = ![15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2862 5320 8183 = ![15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2861 5316 2862 = ![4096953,7814255022,0,8193828552566139,17583956073806934294,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2861 5316 5316 = ![11119074,36524197344,0,38298346279468422,144361459495998440691,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2861 5316 5317 = ![11121935,36539406420,0,38314294132243892,144446238281352839211,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2861 5316 8177 = ![15214595,62201065300,3905078320,65222460286273052,315116411122836917116,27626361566665063345,26346584598620,5587188249500]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 2861 5316 8178 = ![15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2861 5316 8178 = ![15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1612,2862,1250,1,183,5320,16768,18008257613,159569999,988958554,989078758,5939915999411919616,
  ⟨true,176,378498401,3045,1000,427085,6005208095,6381609344,0,0⟩,⟨true,176,378498401,3045,1000,427085,6005208095,9761697565,0,0⟩,
  15231363,62307699573,3909176703,65334274287484482,315854574072548912310,27673805540915276265,26391830752665,5595010692705,
  15214596,62201073477,3905081181,65222468860467966,315116481234028728894,27626386097436712299,26346607993017,5587196434821,
  4635000,68803186875,
  4407145575,10130275625820,4413053112,10146382340991,4418965122,10162506263793,4420265200,10167623370801,15608042450,47428694543945,15636703950,47541931650801,4426183297,10183771728354,4407145575,10130275625820,5578820510,13420536186645,5563718446,13375106769739,5570461195,13394541317950⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8579440650 2862 8574197775 2861 10003631839 (-2500) (-2498) 366 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3918296686773261655631) 15046542597922323 21831567384257754 10138133957732358 (-13218761623167426) (-1546452280020000) 493286901065104 2204329281581700 (-4050275821736967) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3919562267681409101689) 15046542034982271 21831969663230026 10138536674193370 (-13218357343668572) (-1546049126401250) 493039235706376 2204329281581700 (-4050420309740664) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3920081174014492094188) 15046397546978574 21832348499015026 10138915509978370 (-13217978810952200) (-1545670290616250) 492983774147452 2204329281581700 (-4050131182198956) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7836593369584542794334) 30093085180630050 43663134746440164 20276267905213392 (-26437523232968442) (-3092904558476250) 986573801631350 4408658560934460 (-8100551639378412) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7839124531400837686450) 30093084054749946 43663939304384708 20277073338135416 (-26436714673970734) (-3092098251238750) 986078470913894 4408658560934460 (-8100840615385806) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7840162344067003671448) 30092795078742552 43664696975954708 20277831009705416 (-26435957608537990) (-3091340579668750) 985967547796046 4408658560934460 (-8100262360302390) = true := by decide +kernel
theorem paidMid76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (hf:0<=f) (hr:0<=r₄)
  (hr_le:r₄<=f) (hfhi:f<=45000) (hMark:f<=n₁+E)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=285680)
  (hGeo:2097176+E+16*n₃<=8*t+12*n₀+7*n₁)
  (hInvoice:3999926*262144+10000000+1003588*tau<=4000146*t+
    6251389*n₀+3014636*n₁-3936928*n₃+56791*f+224671*r₄-383376*E)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGeo,hInvoice,hn0,hn1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hMark,hGeo,hInvoice,hn0,hn1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hMark,hGeo,hG,hInvoice,hn0,hn1,hn3,hE,hf,hr,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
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
  affineMoments 1048575 3116 5392 3117 = ![4859403,10094599832,0,10584939971539484,24739650948480658979,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3116 5392 5393 = ![11952557,40272424094,0,42228640997705206,162578496843364088699,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 3116 5392 8509 = ![16807285,71493990022,5044872552,74966784405768988,375868872993669866796,36766306894025865553,35063127275840,7861174475456]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 3116 5392 8509 = ![16807285,71493990022,5044872552,74966784405768988,375868872993669866796,36766306894025865553,35063127275840,7861174475456]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3115 5388 3116 = ![4856286,10084887260,0,10574755616210870,24707916497276697755,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3115 5388 5388 = ![11934702,40178773452,0,42130441307123670,162059710795762085835,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 3115 5388 5389 = ![11937817,40195557072,0,42148040186615115,162154533558461991495,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 3115 5388 8503 = ![16789429,71376057237,5040014709,74843123071949070,375022756943416363980,36707116798775022945,35006679133947,7851079881855]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 3115 5388 8504 = ![16789430,71376065740,5040017824,74843131987979180,375022832756420389310,36707144572208815595,35006705620792,7851089585080]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 3115 5388 8504 = ![16789430,71376065740,5040017824,74843131987979180,375022832756420389310,36707144572208815595,35006705620792,7851089585080]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1647,3116,1467,850,170,5392,17856,19448487315,196027999,805442670,805573542,5939915999411919616,
  ⟨true,211,322127758,3864,1000,427085,7373098184,7693128790,0,0⟩,⟨true,211,322127758,3864,1000,427085,7373098184,11700794158,0,0⟩,
  16807285,71493990022,5044872552,74966784405768988,375868872993669866796,36766306894025865553,35063127275840,7861174475456,
  16789430,71376065740,5040017824,74843131987979180,375022832756420389310,36707144572208815595,35006705620792,7851089585080,
  5496849,87329952051,
  4960451440,12108872177045,4966934211,12127524653160,4973421744,12146196303468,4974778872,12151914336108,20116417684,66532852391918,20150361840,66678806726175,12315955597,36179674264558,12280162955,36046904723980,6148003017,15615634770048,6131733080,15564317554390,6139039756,15586392528050⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8921276100 3116 8916033225 3115 11017162007 (-2934) (-1234) 340 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3498685887834906279926) 13522851883754640 19154347628674656 8703713221409316 (-11869189729483266) (-1739250188253426) 387981227120750 1799745539496080 (-3910173865732560) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3500394342772543362400) 13522851262545730 19154913068862092 8704279141674194 (-11868108932998444) (-1738683788263494) 387725529179460 1799745539496080 (-3910360346392048) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3501161988300552974466) 13522664781886242 19155440088424316 8704806161236418 (-11867887275827420) (-1738156768701270) 387664456701220 1799745539496080 (-3909987205448136) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6997371771326106619754) 27045703750719850 38308695233568128 17407426432012514 (-23738379444230188) (-3478500374347428) 775962453759720 3599491076757680 (-7820347726610392) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7000788681201380784702) 27045702508302030 38309826113943000 17408558272542270 (-23736217851260544) (-3477367574367564) 775451057877140 3599491076757680 (-7820720687929368) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7002323972257400008834) 27045329546983054 38310880153067448 17409612311666718 (-23735774536918496) (-3476313535243116) 775328912920660 3599491076757680 (-7819974406041544) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hSites:2*E<=t+tau)
  (hG:t+4*n₀+2*n₁<=2*n₃+293680)
  (hThi:tau<=0+75000)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6251389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGlo,hSites,hG,hThi,hn0,hn1,hn3,hE,hf,hr,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2968 6018 6019 = ![13462890,49407684830,0,51807645324919610,219417303793732133250,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2968 6018 8987 = ![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2968 6018 8987 = ![17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2967 6014 2968 = ![4405996,8715060088,0,9138389774244556,20337486442581259378,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2967 6014 6014 = ![13445001,49304712802,0,51699671461722559,218787147674745288004,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2967 6014 6015 = ![13447968,49322556340,0,51718381745180848,218899671319463438050,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2967 6014 8981 = ![17849512,80148768261,4355326305,84041968203989391,447535079316026264418,34241359033288248766,32655145053461,6462212655191]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 2967 6014 8982 = ![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2967 6014 8982 = ![17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1862,2968,1106,647,80,6018,17890,19351989361,179343999,880189445,880314101,5939915999411919616,
  ⟨true,195,351255712,3526,1000,427085,6747123089,7096281649,0,0⟩,⟨true,195,351255712,3526,1000,427085,6747123089,10820087241,0,0⟩,
  17867402,80273771830,4359733784,84173043785883038,448488858547138966312,34296586815328923358,32707814433448,6470936521336,
  17849513,80148777242,4355329272,84041977621238499,447535163892340503366,34241386974266352202,32655171700088,6462221458280,
  4596536,72457242515,
  6209282330,15482235695985,6216536508,15503922502173,6223795515,15525629952336,6225529968,15532929686862,17408108003,54859203737508,17438932168,54985497266210,11981164975,34456914168755,11946253613,34329546610863,6822137248,17338178817842,6804958370,17283366379965,6812602028,17306741353833⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9422494950 2968 9417252075 2967 10137982063 (-2212) (-918) 160 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4128385928425161115592) 15710872720814991 24470996061651342 11692436849461494 (-13557850143990260) (-1077621534395126) 277828693432240 858501578050560 (-3876774111093352) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4129622220011213770732) 15710872060383010 24471372371628234 11692813696604904 (-13557042696929206) (-1077244150442544) 277722338370800 858501578050560 (-3876935258276416) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4130076856062307833248) 15710710913199946 24471732854508362 11693174179485032 (-13556893093274614) (-1076883667562416) 277696263659760 858501578050560 (-3876612800943344) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8256771852160060613286) 31421745423780469 48941992095500656 23384873685638974 (-27115700272577096) (-2155243067565910) 555657386548800 1717003155125760 (-7753548217782192) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8259244435332165923566) 31421744102916507 48942744715454440 23385627379925794 (-27114085378454988) (-2154488299660746) 555444676425920 1717003155125760 (-7753870512148320) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8260153707434354048598) 31421421808550379 48943465681214696 23386348345686050 (-27113786171145804) (-2153767333900490) 555392527003840 1717003155125760 (-7753225597482176) = true := by decide +kernel
theorem paidCell76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hfhi:f<=0+45000)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hMark:f<=n₁+E)
  (hG:t+4*n₀+2*n₁<=2*n₃+293680)
  (hTlo:0+75000<=tau)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hInvoice:3936928*n₃+383376*E+1003588*tau+1048566601344<=4000146*t+6251389*n₀+3014636*n₁+56791*f+224671*r₄)
  (hTilt:3936928*n₃+283376*E+1003588*tau+1048566601344<=4002646*t+6253889*n₀+2947136*n₁+136791*f+304671*r₄)
  (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*f+426875*r₄)
  (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*f+426875*r₄)
  (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*f+426875*r₄)
  (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hfhi,hNo,hGlo,hMark,hG,hTlo,hn0,hn1,hn3,hE,hInvoice,hTilt,hBPfour0,hBPfour1,hBPfour2,hBPfour3]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<58001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 58001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfFour1176
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
theorem bxLdeep3k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+5761439:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f23,⟨f27,f27_1⟩,⟨f29,f29_1⟩,f36,f37,f97,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,⟨gdv,_⟩,⟨g1,g1_1⟩,⟨g7,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-5761440:=by clear * - bad0;omega
 rcases f23 with f23|f23|f23<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>linarith);linarith]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>linarith)])]);linarith;linarith])])])]);(cases bpT x3 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x6 2<;>linarith)]);linarith;linarith])])])])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x3 3<;>[(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>linarith)]);(cases bpT x2 0<;>[(cases bpT x4 2<;>[(cases bpT t 4<;>linarith);linarith]);linarith])])]);linarith;linarith])])])]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 0<;>[(rcases f17 with f17|f17|f17<;>linarith);linarith])]);(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 3<;>[(cases bpT x4 1<;>linarith);(cases bpT x3 3<;>[(cases bpT x5 1<;>linarith);(cases bpT x4 2<;>linarith)])]);linarith;linarith])])])])])]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);(cases bpT x1 2<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>linarith)]);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x8 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>linarith)])])]);(cases bpT x2 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>linarith)]);linarith]);(cases bpT x2 0<;>[(cases bpT x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);(cases bpT x1 2<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x6 2<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bpT x8 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x6 2<;>linarith)])]);(cases bpT x2 1<;>[(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>linarith)]);linarith]);(cases bpT x2 0<;>[(cases bpT x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);(cases bpT x1 2<;>linarith);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bpT x3 3<;>[(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>linarith)]);(cases bpT x2 0<;>[(cases bpT x4 2<;>[(cases bpT t 4<;>linarith);linarith]);linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[(cases bpT x8 1<;>linarith);(cases bpT x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bpT x8 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x3 3<;>[(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>linarith)]);(cases bpT x2 0<;>[(cases bpT x4 2<;>[(cases bpT t 4<;>linarith);linarith]);linarith])])])]);(cases bpT x2 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>linarith)]);linarith]);(cases bpT x2 0<;>[(cases bpT x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(cases bpT t 1<;>[(cases bpT x3 (-1)<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT x3 (-4)<;>linarith)]);linarith])])]);(cases bpT x4 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])]);(cases bpT x6 1<;>[linarith;(cases bpT x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>linarith);linarith;linarith;(cases bpT x8 1<;>linarith);linarith;linarith;linarith;linarith;linarith]);(cases bpT t 3<;>[(cases bpT x4 1<;>linarith);(cases bpT x3 3<;>[(cases bpT x5 1<;>linarith);(cases bpT x4 2<;>linarith)])])])])])])])]
theorem bxSdeep3k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+5761439:=by
 have hL:=bxLdeep3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep0 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bxHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0-728414*xA+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0+728414*xA-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>linarith)])])])])])])])])]);linarith]);(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x3 1<;>linarith);(cases bpT x3 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 3<;>linarith);linarith])]);linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x3 2<;>linarith)])]);(cases bpT x1 1<;>[(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])]);(cases bpT ρ 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])])]);(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x3 2<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>[(cases bpT x4 1<;>[(cases bpT x1 1<;>linarith);(cases bpT x1 2<;>[(cases bpT τ 2<;>linarith);linarith])]);linarith]);(cases bpT x3 3<;>linarith);linarith]);linarith;linarith;linarith])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>linarith)])])])])])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 1<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x2 3<;>linarith);linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>linarith)])])])]);linarith])]
theorem bxSdeep3k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLdeep3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep2 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ-4477129:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,⟨f11,_⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,⟨f113,f113_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ+4477128:=by clear * - bad0;omega
 cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT ρ 2<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith])])]
theorem bxSdeep3k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-4477129:=by
 have hL:=bxLdeep3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep3 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,_,⟨f19,f19_1⟩,f20,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,f44,f45,f97,⟨f111,_⟩,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[(cases bpT t 1<;>linarith);linarith;(cases bpT x6 0<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bpT t 1<;>linarith);(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(rcases f20 with f20|f20<;>[linarith;(cases bpT a 1<;>linarith)]);(cases bpT t 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)])]);linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT t 1<;>linarith);linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bpT t 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);(cases bpT t 1<;>linarith)])])]);(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])]);(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])]);(cases bpT x6 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])]);(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x6 1<;>[linarith;(cases bpT x7 1<;>linarith)])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT t 1<;>linarith);linarith;(cases bpT x7 0<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bpT t 1<;>linarith);(cases bpT x0 1<;>[(rcases f20 with f20|f20<;>[linarith;(cases bpT a 1<;>linarith)]);(cases bpT t 1<;>linarith)]);(rcases f20 with f20|f20<;>[linarith;(cases bpT a 1<;>linarith)]);linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])]);(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x7 1<;>[(cases bpT τ 2<;>linarith);linarith])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])]);(cases bpT t 1<;>[(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x7 0<;>linarith)]);(cases bpT x2 3<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x7 0<;>linarith);linarith]);linarith;linarith]);(cases bpT x7 (-2)<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x1 1<;>[(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x5 1<;>linarith);linarith;linarith]);(cases bpT t 2<;>[(cases bpT x5 1<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>[(cases bpT x2 2<;>linarith);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])]);(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT x7 1<;>linarith)]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[(cases bpT x5 2<;>linarith);(cases bpT t 4<;>[(cases bpT x5 2<;>linarith);(cases bpT x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x7 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT x4 2<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x7 2<;>[linarith;(cases bpT ρ (-2)<;>[(cases bpT x3 (-1)<;>[(cases bpT x1 4<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>linarith)])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>linarith);linarith])]);(cases bpT t 1<;>linarith)])]
theorem bxSdeep3k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+0:=by
 have hL:=bxLdeep3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep4 s dv info lev)
 linarith only[hL]
theorem bxCdeep0 {j:ℕ} (lev:2<=j) :
 uAC676 ⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩ bxRdeep0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSdeep3k0 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSdeep3k1 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSdeep3k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSdeep3k3 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSdeep3k4 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEdeep0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRdeep0.total
  ((⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRdeep0
   3999978 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRdeep0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
