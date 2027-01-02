import ProximityPrize.SubmissionBinaryLower.SquareLarge67
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.agG
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
open ucZ LG
open BE (jS)
open KW (qJ TB)
open uld (avd co7)
open ubi ubw ucq ucz uck uf8 ucK LA Sc sY MX
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open Ef (tM)
open Sf uzs
open scoped BigOperators Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

structure biO {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) where
  Fset : Finset I
  S1 : Finset I
  S2 : Finset I
  S4 : Finset I
  S14 : Finset I
  eq_F : Fset = S2 ∪ S14
  card_F : Fset.card = S2.card + S14.card
  card_S14 : S14.card = S1.card + S4.card
  sdiff_S1 : ∀ {i}, i ∈ S14 → i ∉ S4 → i ∈ S1
  mem_S2 : ∀ {i}, i ∈ S2 → f.k i = 2 ∧ GU (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  mem_S14 : ∀ {i}, i ∈ S14 → f.k i = 1
  van_S1 : ∀ {i}, i ∈ S1 → GU (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  van_S4 : ∀ {i}, i ∈ S4 → GU (f.F.coeff 1) (BinaryIRSProfile.domain i) = 0
  tail1 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S1,
    ∃ L : Nu K, L ≠ 0 ∧ Pl L 0 3 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Nu K) ^ 1 * L
  tail2 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S2,
    ∃ r : ℕ, r ≤ 5 ∧ ∃ L : Nu K, L ≠ 0 ∧ Pl L 0 1 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Nu K) ^ r * L
  tail4 : ∀ {H}, mixed q f.F ≤ H → ∀ i ∈ S4,
    ∃ L : Nu K, L ≠ 0 ∧ Pl L 0 1 H ∧
    (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Nu K) ^ 1 * L

structure qZ where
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
  q1 : aax
  q2 : aax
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

def qZ.usQ (c : qZ) (q : ℕ) : aax := if q = 1 then c.q1 else c.q2
def qZ.ad0 (c : qZ) (q : ℕ) : ℕ := c.aux1 * q
def qZ.azc (c : qZ) (q : ℕ) : ℕ := c.pSeed1 * q
def qZ.axv (c : qZ) (q : ℕ) : ℕ := c.pBud1 * q
def qZ.aec (c : qZ) : ℤ := (c.f : ℤ) * (c.s + c.f)
def qZ.aiZ (c : qZ) : ℤ :=
  let s : ℤ := c.s; let J : ℤ := c.J; let f : ℤ := c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 8 * (s + 1)) * (f * (f - 1)) * 3 +
   16 * (f * (f - 1) * (2 * f - 1))) / 6
def qZ.awQ (c : qZ) : ℤ :=
  let s : ℤ := c.s; let J : ℤ := c.J; let f : ℤ := c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 6 * (s + 1)) * (f * (f - 1)) * 3 +
   12 * (f * (f - 1) * (2 * f - 1))) / 6

def qZ.acP (c : qZ) (nReg nThree nFinite : ℕ) : ℕ :=
  2 * (c.b * GJ + (c.r * nReg + c.t * nThree) + c.f * nFinite) - 1

noncomputable def qZ.primary (c : qZ) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : biO f) (i : I) (_marks : Bool := true) : ℕ :=
  c.b + (if i ∈ regular f then c.r else 0) + (if i ∈ three f then c.t else 0) + (if i ∈ F.Fset then c.f else 0)

noncomputable def qZ.abw (c : qZ) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : biO f) (i : I) (_marks : Bool := true) : ℕ :=
  (if i ∈ regular f then c.r else 0) + (if i ∈ F.Fset then c.f else 0)

noncomputable def qZ.W (c : qZ) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : biO f) (_marks : Bool := true) : ℕ :=
  c.acP (regular f).card (three f).card F.Fset.card

abbrev akX (n₁ n₂ n₄ : ℕ) := Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄ : ℕ} : akX n₁ n₂ n₄ → ℕ := Sum.elim (fun _ => 3) (fun _ => 1)

def qZ.aQ2 (c : qZ) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : biO f) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i, Fintype.card (FC (c.primary f F i marks) s q T)) +
   (regular f).card * Fintype.card (DG.aap (c.b + c.r) s c.r J q (T + s * H)) +
   Fintype.card (ud2 (akX F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f)) +
   Fintype.card (SU wY (c.W f F marks - f.WF) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (TS d)) <
  Fintype.card (SU wY (c.W f F marks) s q T J d.natDegree (TS d)) +
   (∑ i, Fintype.card (FC (c.primary f F i marks - f.k i) (s - 1) q (T - H))) +
   Fintype.card (ud7 (akX F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f) ui7)

def qZ.ajm (c : qZ) {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (F : biO f) (d : K[X][X]) (marks : Bool := true) : Prop :=
  c.aQ2 f F d c.s c.J (c.ad0 q) (mixed q f.F) marks

def qZ.XK (c : qZ) (q T H m k : ℕ) : ℤ :=
  (rankKerD m c.s : ℤ) * (T + 1) - q * tH m c.s -
   ((rankKerD (m - k) (c.s - 1) : ℤ) * ((T : ℤ) - H + 1) - q * tH (m - k) (c.s - 1))

def qZ.UC (rkS lmS rkC lmC : ℕ) (q T H : ℤ) : ℤ :=
  (rkS : ℤ) * (T + 1) - q * lmS - ((rkC : ℤ) * (T - H + 1) - q * lmC)

def qZ.OO (c : qZ) (n₀ n₁ n₃ E f : ℤ) : ℤ :=
  (2 * (c.b * GJ + c.r * 2097152) - 1 : ℕ) - 2 * (c.r : ℤ) * (n₀ + n₁ + E) +
   (2 * (c.t : ℤ) - 2 * c.r) * n₃ + 2 * (c.f : ℤ) * f

def qZ.afL (c : qZ) (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  (W + 1) * ((T + 1) * c.mS0 - q * c.mS1 - h * c.mS2) -
   (T + 1) * c.mS3 + q * c.mS4 + h * c.mS5 -
   tau * ((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7)

def qZ.afK (c : qZ) (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  (W - WF + 2) * ((T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2) -
   (T - H + 1) * c.mC3 + q * c.mC4 + h * c.mC5 -
   tau * ((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7)

def qZ.bN3 (c : qZ) (q H : ℕ) (n₀ n₁ n₃ nReg f r₄ : ℤ) : ℤ :=
  let T : ℤ := c.aux1 * q
  let pcC := qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
  let pcA := qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
  let pc0 := qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
  let pc3 := qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
  let pcR := qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
  let pcF1 := qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
  2097152 * pcC + n₀ * (pc0 - pcC) + n₁ * (pcA - pcC) +
   n₃ * (pc3 - pcC) + nReg * (pcR - pcC) + f * (pcF1 - pcA) +
   nReg * ((c.ttA : ℤ) * (T + c.s * H + 1) - c.ttB * q) +
   f * (3 * c.aec * (T + 1) + c.aiZ * H) - r₄ * (c.r4K * (T + 1))

def qZ.KX (c : qZ) (q H h : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) : ℤ :=
  let W := c.OO n₀ n₁ n₃ E f
  c.afL q h W tau - c.afK q H h W (t + 5242874) tau -
   2 * c.bN3 q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) f r₄

def qZ.ai0 (c : qZ) (q : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) : Prop :=
  (1048575 * ((c.J : ℤ) + c.s) + c.s * tau ≤ c.OO n₀ n₁ n₃ E f) ∧
  (1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau ≤ c.OO n₀ n₁ n₃ E f - (t + 5242874)) ∧
  0 < c.KX q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
  0 < c.KX q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
  0 < c.KX q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau

def qZ.bzm (c : qZ) (q H h : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let T : ℤ := c.aux1 * q
  let sA : ℤ := (T + 1) * c.mS0 - q * c.mS1 - h * c.mS2
  let sB : ℤ := -((T + 1) * c.mS3) + q * c.mS4 + h * c.mS5
  let sTau : ℤ := -((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7)
  let cA : ℤ := (T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2
  let cB : ℤ := -((T - H + 1) * c.mC3) + q * c.mC4 + h * c.mC5
  let cTau : ℤ := -((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7)
  let w0 : ℤ := (2 * (c.b * GJ + c.r * 2097152) - 1 : ℕ)
  let wR : ℤ := -(2 * (c.r : ℤ))
  let w3 : ℤ := 2 * (c.t : ℤ) - 2 * c.r
  let wF : ℤ := 2 * (c.f : ℤ)
  let dA : ℤ := sA - cA
  let pcC := qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
  let pcA := qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
  let pc0 := qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
  let pc3 := qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
  let pcR := qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
  let pcF1 := qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
  let regK : ℤ := (pcR - pcC) + ((c.ttA : ℤ) * (T + c.s * H + 1) - c.ttB * q)
  let fK : ℤ := (pcF1 - pcA) + (3 * c.aec * (T + 1) + c.aiZ * H)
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

theorem cOb (c : qZ) (q H h : ℕ) (t n₀ n₁ n₃ E f r₄ tau : ℤ) :
    let v := c.bzm q H h
    c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
      v.1 + v.2.1 * t + v.2.2.1 * n₀ + v.2.2.2.1 * n₁ + v.2.2.2.2.1 * n₃ +
      v.2.2.2.2.2.1 * E + v.2.2.2.2.2.2.1 * f + v.2.2.2.2.2.2.2.1 * r₄ + v.2.2.2.2.2.2.2.2 * tau := by
  dsimp only [qZ.KX, qZ.afL, qZ.afK, qZ.bN3, qZ.OO, qZ.bzm]
  ring

def qZ.DN (c : qZ) (q H h : ℕ) (kC kT k0 k1 k3 kE kF kR kTau : ℤ) : Bool :=
  let v := c.bzm q H h
  v.1 == kC && v.2.1 == kT && v.2.2.1 == k0 && v.2.2.2.1 == k1 && v.2.2.2.2.1 == k3 &&
  v.2.2.2.2.2.1 == kE && v.2.2.2.2.2.2.1 == kF && v.2.2.2.2.2.2.2.1 == kR && v.2.2.2.2.2.2.2.2 == kTau

theorem CI {c : qZ} {q H h : ℕ} {kC kT k0 k1 k3 kE kF kR kTau : ℤ}
    (hchk : c.DN q H h kC kT k0 k1 k3 kE kF kR kTau = true)
    (t n₀ n₁ n₃ E f r₄ tau : ℤ) :
    c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
      kC + kT * t + k0 * n₀ + k1 * n₁ + k3 * n₃ + kE * E + kF * f + kR * r₄ + kTau * tau := by
  unfold qZ.DN at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hchk
  have heq := cOb c q H h t n₀ n₁ n₃ E f r₄ tau
  dsimp only at heq
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at heq
  exact heq

def qZ.asL (c : qZ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let w0 : ℤ := (2 * (c.b * GJ + c.r * 2097152) - 1 : ℕ)
  (1048575 * ((c.J : ℤ) + c.s), c.s, 1048575 * ((c.J : ℤ) + c.s - 5), (c.s : ℤ) - 1,
   w0, -(2 * (c.r : ℤ)), 2 * (c.t : ℤ) - 2 * c.r, 2 * (c.f : ℤ))

def qZ.agN (c : qZ) (l1 s1 l2 s2 w0 wR w3 wF : ℤ) : Bool :=
  let v := c.asL
  v.1 == l1 && v.2.1 == s1 && v.2.2.1 == l2 && v.2.2.2.1 == s2 &&
  v.2.2.2.2.1 == w0 && v.2.2.2.2.2.1 == wR && v.2.2.2.2.2.2.1 == w3 && v.2.2.2.2.2.2.2 == wF

theorem agl {c : qZ} {l1 s1 l2 s2 w0 wR w3 wF : ℤ}
    (hchk : c.agN l1 s1 l2 s2 w0 wR w3 wF = true) {n₀ n₁ n₃ E f tau : ℤ}
    (h : l1 + s1 * tau ≤ w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f) :
    1048575 * ((c.J : ℤ) + c.s) + c.s * tau ≤ c.OO n₀ n₁ n₃ E f := by
  unfold qZ.agN at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hchk
  have h1' : 1048575 * ((c.J : ℤ) + c.s) + c.s * tau - c.OO n₀ n₁ n₃ E f =
      c.asL.1 + c.asL.2.1 * tau -
      (c.asL.2.2.2.2.1 + c.asL.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.asL.2.2.2.2.2.2.1 * n₃ + c.asL.2.2.2.2.2.2.2 * f) := by
    dsimp only [qZ.asL, qZ.OO]; ring
  rw [h1, h2, h5, h6, h7, h8] at h1'; linarith

theorem agm {c : qZ} {l1 s1 l2 s2 w0 wR w3 wF : ℤ}
    (hchk : c.agN l1 s1 l2 s2 w0 wR w3 wF = true) {t n₀ n₁ n₃ E f tau : ℤ}
    (h : l2 + s2 * tau ≤ w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f - (t + 5242874)) :
    1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau ≤ c.OO n₀ n₁ n₃ E f - (t + 5242874) := by
  unfold qZ.agN at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hchk
  have h1' : 1048575 * ((c.J : ℤ) + c.s - 5) + ((c.s : ℤ) - 1) * tau - (c.OO n₀ n₁ n₃ E f - (t + 5242874)) =
      c.asL.2.2.1 + c.asL.2.2.2.1 * tau -
      (c.asL.2.2.2.2.1 + c.asL.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.asL.2.2.2.2.2.2.1 * n₃ + c.asL.2.2.2.2.2.2.2 * f - (t + 5242874)) := by
    dsimp only [qZ.asL, qZ.OO]; ring
  rw [h3, h4, h5, h6, h7, h8] at h1'; linarith

def qZ.dzx (c : qZ) : Bool :=
  decide (1 ≤ c.b ∧ 2 ≤ c.s ∧ 5 ≤ c.J ∧ 5 ≤ c.J + c.s ∧
    c.b + c.r + c.t + c.f ≤ 12000 ∧
    30000 ≤ c.aux1 ∧ c.aux1 + c.s * 42 ≤ c.pSeed1 ∧
    c.J + 43 * c.s ≤ c.aux1 ∧ c.s + 24000 ≤ c.aux1 ∧ c.J + 4 * c.s ≤ c.pDeg ∧
    2 * (c.b + c.r) ≤ c.J + c.s ∧ c.r ≤ c.b + c.r ∧
    2 * (c.J + 4 * c.s) ≤ c.aux1 + 1 ∧
    c.ttA = c.r * (c.J + c.s - 2 * (c.b + c.r) + 1) + c.r * (c.r - 1) ∧
    2 * (c.b * GJ + c.t * c.threeCap + c.f * c.finCap) - 1 + c.s * (c.wfHi - 1048574) ≤ c.pWt ∧
    2097152 * 42 + c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000 ∧
    (c.pBud1 ≤ 5940000000000000000 - 500000000 - 80000000000000 - 4000000000000) ∧
    (2 : ℕ) * (2097152 * 42 + c.pBud1) ≤ 2 * 5940000000000000000 - 2 * 500000000 - 160000000000000 - 8000000000000 ∧
    (let checkUzh (q H : ℕ) : Prop :=
       let T : ℤ := c.aux1 * q
       qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
         (c.aec * (T + 1) + c.awQ * H) + c.r4K * (T + 1) ≤
       qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
         (3 * c.aec * (T + 1) + c.aiZ * H)
     checkUzh 1 0 ∧ checkUzh 1 42 ∧ checkUzh 2 0 ∧ checkUzh 2 84) ∧
    (2 ≤ c.b ∧ 3 ≤ c.b + c.t ∧ 2 ≤ c.b + c.f ∧ 2 ≤ c.b + c.r))

structure Cert (c : qZ) where
  hufc : oN 1048575 c.s c.J (c.s + c.J + 1) = ![c.mS0, c.mS1, c.mS2, c.mS3, c.mS4, c.mS5, c.mS6, c.mS7]
  hufa : oN 1048575 (c.s - 1) (c.J - 4) (c.s - 1 + (c.J - 4) + 1) = ![c.mC0, c.mC1, c.mC2, c.mC3, c.mC4, c.mC5, c.mC6, c.mC7]
  hallow1 : uhe.ail c.b c.pDeg c.pWt c.pGap 1 (c.azc 1) (c.axv 1) c.q1 = true
  hallow2 : uhe.ail c.b c.pDeg c.pWt c.pGap 2 (c.azc 2) (c.axv 2) c.q2 = true
  husd : DG.usd (c.b + c.r) c.s c.r c.J = 6 * c.ttB
  hok : c.dzx = true
  hrkB2 : rankKerD (c.b - 2) (c.s - 1) = c.rkB2 ∧ tH (c.b - 2) (c.s - 1) = c.lmB2
  hrkB1 : rankKerD (c.b - 1) (c.s - 1) = c.rkB1 ∧ tH (c.b - 1) (c.s - 1) = c.lmB1
  hrkB0c : rankKerD c.b (c.s - 1) = c.rkB0c ∧ tH c.b (c.s - 1) = c.lmB0c
  hrkB0s : rankKerD c.b c.s = c.rkB0s ∧ tH c.b c.s = c.lmB0s
  hrkR2 : rankKerD (c.b + c.r - 2) (c.s - 1) = c.rkR2 ∧ tH (c.b + c.r - 2) (c.s - 1) = c.lmR2
  hrkR0s : rankKerD (c.b + c.r) c.s = c.rkR0s ∧ tH (c.b + c.r) c.s = c.lmR0s
  hrkT0s : rankKerD (c.b + c.t) c.s = c.rkT0s ∧ tH (c.b + c.t) c.s = c.lmT0s
  hrkT3c : rankKerD (c.b + c.t - 3) (c.s - 1) = c.rkT3c ∧ tH (c.b + c.t - 3) (c.s - 1) = c.lmT3c
  hrkF0s : rankKerD (c.b + c.f) c.s = c.rkF0s ∧ tH (c.b + c.f) c.s = c.lmF0s
  hrkF2c : rankKerD (c.b + c.f - 2) (c.s - 1) = c.rkF2c ∧ tH (c.b + c.f - 2) (c.s - 1) = c.lmF2c
  hrkF1c : rankKerD (c.b + c.f - 1) (c.s - 1) = c.rkF1c ∧ tH (c.b + c.f - 1) (c.s - 1) = c.lmF1c

private theorem cau (s f : ℕ) :
    (∑ i ∈ Finset.range f, ((s : ℤ) + 2 * i + 1)) = (f : ℤ) * (s + f) := by
  induction f with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ejY (s J f a : ℕ) :
    6 * (∑ i ∈ Finset.range f, ((s : ℤ) + 2 * i + 1) * ((a : ℤ) * i + ((J : ℤ) + s) + 1)) =
      (s + 1) * (J + s + 1) * f * 6 +
      (2 * (J + s + 1) + a * (s + 1)) * (f * ((f : ℤ) - 1)) * 3 +
      (2 * (a : ℤ)) * (f * ((f : ℤ) - 1) * (2 * f - 1)) := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem car (c : qZ) :
    (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) = c.aiZ := by
  have h := ejY c.s c.J c.f 8
  have heq : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) =
      (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * ((8 : ℕ) * (i : ℤ) + ((c.J : ℤ) + c.s) + 1)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [heq]; unfold qZ.aiZ; dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6 : ℤ) ≠ 0) (by rw [mul_comm, h]; push_cast; ring)).symm

private theorem ej7 (c : qZ) :
    (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) = c.awQ := by
  have h := ejY c.s c.J c.f 6
  have heq : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) =
      (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * ((6 : ℕ) * (i : ℤ) + ((c.J : ℤ) + c.s) + 1)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [heq]; unfold qZ.awQ; dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6 : ℤ) ≠ 0) (by rw [mul_comm, h]; push_cast; ring)).symm

private theorem cPO (c : qZ) (k n T H : ℕ) (B : ℤ) (ht : H ≤ T) (hk : k ≤ c.J + c.s)
    (hsum : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (k * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) = B) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.f) (fun _ => k)) ≤ (n : ℤ) * B := by
  have single : (∑ i : Fin c.f, (((ugH c.s (c.J + c.s) T H i.val).card : ℤ) - (ugN c.s (c.J + c.s) T H k i.val).card)) ≤ B := by
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold ugH ugN; rw [ar8, ar8]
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

private theorem aO0 (c : qZ) (hJs : 4 ≤ c.J + c.s) (n₁ n₂ n₄ T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ud2 (akX n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f)) : ℤ) -
     Fintype.card (ud7 (akX n₁ n₂ n₄) c.s (c.J + c.s) T H (fun _ => c.f) ui7) ≤
     n₁ * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) +
     n₂ * (c.aec * ((T : ℤ) + 1) + c.awQ * H) +
     n₄ * (c.aec * ((T : ℤ) + 1) + c.awQ * H) := by
  have hs3 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (3 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (3 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, cau, car]; unfold qZ.aec; ring
  have hs1 : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
      c.aec * ((T : ℤ) + 1) + c.awQ * H := by
    have hsp : (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * i + 1) * H)) =
        (1 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1)) +
        (H : ℤ) * (∑ i ∈ Finset.range c.f, ((c.s : ℤ) + 2 * i + 1) * (1 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsp, cau, ej7]; unfold qZ.aec; ring
  have a := cPO c 3 n₁ T H _ ht (by omega) hs3
  have b := cPO c 1 n₂ T H _ ht (by omega) hs1
  have d := cPO c 1 n₄ T H _ ht (by omega) hs1
  conv_lhs => rhs; rw [Fintype.card_sigma]
  conv_lhs => lhs; rw [Fintype.card_sigma]
  rw [Fintype.card_sigma, Fintype.card_sigma] at a b d
  simp only [akX, Fintype.sum_sum_type, ui7, Sum.elim_inl, Sum.elim_inr, Nat.cast_add] at a b d ⊢
  rw [add_sub_add_comm, add_sub_add_comm, ← add_assoc]
  exact add_le_add (add_le_add a b) d

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem aRx : 0 < GJ := by decide +kernel

private theorem uxb (c : qZ) (hb : 1 ≤ c.b) {J : Type} [Fintype J] [DecidableEq J]
    (R F B A M : Finset J) (all : B ⊆ A) (full : ∀ i, i ∉ A → (i ∈ F ↔ i ∈ M)) (many : GJ ≤ A.card) :
    c.acP R.card B.card F.card <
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
    Finset.sum_const, smul_eq_mul, qZ.acP]
  have hba : c.b * GJ ≤ c.b * A.card := Nat.mul_le_mul_left c.b many
  have hpos : 1 ≤ c.b * GJ := Nat.mul_pos hb aRx
  have hmA : A.card * (2 * c.b) = 2 * (c.b * A.card) := by ring
  have hmR : R.card * (2 * c.r) = 2 * (c.r * R.card) := by ring
  have hmB : B.card * (2 * c.t) = 2 * (c.t * B.card) := by ring
  have hmF : F.card * (2 * c.f) = 2 * (c.f * F.card) := by ring
  omega

private theorem aHh (b s k r t f l : ℕ) (hk : k ≤ 3)
    (eq : UL (b + r + t + f) k s ≤ l + 2 * r) :
    (2 * (b : ℤ)) + 2 * t + 2 * f + s * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [UL] at eq ⊢ <;> omega

private theorem bGd (c : qZ) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q} {F : biO f}
    {Az : Finset I} (forced : three f ⊆ Az) (cap : ∀ i, f.k i ≤ 3)
    (L : I → ℕ) (low : ∀ i, UL (c.primary f F i marks) (f.k i) c.s ≤
     L i + (if i ∈ regular f then 2 * c.r else 0)) :
    (2 * (c.b : ℤ)) * Az.card + 2 * c.t * (three f).card +
     2 * c.f * (Az ∩ F.Fset).card + c.s * (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤
     ∑ i ∈ Az, (L i : ℤ) := by
  have site (i : I) :
      (2 * (c.b : ℤ)) + (if i ∈ three f then (2 * (c.t : ℤ)) else 0) +
       (if i ∈ F.Fset then (2 * (c.f : ℤ)) else 0) + c.s * (2 * (f.k i : ℤ) - 1) ≤ L i := by
    have h := aHh c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ F.Fset then c.f else 0) (L i) (cap i)
      (by simpa only [qZ.primary, mul_ite, mul_zero] using low i)
    push_cast [mul_ite, mul_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have h := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    ← Finset.mul_sum] at h
  simpa only [nsmul_eq_mul, mul_comm] using h

private theorem ueH (c : qZ) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : biO f)
    (i : I) (hit : i ∈ regular f) : f.k i = 2 ∧
     GU (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ c.primary f F i marks = c.b + c.r ∧ c.abw f F i marks = c.r := by
  obtain ⟨k2, nz⟩ := (Finset.mem_filter.mp hit).2
  have nt : i ∉ three f := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have nf : i ∉ F.Fset := by
    intro h; rw [F.eq_F] at h
    rcases Finset.mem_union.mp h with h₂ | h₁
    · exact nz (F.mem_S2 h₂).2
    · have := F.mem_S14 h₁; omega
  refine ⟨k2, nz, ?_, ?_⟩ <;> simp [qZ.primary, qZ.abw, hit, nt, nf]

private theorem uyf (c : qZ) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : biO f)
    (i : I) (hit : i ∈ F.Fset) : c.abw f F i marks = c.f := by
  have nr : i ∉ regular f := by
    intro h
    obtain ⟨k2, nz⟩ := (Finset.mem_filter.mp h).2
    rw [F.eq_F] at hit
    rcases Finset.mem_union.mp hit with h₂ | h₁
    · exact nz (F.mem_S2 h₂).2
    · have := F.mem_S14 h₁; omega
  simp [qZ.abw, nr, hit]

private theorem uzc {T : Type*} [Fintype T] {a : T → ℕ} {s c_r J q t : ℕ}
    (r : ℕ) (h : ∀ i, a i = r) :
    (∑ i : T, Fintype.card (DG.aap (a i) s c_r J q t)) =
      Fintype.card T * Fintype.card (DG.aap r s c_r J q t) := by
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem uy5 (c : qZ) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : biO f)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1 ≤ s) (hH : H ≤ T) (room : 4 ≤ J + s)
    (height : mixed q f.F ≤ H) (wf : wY - 1 ≤ f.WF) (fy8 : c.aQ2 f F d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
     E.card ≤ (regular f).card * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
     tG Q wY + 2 * c.r * (regular f).card ≤ c.W f F marks + s * (f.WF - (wY - 1)) ∧
     (∀ i, UL (c.primary f F i marks) (f.k i) s ≤ Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
      (if i ∈ regular f then 2 * c.r else 0)) ∧
     ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (ubu f.F z) P = 0 →
      (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
      c.W f F marks < (∑ i, if i ∈ fits then 2 * c.primary f F i marks else 2 * c.abw f F i marks) →
      BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  obtain ⟨r, rmem, ronto⟩ := enum (regular f)
  obtain ⟨e₁, mem₁, onto₁⟩ := enum F.S1
  obtain ⟨e₄, mem₄, onto₄⟩ := enum F.S4
  obtain ⟨e₂, mem₂, onto₂⟩ := enum F.S2
  let e : akX F.S1.card F.S2.card F.S4.card → I := Sum.elim e₁ (Sum.elim e₂ e₄)
  have tails (i : akX F.S1.card F.S2.card F.S4.card) :
      ∃ r : ℕ, r ≤ 5 ∧ ∃ L : Nu K, L ≠ 0 ∧ Pl L 0 (ui7 i) H ∧
       (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 = (X : Nu K) ^ r * L := by
    cases i with
    | inl a => exact ⟨1, by decide, F.tail1 height (e₁ a) (mem₁ a)⟩
    | inr t => cases t with
      | inr cc => exact ⟨1, by decide, F.tail4 height (e₄ cc) (mem₄ cc)⟩
      | inl bb => exact F.tail2 height (e₂ bb) (mem₂ bb)
  choose er erle L Ln Lb Lf using tails
  have budget :
      (∑ i, Fintype.card (FC (c.primary f F i marks) s q T)) +
       (∑ j, Fintype.card (DG.aap (c.primary f F (r j) marks) s c.r J q (T + s * H))) +
       Fintype.card (ud2 (akX F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f)) +
       Fintype.card (SU wY (c.W f F marks - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 4) d.natDegree (TS d)) <
      Fintype.card (SU wY (c.W f F marks) s q T J d.natDegree (TS d)) +
       (∑ i, Fintype.card (FC (c.primary f F i marks - f.k i) (s - 1) q (T - H))) +
       Fintype.card (ud7 (akX F.S1.card F.S2.card F.S4.card) s (J + s) T H (fun _ => c.f) ui7) := by
    rw [uzc (c.b + c.r) (fun i => (ueH c (marks := marks) f F _ (rmem i)).2.2.1), Fintype.card_fin, f.fw]
    exact fy8
  have cover (i : I) (hi : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi; exact ⟨j, hj, rfl⟩
  have HO (i : I) (non : c.abw f F i marks ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.abw f F i marks) ∨ (∃ j, e j = i ∧ c.f = c.abw f F i marks) := by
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
    · simp [qZ.abw, hr, hf] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, qn, qd, Di, seed, wt, ord, van⟩ := diK
    (J := J) (JB := J + s) (by decide : 1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k
    (fun i => c.primary f F i marks) (fun i => c.abw f F i marks)
    (fun _ => c.r) (fun _ => c.f) er cover HO f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  · simpa only [Fintype.card_fin] using Di
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, f.fw,
      mul_comm (regular f).card, mul_assoc] using wt

private theorem uzF (c : qZ) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (F : biO f)
    (T H : ℕ) (cap : ∀ i, f.k i ≤ 3) :
    (∑ i, c.XK q T H (c.primary f F i marks) (f.k i)) =
      let cc := c.XK q T H c.b 2
      let aa := c.XK q T H c.b 1
      2097152 * cc + (count f.k 0 : ℤ) * (c.XK q T H c.b 0 - cc) +
       (count f.k 1 : ℤ) * (aa - cc) +
       (count f.k 3 : ℤ) * (c.XK q T H (c.b + c.t) 3 - cc) +
       ((regular f).card : ℤ) * (c.XK q T H (c.b + c.r) 2 - cc) +
       (F.S2.card : ℤ) * (c.XK q T H (c.b + c.f) 2 - cc) +
       (F.S14.card : ℤ) * (c.XK q T H (c.b + c.f) 1 - aa) := by
  let cc := c.XK q T H c.b 2
  let aa := c.XK q T H c.b 1
  have term (i : I) :
      c.XK q T H (c.primary f F i marks) (f.k i) =
      cc + (if f.k i = 0 then c.XK q T H c.b 0 - cc else 0) +
       (if f.k i = 1 then aa - cc else 0) + (if f.k i = 3 then c.XK q T H (c.b + c.t) 3 - cc else 0) +
       (if i ∈ regular f then c.XK q T H (c.b + c.r) 2 - cc else 0) +
       (if i ∈ F.S2 then c.XK q T H (c.b + c.f) 2 - cc else 0) +
       (if i ∈ F.S14 then c.XK q T H (c.b + c.f) 1 - aa else 0) := by
    have hi := cap i
    by_cases deep : i ∈ F.S2
    · obtain ⟨kd, ex⟩ := F.mem_S2 deep
      have nr : i ∉ regular f := fun h => (Finset.mem_filter.mp h).2.2 ex
      have ns : i ∉ F.S14 := fun h => (by decide : (2 : ℕ) ≠ 1) (kd.symm.trans (F.mem_S14 h))
      simp [qZ.primary, F.eq_F, three, kd, nr, deep, ns, cc]
    by_cases sh : i ∈ F.S14
    · have kd := F.mem_S14 sh
      simp [qZ.primary, F.eq_F, three, regular, kd, deep, sh, cc, aa] <;> ring
    interval_cases k : f.k i <;>
      simp [qZ.primary, F.eq_F, regular, three, deep, sh, k, cc, aa] <;>
      split_ifs <;> simp_all [Finset.mem_filter]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ahk.ahW, count]
  rfl

private theorem uzH {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} (cap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + tM f = 2097152 := by
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card; intro i hi
    obtain ⟨hu, hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hok.1⟩
  have part := ucg.aUN (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, ahk.ahW, mul_one] at part
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
  unfold tM; omega

private theorem uzJ (c : qZ) (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (_lo : 5 * q ≤ H) (hi : H ≤ 42 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E f r₄ tau : ℤ) (positive : c.ai0 q t n₀ n₁ n₃ E f r₄ tau) :
    0 < c.KX q H h t n₀ n₁ n₃ E f r₄ tau := by
  obtain ⟨_, _, p₀, p₁, p₂⟩ := positive
  have eq : 37 * (q : ℤ) * c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
      (42 * (q : ℤ) - H) * c.KX q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
      ((H : ℤ) - 5 * q - h) * c.KX q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
      h * c.KX q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau := by
    unfold qZ.KX qZ.afL qZ.afK qZ.bN3 qZ.UC
    push_cast; ring
  have qp : 0 < q := by omega
  have a : 0 ≤ 42 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have cc : 0 ≤ (h : ℤ) := by omega
  by_contra! jR
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 37 * (q : ℤ)) jR
  rcases (show 0 < 42 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p₀; have bp := mul_nonneg b p₁.le; have cp := mul_nonneg cc p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_pos e p₁; have cp := mul_nonneg cc p₂.le; omega
  · have ap := mul_nonneg a p₀.le; have bp := mul_nonneg b p₁.le; have cp := mul_pos e p₂; omega

private theorem fRA (A b r t f n0 n1 n3 nE nF nR : ℕ) (hA : 0 < A) (hb : 1 ≤ b)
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

private theorem ej1 (c : qZ) (q T H M : ℤ) (hM : 0 < M) (h0 : 0 ≤ H) (hH : H ≤ M)
    (hl : qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.aec * (T + 1) + c.awQ * 0) + c.r4K * (T + 1) ≤
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.aec * (T + 1) + c.aiZ * 0))
    (hr : qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.aec * (T + 1) + c.awQ * M) + c.r4K * (T + 1) ≤
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.aec * (T + 1) + c.aiZ * M)) :
    qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H) + c.r4K * (T + 1) ≤
    qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H) := by
  have h1 := mul_nonneg (show 0 ≤ M - H by omega) (sub_nonneg.mpr hl)
  have h2 := mul_nonneg h0 (sub_nonneg.mpr hr)
  have hsum : M * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H) + c.r4K * (T + 1))) =
      (M - H) * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0 - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.aec * (T + 1) + c.aiZ * 0)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0 - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.aec * (T + 1) + c.awQ * 0) + c.r4K * (T + 1))) +
      H * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.aec * (T + 1) + c.aiZ * M)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.aec * (T + 1) + c.awQ * M) + c.r4K * (T + 1))) := by
    unfold qZ.UC; ring
  have hnn : 0 ≤ M * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H) + c.r4K * (T + 1))) := by
    rw [hsum]; exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)

theorem uzX {c : qZ} (P : Cert c) {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (F : biO f) (r4Val : ℤ) (hr4 : r4Val * c.r4K = (F.S2.card : ℤ) * c.r4K)
    (wfLo : 5242874 ≤ f.WF) (height : mixed q f.F ≤ 42 * q)
    (cap : ∀ i, f.k i ≤ 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : c.ai0 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3)
      (tM f) F.Fset.card r4Val d.natDegree) : c.ajm f F d marks := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, hsum12, haux30, _, hJ43s, hs24k, _, h2br, hrle, hcapT, httA, _, _, _, _, huzhAll, hsub2⟩ := hok
  have hs1 : 1 ≤ c.s := by omega
  have hJ4 : 4 ≤ c.J := by omega
  have hJs4 : 4 ≤ c.J + c.s := by omega
  let H := mixed q f.F
  let h := TS d
  let T := c.ad0 q
  let tau := d.natDegree
  let t : ℤ := (f.WF : ℤ) - 5242874
  let n₀ := count f.k 0; let n₁ := count f.k 1; let n₃ := count f.k 3
  let nR := (regular f).card; let nF := F.Fset.card
  let nE := tM f; let wt := c.W f F marks
  have part : n₀ + n₁ + n₃ + nR + nE = 2097152 := uzH cap
  have intPart : (n₀ : ℤ) + n₁ + n₃ + nR + nE = 2097152 := by exact_mod_cast part
  have weight : (wt : ℤ) = c.OO n₀ n₁ n₃ nE nF :=
    fRA GJ c.b c.r c.t c.f n₀ n₁ n₃ nE nF nR aRx hb1 part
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
    dsimp only [T, qZ.ad0]; omega
  have cT : q * (c.J - 4 + (c.s - 1)) + h * (c.s - 1) ≤ T - H + 1 := by
    have h1 : q * (c.J - 4 + (c.s - 1)) ≤ q * (c.J + c.s) := Nat.mul_le_mul_left q (by omega)
    have h2 : h * (c.s - 1) + H ≤ 42 * q * c.s := by
      have hhs : h * (c.s - 1) ≤ (42 * q) * (c.s - 1) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (42 * q) * (c.s - 1) + 42 * q = 42 * q * c.s := by
        cases hcs : c.s with | zero => omega | succ n => simp [Nat.mul_succ]
      omega
    have h3 : q * (c.J + c.s) + 42 * q * c.s = (c.J + 43 * c.s) * q := by ring
    have h4 : (c.J + 43 * c.s) * q ≤ c.aux1 * q := Nat.mul_le_mul_right q hJ43s
    dsimp only [T, qZ.ad0]; omega
  have src := (ufl 1048575 wt c.s q T c.J tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (ufl 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  have hupv : ag4 1048575 wt c.s q T c.J tau h 1 = c.afL q h wt tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s + c.J + 1 = c.J + c.s + 1 := by omega
    rw [← hidx, P.hufc]
    dsimp only [qZ.afL, T, qZ.ad0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  have hupn : ag4 1048575 (wt - f.WF) (c.s - 1) q (T - H) (c.J - 4) tau h 2 = c.afK q H h wt f.WF tau := by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx : c.s - 1 + (c.J - 4) + 1 = c.J - 4 + (c.s - 1) + 1 := by omega
    rw [← hidx, P.hufa]
    dsimp only [qZ.afK]
    rw [Nat.cast_sub hW, Nat.cast_sub hT]
    dsimp only [T, qZ.ad0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul]
  rw [hupv] at src; rw [hupn] at cof
  have hseedEq (i : I) : (Fintype.card (FC (c.primary f F i marks) c.s q T) : ℤ) -
      Fintype.card (FC (c.primary f F i marks - f.k i) (c.s - 1) q (T - H)) =
      c.XK q T H (c.primary f F i marks) (f.k i) := by
    have hm : c.primary f F i marks ≤ 12000 := by unfold qZ.primary; split_ifs <;> omega
    have a3M := Nat.sub_le (c.primary f F i marks) (f.k i)
    have hp1 : q * (c.s + 2 * c.primary f F i marks) ≤ T + 1 := by
      have h1 : q * (c.s + 2 * c.primary f F i marks) ≤ q * (c.s + 24000) := Nat.mul_le_mul_left q (by omega)
      have h2 : q * (c.s + 24000) ≤ q * c.aux1 := Nat.mul_le_mul_left q hs24k
      dsimp only [T, qZ.ad0]; rw [Nat.mul_comm c.aux1 q]; omega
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
      dsimp only [T, qZ.ad0]; omega
    have a := TB (c.primary f F i marks) c.s q T hp1
    have b := TB (c.primary f F i marks - f.k i) (c.s - 1) q (T - H) hp2
    unfold qZ.XK; zify [hT] at a b; omega
  have p := uzF c (marks := marks) f F T H cap
  have hpSum : ((∑ i, Fintype.card (FC (c.primary f F i marks) c.s q T) : ℕ) : ℤ) -
      ((∑ i, Fintype.card (FC (c.primary f F i marks - f.k i) (c.s - 1) q (T - H)) : ℕ) : ℤ) =
      ∑ i, c.XK q T H (c.primary f F i marks) (f.k i) := by
    simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, hseedEq]
  rw [← hpSum] at p
  have ex := aO0 c hJs4 F.S1.card F.S2.card F.S4.card T H hT
  have rr : (Fintype.card (DG.aap (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) =
      (c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1) - c.ttB * q := by
    have hcap2 : q * (c.J + 4 * c.s) ≤ T + c.s * H + 1 := by
      rcases hq with rfl | rfl <;> dsimp only [T, qZ.ad0] <;> omega
    have rcpt := DG.uvV (c.b + c.r) c.s c.r c.J q (T + c.s * H) h2br hrle hcap2
    rw [P.husd, ← httA] at rcpt
    have hrcpt : (6 : ℤ) * (Fintype.card (DG.aap (c.b + c.r) c.s c.r c.J q (T + c.s * H)) : ℤ) +
        (q : ℤ) * (6 * (c.ttB : ℤ)) = 6 * ((c.ttA : ℤ) * ((T : ℤ) + c.s * H + 1)) := by
      exact_mod_cast rcpt
    linarith only [hrcpt]
  have positive := uzJ c q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF r4Val tau pass
  have hpcC : c.XK q T H c.b 2 = qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB2.1, P.hrkB2.2]
  have hpcA : c.XK q T H c.b 1 = qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB1.1, P.hrkB1.2]
  have hpc0 : c.XK q T H c.b 0 = qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H := by
    unfold qZ.XK qZ.UC; simp only [Nat.sub_zero]; rw [P.hrkB0s.1, P.hrkB0s.2, P.hrkB0c.1, P.hrkB0c.2]
  have hpc3 : c.XK q T H (c.b + c.t) 3 = qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkT0s.1, P.hrkT0s.2, P.hrkT3c.1, P.hrkT3c.2]
  have hpcR : c.XK q T H (c.b + c.r) 2 = qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkR0s.1, P.hrkR0s.2, P.hrkR2.1, P.hrkR2.2]
  have hpcF2 : c.XK q T H (c.b + c.f) 2 = qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkF0s.1, P.hrkF0s.2, P.hrkF2c.1, P.hrkF2c.2]
  have hpcF1 : c.XK q T H (c.b + c.f) 1 = qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H := by
    unfold qZ.XK qZ.UC; rw [P.hrkF0s.1, P.hrkF0s.2, P.hrkF1c.1, P.hrkF1c.2]
  rw [hpcC, hpcA, hpc0, hpc3, hpcR, hpcF2, hpcF1] at p
  have huzh : qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * ((T : ℤ) + 1) + c.awQ * H) + c.r4K * ((T : ℤ) + 1) ≤
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) := by
    obtain ⟨u10, u142, u20, u284⟩ := huzhAll
    rcases hq with rfl | rfl
    · dsimp only [T, qZ.ad0] at *; push_cast at *
      exact ej1 c 1 (c.aux1 * 1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 u142
    · dsimp only [T, qZ.ad0] at *; push_cast at *
      exact ej1 c 2 (c.aux1 * 2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 u284
  have deepBound := mul_le_mul_of_nonneg_left huzh (Int.natCast_nonneg F.S2.card)
  have huf7_ge : c.awQ ≤ c.aiZ := by
    have h1 := car c; have h2 := ej7 c
    rw [← h1, ← h2]
    apply Finset.sum_le_sum; intro i _
    have hs0 : (0 : ℤ) ≤ (c.s : ℤ) + 2 * i + 1 := by positivity
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    nlinarith only [hs0, hi0]
  have hufr_nn : 0 ≤ c.aec := by unfold qZ.aec; positivity
  have hn := mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (sub_nonneg.mpr huf7_ge) (Int.natCast_nonneg H))
  have ht4 := mul_nonneg (Int.natCast_nonneg F.S4.card) (mul_nonneg (by linarith only [hufr_nn] : 0 ≤ 2 * c.aec) (by positivity : (0 : ℤ) ≤ (T : ℤ) + 1))
  unfold qZ.ajm qZ.aQ2
  rw [← Int.ofNat_lt, ← sub_pos]
  simp only [Nat.cast_add, Nat.cast_mul, uf2 _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
  rw [rr]
  unfold qZ.KX qZ.bN3 at positive
  have hRegEq : (2097152 : ℤ) - n₀ - n₁ - n₃ - nE = nR := by omega
  have htEq : t + 5242874 = (f.WF : ℤ) := by dsimp only [t]; ring
  rw [← weight, hRegEq, htEq] at positive
  have hFsplit : (nF : ℤ) = F.S2.card + F.S14.card := by dsimp only [nF]; rw [F.card_F, Nat.cast_add]
  have hSsplit : (F.S14.card : ℤ) = F.S1.card + F.S4.card := by rw [F.card_S14, Nat.cast_add]
  rw [hFsplit] at positive
  have hpos_r4 : r4Val * (c.r4K * ((T : ℤ) + 1)) = (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) := by
    have : r4Val * (c.r4K * ((T : ℤ) + 1)) = (r4Val * c.r4K) * ((T : ℤ) + 1) := by ring
    rw [this, hr4]; ring
  have hpos_rw : (F.S2.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) +
      (F.S14.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) -
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) =
      (F.S2.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) -
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) +
      (F.S1.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) +
      (F.S4.card : ℤ) * (c.aec * ((T : ℤ) + 1) + c.awQ * H) +
      (F.S4.card : ℤ) * ((2 * c.aec) * ((T : ℤ) + 1)) +
      (F.S4.card : ℤ) * ((c.aiZ - c.awQ) * H) := by
    rw [hSsplit]; ring
  have hpos_f1 : ((F.S2.card : ℤ) + F.S14.card) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) =
      (F.S2.card : ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      (F.S14.card : ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) := add_mul ..
  have hpos_f2 : ((F.S2.card : ℤ) + F.S14.card) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) =
      (F.S2.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) +
      (F.S14.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) := add_mul ..
  have hdb_l : (F.S2.card : ℤ) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
        (c.aec * ((T : ℤ) + 1) + c.awQ * H) + c.r4K * ((T : ℤ) + 1)) =
      (F.S2.card : ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H) +
      (F.S2.card : ℤ) * (c.aec * ((T : ℤ) + 1) + c.awQ * H) +
      (F.S2.card : ℤ) * (c.r4K * ((T : ℤ) + 1)) := by ring
  have hdb_r : (F.S2.card : ℤ) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
        (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H)) =
      (F.S2.card : ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H - qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      (F.S2.card : ℤ) * (3 * c.aec * ((T : ℤ) + 1) + c.aiZ * H) := mul_add ..
  dsimp only [T, H, h, tau, n₀, n₁, n₃, nR, nF, nE, wt, qZ.ad0, wY] at src cof p ex positive deepBound hn ht4 hpos_r4 hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  push_cast at src cof p ex positive deepBound hn ht4 hpos_r4 hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r ⊢
  linarith only [src, cof, p, ex, positive, deepBound, hn, ht4, hpos_r4, hpos_rw, hpos_f1, hpos_f2, hdb_l, hdb_r]

theorem btk {c : qZ} (P : Cert c) (gb : ℤ)
    (hgb : (c.s : ℤ) * (gb - 1) + 2 * (c.f : ℤ) * c.finCap ≤ c.pGap + 1)
    {u₀ u₁ : I → K} {q : ℕ} {marks : Bool} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (F : biO f) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ c.wfHi)
    (height : mixed q f.F ≤ 42 * q) (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (threeCap : (three f).card ≤ c.threeCap) (finCap : F.Fset.card ≤ c.finCap)
    (S : Finset K) (P_ : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (Hz f z (P_ z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < gb)
    (fy8 : c.ajm f F den marks) :
    PC u₀ u₁ q S P_ Az
     (5940000000000000000 * q - 500000000 * q - acI q - acH q) := by
  have hok := of_decide_eq_true P.hok
  obtain ⟨hb1, hs2, hJ5, hJs5, _, haux30, hseed, _, _, hpDeg, _, _, _, _, hwtB, hbud1, _, hbud2, _, _⟩ := hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs4 : 4 ≤ c.J + c.s := by omega
  have many : ∀ z ∈ S, GJ ≤ (Az z).card := by
    intro z hz; obtain ⟨d⟩ := native z hz
    exact (by decide : GJ ≤ ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H := mixed q f.F
  have hT : H ≤ c.ad0 q := height.trans (Nat.mul_le_mul_right q (by omega))
  have wf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q', E', qn', qd', loss', zcap', weight', order', root'⟩ := uy5 c f F den red
    c.s c.J (c.ad0 q) H hs1 hT hJs4 le_rfl wf fy8
  have qw' : tG Q' wY ≤ c.pWt := by
    have k2Q := weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right wfHi 1048574)) _)
    have hpos : 1 ≤ 2 * (c.b * GJ + (c.r * (regular f).card + c.t * (three f).card) + c.f * F.Fset.card) := by
      have : 1 ≤ c.b * GJ := Nat.mul_pos hb1 aRx; omega
    have hpos2 : 1 ≤ 2 * (c.b * GJ + c.t * c.threeCap + c.f * c.finCap) := by
      have : 1 ≤ c.b * GJ := Nat.mul_pos hb1 aRx; omega
    have hmt : c.t * (three f).card ≤ c.t * c.threeCap := Nat.mul_le_mul_left c.t threeCap
    have hmf : c.f * F.Fset.card ≤ c.f * c.finCap := Nat.mul_le_mul_left c.f finCap
    have hregc : 2 * c.r * (regular f).card = 2 * (c.r * (regular f).card) := by ring
    unfold qZ.W qZ.acP at k2Q; omega
  have zc' (j a : ℕ) : ((Q'.coeff j).coeff a).natDegree ≤ c.azc q := by
    refine (zcap' j a).trans ?_
    unfold qZ.ad0 qZ.azc
    have h1 : c.s * H ≤ c.s * (42 * q) := Nat.mul_le_mul_left c.s height
    have h2 : c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q := by ring
    exact (Nat.add_le_add_left h1 _).trans (h2 ▸ Nat.mul_le_mul_right q hseed)
  have van' (z : K) (hz : z ∈ S) (he : z ∉ E') : BCHKSSubstitutionVanish.triEval Q' z (P_ z) = 0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P_ z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (ubu f.F z) (P_ z) = 0 := by
      rw [← d.message, ← d.aed]; unfold lY.kA.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P_ z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [ubx.udz, ← d.fitSet, d.fullFits, d.message, d.received]
    have hup : three f ⊆ Az z := by
      intro i hi; rw [← d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    exact root' z he (P_ z) (Az z) pd onF fit (uxb c hb1 (regular f) F.Fset (three f) (Az z) F.Fset hup (fun _ _ => Iff.rfl) (many z hz))
  have OT (z : K) (hz : z ∈ S) :
      (c.s : ℤ) * G_val f.WF f.k (Az z) + 2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) ≤ c.pGap + 1 := by
    have hg1 : G_val f.WF f.k (Az z) ≤ gb - 1 := by have := gap z hz; omega
    have h1 : (c.s : ℤ) * G_val f.WF f.k (Az z) ≤ (c.s : ℤ) * (gb - 1) :=
      mul_le_mul_of_nonneg_left hg1 (Int.natCast_nonneg c.s)
    have h2 : 2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) ≤ 2 * (c.f : ℤ) * c.finCap := by
      have hf1 : (F.Fset.card : ℤ) - (Az z ∩ F.Fset).card ≤ (c.finCap : ℤ) := by omega
      exact mul_le_mul_of_nonneg_left hf1 (by positivity)
    linarith only [h1, h2, hgb]
  have deficit' (z : K) (hz : z ∈ S) :
      (tG Q' wY : ℤ) - (∑ i ∈ Az z, (Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (ubx.A : ℤ)) ≤ c.pGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z) = (f.WF : ℤ) - 1048574 - ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) := uld.uz9 d cap
    have forced : three f ⊆ Az z := by
      intro i hi; rw [← d.fitSet]; exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have hord := bGd c (marks := marks) (F := F) forced cap (fun i => Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order'
    have hsp : 1 ≤ 2 * (c.b * GJ + (c.r * (regular f).card + c.t * (three f).card) + c.f * F.Fset.card) := by
      have : 1 ≤ c.b * GJ := Nat.mul_pos hb1 aRx; omega
    have hraw : tG Q' wY + 2 * c.r * (regular f).card ≤ c.W f F marks + c.s * (f.WF - 1048574) := weight'
    unfold qZ.W qZ.acP at hraw
    have hwf1 : 1048574 ≤ f.WF := wf
    zify [hsp, hwf1] at hraw
    have hcr := OT z hz
    have hraw_ex : ((2 * ((c.b : ℤ) * 1476421 + ((c.r : ℤ) * (regular f).card + (c.t : ℤ) * (three f).card) + (c.f : ℤ) * F.Fset.card) - 1) : ℤ) =
        2 * (c.b : ℤ) * 1476421 + 2 * (c.r : ℤ) * (regular f).card + 2 * (c.t : ℤ) * (three f).card + 2 * (c.f : ℤ) * F.Fset.card - 1 := by ring
    have h2b : 2 * (c.b : ℤ) * (Az z).card - 2 * (c.b : ℤ) * 1476421 = 2 * (c.b : ℤ) * ((Az z).card - (GJ : ℤ)) := by
      have : (GJ : ℤ) = 1476421 := rfl; rw [this]; ring
    have h2f : 2 * (c.f : ℤ) * F.Fset.card - 2 * (c.f : ℤ) * (Az z ∩ F.Fset).card =
        2 * (c.f : ℤ) * ((F.Fset.card : ℤ) - (Az z ∩ F.Fset).card) := by ring
    have hsc : (c.s : ℤ) * ((f.WF : ℤ) - 1048574) - (c.s : ℤ) * (∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1)) =
        (c.s : ℤ) * G_val f.WF f.k (Az z) := by rw [ch]; ring
    have hdef : (tG Q' wY : ℤ) - (∑ i ∈ Az z, (Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (c.b : ℤ) * ((Az z).card - (GJ : ℤ)) ≤ c.pGap := by
      linarith only [hraw, hraw_ex, h2b, h2f, hsc, hcr, hord]
    have hA : (GJ : ℤ) ≤ (ubx.A : ℤ) := by decide
    have dLU : (0 : ℤ) ≤ 2 * (c.b : ℤ) := by positivity
    nlinarith only [hdef, hA, dLU]
  have hallow : uhe.ail c.b c.pDeg c.pWt c.pGap q (c.azc q) (c.axv q) (c.usQ q) = true := by
    rcases hq with rfl | rfl
    · exact P.hallow1
    · exact P.hallow2
  have ticket : adN u₀ u₁ q (S \ E') P_ Az (c.axv q) :=
    adN.lineOrder Q' c.b c.pDeg (c.azc q) c.pWt c.pGap (c.usQ q) hallow qn' (qd'.trans hpDeg) zc' qw'
      (fun z hz => van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit' z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E', 1, fun _ => S \ E', fun _ => c.axv q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E'
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hreg : (regular f).card ≤ 2097152 := (Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
    have hlos : E'.card ≤ 2097152 * (42 * q) := loss'.trans (Nat.mul_le_mul hreg height)
    have huzL : 2097152 * (42 * q) + c.axv q ≤
        5940000000000000000 * q - 500000000 * q - acI q - acH q := by
      unfold acI acH qZ.axv
      rcases hq with rfl | rfl <;> omega
    exact (Nat.add_le_add_right hlos _).trans huzL

theorem uyg {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ aWN f) :
    ∃ L : Nu K, L ≠ 0 ∧ Pl L 0 3 H ∧
     (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Nu K) ^ 1 * L := by
  have k := (uir.mp hi).1
  obtain ⟨L, n, b, e⟩ := cMd f height i hi
  rw [k] at e
  exact ⟨L, n, b, e⟩

noncomputable def bOV {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : biO f where
  Fset := uoD f
  S1 := uzf f
  S2 := upS f
  S4 := usc f
  S14 := uy4 f
  eq_F := hCq
  card_F := ltA
  card_S14 := mfS
  sdiff_S1 h₁ t := Finset.mem_sdiff.mpr ⟨h₁, t⟩
  mem_S2 h := let ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp h).2; ⟨kd, ex⟩
  mem_S14 h := (uir.mp (Finset.mem_inter.mp h).2).1
  van_S1 h := (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  van_S4 h := (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  tail1 height i hi := uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  tail2 height i hi := uxN f height i (Finset.mem_inter.mp hi).2
  tail4 height i hi := by
    have h2 := (Finset.mem_inter.mp hi).2
    obtain ⟨L, n, b, h⟩ := cpe f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L, n, b, h⟩

end ProximityPrize.SubmissionBinaryLower.ufn.agG

namespace ProximityPrize.SubmissionBinaryLower.ufn.cv9
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ejL:oN 1048575 2529 4954 2529 = ![3199185,5391693120,0,5653591917457440,10720623673478670600,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejK:oN 1048575 2529 4954 4955 = ![9335752,28351657944,0,29728829274628107,103954036538880454569,0,0,0]:=by
 apply Iq 1048575 2529 4954 2529 1213 0 2530 0 2529 0 0 (by decide) _ _ ejL
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem fyD:oN 1048575 2529 4954 7483 = ![12533672,46891597880,2697444256,49169341401326187,217851890451719851905,17589556837177109016,16774729469248,3411590625024]:=by
 apply Iq 1048575 2529 4954 4955 1264 1 2529 2 2527 2 (-2) (by decide) _ _ ejK
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:oN 1048575 2529 4954 7484 = ![12533673,46891605363,2697446785,49169349247810383,217851949166961090573,17589576680935640700,16774748393755,3411597020865]:=by
 rw[show (7484:ℕ)=7483+1 by decide,Xp,fyD]
 decide +kernel
private theorem ejJ:oN 1048575 2528 4950 2529 = ![3199185,5391693120,0,5653591917457440,10720623673478670600,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejI:oN 1048575 2528 4950 4951 = ![9323212,28292492692,0,29666790089427916,103657069064968050448,0,0,0]:=by
 apply Iq 1048575 2528 4950 2529 1211 0 2528 0 2529 0 0 (by decide) _ _ ejJ
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem VA:oN 1048575 2528 4950 7479 = ![12518604,46803931956,2694248864,49077417130375644,217295683471303167336,17556010553643863288,16742737202016,3406205325216]:=by
 apply Iq 1048575 2528 4950 4951 1264 1 2527 2 2527 2 (-2) (by decide) _ _ ejI
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : agG.qZ :=
 ⟨1547,2529,1033,385,231,4954,15070,16024878885,199495019,931209488,931315706,5939900000000000000,5560992,37317,35050,307232,
  ⟨true,620,11027862517,93,188,427658,6377505087,17403270452,0,0⟩,⟨true,620,11027862517,93,188,427658,6377505087,31618867501,0,0⟩,
  12533673,46891605363,2697446785,49169349247810383,217851949166961090573,17589576680935640700,16774748393755,3411597020865,12518604,46803931956,2694248864,49077417130375644,217295683471303167336,17556010553643863288,16742737202016,3406205325216,3466748,46244705606,3635005445,7638590330510,3640109564,7651418224541,3645217758,7664260719297,3646415136,7668522985851,11262812603,30590191121050,11285839170,30671616346840,5926117946,13796363896581,5904009925,13731654870190,4938066959,11048531283132,4924337104,11009712392356,4930409113,11026176738052⟩
private theorem cert : agG.Cert cfg :=
 ⟨Vi,VA,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev an8 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (uoD f).card (upS f).card tau
abbrev ajm {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f (agG.bOV f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 agG.uzX cert hq f (agG.bOV f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem Xj : cfg.agN 7846486725 2529 7841243850 2528 8900762605 (-2066) (-1296) 462 = true := by decide +kernel
private theorem acz : cfg.DN 1 5 0 (-3067532277584330055746) 11657395967308380 18120672284242708 8607100571408428 (-10018682329339562) (-898881813332702) 402186827505386 572194707448896 (-2977915840324950) = true := by decide +kernel
private theorem acA : cfg.DN 1 42 0 (-3068336315442901175650) 11657395504120032 18120927827155478 8607356492327554 (-10018237282019190) (-898625514708770) 401907626160656 572194707448896 (-2978015527532918) = true := by decide +kernel
private theorem acB : cfg.DN 1 42 37 (-3068670181723394682132) 11657295816912064 18121172282632560 8607600947804636 (-10018083935311398) (-898381059231688) 401852960899082 572194707448896 (-2977816034793905) = true := by decide +kernel
private theorem acC : cfg.DN 2 10 0 (-6135064551874568218099) 23314791922098156 36241344549026096 17214201133573924 (-20037364647920288) (-1797763625700098) 804373654578802 1144389414283328 (-5955831677451979) = true := by decide +kernel
private theorem acD : cfg.DN 2 84 0 (-6136672627591710457907) 23314790995721460 36241855634851636 17214712975412176 (-20036474553279544) (-1797251028452234) 803815251889342 1144389414283328 (-5956031051867915) = true := by decide +kernel
private theorem acE : cfg.DN 2 84 74 (-6137340360152697470871) 23314591621305524 36242344545805800 17215201886366340 (-20036167859863960) (-1796762117498070) 803705921366194 1144389414283328 (-5955632066389889) = true := by decide +kernel
theorem bNM (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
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
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 275145000000)
 (fc : f ≤ exc+m)
 (ehi : exc ≤ 3000)
 (ghi : t+4*n+2*m-2*v-234963 ≤ 72480)
 (sz : 0 ≤ z)
 (ratio : (t < 240000) ∨ (9*t+5*z ≤ 2097152+38*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 318118 ∧
 v ≤ 37317 ∧
 f ≤ 35050 ∧
 t+4*n+2*m-2*v-234963 ≤ 72480 ∧
 cfg.ai0 q t n m v exc f exc z := by
 refine ⟨?_,?_,?_,?_,?_⟩
 . linarith only[hn,hm,first,pair,kcap,rdom,ef]
 . linarith only[hn,first,pair,odd,kcap,rdom,ef]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
   . linarith only[hn,third,rdom,ef,fc,ehi,ghi,ratio1]
 . linarith only[ghi]
 . rcases hq with rfl|rfl
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,ghi]
     . apply agG.agm Xj
       linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,ghi]
     . rw [agG.CI acz]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
     . rw [agG.CI acA]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
     . rw [agG.CI acB]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,ghi]
     . apply agG.agm Xj
       linarith only[hn,pair,odd,cash,kcap,rdom,ef,ehi,ghi]
     . rw [agG.CI acC]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
     . rw [agG.CI acD]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
     . rw [agG.CI acE]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,nf,cash,kcap,rdom,ef,fc,ehi,ghi,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,ghi,ratio1]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5560992)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:tM f+3*(three f).card≤299640)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤37317) (finiteCap:(uoD f).card≤35050)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72481)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 agG.btk cert 72481 (by decide) hq f (agG.bOV f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.cv9
namespace ProximityPrize.SubmissionBinaryLower.ufn.cuR
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ejL:oN 1048575 2846 5777 2846 = ![4051281,7683929630,0,8057172669812435,17194006477379736290,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejK:oN 1048575 2846 5777 5778 = ![12397219,43667440584,0,45788570794219329,186142258459259989764,0,0,0]:=by
 apply Iq 1048575 2846 5777 2846 1466 0 2847 0 2846 0 0 (by decide) _ _ ejL
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:oN 1048575 2846 5777 8624 = ![16447077,70907459994,3843989744,74351766463129026,380173961910592947789,29022122072041638456,27677686647648,5470957896560]:=by
 apply Iq 1048575 2846 5777 5778 1423 1 2846 2 2844 2 (-2) (by decide) _ _ ejK
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ejJ:oN 1048575 2845 5773 2846 = ![4051281,7683929630,0,8057172669812435,17194006477379736290,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejI:oN 1048575 2845 5773 5774 = ![12382905,43589063990,0,45706387081696835,185684814162812082050,0,0,0]:=by
 apply Iq 1048575 2845 5773 2846 1464 0 2845 0 2846 0 0 (by decide) _ _ ejJ
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem nWO:oN 1048575 2845 5773 8618 = ![16429917,70792404152,3839939886,74231121816233225,379331534340673517915,28973426555382856395,27631246928808,5463273966930]:=by
 apply Iq 1048575 2845 5773 5774 1422 1 2844 2 2844 2 (-2) (by decide) _ _ ejI
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem VA:oN 1048575 2845 5773 8619 = ![16429917,70792404152,3839939886,74231121816233225,379331534340673517915,28973426555382856395,27631246928808,5463273966930]:=by
 rw[show (8619:ℕ)=8618+1 by decide,Xp,nWO]
 decide +kernel
private abbrev cfg : agG.qZ :=
 ⟨1814,2846,1032,468,199,5777,17161,18051470721,249842603,743937958,744057490,5939900000000000000,5501848,5551,39703,265072,
  ⟨true,777,10898859376,106,154,427692,7982414124,18879176348,0,0⟩,⟨true,777,10898859376,106,154,427692,7982414124,33768228640,0,0⟩,
  16447077,70907459994,3843989744,74351766463129026,380173961910592947789,29022122072041638456,27677686647648,5470957896560,16429917,70792404152,3839939886,74231121816233225,379331534340673517915,28973426555382856395,27631246928808,5463273966930,4089816,61900222924,5666346574,13640931631523,5673148950,13660597349490,5679955985,13680282365035,5681602190,13686957177575,15347619930,46376430148005,15375961822,46487778312781,9396753422,25219496903048,9366872320,25118228975270,7130630441,18005150657054,7113100056,17949182722155,7120849274,17972911850773⟩
private theorem cert : agG.Cert cfg :=
 ⟨Vi,VA,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev an8 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (uoD f).card (upS f).card tau
abbrev ajm {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f (agG.bOV f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 agG.uzX cert hq f (agG.bOV f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem Xj : cfg.agN 9041862225 2846 9036619350 2845 9684977115 (-2064) (-1128) 398 = true := by decide +kernel
private theorem acz : cfg.DN 1 5 0 (-3227941102098278674772) 12222768044965666 19455983204411532 9327999193029842 (-10604965619940500) (-793052843091632) 400237062454130 394394245336096 (-3012815854740412) = true := by decide +kernel
private theorem acA : cfg.DN 1 42 0 (-3228991404989999902318) 12222767437058737 19456305223250870 9328321715589770 (-10604347432024408) (-792729817155880) 399948882306376 394394245336096 (-3012957932516194) = true := by decide +kernel
private theorem acB : cfg.DN 1 42 37 (-3229385809544135300283) 12222625359282955 19456614502806614 9328630995145514 (-10604178407150920) (-792420537600136) 399889244097468 394394245336096 (-3012673627119884) = true := by decide +kernel
private theorem acC : cfg.DN 2 10 0 (-6455882199857643404612) 24445536073501415 38911966382670298 18655998373520988 (-21209931225625732) (-1586105685117208) 800474124370164 788788490142048 (-6025631705430966) = true := by decide +kernel
private theorem acD : cfg.DN 2 84 0 (-6457982805641085859704) 24445534857687557 38912610420348974 18656643418640844 (-21208694849793548) (-1585459633245704) 799897764074656 788788490142048 (-6025915860982530) = true := by decide +kernel
private theorem acE : cfg.DN 2 84 74 (-6458771614749356655634) 24445250702135993 38913228979460462 18657261977752332 (-21208356800046572) (-1584841074134216) 799778487656840 788788490142048 (-6025347250189910) = true := by decide +kernel
theorem bNM (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
 (hn : 0 ≤ n)
 (hv : 0 ≤ v)
 (third : 6*v ≤ e+2*t+2*(n+m))
 (odd : 5*v+z ≤ e+2*t+3*(n+m))
 (nf : 0 ≤ f)
 (cash : exc ≤ f)
 (rdom : e ≤ 2*t-1048576)
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 275145000000)
 (fc : f ≤ exc+m)
 (ehi : exc ≤ 3000)
 (glo : 72480 ≤ t+4*n+2*m-2*v-234963)
 (sz : 0 ≤ z)
 (ratio : (t < 240000) ∨ (9*t+5*z ≤ 2097152+38*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 258974 ∧
 v ≤ 5551 ∧
 f ≤ 39703 ∧
 t+4*n+2*m-2*v-234963 ≤ 82235 ∧
 cfg.ai0 q t n m v exc f exc z := by
 refine ⟨?_,?_,?_,?_,?_⟩
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
   . linarith only[hn,hv,ef,glo,ratio1]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
   . linarith only[hn,third,rdom,ef,glo,ratio1]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
   . linarith only[hn,hv,third,rdom,ef,fc,ehi,ratio1]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
   . linarith only[hn,hv,third,rdom,ef,ratio1]
 . rcases hq with rfl|rfl
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,hv,odd,cash,rdom,ef,ehi,glo]
     . apply agG.agm Xj
       linarith only[hn,hv,odd,cash,rdom,ef,ehi,glo]
     . rw [agG.CI acz]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
     . rw [agG.CI acA]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
     . rw [agG.CI acB]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,hv,odd,cash,rdom,ef,ehi,glo]
     . apply agG.agm Xj
       linarith only[hn,hv,odd,cash,rdom,ef,ehi,glo]
     . rw [agG.CI acC]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
     . rw [agG.CI acD]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
     . rw [agG.CI acE]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hv,third,odd,nf,cash,rdom,ef,fc,ehi,glo,sz,ratio0]
       . linarith only[hn,hv,third,nf,cash,rdom,glo,ratio1]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5501848)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:tM f+3*(three f).card≤299640)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤5551) (finiteCap:(uoD f).card≤39703)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82236)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 agG.btk cert 82236 (by decide) hq f (agG.bOV f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.cuR
namespace ProximityPrize.SubmissionBinaryLower.ufn.cTZ
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ejL:oN 1048575 2447 4807 2448 = ![2997576,4890045648,0,5127577170328776,9411667896138468348,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejK:oN 1048575 2447 4807 4808 = ![8773676,25842848988,0,27098155866954656,91921048176831995568,0,0,0]:=by
 apply Iq 1048575 2447 4807 2448 1180 0 2447 0 2448 0 0 (by decide) _ _ ejL
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem fyD:oN 1048575 2447 4807 7254 = ![11767580,42678070164,2443524648,44751143027523464,192231053957632518444,15452096499946262820,14736285896688,2990262913752]:=by
 apply Iq 1048575 2447 4807 4808 1223 1 2446 2 2446 2 (-2) (by decide) _ _ ejK
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:oN 1048575 2447 4807 7255 = ![11767580,42678070164,2443524648,44751143027523464,192231053957632518444,15452096499946262820,14736285896688,2990262913752]:=by
 rw[show (7255:ℕ)=7254+1 by decide,Xp,fyD]
 decide +kernel
private theorem ejJ:oN 1048575 2446 4803 2446 = ![2992681,4878070030,0,5115019842672235,9380946391460878990,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejI:oN 1048575 2446 4803 4804 = ![8761528,25787255392,0,27039861829773421,91650351284065740739,0,0,0]:=by
 apply Iq 1048575 2446 4803 2446 1179 0 2447 0 2446 0 0 (by decide) _ _ ejJ
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem VA:oN 1048575 2446 4803 7250 = ![11752986,42595758910,2440530744,44664833528089018,191724738468677328886,15421648117601775756,14707248021792,2985378858360]:=by
 apply Iq 1048575 2446 4803 4804 1223 1 2446 2 2444 2 (-2) (by decide) _ _ ejI
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : agG.qZ :=
 ⟨1502,2447,944,328,449,4807,14595,15622182679,321876242,583526998,583629772,5939900000000000000,5560992,37317,134351,727391,
  ⟨true,990,10867441664,92,122,427724,10176658802,21042003314,0,0⟩,⟨true,990,10867441664,92,122,427724,10176658802,36996755600,0,0⟩,
  11767580,42678070164,2443524648,44751143027523464,192231053957632518444,15452096499946262820,14736285896688,2990262913752,11752986,42595758910,2440530744,44664833528089018,191724738468677328886,15421648117601775756,14707248021792,2985378858360,3120864,40251577080,3317210000,6754415381125,3322008697,6766105440806,3326811342,6777809217813,3327940095,6781700781906,9744179120,25307460208225,9765118103,25378168309118,5122707715,11420156795980,5102590542,11363881875213,5899137248,13573567295528,5883884825,13528735489750,5890556750,13547574799525⟩
private theorem cert : agG.Cert cfg :=
 ⟨Vi,VA,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev an8 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (uoD f).card (upS f).card tau
abbrev ajm {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f (agG.bOV f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 agG.uzX cert hq f (agG.bOV f) ((upS f).card : ℤ) rfl wfLo height cap d red pass
private theorem Xj : cfg.agN 7606363050 2447 7601120175 2446 8394591659 (-1888) (-1232) 898 = true := by decide +kernel
private theorem acz : cfg.DN 1 5 0 (-1805311394111191699344) 6858141995345174 10683600963475096 5078678370830850 (-5890347527340924) (-521636720103424) 2999162286056 848904574659218 (-1747006981192920) = true := by decide +kernel
private theorem acA : cfg.DN 1 42 0 (-1806013130667260515020) 6858141560484692 10683819951912044 5078897714663528 (-5889974678088584) (-521417021167168) 2320138372858 848904574659218 (-1747097280830448) = true := by decide +kernel
private theorem acB : cfg.DN 1 42 37 (-1806289876309341735276) 6858051260847164 10684029094069868 5079106856821352 (-5889838203968648) (-521207879009344) 2220662918554 848904574659218 (-1746916570780944) = true := by decide +kernel
private theorem acC : cfg.DN 2 10 0 (-3610622785128655107572) 13716283978937362 21367201908641476 10157356732958274 (-11780695044587388) (-1043273439312880) 5998324566724 1697809147863654 (-3494013959391936) = true := by decide +kernel
private theorem acD : cfg.DN 2 84 0 (-3612026258240792738924) 13716283109216398 21367639885515372 10157795420623630 (-11779949346082708) (-1042834041440368) 4640276740328 1697809147863654 (-3494194558666992) = true := by decide +kernel
private theorem acE : cfg.DN 2 84 74 (-3612579749524955179436) 13716102509941342 21368058169831020 10158213704939278 (-11779676397842836) (-1042415757124720) 4441325831720 1697809147863654 (-3493833138567984) = true := by decide +kernel
theorem bNM (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (first : 6*v ≤ k+e+4*(n+m))
 (pair : 4*v+2*z ≤ k+e+6*(n+m))
 (third : 6*v ≤ e+2*t+2*(n+m))
 (odd : 5*v+z ≤ e+2*t+3*(n+m))
 (avK : 4*exc ≤ t+2*(k+e+4*(n+m)-6*v))
 (cash : exc ≤ f)
 (kcap : k+5 ≤ 2*t)
 (rdom : e ≤ 2*t-1048576)
 (ef : 1000000*t+1978040*n+988800*m-987960*v-163660*z < 275145000000)
 (fc : f ≤ exc+m)
 (sz : 0 ≤ z) (elo : 3000 ≤ exc)
 (ratio : (t < 240000) ∨ (9*t+5*z ≤ 2097152+38*(4*t+3*(n+m)-z-1048576-4*v))) :
 t ≤ 318118 ∧
 v ≤ 37317 ∧
 f ≤ 134351 ∧
 t+4*n+2*m-2*v-234963 ≤ 82235 ∧
 cfg.ai0 q t n m v exc f exc z := by
 refine ⟨?_,?_,?_,?_,?_⟩
 . linarith only[hn,hm,first,pair,kcap,rdom,ef]
 . linarith only[hn,first,pair,odd,kcap,rdom,ef]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
   . linarith only[hn,hv,third,avK,kcap,rdom,ef,fc,ratio1]
 . rcases ratio with ratio0|ratio1
   . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
   . linarith only[hn,hv,third,rdom,ef,ratio1]
 . rcases hq with rfl|rfl
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,hv,pair,odd,avK,cash,kcap,rdom,ef]
     . apply agG.agm Xj
       linarith only[hn,hv,pair,odd,avK,cash,kcap,rdom,ef]
     . rw [agG.CI acz]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
     . rw [agG.CI acA]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
     . rw [agG.CI acB]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hn,hv,pair,odd,avK,cash,kcap,rdom,ef]
     . apply agG.agm Xj
       linarith only[hn,hv,pair,odd,avK,cash,kcap,rdom,ef]
     . rw [agG.CI acC]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
     . rw [agG.CI acD]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
     . rw [agG.CI acE]
       rcases ratio with ratio0|ratio1
       . linarith only[hn,hm,hv,first,pair,third,odd,avK,cash,kcap,rdom,ef,fc,sz,elo,ratio0]
       . linarith only[hn,hv,third,cash,rdom,ef,sz,elo,ratio1]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5560992)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:tM f+3*(three f).card≤299640)
  (smallOnes:count f.k 1≤262535)
  (threeCap:(three f).card≤37317) (finiteCap:(uoD f).card≤134351)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82236)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 agG.btk cert 82236 (by decide) hq f (agG.bOV f) wfLo wfHi height den red cap threeCap finiteCap S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.cTZ
