import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.aaK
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
local notation (priority:=high) "X" => Polynomial.X
structure qZ where
 b :ℕ
 s :ℕ
 r :ℕ
 t :ℕ
 f :ℕ
 J :ℕ
 pDeg :ℕ
 pWt :ℕ
 pGap :ℕ
 aux1 :ℕ
 pSeed1 :ℕ
 pBud1 :ℕ
 q1:aax
 q2:aax
 mS0 :ℕ
 mS1 :ℕ
 mS2 :ℕ
 mS3 :ℕ
 mS4 :ℕ
 mS5 :ℕ
 mS6 :ℕ
 mS7 :ℕ
 mC0 :ℕ
 mC1 :ℕ
 mC2 :ℕ
 mC3 :ℕ
 mC4 :ℕ
 mC5 :ℕ
 mC6 :ℕ
 mC7 :ℕ
 ttA :ℕ
 ttB :ℕ
 rkB2 :ℕ
 lmB2 :ℕ
 rkB1 :ℕ
 lmB1 :ℕ
 rkB0c :ℕ
 lmB0c :ℕ
 rkB0s :ℕ
 lmB0s :ℕ
 rkR2 :ℕ
 lmR2 :ℕ
 rkR0s :ℕ
 lmR0s :ℕ
 rkT0s :ℕ
 lmT0s :ℕ
 rkT3c :ℕ
 lmT3c :ℕ
 rkF0s :ℕ
 lmF0s :ℕ
 rkF2c :ℕ
 lmF2c :ℕ
 rkF1c :ℕ
 lmF1c :ℕ
def qZ.usQ (c:qZ) (q :ℕ):aax:=if q=1 then c.q1 else c.q2
def qZ.ad0 (c:qZ) (q :ℕ) :ℕ:=c.aux1 * q
def qZ.azc (c:qZ) (q :ℕ) :ℕ:=c.pSeed1 * q
def qZ.axv (c:qZ) (q :ℕ) :ℕ:=c.pBud1 * q
def qZ.aec (c:qZ) :ℤ:=(c.f :ℤ) * (c.s + c.f)
def qZ.aiZ (c:qZ) :ℤ :=
  let s :ℤ:=c.s;let J :ℤ:=c.J;let f :ℤ:=c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 8 * (s + 1)) * (f * (f-1)) * 3 +
   16 * (f * (f-1) * (2 * f-1)))/6
def qZ.awQ (c:qZ) :ℤ :=
  let s :ℤ:=c.s;let J :ℤ:=c.J;let f :ℤ:=c.f
  ((s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + 6 * (s + 1)) * (f * (f-1)) * 3 +
   12 * (f * (f-1) * (2 * f-1)))/6
def qZ.acP (c:qZ) (nReg nThree nFinite :ℕ) :ℕ :=
 2 * (c.b * GJ + (c.r * nReg + c.t * nThree) + c.f * nFinite)-1
noncomputable def qZ.primary (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (i:I) (_marks:Bool:=true) :ℕ :=
 c.b + (if i∈regular f then c.r else 0) + (if i∈three f then c.t else 0) + (if i∈uhD f then c.f else 0)
noncomputable def qZ.abw (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (i:I) (_marks:Bool:=true) :ℕ :=
 (if i∈regular f then c.r else 0) + (if i∈uhD f then c.f else 0)
noncomputable def qZ.W (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (_marks:Bool:=true) :ℕ :=
 c.acP (regular f).card (three f).card (uhD f).card
noncomputable def clearTail {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 (uiB f).filter fun i=>(GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0 /\
   (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0
noncomputable def leftTail {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uiB f \ clearTail f
theorem splitTail {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
 (leftTail f).card + (clearTail f).card = (uiB f).card:=
 Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
abbrev akX (n₁ n₂ n₄ n₀ :ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄ ⊕ Fin n₀
def ui7 {n₁ n₂ n₄ n₀ :ℕ} :akX n₁ n₂ n₄ n₀->ℕ:=Sum.elim (fun _=>3) (Sum.elim (fun _=>1) (Sum.elim (fun _=>1) (fun _=>0)))
def qZ.aQ2 (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
   (s J T H :ℕ) (marks:Bool:=true):Prop :=
 (∑ i,Fintype.card (FC (c.primary f i marks) s q T)) +
  (regular f).card * Fintype.card (DG.aap (c.b + c.r) s c.r J q (T + s * H)) +
  Fintype.card (ud2 (akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card) s (J + s) T H (fun _=>c.f)) +
  Fintype.card (SU wY (c.W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY (c.W f marks) s q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (c.primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card) s (J + s) T H (fun _=>c.f) ui7)
def qZ.ajm (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop :=
 c.aQ2 f d c.s c.J (c.ad0 q) (mixed q f.F) marks
def qZ.XK (c:qZ) (q T H m k :ℕ) :ℤ :=
 (rankKerD m c.s :ℤ) * (T + 1)-q * tH m c.s -
  ((rankKerD (m-k) (c.s-1) :ℤ) * ((T :ℤ)-H + 1)-q * tH (m-k) (c.s-1))
def qZ.UC (rkS lmS rkC lmC :ℕ) (q T H :ℤ) :ℤ :=
 (rkS :ℤ) * (T + 1)-q * lmS-((rkC :ℤ) * (T-H + 1)-q * lmC)
def qZ.OO (c:qZ) (n₀ n₁ n₃ E f :ℤ) :ℤ :=
 (2 * (c.b * GJ + c.r * 2097152)-1 :ℕ)-2 * (c.r :ℤ) * (n₀ + n₁ + E) +
  (2 * (c.t :ℤ)-2 * c.r) * n₃ + 2 * (c.f :ℤ) * f
def qZ.afL (c:qZ) (q h :ℕ) (W tau :ℤ) :ℤ :=
 let T :ℤ:=c.aux1 * q
 (W + 1) * ((T + 1) * c.mS0-q * c.mS1-h * c.mS2) -
  (T + 1) * c.mS3 + q * c.mS4 + h * c.mS5 -
  tau * ((T + 1) * c.mS2-q * c.mS6-h * c.mS7)
def qZ.afK (c:qZ) (q H h :ℕ) (W WF tau :ℤ) :ℤ :=
 let T :ℤ:=c.aux1 * q
 (W-WF + 2) * ((T-H + 1) * c.mC0-q * c.mC1-h * c.mC2) -
  (T-H + 1) * c.mC3 + q * c.mC4 + h * c.mC5 -
  tau * ((T-H + 1) * c.mC2-q * c.mC6-h * c.mC7)
def qZ.bN3 (c:qZ) (q H :ℕ) (n₀ n₁ n₃ nReg f r₄ :ℤ) :ℤ :=
 let T :ℤ:=c.aux1 * q
 let pcC:=qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
 let pcA:=qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
 let pc0:=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let pc3:=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 let pcR:=qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
 let pcF1:=qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
 2097152 * pcC + n₀ * (pc0-pcC) + n₁ * (pcA-pcC) +
  n₃ * (pc3-pcC) + nReg * (pcR-pcC) + f * (pcF1-pcA) +
  nReg * ((c.ttA :ℤ) * (T + c.s * H + 1)-c.ttB * q) +
  f * (3 * c.aec * (T + 1) + c.aiZ * H)-r₄ * (2 * c.aec * (T + 1))
def qZ.KX (c:qZ) (q H h :ℕ) (t n₀ n₁ n₃ E f r₄ tau :ℤ) :ℤ :=
 let W:=c.OO n₀ n₁ n₃ E f
 c.afL q h W tau-c.afK q H h W (t + 5242874) tau -
  2 * c.bN3 q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def qZ.ai0 (c:qZ) (q :ℕ) (t n₀ n₁ n₃ E f r₄ tau :ℤ):Prop :=
 (1048575 * ((c.J :ℤ) + c.s) + c.s * tau<=c.OO n₀ n₁ n₃ E f) /\
 (1048575 * ((c.J :ℤ) + c.s-5) + ((c.s :ℤ)-1) * tau<=c.OO n₀ n₁ n₃ E f-(t + 5242874)) /\
 0 < c.KX q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < c.KX q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < c.KX q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau
def qZ.an8 (c:qZ) {u₀ u₁ :I->K} {q :ℕ} (f:Model u₀ u₁ q) (tau :ℕ) (_marks:Bool:=true):Prop :=
 c.ai0 q ((f.WF :ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD f).card (uh6 f).card tau
def qZ.bzm (c:qZ) (q H h :ℕ) :ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ :=
 let T :ℤ:=c.aux1 * q
 let sA :ℤ:=(T + 1) * c.mS0-q * c.mS1-h * c.mS2
 let sB :ℤ := -((T + 1) * c.mS3) + q * c.mS4 + h * c.mS5
 let sTau :ℤ := -((T + 1) * c.mS2-q * c.mS6-h * c.mS7)
 let cA :ℤ:=(T-H + 1) * c.mC0-q * c.mC1-h * c.mC2
 let cB :ℤ := -((T-H + 1) * c.mC3) + q * c.mC4 + h * c.mC5
 let cTau :ℤ := -((T-H + 1) * c.mC2-q * c.mC6-h * c.mC7)
 let w0 :ℤ:=(2 * (c.b * GJ + c.r * 2097152)-1 :ℕ)
 let wR :ℤ := -(2 * (c.r :ℤ))
 let w3 :ℤ:=2 * (c.t :ℤ)-2 * c.r
 let wF :ℤ:=2 * (c.f :ℤ)
 let dA :ℤ:=sA-cA
 let pcC:=qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H
 let pcA:=qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H
 let pc0:=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let pc3:=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 let pcR:=qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H
 let pcF1:=qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H
 let regK :ℤ:=(pcR-pcC) + ((c.ttA :ℤ) * (T + c.s * H + 1)-c.ttB * q)
 let fK :ℤ:=(pcF1-pcA) + (3 * c.aec * (T + 1) + c.aiZ * H)
 let r4K :ℤ := -(2 * c.aec * (T + 1))
 let kC:=sA + sB-cA * (2-5242874)-cB + dA * w0-2 * (2097152 * pcC + 2097152 * regK)
 let kT:=cA
 let kN0:=dA * wR-2 * ((pc0-pcC)-regK)
 let kN1:=dA * wR-2 * ((pcA-pcC)-regK)
 let kN3:=dA * w3-2 * ((pc3-pcC)-regK)
 let kE:=dA * wR-2 * (-regK)
 let kF:=dA * wF-2 * fK
 let kR4 := -(2 * r4K)
 let kTau:=sTau-cTau
 (kC,kT,kN0,kN1,kN3,kE,kF,kR4,kTau)
theorem cOb (c:qZ) (q H h :ℕ) (t n₀ n₁ n₃ E f r₄ tau :ℤ) :
  let v:=c.bzm q H h
  c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
   v.1 + v.2.1 * t + v.2.2.1 * n₀ + v.2.2.2.1 * n₁ + v.2.2.2.2.1 * n₃ +
   v.2.2.2.2.2.1 * E + v.2.2.2.2.2.2.1 * f + v.2.2.2.2.2.2.2.1 * r₄ + v.2.2.2.2.2.2.2.2 * tau:=by
 dsimp only [qZ.KX,qZ.afL,qZ.afK,qZ.bN3,qZ.OO,qZ.bzm]
 ring
def qZ.DN (c:qZ) (q H h :ℕ) (kC kT k0 k1 k3 kE kF kR kTau :ℤ):Bool :=
 let v:=c.bzm q H h
 v.1 == kC && v.2.1 == kT && v.2.2.1 == k0 && v.2.2.2.1 == k1 && v.2.2.2.2.1 == k3 &&
 v.2.2.2.2.2.1 == kE && v.2.2.2.2.2.2.1 == kF && v.2.2.2.2.2.2.2.1 == kR && v.2.2.2.2.2.2.2.2 == kTau
theorem CI {c:qZ} {q H h :ℕ} {kC kT k0 k1 k3 kE kF kR kTau :ℤ}
  (hchk:c.DN q H h kC kT k0 k1 k3 kE kF kR kTau=true)
  (t n₀ n₁ n₃ E f r₄ tau :ℤ) :
  c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
   kC + kT * t + k0 * n₀ + k1 * n₁ + k3 * n₃ + kE * E + kF * f + kR * r₄ + kTau * tau:=by
 unfold qZ.DN at hchk
 simp only [Bool.and_eq_true,beq_iff_eq] at hchk
 obtain⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := hchk
 have heq:=cOb c q H h t n₀ n₁ n₃ E f r₄ tau
 dsimp only at heq
 rw [h1,h2,h3,h4,h5,h6,h7,h8,h9] at heq
 exact heq
def qZ.asL (c:qZ) :ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ :=
  let w0 :ℤ:=(2 * (c.b * GJ + c.r * 2097152)-1 :ℕ)
  (1048575 * ((c.J :ℤ) + c.s),c.s,1048575 * ((c.J :ℤ) + c.s-5),(c.s :ℤ)-1,
   w0,-(2 * (c.r :ℤ)),2 * (c.t :ℤ)-2 * c.r,2 * (c.f :ℤ))
def qZ.agN (c:qZ) (l1 s1 l2 s2 w0 wR w3 wF :ℤ):Bool :=
 let v:=c.asL
 v.1 == l1 && v.2.1 == s1 && v.2.2.1 == l2 && v.2.2.2.1 == s2 &&
 v.2.2.2.2.1 == w0 && v.2.2.2.2.2.1 == wR && v.2.2.2.2.2.2.1 == w3 && v.2.2.2.2.2.2.2 == wF
theorem agl {c:qZ} {l1 s1 l2 s2 w0 wR w3 wF :ℤ}
    (hchk:c.agN l1 s1 l2 s2 w0 wR w3 wF=true) (n₀ n₁ n₃ E f tau :ℤ)
    (h:l1 + s1 * tau<=w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f) :
    1048575 * ((c.J :ℤ) + c.s) + c.s * tau<=c.OO n₀ n₁ n₃ E f:=by
  unfold qZ.agN at hchk
  simp only [Bool.and_eq_true,beq_iff_eq] at hchk
  obtain⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hchk
  have h1':1048575 * ((c.J :ℤ) + c.s) + c.s * tau-c.OO n₀ n₁ n₃ E f =
      c.asL.1 + c.asL.2.1 * tau -
      (c.asL.2.2.2.2.1 + c.asL.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.asL.2.2.2.2.2.2.1 * n₃ + c.asL.2.2.2.2.2.2.2 * f):=by
    dsimp only [qZ.asL,qZ.OO];ring
  rw [h1,h2,h5,h6,h7,h8] at h1';linarith
theorem agm {c:qZ} {l1 s1 l2 s2 w0 wR w3 wF :ℤ}
    (hchk:c.agN l1 s1 l2 s2 w0 wR w3 wF=true) (t n₀ n₁ n₃ E f tau :ℤ)
    (h:l2 + s2 * tau<=w0 + wR * (n₀ + n₁ + E) + w3 * n₃ + wF * f-(t + 5242874)) :
    1048575 * ((c.J :ℤ) + c.s-5) + ((c.s :ℤ)-1) * tau<=c.OO n₀ n₁ n₃ E f-(t + 5242874):=by
  unfold qZ.agN at hchk
  simp only [Bool.and_eq_true,beq_iff_eq] at hchk
  obtain⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hchk
  have h1':1048575 * ((c.J :ℤ) + c.s-5) + ((c.s :ℤ)-1) * tau-(c.OO n₀ n₁ n₃ E f-(t + 5242874)) =
      c.asL.2.2.1 + c.asL.2.2.2.1 * tau -
      (c.asL.2.2.2.2.1 + c.asL.2.2.2.2.2.1 * (n₀ + n₁ + E) +
       c.asL.2.2.2.2.2.2.1 * n₃ + c.asL.2.2.2.2.2.2.2 * f-(t + 5242874)):=by
    dsimp only [qZ.asL,qZ.OO];ring
  rw [h3,h4,h5,h6,h7,h8] at h1';linarith
def qZ.dzx (c:qZ):Bool :=
  decide (1<=c.b/\2<=c.s/\5<=c.J/\5<=c.J + c.s /\
    c.b + c.r + c.t + c.f<=12000 /\
    30000<=c.aux1/\c.aux1 + c.s * 42<=c.pSeed1 /\
    c.J + 43 * c.s<=c.aux1/\c.s + 24000<=c.aux1/\c.J + 4 * c.s<=c.pDeg /\
    2 * (c.b + c.r)<=c.J + c.s/\c.r<=c.b + c.r /\
    2 * (c.J + 4 * c.s)<=c.aux1 + 1 /\
    c.ttA=c.r * (c.J + c.s-2 * (c.b + c.r) + 1) + c.r * (c.r-1) /\
    2 * (c.b * GJ + c.t * 99880 + c.f * 45000)-1 + c.s * (5677590-1048574)<=c.pWt /\
    2097152 * 42 + c.pBud1<=5940000000000000000-500000000-80000000000000-4000000000000 /\
    (c.pBud1<=5940000000000000000-500000000-80000000000000-4000000000000) /\
    (2 :ℕ) * (2097152 * 42 + c.pBud1)<=2 * 5940000000000000000-2 * 500000000-160000000000000-8000000000000 /\
    (let checkUzh (q H :ℕ) :Prop :=
       let T :ℤ:=c.aux1 * q
       qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
         (c.aec * (T + 1) + c.awQ * H) <=
       qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
         (3 * c.aec * (T + 1) + c.aiZ * H)
     checkUzh 1 0/\checkUzh 1 42/\checkUzh 2 0/\checkUzh 2 84) /\
    (2<=c.b/\3<=c.b + c.t/\2<=c.b + c.f/\2<=c.b + c.r))
structure Cert (c:qZ) where
 hufc:oN 1048575 c.s c.J (c.s + c.J + 1) = ![c.mS0,c.mS1,c.mS2,c.mS3,c.mS4,c.mS5,c.mS6,c.mS7]
 hufa:oN 1048575 (c.s-1) (c.J-4) (c.s-1 + (c.J-4) + 1) = ![c.mC0,c.mC1,c.mC2,c.mC3,c.mC4,c.mC5,c.mC6,c.mC7]
 hallow1:uhe.ail c.b c.pDeg c.pWt c.pGap 1 (c.azc 1) (c.axv 1) c.q1=true
 hallow2:uhe.ail c.b c.pDeg c.pWt c.pGap 2 (c.azc 2) (c.axv 2) c.q2=true
 husd:DG.usd (c.b + c.r) c.s c.r c.J=6 * c.ttB
 hok:c.dzx=true
 hrkB2:rankKerD (c.b-2) (c.s-1)=c.rkB2/\tH (c.b-2) (c.s-1)=c.lmB2
 hrkB1:rankKerD (c.b-1) (c.s-1)=c.rkB1/\tH (c.b-1) (c.s-1)=c.lmB1
 hrkB0c:rankKerD c.b (c.s-1)=c.rkB0c/\tH c.b (c.s-1)=c.lmB0c
 hrkB0s:rankKerD c.b c.s=c.rkB0s/\tH c.b c.s=c.lmB0s
 hrkR2:rankKerD (c.b + c.r-2) (c.s-1)=c.rkR2/\tH (c.b + c.r-2) (c.s-1)=c.lmR2
 hrkR0s:rankKerD (c.b + c.r) c.s=c.rkR0s/\tH (c.b + c.r) c.s=c.lmR0s
 hrkT0s:rankKerD (c.b + c.t) c.s=c.rkT0s/\tH (c.b + c.t) c.s=c.lmT0s
 hrkT3c:rankKerD (c.b + c.t-3) (c.s-1)=c.rkT3c/\tH (c.b + c.t-3) (c.s-1)=c.lmT3c
 hrkF0s:rankKerD (c.b + c.f) c.s=c.rkF0s/\tH (c.b + c.f) c.s=c.lmF0s
 hrkF2c:rankKerD (c.b + c.f-2) (c.s-1)=c.rkF2c/\tH (c.b + c.f-2) (c.s-1)=c.lmF2c
 hrkF1c:rankKerD (c.b + c.f-1) (c.s-1)=c.rkF1c/\tH (c.b + c.f-1) (c.s-1)=c.lmF1c
private theorem cau (s f :ℕ) :
  (∑ i∈Finset.range f,((s :ℤ) + 2 * i + 1))=(f :ℤ) * (s + f):=by
 induction f with
 | zero=>simp
 | succ n ih=>rw [Finset.sum_range_succ,ih];push_cast;ring
private theorem ejY (s J f a :ℕ) :
  6 * (∑ i∈Finset.range f,((s :ℤ) + 2 * i + 1) * ((a :ℤ) * i + ((J :ℤ) + s) + 1)) =
   (s + 1) * (J + s + 1) * f * 6 +
   (2 * (J + s + 1) + a * (s + 1)) * (f * ((f :ℤ)-1)) * 3 +
   (2 * (a :ℤ)) * (f * ((f :ℤ)-1) * (2 * f-1)):=by
 induction f with
 | zero=>simp
 | succ n ih =>
  rw [Finset.sum_range_succ,mul_add,ih]
  push_cast;ring
private theorem car (c:qZ) :
  (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (3 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1))=c.aiZ:=by
 have h:=ejY c.s c.J c.f 8
 have heq:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (3 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1)) =
   (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * ((8 :ℕ) * (i :ℤ) + ((c.J :ℤ) + c.s) + 1)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [heq];unfold qZ.aiZ;dsimp only
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(6 :ℤ)≠0) (by rw [mul_comm,h];push_cast;ring)).symm
private theorem ej7 (c:qZ) :
  (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (1 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1))=c.awQ:=by
 have h:=ejY c.s c.J c.f 6
 have heq:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (1 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1)) =
   (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * ((6 :ℕ) * (i :ℤ) + ((c.J :ℤ) + c.s) + 1)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [heq];unfold qZ.awQ;dsimp only
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(6 :ℤ)≠0) (by rw [mul_comm,h];push_cast;ring)).symm
private theorem cPO (c:qZ) (k n T H :ℕ) (B :ℤ) (ht:H<=T) (hk:k<=c.J + c.s)
  (hsum:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (k * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H))=B) :
  (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _=>c.f)) :ℤ) -
   Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _=>c.f) (fun _=>k))<=(n :ℤ) * B:=by
 have single:(∑ i:Fin c.f,(((ugH c.s (c.J + c.s) T H i.val).card :ℤ)-(ugN c.s (c.J + c.s) T H k i.val).card))<=B:=by
  rw [<- hsum, <- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw [ar8,ar8]
  have h1:H<=T + i.val * H:=ht.trans (Nat.le_add_right ..)
  have h2:k<=c.J + c.s + 5 * i.val:=hk.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((c.s :ℤ) + 3 * (i :ℕ) + 1) * ((k :ℤ) * (H :ℤ)):=by positivity
  nlinarith only [nn]
 have hr:(Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _=>c.f)) :ℤ) =
    (n :ℤ) * (∑ i:Fin c.f,((ugH c.s (c.J + c.s) T H i.val).card :ℤ)):=by
  simp only [ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _=>c.f) (fun _=>k)) :ℤ) =
    (n :ℤ) * (∑ i:Fin c.f,((ugN c.s (c.J + c.s) T H k i.val).card :ℤ)):=by
  simp only [ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw [hr,hc, <- mul_sub, <- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem aO0 (c:qZ) (hJs:4<=c.J + c.s) (n₁ n₂ n₄ n₀ T H :ℕ) (ht:H<=T) :
  (Fintype.card (ud2 (akX n₁ n₂ n₄ n₀) c.s (c.J + c.s) T H (fun _=>c.f)) :ℤ) -
   Fintype.card (ud7 (akX n₁ n₂ n₄ n₀) c.s (c.J + c.s) T H (fun _=>c.f) ui7) <=
   n₁ * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) +
   n₂ * (c.aec * ((T :ℤ) + 1) + c.awQ * H) +
   n₄ * (c.aec * ((T :ℤ) + 1) + c.awQ * H) +
   n₀ * (c.awQ * H):=by
 have hs3:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (3 * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) =
    3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H:=by
  have hsp:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (3 * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) =
     (3 * ((T :ℤ) + 1)) * (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1)) +
     (H :ℤ) * (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (3 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1)):=by
    rw [Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  rw [hsp,cau,car];unfold qZ.aec;ring
 have hs1:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (1 * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) =
    c.aec * ((T :ℤ) + 1) + c.awQ * H:=by
  have hsp:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (1 * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) =
     (1 * ((T :ℤ) + 1)) * (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1)) +
     (H :ℤ) * (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (1 * (i :ℤ) + ((c.J :ℤ) + c.s) + 5 * i + 1)):=by
    rw [Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  rw [hsp,cau,ej7];unfold qZ.aec;ring
 have hz0:(∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * (0 * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) <=
    c.awQ * H:=by
  have hz:=ej7 c
  rw [←hz, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have nn:0<=((c.s :ℤ)+2*i+1)*(i:ℤ)*H:=by positivity
  linarith only[nn]
 have e:=cPO c 0 n₀ T H _ ht (by omega)
   (rfl: (∑ i∈Finset.range c.f,((c.s :ℤ) + 2 * i + 1) * ((0:ℕ) * ((T :ℤ) + i * H + 1) + ((c.J :ℤ) + c.s + 5 * i + 1) * H)) = _)
 have e0:=e.trans (mul_le_mul_of_nonneg_left hz0 (Int.natCast_nonneg n₀))
 have a:=cPO c 3 n₁ T H _ ht (by omega) hs3
 have b:=cPO c 1 n₂ T H _ ht (by omega) hs1
 have d:=cPO c 1 n₄ T H _ ht (by omega) hs1
 conv_lhs=>rhs;rw [Fintype.card_sigma]
 conv_lhs=>lhs;rw [Fintype.card_sigma]
 rw [Fintype.card_sigma,Fintype.card_sigma] at a b d e0
 simp only [akX,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b d e0 ⊢
 rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,←add_assoc,←add_assoc]
 exact add_le_add (add_le_add (add_le_add a b) d) e0
private theorem enum {J:Type} [DecidableEq J] (S:Finset J) :
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S) /\ ∀ i∈S, ∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi
 exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem aRx:0 < GJ:=by decide +kernel
private theorem uxb (c:qZ) (hb:1<=c.b) {J:Type} [Fintype J] [DecidableEq J]
    (R F B A M:Finset J) (all:B⊆A) (full : ∀ i,i ∉ A->(i∈F↔i∈M)) (many:GJ<=A.card) :
    c.acP R.card B.card F.card <
     ∑ i,if i∈A then 2 * (c.b + (if i∈R then c.r else 0) + (if i∈B then c.t else 0) + (if i∈F then c.f else 0))
      else 2 * ((if i∈R then c.r else 0) + (if i∈M then c.f else 0)):=by
  have h (i:J) :
      (if i∈A then 2 * (c.b + (if i∈R then c.r else 0) + (if i∈B then c.t else 0) + (if i∈F then c.f else 0))
       else 2 * ((if i∈R then c.r else 0) + (if i∈M then c.f else 0))) =
      ((if i∈A then 2 * c.b else 0) + (if i∈R then 2 * c.r else 0) +
       (if i∈B then 2 * c.t else 0) + (if i∈F then 2 * c.f else 0)):=by
    by_cases hi:i∈A
    ·simp only [ite_eq_left hi];split_ifs<;>omega
    · have nb:i ∉ B:=fun h=>hi (all h)
      have nf:=full i hi
      simp only [ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
      split_ifs<;>omega
  simp only [h,Finset.sum_add_distrib, <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,smul_eq_mul,qZ.acP]
  have hba:c.b * GJ<=c.b * A.card:=Nat.mul_le_mul_left c.b many
  have hpos:1<=c.b * GJ:=Nat.mul_pos hb aRx
  have hmA:A.card * (2 * c.b)=2 * (c.b * A.card):=by ring
  have hmR:R.card * (2 * c.r)=2 * (c.r * R.card):=by ring
  have hmB:B.card * (2 * c.t)=2 * (c.t * B.card):=by ring
  have hmF:F.card * (2 * c.f)=2 * (c.f * F.card):=by ring
  omega
private theorem aHh (b s k r t f l :ℕ) (hk:k<=3)
  (eq:UL (b + r + t + f) k s<=l + 2 * r) :
  (2 * (b :ℤ)) + 2 * t + 2 * f + s * (2 * (k :ℤ)-1)<=l:=by
 interval_cases k<;>simp [UL] at eq ⊢<;>omega
private theorem bGd (c:qZ) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} {f:Model u₀ u₁ q}
    {Az:Finset I} (forced:three f⊆Az) (cap : ∀ i,f.k i<=3)
    (L:I->ℕ) (low : ∀ i,UL (c.primary f i marks) (f.k i) c.s <=
     L i + (if i∈regular f then 2 * c.r else 0)) :
    (2 * (c.b :ℤ)) * Az.card + 2 * c.t * (three f).card +
     2 * c.f * (Az∩uhD f).card + c.s * (∑ i∈Az,(2 * (f.k i :ℤ)-1)) <=
     ∑ i∈Az,(L i :ℤ):=by
  have site (i:I) :
      (2 * (c.b :ℤ)) + (if i∈three f then (2 * (c.t :ℤ)) else 0) +
       (if i∈uhD f then (2 * (c.f :ℤ)) else 0) + c.s * (2 * (f.k i :ℤ)-1)<=L i:=by
    have h:=aHh c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈uhD f then c.f else 0) (L i) (cap i)
      (by simpa only [qZ.primary,mul_ite,mul_zero] using low i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [<- Finset.sum_filter, <- Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    <- Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h
private theorem ueH (c:qZ) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 /\
   GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\c.primary f i marks=c.b + c.r/\c.abw f i marks=c.r:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2 :ℕ)≠3) (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact(by decide:(2 :ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact⟨h.1,h.2,by simp [qZ.primary,hit,hn,hs],by simp [qZ.abw,hit,hs]⟩
private theorem uyf (c:qZ) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):c.abw f i marks=c.f:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact(ukj.mp ht).2.1
  ·exact(uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp [qZ.abw,hr,hit]
open ujb ufW
theorem clearFibre{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(one:f.k i=2)(jR:ueK.exceptional f i)
  (top:(GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
  (mid:(GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0):
  ∃ L:Nu K,L≠0/\Pl L 0 (0) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Nu K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from jR,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L,deg,lc,form⟩:=ueK.bOM f i jR
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i jR)
 have max_deg:L.natDegree<=0:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (GU (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(GU (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(GU (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have alW:(GU (f.F.coeff 0) x).coeff _=(GU (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at alW
   have zx:=leadingCoeff_eq_zero.mp (alW.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  have q3:(GU (f.F.coeff 0) x).natDegree≠4:=by
   intro eq
   have alW:(GU (f.F.coeff 0) x).coeff _=(GU (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at alW
   have zx:=leadingCoeff_eq_zero.mp (alW.symm.trans mid)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height jR L form b
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ)(nz:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=0/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem uyg {u₀ u₁ :I->K} {q H :ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈aWN f) :
  ∃ L:Nu K,L≠0/\Pl L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Nu K)^1 * L:=by
 have k:=(uir.mp hi).1
 obtain⟨L,n,b,e⟩ := cMd f height i hi
 rw [k] at e
 exact⟨L,n,b,e⟩
private theorem uy5 (c:qZ) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (f:Model u₀ u₁ q)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H :ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J + s)
    (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (fy8:c.aQ2 f d s J T H marks) :
    ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J + 4 * s /\
     E.card<=(regular f).card * H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T + s * H) /\
     tG Q wY + 2 * c.r * (regular f).card<=c.W f marks + s * (f.WF-(wY-1)) /\
     (∀ i,UL (c.primary f i marks) (f.k i) s<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
      (if i∈regular f then 2 * c.r else 0)) /\
     ∀ z ∉ E, ∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
      (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
      c.W f marks < (∑ i,if i∈fits then 2 * c.primary f i marks else 2 * c.abw f i marks) ->
      BCHKSSubstitutionVanish.triEval Q z P=0:=by
  obtain⟨r,rmem,ronto⟩ := enum (regular f)
  obtain⟨e₁,mem₁,onto₁⟩ := enum (ukc f)
  obtain⟨e₄,mem₄,onto₄⟩ := enum (uh6 f)
  obtain⟨e₂,mem₂,onto₂⟩ := enum (leftTail f)
  obtain⟨e₀,mem₀,onto₀⟩ := enum (clearTail f)
  let e:akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card->I:=Sum.elim e₁ (Sum.elim e₂ (Sum.elim e₄ e₀))
  have tails (i:akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card) :
      ∃ rr :ℕ,rr<=5 /\ ∃ L:Nu K,L≠0/\Pl L 0 (ui7 i) H /\
       (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=(X:Nu K)^rr * L:=by
    cases i with
    | inl a=>exact⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
    | inr t=>cases t with
      | inr cc =>cases cc with
        | inr dd =>
          obtain⟨hi,top,mid⟩:=Finset.mem_filter.mp (mem₀ dd)
          obtain⟨two,jR,_⟩:=ukj.mp (Finset.mem_inter.mp hi).2
          obtain⟨L,n,b,h⟩:=clearFibre f height (e₀ dd) two jR top mid
          rw [two] at h
          exact⟨3,by decide,L,n,b,h⟩
        | inl cc =>
          have hi:=(Finset.mem_inter.mp (mem₄ cc)).2
          obtain⟨L,n,b,h⟩ := cpe f height (e₄ cc) hi
          rw [(uir.mp (Finset.mem_filter.mp hi).1).1] at h
          exact⟨1,by decide,L,n,b,h⟩
      | inl bb=>exact uxN f height (e₂ bb) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₂ bb)).1).2
  choose er erle L Ln Lb Lf using tails
  have hsumr:(∑ j:Fin (regular f).card,Fintype.card (DG.aap (c.primary f (r j) marks) s c.r J q (T + s * H))) =
      (regular f).card * Fintype.card (DG.aap (c.b + c.r) s c.r J q (T + s * H)):=by
    simp only [fun i=>(ueH c (marks:=marks) f _ (rmem i)).2.2.1,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have budget :
      (∑ i,Fintype.card (FC (c.primary f i marks) s q T)) +
       (∑ j,Fintype.card (DG.aap (c.primary f (r j) marks) s c.r J q (T + s * H))) +
       Fintype.card (ud2 (akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card) s (J + s) T H (fun _=>c.f)) +
       Fintype.card (SU wY (c.W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
      Fintype.card (SU wY (c.W f marks) s q T J d.natDegree (TS d)) +
       (∑ i,Fintype.card (FC (c.primary f i marks-f.k i) (s-1) q (T-H))) +
       Fintype.card (ud7 (akX (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card) s (J + s) T H (fun _=>c.f) ui7):=by
    rw [hsumr,f.fw];exact fy8
  have cover (i:I) (hi:i∈regular f) : ∃ j,r j=i/\c.r=c.r:=by
    obtain⟨j,hj⟩ := ronto i hi;exact⟨j,hj,rfl⟩
  have HO (i:I) (non:c.abw f i marks≠0) :
      (∃ j,r j=i/\c.r=c.abw f i marks)\/(∃ j,e j=i/\c.f=c.abw f i marks):=by
    by_cases hr:i∈regular f
    ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases hf:i∈uhD f
    · have hmiss:=(uyf c (marks:=marks) f i hf).symm
      rw [ur5] at hf
      rcases Finset.mem_union.mp hf with h₂ | h₁
      ·by_cases ct:i∈clearTail f
       ·obtain⟨j,hj⟩ := onto₀ i ct;exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inr j)),hj,hmiss⟩
       obtain⟨j,hj⟩ := onto₂ i (Finset.mem_sdiff.mpr ⟨h₂,ct⟩);exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
      · by_cases tt:i∈uh6 f
        ·obtain⟨j,hj⟩ := onto₄ i tt;exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inl j)),hj,hmiss⟩
        obtain⟨j,hj⟩ := onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,tt⟩);exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
    ·simp [qZ.abw,hr,hf] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩ := fyl (W:=c.W f marks)
    (J:=J) (JB:=J + s) (by decide:1 < wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k
    (fun i=>c.primary f i marks) (fun i=>c.abw f i marks)
    (fun _=>c.r) (fun _=>c.f) er cover HO f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun i=>(ueH c (marks:=marks) f _ (rmem i)).1)
    (fun i=>(ueH c (marks:=marks) f _ (rmem i)).2.1)
    L ui7 (fun i=>by rcases i with i|i|i|i<;>simp [ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (c.W f marks) (by simp)
    (by intro u h₁ h₂;simp) (by
      intro i
      cases i with
      | inl a=>exact(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
      | inr tt=>cases tt with
        | inr cc=>cases cc with
          | inr dd=>exact(ukj.mp (Finset.mem_inter.mp (Finset.mem_filter.mp (mem₀ dd)).1).2).2.1
          | inl cc=>exact(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ cc)).2).1).2.1
        | inl bb=>exact(ukj.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₂ bb)).1).2).2.1)
    (by
      have empty:Fintype.card (uwS 0 J s (T + s * H) (1:K[X]).natDegree)=0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
      simpa only [empty,add_zero] using budget)
  rw [Fintype.card_fin] at Di
  refine⟨Q,E,qn,qd,Di,seed,wt,ord, ?_⟩
  intro z hz P fits hp hf hit load
  exact van z hz P fits hp hf hit isCoprime_one_left load
private theorem uzF (c:qZ) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H :ℕ)
    (cap : ∀ i,f.k i<=3) :
    (∑ i,c.XK q T H (c.primary f i marks) (f.k i)) =
      let cc:=c.XK q T H c.b 2
      let aa:=c.XK q T H c.b 1
      2097152 * cc + (count f.k 0 :ℤ) * (c.XK q T H c.b 0-cc) + (count f.k 1 :ℤ) * (aa-cc) +
       (count f.k 3 :ℤ) * (c.XK q T H (c.b + c.t) 3-cc) +
       ((regular f).card :ℤ) * (c.XK q T H (c.b + c.r) 2-cc) +
       ((uiB f).card :ℤ) * (c.XK q T H (c.b + c.f) 2-cc) +
       ((uno f).card :ℤ) * (c.XK q T H (c.b + c.f) 1-aa):=by
  let cc:=c.XK q T H c.b 2
  let aa:=c.XK q T H c.b 1
  have term (i:I) :
      c.XK q T H (c.primary f i marks) (f.k i) =
      cc + (if f.k i=0 then c.XK q T H c.b 0-cc else 0) +
       (if f.k i=1 then aa-cc else 0) + (if f.k i=3 then c.XK q T H (c.b + c.t) 3-cc else 0) +
       (if i∈regular f then c.XK q T H (c.b + c.r) 2-cc else 0) +
       (if i∈uiB f then c.XK q T H (c.b + c.f) 2-cc else 0) +
       (if i∈uno f then c.XK q T H (c.b + c.f) 1-aa else 0):=by
    have hi:=cap i
    by_cases deep:i∈uiB f
    · obtain⟨kd,ex,_⟩ := ukj.mp (Finset.mem_inter.mp deep).2
      have nr:i ∉ regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
      have ns:i ∉ uno f:=fun h=>(by decide:(2 :ℕ)≠1) (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
      simp [qZ.primary,ur5,three,kd,nr,deep,ns,cc]
    by_cases sh:i∈uno f
    · obtain⟨kd,ex,_⟩ := uir.mp (Finset.mem_inter.mp sh).2
      simp [qZ.primary,ur5,three,regular,kd,deep,sh,cc,aa]<;>ring
    interval_cases k:f.k i<;>
      simp [qZ.primary,ur5,regular,three,deep,sh,k,cc,aa]<;>
      split_ifs<;>simp_all [Finset.mem_filter]
  simp only [term,Finset.sum_add_distrib, <- Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ahk.ahW,count]
  rfl
private theorem uzH {u₀ u₁ :I->K} {q :ℕ} {f:Model u₀ u₁ q} (cap : ∀ i,f.k i<=3) :
  count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + tM f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card;intro i hi
  obtain⟨hu,hok⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.aUN (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at part
 change 2097152=count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at part
 unfold tM;omega
private theorem uzJ (c:qZ) (q H h :ℕ) (hq:q=1\/q=2)
  (_lo:5 * q<=H) (hi:H<=42 * q) (seed:h + 5 * q<=H)
  (t n₀ n₁ n₃ E f r₄ tau :ℤ) (positive:c.ai0 q t n₀ n₁ n₃ E f r₄ tau) :
  0 < c.KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain⟨_,_,p₀,p₁,p₂⟩ := positive
 have eq:37 * (q :ℤ) * c.KX q H h t n₀ n₁ n₃ E f r₄ tau =
   (42 * (q :ℤ)-H) * c.KX q (5 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H :ℤ)-5 * q-h) * c.KX q (42 * q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h * c.KX q (42 * q) (37 * q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold qZ.KX qZ.afL qZ.afK qZ.bN3 qZ.UC
  push_cast;ring
 have qp:0 < q:=by omega
 have a:0<=42 * (q :ℤ)-H:=by omega
 have b:0<=(H :ℤ)-5 * q-h:=by omega
 have cc:0<=(h :ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37 * (q :ℤ)) jR
 rcases(show 0 < 42 * (q :ℤ)-H\/0 < (H :ℤ)-5 * q-h\/0 < (h :ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg cc p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg cc p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
private theorem fRA (A b r t f n0 n1 n3 nE nF nR :ℕ) (hA:0 < A) (hb:1<=b)
  (hp:n0 + n1 + n3 + nR + nE=2097152) :
  ((2 * (b * A + (r * nR + t * n3) + f * nF)-1 :ℕ) :ℤ) =
  ((2 * (b * A + r * 2097152)-1 :ℕ) :ℤ)-2 * (r :ℤ) * ((n0 :ℤ) + n1 + nE) +
   (2 * (t :ℤ)-2 * r) * n3 + 2 * (f :ℤ) * nF:=by
 have hba:1<=b * A:=Nat.mul_pos hb hA
 have hpos:1<=2 * (b * A + (r * nR + t * n3) + f * nF):=by omega
 have hpos2:1<=2 * (b * A + r * 2097152):=by omega
 rw [Nat.cast_sub hpos,Nat.cast_sub hpos2]
 have hR:(nR :ℤ)=2097152-n0-n1-n3-nE:=by omega
 push_cast;rw [hR];ring
private theorem ej1 (c:qZ) (q T H M :ℤ) (hM:0 < M) (h0:0<=H) (hH:H<=M)
    (hl:qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.aec * (T + 1) + c.awQ * 0) <=
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.aec * (T + 1) + c.aiZ * 0))
    (hr:qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.aec * (T + 1) + c.awQ * M) <=
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.aec * (T + 1) + c.aiZ * M)) :
    qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H) <=
    qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H):=by
  have h1:=mul_nonneg (show 0<=M-H by omega) (sub_nonneg.mpr hl)
  have h2:=mul_nonneg h0 (sub_nonneg.mpr hr)
  have hsum:M * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H))) =
      (M-H) * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T 0-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T 0 +
      (3 * c.aec * (T + 1) + c.aiZ * 0)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T 0-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T 0 +
      (c.aec * (T + 1) + c.awQ * 0))) +
      H * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T M-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T M +
      (3 * c.aec * (T + 1) + c.aiZ * M)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T M-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T M +
      (c.aec * (T + 1) + c.awQ * M))):=by
    unfold qZ.UC;ring
  have hnn:0<=M * ((qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * (T + 1) + c.aiZ * H)) -
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * (T + 1) + c.awQ * H))):=by
    rw [hsum];exact add_nonneg h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hM)
def qZ.quarter (c:qZ) (q T H :ℕ):Prop :=
  4 * (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * ((T :ℤ) + 1) + c.awQ * H)) + 2 * (c.aec :ℤ) * (T + 1 :ℤ) <=
  4 * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H))
private theorem imv (x y n bonus z k :ℤ) (hn:0<=n) (hz:0<=z) (hk:0<=k) (hxy:x<=y)
  (hb:bonus=0\/(4 * bonus<=n+2*k/\4 * x + 2*z<=4 * y)) :
  n * x + bonus * (2*z)<=n * y + k*z:=by
 rcases hb with rfl | ⟨m,w⟩
 ·linarith only [mul_le_mul_of_nonneg_left hxy hn,mul_nonneg hk hz]
 linarith only [mul_le_mul_of_nonneg_left w hn,mul_le_mul_of_nonneg_right m hz]
theorem hWM {c:qZ} (P:Cert c) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (hq:q=1\/q=2)
    (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (height:mixed q f.F<=42 * q)
    (cap : ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (bonus :ℤ)
    (OT:bonus=0\/(4 * bonus<=(uiB f).card+2*(clearTail f).card/\c.quarter q (c.ad0 q) (mixed q f.F)))
    (pass:c.ai0 q ((f.WF :ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
      (tM f) (uhD f).card ((uh6 f).card + bonus :ℤ) d.natDegree):c.ajm f d marks:=by
  have hok:=of_decide_eq_true P.hok
  obtain⟨hb1,hs2,hJ5,hJs5,hsum12,haux30,_,hJ43s,hs24k,_,h2br,hrle,hcapT,httA,_,_,_,_,huzhAll,hsub2⟩ := hok
  have hs1:1<=c.s:=by omega
  have hJ4:4<=c.J:=by omega
  have hJs4:4<=c.J + c.s:=by omega
  let H:=mixed q f.F
  let h:=TS d
  let T:=c.ad0 q
  let tau:=d.natDegree
  let t :ℤ:=(f.WF :ℤ)-5242874
  let n₀:=count f.k 0;let n₁:=count f.k 1;let n₃:=count f.k 3
  let nR:=(regular f).card;let n₄:=(uh6 f).card;let nF:=(uhD f).card
  let nE:=tM f;let wt:=c.W f marks
  have part:n₀ + n₁ + n₃ + nR + nE=2097152:=uzH cap
  have intPart:(n₀ :ℤ) + n₁ + n₃ + nR + nE=2097152:=by exact_mod_cast part
  have weight:(wt :ℤ)=c.OO n₀ n₁ n₃ nE nF :=
    fRA GJ c.b c.r c.t c.f n₀ n₁ n₃ nE nF nR aRx hb1 part
  have sr0:=pass.1
  have cr0:=pass.2.1
  rw [<- weight] at sr0 cr0
  have sr:1048575 * (c.J + c.s) + c.s * tau<=wt:=by
    zify;linarith only [sr0]
  have hW:f.WF<=wt:=by
    zify
    have hnn1:(0 :ℤ)<=1048575 * ((c.J :ℤ) + c.s-5):=by
      have:(0 :ℤ)<=(c.J :ℤ) + c.s-5:=by omega
      positivity
    have hnn2:(0 :ℤ)<=((c.s :ℤ)-1) * tau:=by
      have:(0 :ℤ)<=(c.s :ℤ)-1:=by omega
      positivity
    linarith only [cr0,hnn1,hnn2]
  have cr:1048575 * (c.J-4 + (c.s-1)) + (c.s-1) * tau<=wt-f.WF:=by
    zify [hJ4,hs1,hW];linarith only [cr0]
  have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi:H<=42 * q:=height
  have hT:H<=T:=Hhi.trans (Nat.mul_le_mul_right q (by omega))
  have sT:q * (c.J + c.s) + h * c.s<=T + 1:=by
    have hh:h<=42 * q:=by omega
    have h1:h * c.s<=42 * q * c.s:=Nat.mul_le_mul_right c.s hh
    have h2:q * (c.J + c.s) + 42 * q * c.s=(c.J + 43 * c.s) * q:=by ring
    have h3:(c.J + 43 * c.s) * q<=c.aux1 * q:=Nat.mul_le_mul_right q hJ43s
    dsimp only [T,qZ.ad0];omega
  have cT:q * (c.J-4 + (c.s-1)) + h * (c.s-1)<=T-H + 1:=by
    have hh:h + 42<=h + 42:=le_rfl
    have h1:q * (c.J-4 + (c.s-1))<=q * (c.J + c.s):=Nat.mul_le_mul_left q (by omega)
    have h2:h * (c.s-1) + H<=42 * q * c.s:=by
      have hhs:h * (c.s-1)<=(42 * q) * (c.s-1):=Nat.mul_le_mul_right _ (by omega)
      have hmul:(42 * q) * (c.s-1) + 42 * q=42 * q * c.s:=by
        cases hcs:c.s with | zero=>omega | succ n=>simp [Nat.mul_succ]
      omega
    have h3:q * (c.J + c.s) + 42 * q * c.s=(c.J + 43 * c.s) * q:=by ring
    have h4:(c.J + 43 * c.s) * q<=c.aux1 * q:=Nat.mul_le_mul_right q hJ43s
    dsimp only [T,qZ.ad0];omega
  have src:=(ufl 1048575 wt c.s q T c.J tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof:=(ufl 1048575 (wt-f.WF) (c.s-1) q (T-H) (c.J-4) tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  have hupv:ag4 1048575 wt c.s q T c.J tau h 1=c.afL q h wt tau:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx:c.s + c.J + 1=c.J + c.s + 1:=by omega
    rw [<- hidx,P.hufc]
    dsimp only [qZ.afL,T,qZ.ad0]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_mul]
  have hupn:ag4 1048575 (wt-f.WF) (c.s-1) q (T-H) (c.J-4) tau h 2=c.afK q H h wt f.WF tau:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    have hidx:c.s-1 + (c.J-4) + 1=c.J-4 + (c.s-1) + 1:=by omega
    rw [<- hidx,P.hufa]
    dsimp only [qZ.afK]
    rw [Nat.cast_sub hW,Nat.cast_sub hT]
    dsimp only [T,qZ.ad0]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_mul]
  rw [hupv] at src;rw [hupn] at cof
  have hseedEq (i:I):(Fintype.card (FC (c.primary f i marks) c.s q T) :ℤ) -
      Fintype.card (FC (c.primary f i marks-f.k i) (c.s-1) q (T-H)) =
      c.XK q T H (c.primary f i marks) (f.k i):=by
    have hm:c.primary f i marks<=12000:=by unfold qZ.primary;split_ifs<;>omega
    have a3M:=Nat.sub_le (c.primary f i marks) (f.k i)
    have hp1:q * (c.s + 2 * c.primary f i marks)<=T + 1:=by
      have h1:q * (c.s + 2 * c.primary f i marks)<=q * (c.s + 24000):=Nat.mul_le_mul_left q (by omega)
      have h2:q * (c.s + 24000)<=q * c.aux1:=Nat.mul_le_mul_left q hs24k
      dsimp only [T,qZ.ad0];rw [Nat.mul_comm c.aux1 q];omega
    have hp2:q * (c.s-1 + 2 * (c.primary f i marks-f.k i))<=T-H + 1:=by
      have h1:q * (c.s-1 + 2 * (c.primary f i marks-f.k i)) + 42 * q<=q * (c.s + 24000) + 42 * q:=by
        have:=Nat.mul_le_mul_left q (show c.s-1 + 2 * (c.primary f i marks-f.k i)<=c.s + 24000 by omega)
        omega
      have h2:q * (c.s + 24000) + 42 * q<=c.aux1 * q:=by
        have h3:(c.s + 24000 + 42) * q<=c.aux1 * q:=by
          have:c.s + 24000 + 42<=c.aux1:=by omega
          exact Nat.mul_le_mul_right q this
        have h4:q * (c.s + 24000) + 42 * q=(c.s + 24000 + 42) * q:=by ring
        omega
      dsimp only [T,qZ.ad0];omega
    have a:=TB (c.primary f i marks) c.s q T hp1
    have b:=TB (c.primary f i marks-f.k i) (c.s-1) q (T-H) hp2
    unfold qZ.XK;zify [hT] at a b;omega
  have p:=uzF c (marks:=marks) f T H cap
  have hpSum:((∑ i,Fintype.card (FC (c.primary f i marks) c.s q T) :ℕ) :ℤ) -
      ((∑ i,Fintype.card (FC (c.primary f i marks-f.k i) (c.s-1) q (T-H)) :ℕ) :ℤ) =
      ∑ i,c.XK q T H (c.primary f i marks) (f.k i):=by
    simp only [Nat.cast_sum, <- Finset.sum_sub_distrib,hseedEq]
  rw [<- hpSum] at p
  have ex:=aO0 c hJs4 (ukc f).card (leftTail f).card (uh6 f).card (clearTail f).card T H hT
  have rr:(Fintype.card (DG.aap (c.b + c.r) c.s c.r c.J q (T + c.s * H)) :ℤ) =
      (c.ttA :ℤ) * ((T :ℤ) + c.s * H + 1)-c.ttB * q:=by
    have hcap2:q * (c.J + 4 * c.s)<=T + c.s * H + 1:=by
      rcases hq with rfl | rfl<;>dsimp only [T,qZ.ad0]<;>omega
    have rcpt:=DG.uvV (c.b + c.r) c.s c.r c.J q (T + c.s * H) h2br hrle hcap2
    rw [P.husd, <- httA] at rcpt
    have hrcpt:(6 :ℤ) * (Fintype.card (DG.aap (c.b + c.r) c.s c.r c.J q (T + c.s * H)) :ℤ) +
        (q :ℤ) * (6 * (c.ttB :ℤ))=6 * ((c.ttA :ℤ) * ((T :ℤ) + c.s * H + 1)):=by
      exact_mod_cast rcpt
    linarith only [hrcpt]
  have positive:=uzJ c q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF ((n₄ :ℤ) + bonus) tau pass
  have hpcC:c.XK q T H c.b 2=qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkB0s.1,P.hrkB0s.2,P.hrkB2.1,P.hrkB2.2]
  have hpcA:c.XK q T H c.b 1=qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkB0s.1,P.hrkB0s.2,P.hrkB1.1,P.hrkB1.2]
  have hpc0:c.XK q T H c.b 0=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H:=by
    unfold qZ.XK qZ.UC;simp only [Nat.sub_zero];rw [P.hrkB0s.1,P.hrkB0s.2,P.hrkB0c.1,P.hrkB0c.2]
  have hpc3:c.XK q T H (c.b + c.t) 3=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkT0s.1,P.hrkT0s.2,P.hrkT3c.1,P.hrkT3c.2]
  have hpcR:c.XK q T H (c.b + c.r) 2=qZ.UC c.rkR0s c.lmR0s c.rkR2 c.lmR2 q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkR0s.1,P.hrkR0s.2,P.hrkR2.1,P.hrkR2.2]
  have hpcF2:c.XK q T H (c.b + c.f) 2=qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkF0s.1,P.hrkF0s.2,P.hrkF2c.1,P.hrkF2c.2]
  have hpcF1:c.XK q T H (c.b + c.f) 1=qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H:=by
    unfold qZ.XK qZ.UC;rw [P.hrkF0s.1,P.hrkF0s.2,P.hrkF1c.1,P.hrkF1c.2]
  rw [hpcC,hpcA,hpc0,hpc3,hpcR,hpcF2,hpcF1] at p
  have huzh:qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
      (c.aec * ((T :ℤ) + 1) + c.awQ * H) <=
      qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
      (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H):=by
    obtain⟨u10,u142,u20,u284⟩ := huzhAll
    rcases hq with rfl | rfl
    · dsimp only [T,qZ.ad0] at *;push_cast at *
      exact ej1 c 1 (c.aux1 * 1) H 42 (by omega) (Int.natCast_nonneg H) (by omega) u10 u142
    · dsimp only [T,qZ.ad0] at *;push_cast at *
      exact ej1 c 2 (c.aux1 * 2) H 84 (by omega) (Int.natCast_nonneg H) (by omega) u20 u284
  have deepBound:=imv _ _ _ bonus ((c.aec :ℤ) * ((T :ℤ) + 1)) (clearTail f).card
    (Int.natCast_nonneg (uiB f).card) (by unfold qZ.aec;positivity) (Int.natCast_nonneg _) huzh (by
      rcases OT with e|⟨e,r⟩
      ·exact Or.inl e
      exact Or.inr ⟨e,by unfold qZ.quarter at r;dsimp only [T,H] at *;linarith only [r]⟩)
  have hsplit:((leftTail f).card:ℤ)+(clearTail f).card=(uiB f).card:=by exact_mod_cast splitTail f
  have tailEq:=congrArg (fun x:ℤ=>x*(c.aec*((T:ℤ)+1)+c.awQ*H)) hsplit

  have huf7_ge:c.awQ<=c.aiZ:=by
    have h1:=car c;have h2:=ej7 c
    rw [<- h1, <- h2]
    apply Finset.sum_le_sum;intro i _
    have hs0:(0 :ℤ)<=(c.s :ℤ) + 2 * i + 1:=by positivity
    have hi0:(0 :ℤ)<=(i :ℤ):=Int.natCast_nonneg i
    nlinarith only [hs0,hi0]
  have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (mul_nonneg (sub_nonneg.mpr huf7_ge) (Int.natCast_nonneg H))
  unfold qZ.ajm qZ.aQ2
  rw [<- Int.ofNat_lt, <- sub_pos]
  simp only [Nat.cast_add,Nat.cast_mul,uf2 _ _ _ _ _ _ _ _ (by decide:1 < wY)]
  rw [rr]
  unfold qZ.KX qZ.bN3 at positive
  have hRegEq:(2097152 :ℤ)-n₀-n₁-n₃-nE=nR:=by omega
  have htEq:t + 5242874=(f.WF :ℤ):=by dsimp only [t];ring
  rw [<- weight,hRegEq,htEq] at positive
  have hFsplit:(nF :ℤ)=(uiB f).card + (uno f).card:=by
    dsimp only [nF];rw [drS,Nat.cast_add]
  have hSsplit:((uno f).card :ℤ)=(ukc f).card + (uh6 f).card:=by
    rw [dr5,Nat.cast_add]
  rw [hFsplit] at positive
  have hpos_rw:((uiB f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) +
      ((uno f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) -
      ((uh6 f).card :ℤ) * (2 * c.aec * ((T :ℤ) + 1)) =
      ((uiB f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) +
      ((ukc f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) +
      ((uh6 f).card :ℤ) * (c.aec * ((T :ℤ) + 1) + c.awQ * H) +
      ((uh6 f).card :ℤ) * ((c.aiZ-c.awQ) * H):=by
    rw [hSsplit];ring
  have hpos_f1:(((uiB f).card :ℤ) + (uno f).card) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) =
      ((uiB f).card :ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      ((uno f).card :ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H):=add_mul ..
  have hpos_f2:(((uiB f).card :ℤ) + (uno f).card) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) =
      ((uiB f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H) +
      ((uno f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H):=add_mul ..
  have hdb_l:((uiB f).card :ℤ) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H +
        (c.aec * ((T :ℤ) + 1) + c.awQ * H)) =
      ((uiB f).card :ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF2c c.lmF2c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB2 c.lmB2 q T H) +
      ((uiB f).card :ℤ) * (c.aec * ((T :ℤ) + 1) + c.awQ * H):=mul_add ..
  have hdb_r:((uiB f).card :ℤ) *
      (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H +
        (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H)) =
      ((uiB f).card :ℤ) * (qZ.UC c.rkF0s c.lmF0s c.rkF1c c.lmF1c q T H-qZ.UC c.rkB0s c.lmB0s c.rkB1 c.lmB1 q T H) +
      ((uiB f).card :ℤ) * (3 * c.aec * ((T :ℤ) + 1) + c.aiZ * H):=mul_add ..
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,qZ.ad0,wY] at src cof p ex positive deepBound hn hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r tailEq ⊢
  push_cast at src cof p ex positive deepBound hn hpos_rw hpos_f1 hpos_f2 hdb_l hdb_r tailEq ⊢
  linarith only [src,cof,p,ex,positive,deepBound,hn,hpos_rw,hpos_f1,hpos_f2,hdb_l,hdb_r,tailEq]
theorem uzX {c:qZ} (P:Cert c) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (height:mixed q f.F<=42 * q)
  (cap : ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:c.an8 f d.natDegree marks):c.ajm f d marks:=by
 exact hWM P hq f wfLo height cap d red 0 (Or.inl rfl) (by simpa only [add_zero,qZ.an8] using pass)
theorem ep5 {c:qZ} (P:Cert c) {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (hq:q=1\/q=2)
    (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5677590)
    (height:mixed q f.F<=42 * q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i,f.k i<=3) (ev:tM f + 3 * (three f).card<=299640)
    (_smallOnes:count f.k 1<=262535)
    (S:Finset K) (P_:K->K[X]) (Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (Hz f z (P_ z) (Az z)))
    (OT : ∀ z∈S,(c.s :ℤ) * G_val f.WF f.k (Az z) +
      2 * (c.f :ℤ) * (((uhD f).card :ℤ)-(Az z∩uhD f).card)<=c.pGap + 1)
    (fy8:c.ajm f den marks) :
    PC u₀ u₁ q S P_ Az
     (5940000000000000000 * q-500000000 * q-acI q-acH q):=by
  have hok:=of_decide_eq_true P.hok
  obtain⟨hb1,hs2,hJ5,hJs5,_,haux30,hseed,_,_,hpDeg,_,_,_,_,hwtB,hbud1,_,hbud2,_,_⟩ := hok
  have hs1:1<=c.s:=by omega
  have hJs4:4<=c.J + c.s:=by omega
  have many : ∀ z∈S,GJ<=(Az z).card:=by
    intro z hz;obtain⟨d⟩ := native z hz
    exact(by decide:GJ<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  let H:=mixed q f.F
  have hT:H<=c.ad0 q:=height.trans (Nat.mul_le_mul_right q (by omega))
  have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
  obtain⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩ := uy5 c f den red
    c.s c.J (c.ad0 q) H hs1 hT hJs4 le_rfl wf fy8
  have comb:(uhD f).card<=45000:=by rw [u2x];exact min_le_left _ _
  have qw':tG Q' wY<=c.pWt:=by
    have k2Q:=weight'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c.s (Nat.sub_le_sub_right wfHi 1048574)) _)
    have hpos:1<=2 * (c.b * GJ + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card):=by
      have:1<=c.b * GJ:=Nat.mul_pos hb1 aRx;omega
    have hpos2:1<=2 * (c.b * GJ + c.t * 99880 + c.f * 45000):=by
      have:1<=c.b * GJ:=Nat.mul_pos hb1 aRx;omega
    have h3:(three f).card<=99880:=by omega
    have hmt:c.t * (three f).card<=c.t * 99880:=Nat.mul_le_mul_left c.t h3
    have hmf:c.f * (uhD f).card<=c.f * 45000:=Nat.mul_le_mul_left c.f comb
    have hregc:2 * c.r * (regular f).card=2 * (c.r * (regular f).card):=by ring
    unfold qZ.W qZ.acP at k2Q;omega
  have zc' (j a :ℕ):((Q'.coeff j).coeff a).natDegree<=c.azc q:=by
    refine(zcap' j a).trans ?_
    unfold qZ.ad0 qZ.azc
    have h1:c.s * H<=c.s * (42 * q):=Nat.mul_le_mul_left c.s height
    have h2:c.aux1 * q + c.s * (42 * q)=(c.aux1 + c.s * 42) * q:=by ring
    exact(Nat.add_le_add_left h1 _).trans (h2 ▸ Nat.mul_le_mul_right q hseed)
  have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P_ z)=0:=by
    obtain⟨d⟩ := native z hz
    have pd:(P_ z).natDegree<=wY:=d.message ▸ d.D.hPdeg
    have onF:evalContact (ubu f.F z) (P_ z)=0:=by
      rw [<- d.message, <- d.aed];unfold lY.kA.F;exact d.D.hFvan
    have fit (i:I):i∈Az z↔(P_ z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
      rw [ubx.udz, <- d.fitSet,d.fullFits,d.message,d.received]
    have hup:three f⊆Az z:=by
      intro i hi;rw [<- d.fitSet];exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    exact root' z he (P_ z) (Az z) pd onF fit (uxb c hb1 (regular f) (uhD f) (three f) (Az z) (uhD f) hup (fun _ _=>Iff.rfl) (many z hz))
  have deficit' (z:K) (hz:z∈S) :
      (tG Q' wY :ℤ)-(∑ i∈Az z,(Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) :ℤ)) +
      2 * (c.b :ℤ) * ((Az z).card-(ubx.A :ℤ))<=c.pGap:=by
    obtain⟨d⟩ := native z hz
    have ch:G_val f.WF f.k (Az z)=(f.WF :ℤ)-1048574 - ∑ i∈Az z,(2 * (f.k i :ℤ)-1):=uld.uz9 d cap
    have forced:three f⊆Az z:=by
      intro i hi;rw [<- d.fitSet];exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
    have hord:=bGd c (marks:=marks) forced cap (fun i=>Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order'
    have hsp:1<=2 * (c.b * GJ + (c.r * (regular f).card + c.t * (three f).card) + c.f * (uhD f).card):=by
      have:1<=c.b * GJ:=Nat.mul_pos hb1 aRx;omega
    have hraw:tG Q' wY + 2 * c.r * (regular f).card<=c.W f marks + c.s * (f.WF-1048574):=weight'
    unfold qZ.W qZ.acP at hraw
    have hwf1:1048574<=f.WF:=wf
    zify [hsp,hwf1] at hraw
    have hcr:=OT z hz
    have hraw_ex:((2 * ((c.b :ℤ) * 1476421 + ((c.r :ℤ) * (regular f).card + (c.t :ℤ) * (three f).card) + (c.f :ℤ) * (uhD f).card)-1) :ℤ) =
        2 * (c.b :ℤ) * 1476421 + 2 * (c.r :ℤ) * (regular f).card + 2 * (c.t :ℤ) * (three f).card + 2 * (c.f :ℤ) * (uhD f).card-1:=by ring
    have h2b:2 * (c.b :ℤ) * (Az z).card-2 * (c.b :ℤ) * 1476421=2 * (c.b :ℤ) * ((Az z).card-(GJ :ℤ)):=by
      have:(GJ :ℤ)=1476421:=rfl;rw [this];ring
    have h2f:2 * (c.f :ℤ) * (uhD f).card-2 * (c.f :ℤ) * (Az z∩uhD f).card =
        2 * (c.f :ℤ) * (((uhD f).card :ℤ)-(Az z∩uhD f).card):=by ring
    have hsc:(c.s :ℤ) * ((f.WF :ℤ)-1048574)-(c.s :ℤ) * (∑ i∈Az z,(2 * (f.k i :ℤ)-1)) =
        (c.s :ℤ) * G_val f.WF f.k (Az z):=by rw [ch];ring
    have hdef:(tG Q' wY :ℤ)-(∑ i∈Az z,(Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) :ℤ)) +
        2 * (c.b :ℤ) * ((Az z).card-(GJ :ℤ))<=c.pGap:=by
      linarith only [hraw,hraw_ex,h2b,h2f,hsc,hcr,hord]
    have hA:(GJ :ℤ)<=(ubx.A :ℤ):=by decide
    have dLU:(0 :ℤ)<=2 * (c.b :ℤ):=by positivity
    nlinarith only [hdef,hA,dLU]
  have hallow:uhe.ail c.b c.pDeg c.pWt c.pGap q (c.azc q) (c.axv q) (c.usQ q)=true:=by
    rcases hq with rfl | rfl
    ·exact P.hallow1
    ·exact P.hallow2
  have ticket:adN u₀ u₁ q (S \ E') P_ Az (c.axv q) :=
    adN.lineOrder Q' c.b c.pDeg (c.azc q) c.pWt c.pGap (c.usQ q) hallow qn' (qd'.trans hpDeg) zc' qw'
      (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
  refine⟨E',1,fun _=>S \ E',fun _=>c.axv q,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
  · intro z hz
    by_cases zz:z∈E'
    ·exact Finset.mem_union_left _ zz
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hreg:(regular f).card<=2097152:=(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
    have hlos:E'.card<=2097152 * (42 * q):=loss'.trans (Nat.mul_le_mul hreg height)
    have huzL:2097152 * (42 * q) + c.axv q <=
        5940000000000000000 * q-500000000 * q-acI q-acH q:=by
      unfold acI acH qZ.axv
      rcases hq with rfl | rfl<;>omega
    exact(Nat.add_le_add_right hlos _).trans huzL
theorem btk {c:qZ} (P:Cert c) (gb :ℤ) (hgb:(c.s :ℤ) * (gb-1) + 2 * (c.f :ℤ) * 45000<=c.pGap + 1)
  {u₀ u₁ :I->K} {q :ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42 * q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap : ∀ i,f.k i<=3) (ev:tM f + 3 * (three f).card<=299640)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K) (P_:K->K[X]) (Az:K->Finset I)
  (native : ∀ z∈S,Nonempty (Hz f z (P_ z) (Az z)))
  (gap : ∀ z∈S,G_val f.WF f.k (Az z) < gb)
  (fy8:c.ajm f den marks) :
  PC u₀ u₁ q S P_ Az
   (5940000000000000000 * q-500000000 * q-acI q-acH q):=by
 have comb:(uhD f).card<=45000:=by rw [u2x];exact min_le_left _ _
 refine ep5 P hq f wfLo wfHi height den red cap ev smallOnes S P_ Az native ?_ fy8
 intro z hz
 have hg:G_val f.WF f.k (Az z)<=gb-1:=by have:=gap z hz;omega
 have hf1:((uhD f).card :ℤ)-(Az z∩uhD f).card<=45000:=by
  have:(uhD f).card<=45000:=comb;omega
 have hs0:(0 :ℤ)<=c.s:=Int.natCast_nonneg c.s
 have hf0:(0 :ℤ)<=2 * (c.f :ℤ):=by positivity
 nlinarith only [hg,hf1,hs0,hf0,hgb]
end ProximityPrize.SubmissionBinaryLower.ufn.aaK
namespace ProximityPrize.SubmissionBinaryLower.ufn.b0c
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
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem bGD:
  oN 1048575 3316 5796 3317 = ![5502903,12165084232,0,12755997116027284,31727353826838862129,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem bGE:
  oN 1048575 3316 5796 5797 = ![13727823,49641932832,0,52053270001910844,215205695769546088849,0,0,0]:=by
 apply Iq 1048575 3316 5796 3317 1240 0 3316 0 3317 0 (0) (by decide) _ _ bGD
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem bGF:
  oN 1048575 3316 5796 9113 = ![19225751,87587716672,6079793152,91842258137852126,493344389632178512524,47521718626716753203,45320300165848,10081819056856]:=by
 apply Iq 1048575 3316 5796 5797 1658 1 3315 2 3315 2 (-2) (by decide) _ _ bGE
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:
  oN 1048575 3316 5796 9113 = ![19225751,87587716672,6079793152,91842258137852126,493344389632178512524,47521718626716753203,45320300165848,10081819056856]:=
 bGF
private theorem bGA:
  oN 1048575 3315 5792 3316 = ![5499586,12154085060,0,12744463664746970,31689108902393340905,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem bGB:
  oN 1048575 3315 5792 5792 = ![13708764,49534577702,0,51940700132171570,214566809157314816195,0,0,0]:=by
 apply Iq 1048575 3315 5792 3316 1238 0 3315 0 3316 0 (0) (by decide) _ _ bGA
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem bGC:
  oN 1048575 3315 5792 5793 = ![13712079,49553778182,0,51960833269994615,214683420291585892835,0,0,0]:=by
 rw[show (5793:ℕ)=5792+1 by decide,Xp,bGB]
 decide +kernel
private theorem b0v:
  oN 1048575 3315 5792 9107 = ![19206691,87452862795,6074291909,91700853774978570,492307670274376607190,47450051217923646995,45251952716183,10069653979255]:=by
 apply Iq 1048575 3315 5792 5793 1657 1 3315 2 3313 2 (-2) (by decide) _ _ bGC
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem dAc:
  oN 1048575 3315 5792 9108 = ![19206692,87452871902,6074295224,91700863324347780,492307757240482002660,47450082874082578145,45251982905888,10069664968480]:=by
 rw[show (9108:ℕ)=9107+1 by decide,Xp,b0v]
 decide +kernel
theorem VA:
  oN 1048575 3315 5792 9108 = ![19206692,87452871902,6074295224,91700863324347780,492307757240482002660,47450082874082578145,45251982905888,10069664968480]:=
 dAc
private abbrev cfg:aaK.qZ :=
 ⟨1714,3316,1602,565,253,5796,19060,20546622643,122249999,1516837431,1516976703,5939915999411919616,
  ⟨true,381,10778536172,122,302,427544,3915296471,14691735491,0,0⟩,⟨true,381,10778536172,122,302,427544,3915296471,27426910512,0,0⟩,
  19225751,87587716672,6079793152,91842258137852126,493344389632178512524,47521718626716753203,45320300165848,10081819056856,19206692,87452871902,6074295224,91700863324347780,492307757240482002660,47450082874082578145,45251982905888,10069664968480,6539364,110611475997,5698639384,14679033494868,5705786020,14700683646210,5712937685,14722355055135,5714407440,14728907222925,24280692085,85494971759535,24319169292,85671112566261,10590558580,30746777875850,10557518466,30627339044445,7688562392,20929871061148,7669719880,20866068508665,7678170731,20893480097700⟩
private theorem cert:aaK.Cert cfg :=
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
abbrev an8 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.an8 f tau marks
abbrev ajm {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 aaK.uzX cert hq f wfLo height cap d red pass
private theorem Xj:cfg.agN 9554615400 3316 9549372525 3315 11780446195 (-3204) (-2074) 506=true:=by decide +kernel
private theorem acz:cfg.DN 1 5 0 (-7563394116267896014710) 29133341821589582 39481115189267086 17785332257353026 (-23625328669118530) (-3895194366235434) 1039874616707366 5478555908345696 (-8339425043057056)=true:=by decide +kernel
private theorem acA:cfg.DN 1 42 0 (-7565552336591232026510) 29133341110941978 39481816943465246 17786034540774396 (-23624182382105644) (-3894491553963000) 1039410376859030 5478555908345696 (-8339649791980344)=true:=by decide +kernel
private theorem acB:cfg.DN 1 42 37 (-7566476561470212105644) 29133116362018690 39482468711833790 17786686309142940 (-23623760482106780) (-3893839785594456) 1039307444651014 5478555908345696 (-8339200090710432)=true:=by decide +kernel
private theorem acC:cfg.DN 2 10 0 (-15126788227549565669170) 58266683623972472 78962230352505576 35570664502980786 (-47250657322661608) (-7790388729902862) 2079749232729102 10957111813079564 (-16678850080616184)=true:=by decide +kernel
private theorem acD:cfg.DN 2 84 0 (-15131104668196237692770) 58266682202677264 78963633860901896 35572069069823526 (-47248364748635836) (-7788983105357994) 2078820753032430 10957111813079564 (-16679299578462760)=true:=by decide +kernel
private theorem acE:cfg.DN 2 84 74 (-15132953117954197851038) 58266232704830688 78964937397638984 35573372606560614 (-47247520948638108) (-7787679568620906) 2078614888616398 10957111813079564 (-16678400175922936)=true:=by decide +kernel
theorem il9 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=434716)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680) (ev47:E+3*n₃<=299640) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f) (hfhi:f<=45000)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=286389999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=264963)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hB4:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+11358*f+44934*r₄)
  (hGeoA:2097176+E+16*n₃<=8*t+12*n₀+7*n₁)
  (hCall79_0:f<=n₁+E)
  (hCall79_1:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+215806*f+853750*r₄)
  (hCall79_2:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+215806*f+853750*r₄):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
  ·rw [aaK.CI acA];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
  ·rw [aaK.CI acB];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
  ·rw [aaK.CI acD];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
  ·rw [aaK.CI acE];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB4,hGeoA,hCall79_0,hCall79_1,hCall79_2]
theorem ip9 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=434716)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680) (ev47:E+3*n₃<=299640) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f) (hfhi:f<=45000)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=286389999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=264963)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hX1:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+113582*f+449342*r₄)
  (hGeoA:2097176+E+16*n₃<=8*t+12*n₀+7*n₁):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
  ·rw [aaK.CI acA];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
  ·rw [aaK.CI acB];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
  ·rw [aaK.CI acD];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
  ·rw [aaK.CI acE];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hX1,hGeoA]
theorem ima (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=434716)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680) (ev47:E+3*n₃<=299640) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f) (hfhi:f<=45000)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=286389999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=264963)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hB1:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+215806*f+853750*r₄)
  (hGeoA:2097176+E+16*n₃<=8*t+12*n₀+7*n₁):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
  ·rw [aaK.CI acA];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
  ·rw [aaK.CI acB];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
  ·rw [aaK.CI acD];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
  ·rw [aaK.CI acE];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB1,hGeoA]
theorem paidLow76J1 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=434716)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680) (ev47:E+3*n₃<=299640) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f) (hfhi:f<=45000)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=286389999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=264963)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hB0:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+11358*f+44934*r₄)
  (hr4:r₄<=n₁) (sites80:2097176+E+16*n₃<=8*t+12*n₀+7*n₁):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
  ·rw [aaK.CI acA];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
  ·rw [aaK.CI acB];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
  ·rw [aaK.CI acD];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
  ·rw [aaK.CI acE];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB0,hr4,sites80]
theorem il8 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (hthi:t<=434716)
  (hn0:0<=n₀) (hn1:0<=n₁) (hn3:0<=n₃) (hE:0<=E) (htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680) (ev47:E+3*n₃<=299640) (htau_le:tau<=t)
  (hf:0<=f) (hr:0<=r₄) (hr_le:r₄<=f) (hfhi:f<=45000)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)
  (hNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=286389999999)
  (hG:t+4*n₀+2*n₁-2*n₃<=264963)
  (hineq:3997610*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E)
  (hB2:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130270*n₁+215806*f+44934*r₄)
  (hGeoA:2097176+E+16*n₃<=8*t+12*n₀+7*n₁)
  (hCall79_0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+215806*f+44934*r₄)
  (hCall79_1:f<=n₁+E):
  cfg.ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold aaK.qZ.ai0
 refine⟨?_,?_,?_⟩
 ·exact aaK.agl Xj n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1])
 ·exact aaK.agm Xj t n₀ n₁ n₃ E f tau (by linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1])
 rcases hq with rfl | rfl
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acz];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
  ·rw [aaK.CI acA];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
  ·rw [aaK.CI acB];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
 ·refine⟨?_,?_,?_⟩
  ·rw [aaK.CI acC];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
  ·rw [aaK.CI acD];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
  ·rw [aaK.CI acE];linarith only[ht0,hthi,hn0,hn1,hn3,hE,htau0,h01,ev47,htau_le,hf,hr,hr_le,hfhi,nzc,hNo,hG,hineq,hB2,hGeoA,hCall79_0,hCall79_1]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<30001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 aaK.btk cert 30001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.b0c
