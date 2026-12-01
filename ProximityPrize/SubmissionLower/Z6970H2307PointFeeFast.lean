import ProximityPrize.SubmissionLower.Z6970H2307GateQuoteFast
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-! Explicit-Nat-primitive copies of the point fee / geometry / room evaluators, with bridge lemmas. -/
namespace Height2307PointCertificates
open Height2307PointRowsCore (Gates)

def gatesF : Gates := ⟨Height2307GateFast.GF, Gated, Height2307GateDispatch.gatedFast⟩

theorem gatesF_eq : gatesF = gates := by
  unfold gatesF
  rw [Height2307GateFast.GF_eq]
end Height2307PointCertificates

namespace Height2307PointFastPrice
open K1_13 (Shape mixed32 volume32 difference chart liftedChart ceilDiv)
open Low6969Prices (BentCap bentIntegral addBent ambientMix tiltedSurface bentGraph bentLift
  taylorLength primaryBox errors incidenceGap physicalDegree tiltedFits activeFitsPrice activeLoss
  activeClips surfaceNumerator32 physicalPriceOld physicalPriceWith physicalPriceTilted
  physicalPriceActive physicalPrice tiltedSurfaceActive)
open Low6969SharedPrice (Surface Rate surfaceScale coord expression deficit slope)

def mixPosN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qj) rj) st) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pb) qt) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qb) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qb) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qj) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qj) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qj) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qt) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qt) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qt) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qb) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qb) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qj) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qj) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qj) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qt) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qt) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 216 pt) qt) rt) st))
def mixNegN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qj) rt) st) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qt) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qb) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qj) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qt) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qt) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pj) qt) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qb) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qb) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qj) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pt) qj) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qj) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qj) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qt) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qt) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qt) rt) sj))
def mixFN (p q r s : Shape) : ℕ :=
  Nat.sub (mixPosN p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t) (mixNegN p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t)
theorem mixFN_eq (p q r s : Shape) : mixFN p q r s = mixF p q r s := by
  simp only [mixFN, mixF, mix4, mixPosN, mixNegN, mixPos, mixNeg, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]

def surfaceNumerator32N (p q : Shape) : ℕ :=
  let L := taylorLength
  let g : Shape := ⟨max p.b (p.j + 1), p.j + 1, min (p.t + 1) ((p.j + 1) / 3)⟩
  let a := liftedChart (L + 1) p
  let b := liftedChart (L + 2) p
  min (mixFN p q (chart (L + 1) p) (chart (L + 2) p))
    (mixFN p q a b + (L + 1) * mixFN p q g b + (L + 2) * mixFN p q g a)

def physicalPriceOldN (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv (surfaceNumerator32N p q) 32 +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b * (chart (taylorLength + 1) p).b)
      incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixFN p q auxBox h + 2 * x.t * mixFN p p p h
  let points := mixFN p q auxBox p + 2 * x.t * mixFN p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)

def physicalPriceWithN (x : Shape) (l surface : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv surface (60 * 32) +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b * (chart (taylorLength + 1) p).b)
      incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixFN p q auxBox h + 2 * x.t * mixFN p p p h
  let points := mixFN p q auxBox p + 2 * x.t * mixFN p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)

def physicalPriceN (x : Shape) (l K : ℕ) : ℕ :=
  if tiltedFits x then
    let base := min (physicalPriceOldN x l) (physicalPriceWithN x l (tiltF x.chamber primaryBox))
    if activeFitsPrice x K then
      min base (physicalPriceWithN x l (tiltF x.chamber primaryBox - activeLoss (activeClips x.chamber K)))
    else base
  else physicalPriceOldN x l

def chargeN (x : Shape) (l scale S : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv S scale +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b *
      (chart (taylorLength + 1) p).b) incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixFN p q auxBox h + 2 * x.t * mixFN p p p h
  let points := mixFN p q auxBox p + 2 * x.t * mixFN p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)

def fourSurfaceN (p q : Shape) : ℕ :=
  mixFN p q (chart (taylorLength+1) p) (chart (taylorLength+2) p)

def contractedPriceN (x h : Shape) (l active : ℕ) : ℕ :=
  let q := Low6969RetainedCut.chamberHull (Low6969RetainedCut.residualBox h l)
  let old := physicalPriceN x l active
  let four := if 0 < q.t then min old (chargeN x l 32 (fourSurfaceN x.chamber q)) else old
  if tiltedFits x then min four (chargeN x l (60*32) (tiltF x.chamber q)) else four

def surfaceN (kind : Surface) (f q : Shape) : ℕ :=
  match kind with
  | .ordinary =>
    let p := f.chamber
    mixFN p q (chart (taylorLength + 1) p) (chart (taylorLength + 2) p)
  | .tilted => tiltF f.chamber q

def weightsN (kind : Surface) (f : Shape) : Shape :=
  let b := surfaceN kind f ⟨1,0,0⟩
  let j := surfaceN kind f ⟨1,1,0⟩ - b
  let t := surfaceN kind f ⟨3,3,1⟩ - 3 * (b+j)
  ⟨b,j,t⟩

def RateFitsN (f : Shape) (u : Rate) : Prop :=
  let p := coord slope u.pivot
  let q := coord f u.pivot
  let w := weightsN u.kind f
  let target := 3 * surfaceScale u.kind * u.amount
  (u.kind = .tilted → tiltedFits f) ∧
  0 < u.split ∧ u.split*p < q ∧
  (∀ i, p * coord f i ≤ q * coord slope i) ∧
  (∀ useIndex : Bool, expression w slope useIndex u.topIndex ≤ target) ∧
  (∀ useIndex : Bool, expression w (deficit q p f) useIndex u.topIndex ≤ target*(q-u.split*p))

instance (f : Shape) (u : Rate) : Decidable (RateFitsN f u) := by
  unfold RateFitsN
  infer_instance

def additiveBaseN (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let h1 := chart (taylorLength+1) p
  let cont := ceilDiv ((errors+2*incidenceGap)*x.b*q.b*h1.b) incidenceGap
  let z := q.plus (p.scale 4)
  let cv := mixFN p q z h + 2*x.t*mixFN p p p h
  let pt := mixFN p q z p + 2*x.t*mixFN p p p p
  ceilDiv cont l + 2*physicalDegree*x.b*q.b +
    ceilDiv (errors*cv+2*incidenceGap*pt) (32*incidenceGap)

def priceN (x : Shape) (l K : ℕ) (u : Rate) : ℕ :=
  ceilDiv (physicalPriceN x l K + u.split*additiveBaseN x l + u.split*u.amount + 1)
    (u.split+1) + Low6969SharedPrice.nonsharedFee x l

theorem surfaceNumerator32N_eq (p q : Shape) : surfaceNumerator32N p q = surfaceNumerator32F p q := by
  simp only [surfaceNumerator32N, surfaceNumerator32F, mixFN_eq]
theorem physicalPriceOldN_eq (x : Shape) (l : ℕ) : physicalPriceOldN x l = physicalPriceOldF x l := by
  simp only [physicalPriceOldN, physicalPriceOldF, surfaceNumerator32N_eq, mixFN_eq]
theorem physicalPriceWithN_eq (x : Shape) (l s : ℕ) : physicalPriceWithN x l s = physicalPriceWithF x l s := by
  simp only [physicalPriceWithN, physicalPriceWithF, mixFN_eq]
theorem physicalPriceN_eq (x : Shape) (l K : ℕ) : physicalPriceN x l K = physicalPriceF x l K := by
  simp only [physicalPriceN, physicalPriceF, physicalPriceOldN_eq, physicalPriceWithN_eq]
theorem chargeN_eq (x : Shape) (l scale S : ℕ) : chargeN x l scale S = chargeF x l scale S := by
  simp only [chargeN, chargeF, mixFN_eq]
theorem fourSurfaceN_eq (p q : Shape) : fourSurfaceN p q = fourSurfaceF p q := by
  simp only [fourSurfaceN, fourSurfaceF, mixFN_eq]
theorem contractedPriceN_eq (x h : Shape) (l active : ℕ) :
    contractedPriceN x h l active = contractedPriceF x h l active := by
  simp only [contractedPriceN, contractedPriceF, physicalPriceN_eq, chargeN_eq, fourSurfaceN_eq]
theorem surfaceN_eq (kind : Surface) (f q : Shape) : surfaceN kind f q = surfaceF kind f q := by
  cases kind <;> simp only [surfaceN, surfaceF, mixFN_eq]
theorem weightsN_eq (kind : Surface) (f : Shape) : weightsN kind f = weightsF kind f := by
  simp only [weightsN, weightsF, surfaceN_eq]
theorem rateFitsN_iff (f : Shape) (u : Rate) : RateFitsN f u ↔ RateFitsF f u := by
  simp only [RateFitsN, RateFitsF, weightsN_eq]
theorem additiveBaseN_eq (x : Shape) (l : ℕ) : additiveBaseN x l = additiveBaseF x l := by
  simp only [additiveBaseN, additiveBaseF, mixFN_eq]
theorem priceN_eq (x : Shape) (l K : ℕ) (u : Rate) : priceN x l K u = priceF x l K u := by
  simp only [priceN, priceF, physicalPriceN_eq, additiveBaseN_eq]

end Height2307PointFastPrice

namespace Height2307PointRowsCore
open K1_13 (Shape)
open Height2307Bands
open Height2307PointFastPrice
open Height2307Allocation (residual)
open Low6969RetainedCut (chamberHull residualBox)
open Low6969Prices (tiltedFits)

def feeN (k : Band) (j t : ℕ) (r : Tile) : ℕ :=
  let y : Shape := ⟨r.hi,j,t⟩
  match r.how with
  | .old => physicalPriceOldN y r.m
  | .four => chargeN y r.m 32 (fourSurfaceN y.chamber (hull k r.m))
  | .tilt => chargeN y r.m 1920 (tiltF y.chamber (hull k r.m))
  | .direct => contractedPriceN y (start k) r.m 179
  | .shared u => priceN y r.m 179 u
  | .gate => additiveBaseN y r.m + Low6969SharedThirdCut.preciseFee y r.m + Height2307GateFast.GF y

def geomN (k : Band) (j t : ℕ) (r : Tile) : Prop :=
  match r.how with
  | .old => True
  | .four => 0 < (hull k r.m).t
  | .tilt => tiltedFits ⟨r.lo,j,t⟩
  | .direct => r.lo = r.hi
  | .shared u => r.lo = r.hi ∧ RateFitsN ⟨r.hi,j,t⟩ u
  | .gate => r.lo = r.hi ∧ Height2307GateDispatch.Gated k.val ⟨r.hi,j,t⟩

instance (k : Band) (j t : ℕ) (r : Tile) : Decidable (geomN k j t r) := by
  cases r with
  | mk lo hi m how debt bucket =>
    cases how with
    | old => unfold geomN; infer_instance
    | four => unfold geomN; infer_instance
    | tilt => unfold geomN; infer_instance
    | direct => unfold geomN; infer_instance
    | shared u => unfold geomN; infer_instance
    | gate =>
      unfold geomN
      letI : Decidable (Height2307GateDispatch.Gated k.val ⟨hi,j,t⟩) := Height2307GateDispatch.gatedFast _ _
      infer_instance

def roomN (k : Band) (j t : ℕ) (r : Tile) : Prop :=
  match r.debt with
  | none => feeN k j t r ≤ allowance k ((start k).t+t) r.lo j t
  | some d => r.lo = r.hi ∧ book k (residual k ⟨r.hi,j,t⟩) = some d ∧
      feeN k j t r + d + reserve k + Low6969Prices.lowerCap ((start k).t+t) ≤ budget

instance (k : Band) (j t : ℕ) (r : Tile) : Decidable (roomN k j t r) := by
  cases r with
  | mk lo hi m how debt bucket =>
    cases debt <;> unfold roomN <;> infer_instance

def paidN (k : Band) (j t : ℕ) (r : Tile) : Bool :=
  (decide (0 < r.m) && checkOrder k r.bucket r.lo j r.m) && decide (geomN k j t r ∧ roomN k j t r)

theorem feeN_eq (k : Band) (j t : ℕ) (r : Tile) :
    feeN k j t r = fee Height2307PointCertificates.gatesF k j t r := by
  obtain ⟨lo,hi,m,how,debt,bucket⟩ := r
  cases how <;> simp only [feeN, fee, physicalPriceOldN_eq, chargeN_eq, fourSurfaceN_eq, contractedPriceN_eq,
    priceN_eq, additiveBaseN_eq] <;> rfl

theorem geomN_iff (k : Band) (j t : ℕ) (r : Tile) :
    geomN k j t r ↔ geom Height2307PointCertificates.gatesF k j t r := by
  obtain ⟨lo,hi,m,how,debt,bucket⟩ := r
  cases how <;> simp only [geomN, geom, rateFitsN_iff] <;> exact Iff.rfl

theorem roomN_iff (k : Band) (j t : ℕ) (r : Tile) :
    roomN k j t r ↔ room Height2307PointCertificates.gatesF k j t r := by
  obtain ⟨lo,hi,m,how,debt,bucket⟩ := r
  cases debt <;> simp only [roomN, room, feeN_eq] <;> exact Iff.rfl

theorem paidN_eq (k : Band) (j t : ℕ) (r : Tile) :
    paidN k j t r = paid Height2307PointCertificates.gatesF k j t r := by
  unfold paidN paid
  rw [decide_eq_decide.mpr (and_congr (geomN_iff k j t r) (roomN_iff k j t r))]
theorem decN_eq (g : Gates) (hg : g = Height2307PointCertificates.gatesF) (k : Band) (j t : ℕ) (r : Tile) :
    decide (geomN k j t r ∧ roomN k j t r) = decide (geom g k j t r ∧ room g k j t r) := by
  subst hg
  exact decide_eq_decide.mpr (and_congr (geomN_iff k j t r) (roomN_iff k j t r))

theorem paidN_eq' (g : Gates) (hg : g = Height2307PointCertificates.gatesF) (k : Band) (j t : ℕ) (r : Tile) :
    paidN k j t r = paid g k j t r := by
  subst hg
  exact paidN_eq k j t r

end Height2307PointRowsCore
