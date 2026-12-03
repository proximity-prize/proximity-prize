import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Final50SurfaceLinearFive
import ProximityPrize.SubmissionLower.Fast017
import ProximityPrize.SubmissionLower.CP_LowJoinAllocation
set_option Elab.async false

-- merge9 module Z6970CompanionBook
section Merged_Z6970CompanionBook
set_option Elab.async false

-- merged module Z6970H2307PointPrices
section Merged_Z6970H2307PointPrices

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Height2307PointRectangle
open K1_13 (Shape InBox ceilDiv)
open K1_13_8_2 (Chamber mixed_mono)
open Low6969RetainedCut (contractedPrice cutPrice fourSurface chamberHull residualBox hull_valid)
open Low6969Prices (physicalPrice physicalPriceOld)
open Low6969GeometryCut (chargedPrice)
open Low6969Monotone (box_refl normalize_mono normalize_chamber plus_mono plus_chamber scale_mono scale_chamber chart_mono chart_chamber)
open Low6969Monotone (box_refl normalize_mono normalize_chamber plus_mono plus_chamber
  scale_mono scale_chamber chart_mono chart_chamber)

/-- `physicalPriceOld` with the mixed surface numerator left free. -/
def charge (x : Shape) (l scale S : ℕ) : ℕ :=
  let p := x.chamber
  let q := Low6969Prices.primaryBox
  let h := K1_13.chart Low6969Prices.taylorLength p
  let numerator := ceilDiv S scale +
    ceilDiv ((Low6969Prices.errors + 2 * Low6969Prices.incidenceGap) * x.b * q.b *
      (K1_13.chart (Low6969Prices.taylorLength + 1) p).b) Low6969Prices.incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := K1_13.mixed32 p q auxBox h + 2 * x.t * K1_13.mixed32 p p p h
  let points := K1_13.mixed32 p q auxBox p + 2 * x.t * K1_13.mixed32 p p p p
  ceilDiv numerator l + 2 * Low6969Prices.physicalDegree * x.b * q.b +
    ceilDiv (Low6969Prices.errors * curves + 2 * Low6969Prices.incidenceGap * points)
      (32 * Low6969Prices.incidenceGap)

theorem cut_eq (x : Shape) (l scale S : ℕ) : cutPrice x l scale S = charge x l scale S := by
  simp only [cutPrice, charge, chargedPrice, Low6969GeometryCut.auxCurves32,
    Low6969GeometryCut.auxPoints32, Low6969GeometryCut.membershipDegree, Nat.mul_assoc]
  rfl

theorem charge_mono {x y : Shape} (h : InBox x y) (hx : 3 * x.t ≤ x.j)
    (hy : 3 * y.t ≤ y.j) (l scale : ℕ) {S S' : ℕ} (hS : S ≤ S') : charge x l scale S ≤ charge y l scale S' := by
  let p := x.chamber
  let p' := y.chamber
  let q : Shape := Low6969Prices.primaryBox
  let L := Low6969Prices.taylorLength
  let A := q.plus (p.scale 4)
  let A' := q.plus (p'.scale 4)
  have hp := normalize_mono h
  have hpc : Chamber p := normalize_chamber x hx
  have hp'c : Chamber p' := normalize_chamber y hy
  have hqc : Chamber q := ⟨by decide, by decide⟩
  have ha : InBox A A' := plus_mono (box_refl q) (scale_mono hp 4)
  have hac : Chamber A := plus_chamber hqc (scale_chamber hpc 4)
  have ha'c : Chamber A' := plus_chamber hqc (scale_chamber hp'c 4)
  have hb := (chart_mono (L+1) hp).1
  have hmain : (Low6969Prices.errors + 2*Low6969Prices.incidenceGap) * x.b * q.b * (K1_13.chart (L+1) p).b ≤
      (Low6969Prices.errors + 2*Low6969Prices.incidenceGap) * y.b * q.b * (K1_13.chart (L+1) p').b := by
    have := h.1
    gcongr
  have hcurve := mixed_mono hp (box_refl q) ha (chart_mono L hp) hp'c hqc ha'c hqc hac (chart_chamber L p)
  have hpoint := mixed_mono hp (box_refl q) ha hp hp'c hqc ha'c hqc hac hpc
  have hcurve' := mixed_mono hp hp hp (chart_mono L hp) hp'c hp'c hp'c hpc hpc (chart_chamber L p)
  have hpoint' := mixed_mono hp hp hp hp hp'c hp'c hp'c hpc hpc hpc
  have htc := Nat.mul_le_mul_left 2 h.2.2
  have hc := Nat.add_le_add hcurve (Nat.mul_le_mul htc hcurve')
  have hn := Nat.add_le_add hpoint (Nat.mul_le_mul htc hpoint')
  have hgeom := Nat.add_le_add (Nat.mul_le_mul_left Low6969Prices.errors hc)
    (Nat.mul_le_mul_left (2*Low6969Prices.incidenceGap) hn)
  have hraw := Nat.mul_le_mul_right q.b (Nat.mul_le_mul_left (2*Low6969Prices.physicalDegree) h.1)
  exact Nat.add_le_add
    (Nat.add_le_add (Low6969Monotone.ceil_mono (Nat.add_le_add
      (Low6969Monotone.ceil_mono hS _) (Low6969Monotone.ceil_mono hmain _)) l) hraw)
    (Low6969Monotone.ceil_mono hgeom _)

end Height2307PointRectangle

namespace Height2307PointWidthAffine
open K1_13 (Shape)
open Low6969Prices (BentCap addBent bentIntegral ambientMix tiltedSurface tiltedFits
  bentGraph bentLift taylorLength)
open Final50SharedPrice (signedFive signed_five_nonneg)

private abbrev Slot := BentCap × ℕ
private def atWidth (x : ℕ) (s : Slot) : BentCap :=
  (⟨s.1.1.b+x*s.2,s.1.1.j,s.1.1.t⟩,s.1.2)
private def add (a b : Slot) : Slot := (addBent a.1 b.1,a.2+b.2)
private def zero : Slot := ((⟨0,0,0⟩,0),0)

private theorem at_add (x : ℕ) (a b : Slot) :
    atWidth x (add a b) = addBent (atWidth x a) (atWidth x b) := by
  simp only [atWidth,add,addBent,Shape.plus,Prod.mk.injEq,Shape.mk.injEq,and_true]
  ring

private theorem fold_slots (x : ℕ) (s : List Slot) :
    (s.map (atWidth x)).foldl addBent (⟨0,0,0⟩,0) = atWidth x (s.foldl add zero) := by
  change (s.map (atWidth x)).foldl addBent (atWidth x zero) = _
  rw [List.foldl_map]
  exact List.foldl_hom (atWidth x) (fun a b => (at_add x a b).symm)

private def raw (s : List BentCap) : ℤ :=
  s.sublists.foldl (fun acc boxes =>
    let p := boxes.foldl addBent (⟨0,0,0⟩,0)
    acc + (-1 : ℤ) ^ (5-boxes.length) * bentIntegral p.1.b p.1.j p.1.t p.2) 0

private theorem integral_affine (B x W J T H : ℤ) :
    bentIntegral (B+x*W) J T H = bentIntegral B J T H + x *
      (bentIntegral (B+W) J T H-bentIntegral B J T H) := by
  simp only [bentIntegral]
  ring

private def integralTerm (boxes : List Slot) (x : ℕ) : ℤ :=
  let p := atWidth x (boxes.foldl add zero)
  (-1 : ℤ) ^ (5-boxes.length) * bentIntegral p.1.b p.1.j p.1.t p.2

private theorem term_affine (boxes : List Slot) (x : ℕ) :
    integralTerm boxes x = integralTerm boxes 0 + (x : ℤ) *
      (integralTerm boxes 1-integralTerm boxes 0) := by
  simp only [integralTerm, atWidth, Nat.cast_add, Nat.cast_mul, zero_mul, one_mul, add_zero, integral_affine]
  ring

private theorem raw_eq_sum (s : List Slot) (x : ℕ) :
    raw (s.map (atWidth x)) = (s.sublists.map (fun a => integralTerm a x)).sum := by
  simp only [raw,List.sublists_map,List.sum_eq_foldl]
  rw [List.foldl_map,List.foldl_map]
  simp only [fold_slots,List.length_map,integralTerm]

private theorem raw_affine (s : List Slot) (x : ℕ) :
    raw (s.map (atWidth x)) = raw (s.map (atWidth 0)) + (x : ℤ) *
      (raw (s.map (atWidth 1))-raw (s.map (atWidth 0))) := by
  simp only [raw_eq_sum]
  generalize s.sublists = rows
  induction rows with
  | nil => simp
  | cons boxes rows ih =>
    simp only [List.map_cons,List.sum_cons,term_affine boxes x,ih]
    ring

private def slots (j t : ℕ) (q : Shape) : List Slot :=
  let p : Shape := ⟨j+1,j,t⟩
  [((p,0),1), ((q,0),0), (bentGraph p,1),
    (bentLift (taylorLength-4) p,taylorLength-4),
    (bentLift (taylorLength-3) p,taylorLength-3)]

private theorem map_slots (j t x : ℕ) (q : Shape) :
    (slots j t q).map (atWidth x) =
      let p : Shape := ⟨j+1+x,j,t⟩
      [(p,0),(q,0),bentGraph p,bentLift (taylorLength-4) p,bentLift (taylorLength-3) p] := by
  simp [slots, atWidth, bentGraph, bentLift, Nat.add_mul, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]

private theorem raw_nonneg (j t x : ℕ) (q : Shape) (ht : 1≤t) (hj : 3*t+3≤j) :
    0 ≤ raw ((slots j t q).map (atWidth x)) := by
  rw [map_slots]
  let p : Shape := ⟨j+1+x,j,t⟩
  have hb : p.j ≤ p.b := by dsimp [p]; omega
  change 0 ≤ signedFive (p,0) (q,0) (bentGraph p) (bentLift (taylorLength-4) p)
    (bentLift (taylorLength-3) p)
  have hch : 3*p.t≤p.j := by dsimp [p]; omega
  exact signed_five_nonneg _ _ _ _ _ ⟨hb,hch,Nat.zero_le _⟩
    (Low48BentSupport.graph_chamber ht hj)
    (Low48BentSupport.lifted_chamber hb hj (by decide))
    (Low48BentSupport.lifted_chamber hb hj (by decide))

/-- Within one index and top degree, the tilted surface increases with width. -/
theorem tilted_width_mono (q : Shape) {b B j t : ℕ} (hb : j+1≤b) (hB : b≤B)
    (ht : 1≤t) (hj : 3*t+3≤j) :
    tiltedSurface (⟨b,j,t⟩ : Shape).chamber q ≤ tiltedSurface (⟨B,j,t⟩ : Shape).chamber q := by
  let s := slots j t q
  let f (x : ℕ) := raw (s.map (atWidth x))
  have ha (x : ℕ) : f x = f 0 + (x : ℤ) * (f 1-f 0) := raw_affine s x
  have hp (x : ℕ) : 0≤f x := raw_nonneg j t x q ht hj
  have hs : 0≤f 1-f 0 := by
    by_contra! h
    have hle : f 1-f 0 ≤ -1 := by omega
    let wid := (f 0).toNat+1
    have hwid : (wid : ℤ)=f 0+1 := by simp [wid,Int.toNat_of_nonneg (hp 0)]
    have hmul := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg wid)
    have hx := hp wid
    rw [ha wid,hwid] at hx
    rw [hwid] at hmul
    simp only [mul_neg,mul_one] at hmul
    omega
  have hr (a : ℕ) (h : j+1≤a) :
      tiltedSurface (⟨a,j,t⟩ : Shape).chamber q = (f (a-(j+1))).toNat := by
    have hmax : max a j = a := max_eq_left (by omega)
    have eq : j+1+(a-(j+1))=a := Nat.add_sub_of_le h
    simp only [f,s,map_slots,eq,tiltedSurface,Shape.chamber,hmax,ambientMix,raw]
  rw [hr _ hb,hr _ (hb.trans hB)]
  apply Int.toNat_le_toNat
  rw [ha (b-(j+1)),ha (B-(j+1))]
  have hw : ((b-(j+1) : ℕ) : ℤ) ≤ ((B-(j+1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.sub_le_sub_right hB (j+1)
  exact add_le_add (le_refl (f 0)) (mul_le_mul_of_nonneg_right hw hs)

end Height2307PointWidthAffine

namespace Height2307PointFastPrice
open K1_13 (Shape mixed32 volume32 difference chart liftedChart ceilDiv)
open Low6969Prices (BentCap bentIntegral addBent ambientMix tiltedSurface bentGraph bentLift
  taylorLength primaryBox errors incidenceGap physicalDegree tiltedFits activeFitsPrice activeLoss
  activeClips surfaceNumerator32 physicalPriceOld physicalPriceWith physicalPriceTilted
  physicalPriceActive physicalPrice tiltedSurfaceActive)
def mixPos (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ :=
  16 * pb * qj * rj * st +
    16 * pb * qj * rt * sj +
    16 * pb * qt * rj * sj +
    144 * pb * qt * rt * st +
    16 * pj * qb * rj * st +
    16 * pj * qb * rt * sj +
    16 * pj * qj * rb * st +
    16 * pj * qj * rt * sb +
    56 * pj * qj * rt * st +
    16 * pj * qt * rb * sj +
    16 * pj * qt * rj * sb +
    56 * pj * qt * rj * st +
    56 * pj * qt * rt * sj +
    16 * pt * qb * rj * sj +
    144 * pt * qb * rt * st +
    16 * pt * qj * rb * sj +
    16 * pt * qj * rj * sb +
    56 * pt * qj * rj * st +
    56 * pt * qj * rt * sj +
    144 * pt * qt * rb * st +
    56 * pt * qt * rj * sj +
    144 * pt * qt * rt * sb +
    216 * pt * qt * rt * st
def mixNeg (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ :=
  48 * pb * qj * rt * st +
    48 * pb * qt * rj * st +
    48 * pb * qt * rt * sj +
    48 * pj * qb * rt * st +
    24 * pj * qj * rj * st +
    24 * pj * qj * rt * sj +
    48 * pj * qt * rb * st +
    24 * pj * qt * rj * sj +
    48 * pj * qt * rt * sb +
    120 * pj * qt * rt * st +
    48 * pt * qb * rj * st +
    48 * pt * qb * rt * sj +
    48 * pt * qj * rb * st +
    24 * pt * qj * rj * sj +
    48 * pt * qj * rt * sb +
    120 * pt * qj * rt * st +
    48 * pt * qt * rb * sj +
    48 * pt * qt * rj * sb +
    120 * pt * qt * rj * st +
    120 * pt * qt * rt * sj
def mix4 (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ :=
  mixPos pb pj pt qb qj qt rb rj rt sb sj st - mixNeg pb pj pt qb qj qt rb rj rt sb sj st
def mixF (p q r s : Shape) : ℕ :=
  mix4 p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t
theorem mixF_eq (p q r s : Shape) : mixF p q r s = mixed32 p q r s := by
  obtain ⟨pb,pj,pt⟩ := p
  obtain ⟨qb,qj,qt⟩ := q
  obtain ⟨rb,rj,rt⟩ := r
  obtain ⟨sb,sj,st⟩ := s
  have key : difference (difference (difference (difference volume32 ⟨pb,pj,pt⟩) ⟨qb,qj,qt⟩)
      ⟨rb,rj,rt⟩) ⟨sb,sj,st⟩ ⟨0,0,0⟩ = (mixPos pb pj pt qb qj qt rb rj rt sb sj st : ℤ) -
        (mixNeg pb pj pt qb qj qt rb rj rt sb sj st : ℤ) := by
    simp only [difference, volume32, K1_13.Shape.plus, mixPos, mixNeg]
    push_cast
    ring
  unfold mixF mix4 mixed32
  dsimp only
  rw [key]
  omega
def bentPos (B J T H : ℕ) : ℕ :=
  H * (160*T^2*H^2 + 540*T^4 + 960*J*H^3 + 960*J*T^2*H + 840*J^2*T^2 + 240*J^3*H +
    640*B*T*H^2 + 1440*B*T^3 + 640*B*J*H^2 + 960*B*J*T*H + 480*B*J^2*T)
def bentNeg (B J T H : ℕ) : ℕ :=
  H * (576*H^4 + 480*T^3*H + 320*J*T*H^2 + 1200*J*T^3 + 480*J^2*H^2 + 480*J^2*T*H +
    240*J^3*T + 960*B*H^3 + 1440*B*T^2*H + 1440*B*J*T^2 + 480*B*J^2*H)
theorem bent_eq (B J T H : ℕ) :
    bentIntegral B J T H = (bentPos B J T H : ℤ) - (bentNeg B J T H : ℤ) := by
  simp only [bentIntegral, bentPos, bentNeg]
  push_cast
  ring
def mixStep (acc : ℕ × ℕ) (boxes : List BentCap) : ℕ × ℕ :=
  let s := boxes.foldl addBent (⟨0,0,0⟩, 0)
  let a := bentPos s.1.b s.1.j s.1.t s.2
  let n := bentNeg s.1.b s.1.j s.1.t s.2
  if (5 - boxes.length) % 2 = 0 then (acc.1 + a, acc.2 + n) else (acc.1 + n, acc.2 + a)
def ambientMixF (caps : List BentCap) : ℕ :=
  let r := caps.sublists.foldl mixStep (0,0)
  r.1 - r.2
private theorem fold_eq (Ls : List (List BentCap)) (a : ℤ) (acc : ℕ × ℕ)
    (h : a = acc.1 - acc.2) :
    Ls.foldl (fun acc boxes =>
      let s := boxes.foldl addBent (⟨0,0,0⟩, 0)
      acc + (-1 : ℤ) ^ (5 - boxes.length) * bentIntegral s.1.b s.1.j s.1.t s.2) a =
      ((Ls.foldl mixStep acc).1 : ℤ) - (Ls.foldl mixStep acc).2 := by
  induction Ls generalizing a acc with
  | nil => simpa using h
  | cons boxes rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [bent_eq, h, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (5 - boxes.length) with e | e
    · simp only [mixStep, e, ↓reduceIte, pow_zero, one_mul]
      push_cast; ring
    · simp only [mixStep, e, Nat.one_ne_zero, ↓reduceIte, pow_one]
      push_cast; ring
theorem ambientMix_eq (caps : List BentCap) : ambientMix caps = ambientMixF caps := by
  have key := fold_eq caps.sublists 0 (0,0) (by simp)
  unfold ambientMix ambientMixF
  dsimp only at key ⊢
  rw [key]
  omega
def tiltFRef (p q : Shape) : ℕ :=
  ambientMixF [(p, 0), (q, 0), bentGraph p,
    bentLift (taylorLength - 4) p, bentLift (taylorLength - 3) p]
theorem tiltFRef_eq (p q : Shape) : tiltFRef p q = tiltedSurface p q := by
  unfold tiltFRef tiltedSurface
  rw [ambientMix_eq]
/-! Kernel-friendly unrolled evaluator for the five-cap inclusion-exclusion. -/
def bentPosN (B J T H : ℕ) : ℕ := Nat.mul H (Nat.add (Nat.mul T (Nat.add (Nat.mul T (Nat.add (Nat.mul H (Nat.add (Nat.mul H (160)) (Nat.mul J (960)))) (Nat.add (Nat.mul T (Nat.add (Nat.mul T (540)) (Nat.mul B (1440)))) (Nat.mul J (Nat.mul J (840)))))) (Nat.mul B (Nat.add (Nat.mul H (Nat.add (Nat.mul H (640)) (Nat.mul J (960)))) (Nat.mul J (Nat.mul J (480))))))) (Nat.mul H (Nat.mul J (Nat.add (Nat.mul H (Nat.add (Nat.mul H (960)) (Nat.mul B (640)))) (Nat.mul J (Nat.mul J (240)))))))
def bentNegN (B J T H : ℕ) : ℕ := Nat.mul H (Nat.add (Nat.mul H (Nat.add (Nat.mul H (Nat.add (Nat.mul H (Nat.add (Nat.mul H (576)) (Nat.mul B (960)))) (Nat.mul J (Nat.add (Nat.mul T (320)) (Nat.mul J (480)))))) (Nat.add (Nat.mul T (Nat.add (Nat.mul T (Nat.add (Nat.mul T (480)) (Nat.mul B (1440)))) (Nat.mul J (Nat.mul J (480))))) (Nat.mul J (Nat.mul J (Nat.mul B (480))))))) (Nat.mul T (Nat.mul J (Nat.add (Nat.mul T (Nat.add (Nat.mul T (1200)) (Nat.mul B (1440)))) (Nat.mul J (Nat.mul J (240)))))))
def ambN (fa fn : ℕ → ℕ → ℕ → ℕ → ℕ) (b0 j0 t0 h0 b1 j1 t1 h1 b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (fn 0 0 0 0)) (fa (Nat.add 0 b0) (Nat.add 0 j0) (Nat.add 0 t0) (Nat.add 0 h0))) (fa (Nat.add 0 b1) (Nat.add 0 j1) (Nat.add 0 t1) (Nat.add 0 h1))) (fn (Nat.add (Nat.add 0 b0) b1) (Nat.add (Nat.add 0 j0) j1) (Nat.add (Nat.add 0 t0) t1) (Nat.add (Nat.add 0 h0) h1))) (fa (Nat.add 0 b2) (Nat.add 0 j2) (Nat.add 0 t2) (Nat.add 0 h2))) (fn (Nat.add (Nat.add 0 b0) b2) (Nat.add (Nat.add 0 j0) j2) (Nat.add (Nat.add 0 t0) t2) (Nat.add (Nat.add 0 h0) h2))) (fn (Nat.add (Nat.add 0 b1) b2) (Nat.add (Nat.add 0 j1) j2) (Nat.add (Nat.add 0 t1) t2) (Nat.add (Nat.add 0 h1) h2))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) (Nat.add (Nat.add (Nat.add 0 h0) h1) h2))) (fa (Nat.add 0 b3) (Nat.add 0 j3) (Nat.add 0 t3) (Nat.add 0 h3))) (fn (Nat.add (Nat.add 0 b0) b3) (Nat.add (Nat.add 0 j0) j3) (Nat.add (Nat.add 0 t0) t3) (Nat.add (Nat.add 0 h0) h3))) (fn (Nat.add (Nat.add 0 b1) b3) (Nat.add (Nat.add 0 j1) j3) (Nat.add (Nat.add 0 t1) t3) (Nat.add (Nat.add 0 h1) h3))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b1) b3) (Nat.add (Nat.add (Nat.add 0 j0) j1) j3) (Nat.add (Nat.add (Nat.add 0 t0) t1) t3) (Nat.add (Nat.add (Nat.add 0 h0) h1) h3))) (fn (Nat.add (Nat.add 0 b2) b3) (Nat.add (Nat.add 0 j2) j3) (Nat.add (Nat.add 0 t2) t3) (Nat.add (Nat.add 0 h2) h3))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b2) b3) (Nat.add (Nat.add (Nat.add 0 j0) j2) j3) (Nat.add (Nat.add (Nat.add 0 t0) t2) t3) (Nat.add (Nat.add (Nat.add 0 h0) h2) h3))) (fa (Nat.add (Nat.add (Nat.add 0 b1) b2) b3) (Nat.add (Nat.add (Nat.add 0 j1) j2) j3) (Nat.add (Nat.add (Nat.add 0 t1) t2) t3) (Nat.add (Nat.add (Nat.add 0 h1) h2) h3))) (fn (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b3) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j3) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t3) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h3))) (fa (Nat.add 0 b4) (Nat.add 0 j4) (Nat.add 0 t4) (Nat.add 0 h4))) (fn (Nat.add (Nat.add 0 b0) b4) (Nat.add (Nat.add 0 j0) j4) (Nat.add (Nat.add 0 t0) t4) (Nat.add (Nat.add 0 h0) h4))) (fn (Nat.add (Nat.add 0 b1) b4) (Nat.add (Nat.add 0 j1) j4) (Nat.add (Nat.add 0 t1) t4) (Nat.add (Nat.add 0 h1) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b1) b4) (Nat.add (Nat.add (Nat.add 0 j0) j1) j4) (Nat.add (Nat.add (Nat.add 0 t0) t1) t4) (Nat.add (Nat.add (Nat.add 0 h0) h1) h4))) (fn (Nat.add (Nat.add 0 b2) b4) (Nat.add (Nat.add 0 j2) j4) (Nat.add (Nat.add 0 t2) t4) (Nat.add (Nat.add 0 h2) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b2) b4) (Nat.add (Nat.add (Nat.add 0 j0) j2) j4) (Nat.add (Nat.add (Nat.add 0 t0) t2) t4) (Nat.add (Nat.add (Nat.add 0 h0) h2) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b1) b2) b4) (Nat.add (Nat.add (Nat.add 0 j1) j2) j4) (Nat.add (Nat.add (Nat.add 0 t1) t2) t4) (Nat.add (Nat.add (Nat.add 0 h1) h2) h4))) (fn (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h4))) (fn (Nat.add (Nat.add 0 b3) b4) (Nat.add (Nat.add 0 j3) j4) (Nat.add (Nat.add 0 t3) t4) (Nat.add (Nat.add 0 h3) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b0) b3) b4) (Nat.add (Nat.add (Nat.add 0 j0) j3) j4) (Nat.add (Nat.add (Nat.add 0 t0) t3) t4) (Nat.add (Nat.add (Nat.add 0 h0) h3) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b1) b3) b4) (Nat.add (Nat.add (Nat.add 0 j1) j3) j4) (Nat.add (Nat.add (Nat.add 0 t1) t3) t4) (Nat.add (Nat.add (Nat.add 0 h1) h3) h4))) (fn (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h3) h4))) (fa (Nat.add (Nat.add (Nat.add 0 b2) b3) b4) (Nat.add (Nat.add (Nat.add 0 j2) j3) j4) (Nat.add (Nat.add (Nat.add 0 t2) t3) t4) (Nat.add (Nat.add (Nat.add 0 h2) h3) h4))) (fn (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h2) h3) h4))) (fn (Nat.add (Nat.add (Nat.add (Nat.add 0 b1) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j1) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t1) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h1) h2) h3) h4))) (fa (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h3) h4)))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (fa 0 0 0 0)) (fn (Nat.add 0 b0) (Nat.add 0 j0) (Nat.add 0 t0) (Nat.add 0 h0))) (fn (Nat.add 0 b1) (Nat.add 0 j1) (Nat.add 0 t1) (Nat.add 0 h1))) (fa (Nat.add (Nat.add 0 b0) b1) (Nat.add (Nat.add 0 j0) j1) (Nat.add (Nat.add 0 t0) t1) (Nat.add (Nat.add 0 h0) h1))) (fn (Nat.add 0 b2) (Nat.add 0 j2) (Nat.add 0 t2) (Nat.add 0 h2))) (fa (Nat.add (Nat.add 0 b0) b2) (Nat.add (Nat.add 0 j0) j2) (Nat.add (Nat.add 0 t0) t2) (Nat.add (Nat.add 0 h0) h2))) (fa (Nat.add (Nat.add 0 b1) b2) (Nat.add (Nat.add 0 j1) j2) (Nat.add (Nat.add 0 t1) t2) (Nat.add (Nat.add 0 h1) h2))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) (Nat.add (Nat.add (Nat.add 0 h0) h1) h2))) (fn (Nat.add 0 b3) (Nat.add 0 j3) (Nat.add 0 t3) (Nat.add 0 h3))) (fa (Nat.add (Nat.add 0 b0) b3) (Nat.add (Nat.add 0 j0) j3) (Nat.add (Nat.add 0 t0) t3) (Nat.add (Nat.add 0 h0) h3))) (fa (Nat.add (Nat.add 0 b1) b3) (Nat.add (Nat.add 0 j1) j3) (Nat.add (Nat.add 0 t1) t3) (Nat.add (Nat.add 0 h1) h3))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b1) b3) (Nat.add (Nat.add (Nat.add 0 j0) j1) j3) (Nat.add (Nat.add (Nat.add 0 t0) t1) t3) (Nat.add (Nat.add (Nat.add 0 h0) h1) h3))) (fa (Nat.add (Nat.add 0 b2) b3) (Nat.add (Nat.add 0 j2) j3) (Nat.add (Nat.add 0 t2) t3) (Nat.add (Nat.add 0 h2) h3))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b2) b3) (Nat.add (Nat.add (Nat.add 0 j0) j2) j3) (Nat.add (Nat.add (Nat.add 0 t0) t2) t3) (Nat.add (Nat.add (Nat.add 0 h0) h2) h3))) (fn (Nat.add (Nat.add (Nat.add 0 b1) b2) b3) (Nat.add (Nat.add (Nat.add 0 j1) j2) j3) (Nat.add (Nat.add (Nat.add 0 t1) t2) t3) (Nat.add (Nat.add (Nat.add 0 h1) h2) h3))) (fa (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b3) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j3) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t3) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h3))) (fn (Nat.add 0 b4) (Nat.add 0 j4) (Nat.add 0 t4) (Nat.add 0 h4))) (fa (Nat.add (Nat.add 0 b0) b4) (Nat.add (Nat.add 0 j0) j4) (Nat.add (Nat.add 0 t0) t4) (Nat.add (Nat.add 0 h0) h4))) (fa (Nat.add (Nat.add 0 b1) b4) (Nat.add (Nat.add 0 j1) j4) (Nat.add (Nat.add 0 t1) t4) (Nat.add (Nat.add 0 h1) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b1) b4) (Nat.add (Nat.add (Nat.add 0 j0) j1) j4) (Nat.add (Nat.add (Nat.add 0 t0) t1) t4) (Nat.add (Nat.add (Nat.add 0 h0) h1) h4))) (fa (Nat.add (Nat.add 0 b2) b4) (Nat.add (Nat.add 0 j2) j4) (Nat.add (Nat.add 0 t2) t4) (Nat.add (Nat.add 0 h2) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b2) b4) (Nat.add (Nat.add (Nat.add 0 j0) j2) j4) (Nat.add (Nat.add (Nat.add 0 t0) t2) t4) (Nat.add (Nat.add (Nat.add 0 h0) h2) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b1) b2) b4) (Nat.add (Nat.add (Nat.add 0 j1) j2) j4) (Nat.add (Nat.add (Nat.add 0 t1) t2) t4) (Nat.add (Nat.add (Nat.add 0 h1) h2) h4))) (fa (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h4))) (fa (Nat.add (Nat.add 0 b3) b4) (Nat.add (Nat.add 0 j3) j4) (Nat.add (Nat.add 0 t3) t4) (Nat.add (Nat.add 0 h3) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b0) b3) b4) (Nat.add (Nat.add (Nat.add 0 j0) j3) j4) (Nat.add (Nat.add (Nat.add 0 t0) t3) t4) (Nat.add (Nat.add (Nat.add 0 h0) h3) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b1) b3) b4) (Nat.add (Nat.add (Nat.add 0 j1) j3) j4) (Nat.add (Nat.add (Nat.add 0 t1) t3) t4) (Nat.add (Nat.add (Nat.add 0 h1) h3) h4))) (fa (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h3) h4))) (fn (Nat.add (Nat.add (Nat.add 0 b2) b3) b4) (Nat.add (Nat.add (Nat.add 0 j2) j3) j4) (Nat.add (Nat.add (Nat.add 0 t2) t3) t4) (Nat.add (Nat.add (Nat.add 0 h2) h3) h4))) (fa (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h2) h3) h4))) (fa (Nat.add (Nat.add (Nat.add (Nat.add 0 b1) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add 0 j1) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add 0 t1) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add 0 h1) h2) h3) h4))) (fn (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 b0) b1) b2) b3) b4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 j0) j1) j2) j3) j4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 t0) t1) t2) t3) t4) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 h0) h1) h2) h3) h4)))
theorem bentPosN_eq (B J T H : ℕ) : bentPosN B J T H = bentPos B J T H := by
  unfold bentPosN bentPos
  simp only [Nat.add_eq, Nat.mul_eq]
  ring
theorem bentNegN_eq (B J T H : ℕ) : bentNegN B J T H = bentNeg B J T H := by
  unfold bentNegN bentNeg
  simp only [Nat.add_eq, Nat.mul_eq]
  ring
set_option maxRecDepth 100000 in
theorem ambN_ref (c0 c1 c2 c3 c4 : BentCap) :
    ambientMixF [c0,c1,c2,c3,c4] = ambN bentPos bentNeg c0.1.b c0.1.j c0.1.t c0.2 c1.1.b c1.1.j c1.1.t c1.2
      c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2 := by
  with_unfolding_all exact rfl
def tiltF (p q : Shape) : ℕ :=
  ambN bentPosN bentNegN p.b p.j p.t 0 q.b q.j q.t 0
    (bentGraph p).1.b (bentGraph p).1.j (bentGraph p).1.t (bentGraph p).2
    (bentLift (taylorLength - 4) p).1.b (bentLift (taylorLength - 4) p).1.j (bentLift (taylorLength - 4) p).1.t (bentLift (taylorLength - 4) p).2
    (bentLift (taylorLength - 3) p).1.b (bentLift (taylorLength - 3) p).1.j (bentLift (taylorLength - 3) p).1.t (bentLift (taylorLength - 3) p).2
theorem tiltF_eq (p q : Shape) : tiltF p q = tiltedSurface p q := by
  rw [← tiltFRef_eq]
  unfold tiltF tiltFRef
  rw [ambN_ref]
  have h1 : bentPosN = bentPos := funext fun a => funext fun b => funext fun c => funext fun d => bentPosN_eq a b c d
  have h2 : bentNegN = bentNeg := funext fun a => funext fun b => funext fun c => funext fun d => bentNegN_eq a b c d
  rw [h1, h2]
def surfaceNumerator32F (p q : Shape) : ℕ :=
  let L := taylorLength
  let g : Shape := ⟨max p.b (p.j + 1), p.j + 1, min (p.t + 1) ((p.j + 1) / 3)⟩
  let a := liftedChart (L + 1) p
  let b := liftedChart (L + 2) p
  min (mixF p q (chart (L + 1) p) (chart (L + 2) p))
    (mixF p q a b + (L + 1) * mixF p q g b + (L + 2) * mixF p q g a)
def physicalPriceOldF (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv (surfaceNumerator32F p q) 32 +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b * (chart (taylorLength + 1) p).b)
      incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixF p q auxBox h + 2 * x.t * mixF p p p h
  let points := mixF p q auxBox p + 2 * x.t * mixF p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)
def physicalPriceWithF (x : Shape) (l surface : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv surface (60 * 32) +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b * (chart (taylorLength + 1) p).b)
      incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixF p q auxBox h + 2 * x.t * mixF p p p h
  let points := mixF p q auxBox p + 2 * x.t * mixF p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)
def physicalPriceF (x : Shape) (l K : ℕ) : ℕ :=
  if tiltedFits x then
    let base := min (physicalPriceOldF x l) (physicalPriceWithF x l (tiltF x.chamber primaryBox))
    if activeFitsPrice x K then
      min base (physicalPriceWithF x l (tiltF x.chamber primaryBox - activeLoss (activeClips x.chamber K)))
    else base
  else physicalPriceOldF x l
theorem physicalPriceOldF_eq (x : Shape) (l : ℕ) : physicalPriceOldF x l = physicalPriceOld x l := by
  simp only [physicalPriceOldF, physicalPriceOld, surfaceNumerator32F, surfaceNumerator32, mixF_eq]
theorem physicalPriceWithF_eq (x : Shape) (l s : ℕ) : physicalPriceWithF x l s = physicalPriceWith x l s := by
  simp only [physicalPriceWithF, physicalPriceWith, mixF_eq]
theorem physicalPriceF_eq (x : Shape) (l K : ℕ) : physicalPriceF x l K = physicalPrice x l K := by
  simp only [physicalPriceF, physicalPrice, physicalPriceTilted, physicalPriceActive,
    tiltedSurfaceActive, physicalPriceOldF_eq, physicalPriceWithF_eq, tiltF_eq]
def chargeF (x : Shape) (l scale S : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv S scale +
    ceilDiv ((errors + 2 * incidenceGap) * x.b * q.b *
      (chart (taylorLength + 1) p).b) incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixF p q auxBox h + 2 * x.t * mixF p p p h
  let points := mixF p q auxBox p + 2 * x.t * mixF p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (errors * curves + 2 * incidenceGap * points) (32 * incidenceGap)
theorem chargeF_eq (x : Shape) (l scale S : ℕ) :
    chargeF x l scale S = Low6969RetainedCut.cutPrice x l scale S := by
  rw [Height2307PointRectangle.cut_eq]
  simp only [chargeF, Height2307PointRectangle.charge, mixF_eq]
def fourSurfaceF (p q : Shape) : ℕ :=
  mixF p q (chart (taylorLength+1) p) (chart (taylorLength+2) p)
theorem fourSurfaceF_eq (p q : Shape) : fourSurfaceF p q = Low6969RetainedCut.fourSurface p q := by
  simp only [fourSurfaceF, Low6969RetainedCut.fourSurface, mixF_eq]
def contractedPriceF (x h : Shape) (l active : ℕ) : ℕ :=
  let q := Low6969RetainedCut.chamberHull (Low6969RetainedCut.residualBox h l)
  let old := physicalPriceF x l active
  let four := if 0 < q.t then min old (chargeF x l 32 (fourSurfaceF x.chamber q)) else old
  if tiltedFits x then min four (chargeF x l (60*32) (tiltF x.chamber q)) else four
theorem contractedPriceF_eq (x h : Shape) (l active : ℕ) :
    contractedPriceF x h l active = Low6969RetainedCut.contractedPrice x h l active := by
  simp only [contractedPriceF, Low6969RetainedCut.contractedPrice, physicalPriceF_eq, chargeF_eq,
    fourSurfaceF_eq, tiltF_eq]
open Low6969SharedPrice (Surface Rate surfaceScale coord expression deficit slope)
def surfaceF (kind : Surface) (f q : Shape) : ℕ :=
  match kind with
  | .ordinary =>
    let p := f.chamber
    mixF p q (chart (taylorLength + 1) p) (chart (taylorLength + 2) p)
  | .tilted => tiltF f.chamber q
theorem surfaceF_eq (kind : Surface) (f q : Shape) :
    surfaceF kind f q = Low6969SharedPrice.surface kind f q := by
  cases kind <;> simp only [surfaceF, Low6969SharedPrice.surface, mixF_eq, tiltF_eq]
def weightsF (kind : Surface) (f : Shape) : Shape :=
  let b := surfaceF kind f ⟨1,0,0⟩
  let j := surfaceF kind f ⟨1,1,0⟩ - b
  let t := surfaceF kind f ⟨3,3,1⟩ - 3 * (b+j)
  ⟨b,j,t⟩
theorem weightsF_eq (kind : Surface) (f : Shape) :
    weightsF kind f = Low6969SharedPrice.weights kind f := by
  simp only [weightsF, Low6969SharedPrice.weights, surfaceF_eq]
def RateFitsF (f : Shape) (u : Rate) : Prop :=
  let p := coord slope u.pivot
  let q := coord f u.pivot
  let w := weightsF u.kind f
  let target := 3 * surfaceScale u.kind * u.amount
  (u.kind = .tilted → tiltedFits f) ∧
  0 < u.split ∧ u.split*p < q ∧
  (∀ i, p * coord f i ≤ q * coord slope i) ∧
  (∀ useIndex : Bool, expression w slope useIndex u.topIndex ≤ target) ∧
  (∀ useIndex : Bool, expression w (deficit q p f) useIndex u.topIndex ≤ target*(q-u.split*p))
instance (f : Shape) (u : Rate) : Decidable (RateFitsF f u) := by
  unfold RateFitsF
  infer_instance
theorem rateFitsF_iff (f : Shape) (u : Rate) : RateFitsF f u ↔ Low6969SharedPrice.RateFits f u := by
  simp only [RateFitsF, Low6969SharedPrice.RateFits, weightsF_eq]
def additiveBaseF (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let h1 := chart (taylorLength+1) p
  let cont := ceilDiv ((errors+2*incidenceGap)*x.b*q.b*h1.b) incidenceGap
  let z := q.plus (p.scale 4)
  let cv := mixF p q z h + 2*x.t*mixF p p p h
  let pt := mixF p q z p + 2*x.t*mixF p p p p
  ceilDiv cont l + 2*physicalDegree*x.b*q.b +
    ceilDiv (errors*cv+2*incidenceGap*pt) (32*incidenceGap)
def priceF (x : Shape) (l K : ℕ) (u : Rate) : ℕ :=
  ceilDiv (physicalPriceF x l K + u.split*additiveBaseF x l + u.split*u.amount + 1)
    (u.split+1) + Low6969SharedPrice.nonsharedFee x l
theorem priceF_eq (x : Shape) (l K : ℕ) (u : Rate) :
    priceF x l K u = Low6969SharedPrice.price x l K u := by
  simp only [priceF, Low6969SharedPrice.price, Low6969SharedPrice.additiveBase, additiveBaseF,
    physicalPriceF_eq, mixF_eq]

theorem additiveBaseF_eq (x : Shape) (l : ℕ) : additiveBaseF x l = Low6969SharedPrice.additiveBase x l := by
  simp only [additiveBaseF, Low6969SharedPrice.additiveBase, mixF_eq]

end Height2307PointFastPrice

end Merged_Z6970H2307PointPrices

-- merged module Z6970CompanionCount
section Merged_Z6970CompanionCount

set_option autoImplicit false
set_option Elab.async false

namespace Height2307Companion
open K1_13 (Shape InBox)
open Finset
open scoped BigOperators

def legal (x : Shape) : Prop :=
  1 ≤ x.t ∧ 3*x.t ≤ x.j ∧ x.t ≤ x.b ∧ x.j ≤ 2*x.b+x.t

def number (b j t : ℕ) : ℕ := min b (min (j/3) t)

/-- A charge is either per partner or per unit of its degree. -/
def charge (byDegree : Bool) (rate : ℕ) (x : Shape) : ℕ :=
  if byDegree then rate*x.b else rate

def bill (byDegree : Bool) (rate b j t : ℕ) : ℕ :=
  rate * (if byDegree then b else number b j t)

theorem sum_le_bill {ι : Type*} {s : Finset ι} {a : ι → Shape} {cost : ι → ℕ}
    {b j t rate : ℕ} {byDegree : Bool}
    (ha : ∀ i ∈ s, legal (a i))
    (hb : (∑ i ∈ s, (a i).b) ≤ b)
    (hj : (∑ i ∈ s, (a i).j) ≤ j)
    (ht : (∑ i ∈ s, (a i).t) ≤ t)
    (hcost : ∀ i ∈ s, cost i ≤ charge byDegree rate (a i)) :
    (∑ i ∈ s, cost i) ≤ bill byDegree rate b j t := by
  have h := sum_le_sum hcost
  cases byDegree with
  | true =>
      simpa only [charge,bill,if_true,←mul_sum] using h.trans
        (show (∑ i ∈ s, charge true rate (a i)) ≤ bill true rate b j t by
          simpa only [charge,bill,if_true,←mul_sum] using Nat.mul_le_mul_left rate hb)
  | false =>
      have oneT : s.card ≤ ∑ i ∈ s, (a i).t := by
        simpa using (sum_le_sum (fun i hi => (ha i hi).1))
      have topB : (∑ i ∈ s, (a i).t) ≤ ∑ i ∈ s, (a i).b :=
        sum_le_sum (fun i hi => (ha i hi).2.2.1)
      have threeJ : 3*(∑ i ∈ s, (a i).t) ≤ ∑ i ∈ s, (a i).j := by
        rw [mul_sum]
        exact sum_le_sum (fun i hi => (ha i hi).2.1)
      have hc : s.card ≤ number b j t := le_min (oneT.trans (topB.trans hb))
        (le_min (by omega) (oneT.trans ht))
      have hz : (∑ i ∈ s, charge false rate (a i)) = rate*s.card := by
        simp [charge,Nat.mul_comm]
      rw [hz] at h
      exact h.trans (Nat.mul_le_mul_left rate hc)

theorem member_fits {ι : Type*} {s : Finset ι} {a : ι → Shape}
    {b j t : ℕ} (hb : (∑ i ∈ s, (a i).b) ≤ b)
    (hj : (∑ i ∈ s, (a i).j) ≤ j) (ht : (∑ i ∈ s, (a i).t) ≤ t)
    {i : ι} (hi : i ∈ s) : InBox (a i) ⟨b,j,t⟩ :=
  ⟨(single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hb,
   (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hj,
   (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans ht⟩

end Height2307Companion

end Merged_Z6970CompanionCount

-- merged module Z6970CompanionRegistry
section Merged_Z6970CompanionRegistry
set_option autoImplicit false
set_option Elab.async false

namespace Height2307Companion
open K1_13 (Shape InBox)
open Finset
open scoped BigOperators

structure Rule where
  band : ℕ
  cap : Shape
  byDegree : Bool
  rate : ℕ

def normBox (r : Shape) : Shape :=
  let t := number r.b r.j r.t
  ⟨r.b,min r.j (2*r.b+t),t⟩

theorem fit_norm {x r : Shape} (hx : legal x) (hr : InBox x r) : InBox x (normBox r) := by
  obtain ⟨h0,hj,hb,hi⟩ := hx
  obtain ⟨hB,hJ,hT⟩ := hr
  have h : x.t ≤ number r.b r.j r.t := le_min (hb.trans hB) (le_min (by omega) hT)
  exact ⟨hB,le_min hJ (by omega),h⟩

def applies (k : ℕ) (rest : Shape) (r : Rule) : Bool :=
  let n := normBox rest
  decide (k=r.band ∧ n.b≤r.cap.b ∧ n.j≤r.cap.j ∧ n.t≤r.cap.t)

def select (k : ℕ) (rest : Shape) : List Rule → Option ℕ
  | [] => none
  | h :: tail =>
    let next := select k rest tail
    if applies k rest h then
      let d := bill h.byDegree h.rate rest.b rest.j rest.t
      some (match next with | none => d | some v => min d v)
    else next

theorem select_spec {n k : ℕ} {rest : Shape} {rules : List Rule}
    (h : ∀ r ∈ rules, applies k rest r = true → n ≤ bill r.byDegree r.rate rest.b rest.j rest.t)
    {debt : ℕ} (hd : select k rest rules = some debt) : n ≤ debt := by
  induction rules generalizing debt with
  | nil => simp [select] at hd
  | cons a rs ih =>
    have tail {v : ℕ} (he : select k rest rs = some v) : n ≤ v :=
      ih (fun r hr => h r (List.mem_cons_of_mem a hr)) he
    by_cases yes : applies k rest a = true
    · have ha := h a (List.mem_cons_self ..) yes
      cases he : select k rest rs with
      | none => simp [select,yes,he] at hd; omega
      | some v =>
        have hv := tail he
        simp [select,yes,he] at hd
        omega
    · simp [select,yes] at hd
      exact tail hd

def fromRules (k : ℕ) (r : Shape) (rules : List Rule) : Option ℕ :=
  if number r.b r.j r.t=0 then some 0 else select k r rules

theorem fromRules_sound {ι : Type*} {s : Finset ι} {a : ι → Shape} {cost : ι → ℕ}
    {k debt : ℕ} {r : Shape} {rules : List Rule}
    (hbook : fromRules k r rules = some debt)
    (ha : ∀ i ∈ s, legal (a i))
    (hb : (∑ i ∈ s, (a i).b) ≤ r.b)
    (hj : (∑ i ∈ s, (a i).j) ≤ r.j)
    (ht : (∑ i ∈ s, (a i).t) ≤ r.t)
    (prices : ∀ t ∈ rules, k=t.band → ∀ i ∈ s, InBox (a i) t.cap →
        cost i ≤ charge t.byDegree t.rate (a i)) : (∑ i ∈ s, cost i) ≤ debt := by
  classical
  have fits (i) (hi : i ∈ s) : InBox (a i) (normBox r) := fit_norm (ha i hi) (member_fits hb hj ht hi)
  by_cases hz : number r.b r.j r.t = 0
  · have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hpos := (ha i hi).1
      have ht0 := (fits i hi).2.2
      change (a i).t ≤ number r.b r.j r.t at ht0
      omega
    simp [he]
  · apply select_spec (rules := rules) (k := k) (rest := r) _ (by simpa [fromRules,hz] using hbook)
    intro t mem hy
    have ok : k=t.band ∧ (normBox r).b≤t.cap.b ∧ (normBox r).j≤t.cap.j ∧ (normBox r).t≤t.cap.t := of_decide_eq_true hy
    apply sum_le_bill ha hb hj ht
    intro i hi
    have f := fits i hi
    exact prices t mem ok.1 i hi ⟨f.1.trans ok.2.1,f.2.1.trans ok.2.2.1,f.2.2.trans ok.2.2.2⟩
end Height2307Companion

end Merged_Z6970CompanionRegistry

-- merged module Z6970CompanionBook
section Merged_Z6970CompanionBook

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

namespace Height2307Companion
open K1_13 (Shape InBox)

def rule0 : Rule := ⟨0,⟨123,5,1⟩,false,13908324562457638⟩

def rule1 : Rule := ⟨0,⟨54,15,1⟩,false,22940588105726584⟩

def rule2 : Rule := ⟨0,⟨124,10,3⟩,false,25261884590037539⟩

def rule3 : Rule := ⟨0,⟨52,4,1⟩,false,7277877017449032⟩

def rule4 : Rule := ⟨0,⟨7,10,1⟩,false,16028451824349056⟩

def rule5 : Rule := ⟨0,⟨49,16,2⟩,false,25261884590037539⟩

def rule6 : Rule := ⟨0,⟨7,18,4⟩,true,6572347837558208⟩

def rule7 : Rule := ⟨0,⟨58,14,1⟩,false,22940588105726584⟩

def rule8 : Rule := ⟨0,⟨62,13,1⟩,false,22940588105726584⟩

def rule9 : Rule := ⟨0,⟨10,15,2⟩,false,22064481967072149⟩

def rule10 : Rule := ⟨0,⟨38,18,2⟩,false,25261884590037539⟩

def rule11 : Rule := ⟨0,⟨125,10,2⟩,false,25261884590037539⟩

def rule12 : Rule := ⟨2,⟨19,13,1⟩,false,3570788005668000⟩

def rule13 : Rule := ⟨2,⟨4,10,2⟩,false,2865653131914797⟩

def rule14 : Rule := ⟨3,⟨18,13,1⟩,false,3285684089007720⟩

def rule15 : Rule := ⟨3,⟨3,8,2⟩,false,2865635836600980⟩

def rule16 : Rule := ⟨4,⟨15,13,1⟩,false,3000588283283676⟩

def rule17 : Rule := ⟨5,⟨12,13,1⟩,false,2865635836600980⟩

def rule18 : Rule := ⟨6,⟨9,13,1⟩,false,2865618541287163⟩

def rule19 : Rule := ⟨7,⟨8,13,1⟩,false,2167821865059093⟩

def rule20 : Rule := ⟨8,⟨5,11,1⟩,false,1430783657172211⟩

def rule21 : Rule := ⟨9,⟨2,5,1⟩,false,1005118269738545⟩

def rule22 : Rule := ⟨10,⟨9,12,1⟩,false,1668452430029632⟩

def rule23 : Rule := ⟨11,⟨6,12,1⟩,false,1668445592710835⟩

def rule24 : Rule := ⟨12,⟨2,5,1⟩,false,1005118269738545⟩

def rule25 : Rule := ⟨13,⟨6,12,1⟩,false,1589275447697825⟩

def rule26 : Rule := ⟨14,⟨2,5,1⟩,false,1005118269738545⟩

def rule27 : Rule := ⟨17,⟨1,3,1⟩,false,145518067411104⟩

def rule28 : Rule := ⟨20,⟨4,9,1⟩,false,574383712170791⟩

def rules : List Rule := [rule0,rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9,rule10,rule11,rule12,rule13,rule14,rule15,rule16,rule17,rule18,rule19,rule20,rule21,rule22,rule23,rule24,rule25,rule26,rule27,rule28]

def book (k : ℕ) (r : Shape) : Option ℕ := fromRules k r rules

end Height2307Companion

end Merged_Z6970CompanionBook

end Merged_Z6970CompanionBook

-- merge9 module CP_LowJoinFastFees
section Merged_CP_LowJoinFastFees

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace LowJoinFastFees
open K1_13 (Shape mixed32 chart liftedChart ceilDiv)
open LowJoinOrdinaryPrices (primaryBox taylorLength physicalDegree errors incidenceGap
  tiltedFits tiltedSurface bentGraph bentLift activeClips activeFitsPrice activeLoss)
open LowJoinOrdinary (chamberHull residualBox)
open LowJoinSharedPrice (Surface Rate surfaceScale coord expression deficit slope)
open Height2307PointFastPrice (ambN ambN_ref bentPosN bentNegN bentPosN_eq bentNegN_eq bentPos bentNeg)

def mixPosN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qj) rj) st) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pb) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pb) qt) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qb) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qb) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qj) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qj) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qj) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qt) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pj) qt) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pj) qt) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qb) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qb) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qj) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 16 pt) qj) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qj) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qt) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 56 pt) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 144 pt) qt) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 216 pt) qt) rt) st))
def mixNegN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qj) rt) st) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pb) qt) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qb) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qj) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qj) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qt) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pj) qt) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pj) qt) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pj) qt) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qb) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qb) rt) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qj) rb) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 24 pt) qj) rj) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qj) rt) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qj) rt) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qt) rb) sj)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 48 pt) qt) rj) sb)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qt) rj) st)) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 120 pt) qt) rt) sj))
def mixFN (p q r s : Shape) : ℕ :=
  Nat.sub (mixPosN p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t) (mixNegN p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t)
theorem mixFN_eq (p q r s : Shape) : mixFN p q r s = Height2307PointFastPrice.mixF p q r s := by
  simp only [mixFN, Height2307PointFastPrice.mixF, Height2307PointFastPrice.mix4, mixPosN, mixNegN, Height2307PointFastPrice.mixPos, Height2307PointFastPrice.mixNeg, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]


theorem mix_eq (p q r s : Shape) : mixFN p q r s = mixed32 p q r s :=
  (mixFN_eq p q r s).trans (Height2307PointFastPrice.mixF_eq p q r s)

def tiltF (p q : Shape) : ℕ :=
  ambN bentPosN bentNegN p.b p.j p.t 0 q.b q.j q.t 0
    (bentGraph p).1.b (bentGraph p).1.j (bentGraph p).1.t (bentGraph p).2
    (bentLift (taylorLength - 4) p).1.b (bentLift (taylorLength - 4) p).1.j (bentLift (taylorLength - 4) p).1.t (bentLift (taylorLength - 4) p).2
    (bentLift (taylorLength - 3) p).1.b (bentLift (taylorLength - 3) p).1.j (bentLift (taylorLength - 3) p).1.t (bentLift (taylorLength - 3) p).2
theorem tiltF_eq (p q : Shape) : tiltF p q = tiltedSurface p q := by
  unfold tiltF tiltedSurface
  change ambN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =
    Low6969Prices.ambientMix [(p, 0), (q, 0), bentGraph p,
      bentLift (taylorLength - 4) p, bentLift (taylorLength - 3) p]
  rw [Height2307PointFastPrice.ambientMix_eq,ambN_ref]
  have h1 : bentPosN = bentPos := funext fun a => funext fun b => funext fun c => funext fun d => bentPosN_eq a b c d
  have h2 : bentNegN = bentNeg := funext fun a => funext fun b => funext fun c => funext fun d => bentNegN_eq a b c d
  rw [h1, h2]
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
  let q := chamberHull (residualBox h l)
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

private def nonsharedFee (x : Shape) (l : ℕ) : ℕ :=
  ceilDiv (2*x.b*primaryBox.b^2*(chart (taylorLength+2) x.chamber).b) l

def priceN (x : Shape) (l K : ℕ) (u : Rate) : ℕ :=
  ceilDiv (physicalPriceN x l K + u.split*additiveBaseN x l + u.split*u.amount + 1)
    (u.split+1) + nonsharedFee x l

def preciseFee (x : Shape) (l : ℕ) : ℕ :=
  min (nonsharedFee x l)
    (K1_13.ceilDiv
      ((errors * (chart (taylorLength+2) x.chamber).b +
        incidenceGap) * (x.b * primaryBox.b * primaryBox.b))
      (incidenceGap * l))




theorem surfaceOld_eq (p q : Shape) : surfaceNumerator32N p q =
    LowJoinOrdinaryPrices.surfaceNumerator32 p q := by
  simp only [surfaceNumerator32N, LowJoinOrdinaryPrices.surfaceNumerator32, mix_eq]

theorem old_eq (x : Shape) (l : ℕ) : physicalPriceOldN x l = LowJoinOrdinaryPrices.physicalPriceOld x l := by
  simp only [physicalPriceOldN, LowJoinOrdinaryPrices.physicalPriceOld, surfaceOld_eq, mix_eq]

theorem with_eq (x : Shape) (l s : ℕ) :
    physicalPriceWithN x l s = LowJoinOrdinaryPrices.physicalPriceWith x l s := by
  simp only [physicalPriceWithN, LowJoinOrdinaryPrices.physicalPriceWith, mix_eq]

theorem physical_eq (x : Shape) (l K : ℕ) : physicalPriceN x l K = LowJoinOrdinaryPrices.physicalPrice x l K := by
  simp only [physicalPriceN, LowJoinOrdinaryPrices.physicalPrice, old_eq, with_eq, tiltF_eq,
    LowJoinOrdinaryPrices.physicalPriceTilted, LowJoinOrdinaryPrices.physicalPriceActive,
    LowJoinOrdinaryPrices.tiltedSurfaceActive]

theorem charge_eq (x : Shape) (l scale S : ℕ) : chargeN x l scale S = LowJoinOrdinary.cutPrice x l scale S := by
  simp only [chargeN, mix_eq, LowJoinOrdinary.cutPrice, LowJoinGeometryCut.chargedPrice,
    LowJoinGeometryCut.membershipDegree, LowJoinGeometryCut.auxCurves32,
    LowJoinGeometryCut.auxPoints32, Nat.mul_assoc]

theorem four_eq (p q : Shape) : fourSurfaceN p q = LowJoinOrdinary.fourSurface p q := by
  simp only [fourSurfaceN, LowJoinOrdinary.fourSurface, mix_eq]

theorem direct_eq (x r : Shape) (l K : ℕ) : contractedPriceN x r l K = LowJoinOrdinary.contractedPrice x r l K := by
  simp only [contractedPriceN, LowJoinOrdinary.contractedPrice, physical_eq, charge_eq, four_eq, tiltF_eq]

theorem surface_eq (kind : Surface) (p q : Shape) :
    surfaceN kind p q = LowJoinSharedPrice.surface kind p q := by
  cases kind <;> simp only [surfaceN,LowJoinSharedPrice.surface,mix_eq,tiltF_eq]

theorem weights_eq (kind : Surface) (p : Shape) :
    weightsN kind p = LowJoinSharedPrice.weights kind p := by
  simp only [weightsN,LowJoinSharedPrice.weights,surface_eq]

theorem fits_eq (f : Shape) (u : Rate) : RateFitsN f u ↔ LowJoinSharedPrice.RateFits f u := by
  simp only [RateFitsN,LowJoinSharedPrice.RateFits,weights_eq]

theorem additive_eq (x : Shape) (l : ℕ) : additiveBaseN x l = LowJoinSharedPrice.additiveBase x l := by
  simp only [additiveBaseN,LowJoinSharedPrice.additiveBase,mix_eq]

theorem shared_eq (x : Shape) (l K : ℕ) (u : Rate) :
    priceN x l K u = LowJoinSharedPrice.price x l K u := by
  simp only [priceN,LowJoinSharedPrice.price,physical_eq,additive_eq,nonsharedFee,LowJoinSharedPrice.nonsharedFee]

theorem precise_eq (x : Shape) (l : ℕ) : preciseFee x l = LowJoinSharedThirdCut.preciseFee x l := rfl


namespace Retained
open LowJoinFatCount

def hypersurface (x : Shape) : ℕ :=
  let p := x.chamber
  let h := divisorChart x
  let q := divisorBox
  let cut : Shape := ⟨max (max h.b q.b) (max h.j (q.j+1)),max h.j (q.j+1),max 1 h.t⟩
  ceilDiv (errors*mixFN p q cut h) (32*incidenceGap) + ceilDiv (mixFN p q cut p) 32 +
    20*p.b*h.b^2 + 5*physicalDegree*p.b*h.b + 1

def singular (x : Shape) : ℕ :=
  if x.b=14 ∧ x.j=7 ∧ x.t=2 then 95440612281273 + x.t*x.b^2 + 1
  else
    let h := fatChart x
    if 1 < x.t then ceilDiv (4*x.t*mixFN x.chamber x.chamber h h) 32 + x.t*x.b^2 + 1 else 0

def curves (x : Shape) : ℕ :=
  let p := x.chamber
  let h := fatChart x
  let q := LowJoinFatPrices.resultantBox
  ceilDiv (errors*mixFN p q q h+incidenceGap*mixFN p q q p) (32*incidenceGap*curveLength)

def fat (x : Shape) : ℕ := hypersurface x+singular x+curves x+isolatedPrice
theorem fat_eq (x : Shape) : fat x = fatPrice x := by
  simp only [fat,fatPrice,hypersurface,hypersurfacePrice,singular,singularPrice,curves,highCurvePrice,mix_eq]

def split (b j c i : ℕ) : ℕ :=
  let b₂ := b-c
  let j₂ := j-i
  if 0 < c ∧ c < b ∧ 3 ≤ i ∧ i + 3 ≤ j ∧ i ≤ 3*c ∧ j₂ ≤ 3*b₂ then
    fat ⟨c,i,1⟩+fat ⟨b₂,j₂,1⟩
  else 0

theorem split_eq (b j c i : ℕ) : split b j c i = LowJoinRetainedTariffs.splitFee b j c i := by
  simp only [split,LowJoinRetainedTariffs.splitFee,fat_eq]

def price (x : Shape) : ℕ :=
  if x.t=0 then 0
  else if x.t=1 then fat x
  else (List.range x.b).foldl
      (fun p b => (List.range x.j).foldl (fun q j => max q (split x.b x.j b j)) p) (fat x)

theorem price_eq (x : Shape) : price x = LowJoinAllocation.retainedPrice x := by
  simp only [price,LowJoinAllocation.retainedPrice,LowJoinRetainedTariffs.price,fat_eq,split_eq]

end Retained
end LowJoinFastFees

end Merged_CP_LowJoinFastFees
