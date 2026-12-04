import ProximityPrize.SubmissionLower.Z6970H2307PointOrderBuckets
import ProximityPrize.SubmissionLower.Z6970CompanionBook
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase
import ProximityPrize.SubmissionLower.Z6970H2307OrderExclusions
import ProximityPrize.SubmissionLower.Z6970H2307GateDispatchData

section ZMerged_Z6970H2307PointRowsCore
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Height2307PointRowsCore
open K1_13 (Shape InBox)
open K1_13_8 (Valid)
open K1_13_8_2 (Chamber mixed_mono)
open Height2307Bands
open Height2307Allocation (PointTable Quote residual)
open Height2307PointFastPrice
open Low6969RetainedCut (contractedPrice cutPrice fourSurface chamberHull residualBox hull_valid)
open Low6969Prices (physicalPrice physicalPriceOld tiltedSurface tiltedFits)
open Low6969Monotone (box_refl normalize_mono normalize_chamber chart_mono chart_chamber)

abbrev order (k : Band) (x : Shape) := Height2307Orders.order k x.b x.j
abbrev book (k : Band) (x : Shape) := Height2307Companion.book k.val x
structure Gates where
  price : Shape → ℕ
  fits : ℕ → Shape → Prop
  choose : DecidableRel fits

variable (g : Gates)
local instance (k : ℕ) (x : Shape) : Decidable (g.fits k x) := g.choose k x

private theorem one_le_lookup (b j : ℕ) (ps : List Height2307Orders.Threshold) :
    1 ≤ Height2307Orders.lookup b j ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact ih.trans (le_max_right _ _)

theorem lookup_mono {b B j : ℕ} (h : b ≤ B) (ps : List Height2307Orders.Threshold) :
    Height2307Orders.lookup b j ps ≤ Height2307Orders.lookup B j ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [Height2307Orders.lookup]
    by_cases h₁ : p.b ≤ b ∧ p.j ≤ j
    · have h₂ : p.b≤B ∧ p.j≤j := ⟨h₁.1.trans h,h₁.2⟩
      rw [if_pos h₁,if_pos h₂]
      exact max_le_max le_rfl ih
    · rw [if_neg h₁]
      exact max_le ((one_le_lookup B j ps).trans (le_max_right _ _)) (ih.trans (le_max_right _ _))

inductive Method
  | old | four | tilt | direct | shared (rate : Low6969SharedPrice.Rate) | gate

structure Tile where
  lo : ℕ
  hi : ℕ
  m : ℕ
  how : Method
  debt : Option ℕ := none
  bucket : ℕ := 0

abbrev hull (k : Band) (m : ℕ) := chamberHull (residualBox (start k) m)

def fee (k : Band) (j t : ℕ) (r : Tile) : ℕ :=
  let y : Shape := ⟨r.hi,j,t⟩
  match r.how with
  | .old => physicalPriceOldF y r.m
  | .four => chargeF y r.m 32 (fourSurfaceF y.chamber (hull k r.m))
  | .tilt => chargeF y r.m 1920 (tiltF y.chamber (hull k r.m))
  | .direct => contractedPriceF y (start k) r.m 179
  | .shared u => priceF y r.m 179 u
  | .gate => additiveBaseF y r.m + Low6969SharedThirdCut.preciseFee y r.m + g.price y

def geom (k : Band) (j t : ℕ) (r : Tile) : Prop :=
  match r.how with
  | .old => True
  | .four => 0 < (hull k r.m).t
  | .tilt => tiltedFits ⟨r.lo,j,t⟩
  | .direct => r.lo = r.hi
  | .shared u => r.lo = r.hi ∧ RateFitsF ⟨r.hi,j,t⟩ u
  | .gate => r.lo = r.hi ∧ g.fits k.val ⟨r.hi,j,t⟩

instance (k : Band) (j t : ℕ) (r : Tile) : Decidable (geom g k j t r) := by
  cases r with
  | mk lo hi m how debt bucket =>
    cases how <;> unfold geom <;> infer_instance

def room (k : Band) (j t : ℕ) (r : Tile) : Prop :=
  match r.debt with
  | none => fee g k j t r ≤ allowance k ((start k).t+t) r.lo j t
  | some d => r.lo = r.hi ∧ book k (residual k ⟨r.hi,j,t⟩) = some d ∧
      fee g k j t r + d + reserve k + Low6969Prices.lowerCap ((start k).t+t) ≤ budget

instance (k : Band) (j t : ℕ) (r : Tile) : Decidable (room g k j t r) := by
  cases r with
  | mk lo hi m how debt bucket =>
    cases debt <;> unfold room <;> infer_instance

private def bucketTest (k : Band) (i : ℕ) (f : Height2307Orders.Threshold → Bool) : Bool :=
  match (Height2307PointOrder.buckets k.val)[i]? with
  | some ps => ps.any f
  | none => false

def checkOrder (k : Band) (i b j m : ℕ) : Bool :=
  decide (m ≤ 1) || bucketTest k i (fun p => decide (m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j))

private theorem bound_of_mem {b j m : ℕ} {p : Height2307Orders.Threshold}
    (hm : m ≤ p.m) (hb : p.b ≤ b) (hj : p.j ≤ j)
    (ps : List Height2307Orders.Threshold) (hp : p ∈ ps) :
    m ≤ Height2307Orders.lookup b j ps := by
  induction ps with
  | nil => simp at hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · simp only [Height2307Orders.lookup, if_pos (show p.b ≤ b ∧ p.j ≤ j from ⟨hb,hj⟩)]
      exact hm.trans (le_max_left _ _)
    · exact (ih hrest).trans (le_max_right _ _)

private theorem checkOrder_sound (k : Band) (i b j m : ℕ)
    (h : checkOrder k i b j m = true) : m ≤ Height2307Orders.lookup b j (Height2307Orders.thresholds k) := by
  unfold checkOrder at h
  rcases Bool.or_eq_true_iff.mp h with h₁ | h₂
  · exact (of_decide_eq_true h₁).trans (one_le_lookup b j _)
  · unfold bucketTest at h₂
    split at h₂
    next ps he =>
      obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp h₂
      obtain ⟨hm,hb,hj⟩ : m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j := of_decide_eq_true hq
      exact bound_of_mem hm hb hj _ (Height2307PointOrder.mem_of_bucket he hp)
    next => simp at h₂

theorem checkOrder_mono (k : Band) (i b B j m : Nat) (hb : b ≤ B)
    (h : checkOrder k i b j m = true) : checkOrder k i B j m = true := by
  unfold checkOrder at *
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl h)
  · apply Bool.or_eq_true_iff.mpr
    right
    unfold bucketTest at h ⊢
    split at h
    next ps eq =>
      obtain ⟨p, hp, htest⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlo, hj⟩ : m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j := of_decide_eq_true htest
      exact List.any_eq_true.mpr ⟨p, hp, decide_eq_true ⟨hm, hlo.trans hb, hj⟩⟩
    next => simp at h

def paid (k : Band) (j t : ℕ) (r : Tile) : Bool :=
  (decide (0 < r.m) && checkOrder k r.bucket r.lo j r.m) &&
    decide (geom g k j t r ∧ room g k j t r)

private theorem contracted_old (x h : Shape) (m : ℕ) :
    contractedPrice x h m 179 ≤ physicalPriceOld x m := by
  apply le_trans _ (Low6969Monotone.physicalPrice_le_old x m 179)
  unfold contractedPrice
  dsimp only
  split
  · refine (min_le_left _ _).trans ?_
    split
    · exact min_le_left _ _
    · exact le_rfl
  · split
    · exact min_le_left _ _
    · exact le_rfl

private theorem quote_of_geom (k : Band) (j t b : ℕ) (r : Tile)
    (ht : 0<t) (hj : 3*t≤j) (hlo : r.lo ≤ b) (hhi : b ≤ r.hi)
    (h : geom g k j t r) : Quote g.price g.fits k ⟨b,j,t⟩ r.m (fee g k j t r) := by
  obtain ⟨lo,hi,m,how,debt⟩ := r
  dsimp at hlo hhi
  let x : Shape := ⟨b,j,t⟩
  let y : Shape := ⟨hi,j,t⟩
  have hbox : InBox x y := ⟨hhi,le_rfl,le_rfl⟩
  cases how with
  | old =>
    left
    simp only [fee, physicalPriceOldF_eq]
    exact (contracted_old x (start k) m).trans (Low6969Monotone.physical_mono hbox hj hj m)
  | four =>
    left
    have hq : 0 < (hull k m).t := h
    have hqc : Chamber (hull k m) := by
      have r := hull_valid (residualBox (start k) m)
      exact ⟨r.1,r.2.1⟩
    have hp := normalize_mono hbox
    have hpc : Chamber y.chamber := normalize_chamber y hj
    have hsurf : fourSurface x.chamber (hull k m) ≤ fourSurface y.chamber (hull k m) :=
      mixed_mono hp (box_refl _) (chart_mono _ hp) (chart_mono _ hp) hpc hqc
        (chart_chamber _ _) hqc (chart_chamber _ _) (chart_chamber _ _)
    have hc : contractedPrice x (start k) m 179 ≤ cutPrice x m 32 (fourSurface x.chamber (hull k m)) := by
      unfold contractedPrice
      dsimp only
      rw [if_pos hq]
      split
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    simp only [fee, fourSurfaceF_eq, chargeF_eq]
    exact hc.trans (by
      rw [Height2307PointRectangle.cut_eq, Height2307PointRectangle.cut_eq]
      exact Height2307PointRectangle.charge_mono hbox hj hj m 32 hsurf)
  | tilt =>
    left
    obtain ⟨hj',hb'⟩ : 3*t+3≤j ∧ j+1≤lo := h
    have hx : tiltedFits x := ⟨hj',hb'.trans hlo⟩
    have hc : contractedPrice x (start k) m 179 ≤ cutPrice x m 1920 (tiltedSurface x.chamber (hull k m)) := by
      unfold contractedPrice
      dsimp only
      rw [if_pos hx]
      exact min_le_right _ _
    simp only [fee, tiltF_eq, chargeF_eq]
    exact hc.trans (by
      rw [Height2307PointRectangle.cut_eq, Height2307PointRectangle.cut_eq]
      exact Height2307PointRectangle.charge_mono hbox hj hj m 1920
        (Height2307PointWidthAffine.tilted_width_mono _ (hb'.trans hlo) hhi ht hj'))
  | direct =>
    have eq : b = hi := by have : lo = hi := h; omega
    subst b
    exact Or.inl (by simp only [fee,contractedPriceF_eq,le_refl])
  | shared u =>
    obtain ⟨e,fit⟩ : lo = hi ∧ RateFitsF y u := h
    have eq : b=hi := by omega
    subst b
    exact Or.inr (Or.inl ⟨u,(rateFitsF_iff y u).mp fit,by simp only [fee,priceF_eq,le_refl]⟩)
  | gate =>
    obtain ⟨e,gate⟩ : lo = hi ∧ g.fits k.val y := h
    have eq : b=hi := by omega
    subst b
    exact Or.inr (Or.inr ⟨gate,by simp only [fee,additiveBaseF_eq,Height2307Count6970.gatePrice,le_refl]⟩)

def Point (k : Band) (x : Shape) : Prop :=
    ∃ m amount, 0<m ∧ m≤order k x ∧ Quote g.price g.fits k x m amount ∧
      (amount ≤ allowance k ((start k).t+x.t) x.b x.j x.t ∨
        ∃ d, book k (residual k x) = some d ∧
          amount+d+reserve k+Low6969Prices.lowerCap ((start k).t+x.t)≤budget)

theorem tile_point (k : Band) (j t b : ℕ) (r : Tile)
    (ht : 0<t) (hj : 3*t≤j) (hlo : r.lo ≤ b) (hhi : b ≤ r.hi)
    (h : paid g k j t r = true) : Point g k ⟨b,j,t⟩ := by
  obtain ⟨checks, hroom⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hpos, hord⟩ := Bool.and_eq_true_iff.mp checks
  have pos : 0 < r.m := of_decide_eq_true hpos
  have ord := checkOrder_sound _ _ _ _ _ hord
  obtain ⟨geo,money⟩ : geom g k j t r ∧ room g k j t r := of_decide_eq_true hroom
  refine ⟨r.m,fee g k j t r,pos,?_,quote_of_geom g k j t b r ht hj hlo hhi geo,?_⟩
  · exact ord.trans (lookup_mono hlo (Height2307Orders.thresholds k))
  · cases hd : r.debt with
    | none =>
      left
      have hfee : fee g k j t r ≤ allowance k ((start k).t+t) r.lo j t := by simpa only [room,hd] using money
      exact hfee.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (weight_mono k hlo le_rfl le_rfl)))
    | some d =>
      obtain ⟨eq,booked,bill⟩ : r.lo=r.hi ∧ book k (residual k ⟨r.hi,j,t⟩)=some d ∧
          fee g k j t r+d+reserve k+Low6969Prices.lowerCap ((start k).t+t)≤budget := by
        simpa only [room,hd] using money
      have hb : b=r.hi := by omega
      subst b
      exact Or.inr ⟨d,booked,bill⟩

def covers (upper : ℕ) (next : ℕ) : List Tile → Bool
  | [] => decide (upper<next)
  | r::tail => decide (r.lo=next ∧ next≤r.hi) && covers upper (r.hi+1) tail

theorem pick {upper next b : ℕ} {rs : List Tile}
    (h : covers upper next rs = true) (lo : next≤b) (hi : b≤upper) :
    ∃ r ∈ rs, r.lo≤b ∧ b≤r.hi := by
  induction rs generalizing next with
  | nil =>
    have : upper<next := of_decide_eq_true h
    omega
  | cons r tail ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hr : b≤r.hi
    · exact ⟨r,List.mem_cons_self, by simpa only [h.1.1] using lo,hr⟩
    · obtain ⟨r',mem,hlo,hhi⟩ := ih h.2 (by omega)
      exact ⟨r',List.mem_cons_of_mem _ mem,hlo,hhi⟩

def beginWidth (j t : ℕ) : ℕ := max 1 ((j-t+1)/2)
def endWidth (k : Band) : ℕ := 143-(start k).b

structure Row (k : Band) where
  t : ℕ
  j : ℕ
  tiles : List Tile
  cover : covers (endWidth k) (beginWidth j t) tiles = true
  pay : tiles.all (paid g k j t) = true

def key {k : Band} (r : Row g k) : ℕ × ℕ := (r.t,r.j)

def keys (k : Band) : List (ℕ × ℕ) :=
  ((List.range (16-(start k).t)).map (·+1)).flatMap fun t =>
    ((List.range (61-(start k).j-3*t)).map (·+3*t)).map fun j => (t,j)

theorem of_rows {k : Band} (rs : List (Row g k)) (rowKeys : rs.map (key g) = keys k)
    (x : Shape) (hv : Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : InBox ((start k).plus x) (Low6969Prices.fullCap 16)) : Point g k x := by
  obtain ⟨b,j,t⟩ := x
  change (start k).b+b≤143 ∧ (start k).j+j≤60 ∧ (start k).t+t≤16 at fit
  change 0<t ∧ 3*t≤j ∧ j≤3*b at hv
  change j≤2*b+t at strong
  have present : (t,j) ∈ keys k := by
    apply List.mem_flatMap.mpr
    refine ⟨t,?_,?_⟩
    · apply List.mem_map.mpr
      exact ⟨t-1,List.mem_range.mpr (by omega),by omega⟩
    · apply List.mem_map.mpr
      refine ⟨j,List.mem_map.mpr ⟨j-3*t,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  have mem : (t,j) ∈ rs.map (key g) := by rw [rowKeys]; exact present
  obtain ⟨row,hr,he⟩ := List.mem_map.mp mem
  have ht : row.t=t := congrArg Prod.fst he
  have hj : row.j=j := congrArg Prod.snd he
  have lb : beginWidth row.j row.t ≤ b := by unfold beginWidth; rw [ht,hj]; omega
  have ub : b≤endWidth k := by unfold endWidth; omega
  obtain ⟨r,inside,hlo,hhi⟩ := pick row.cover lb ub
  have good := (List.all_eq_true.mp row.pay) r inside
  rw [ht,hj] at good
  exact tile_point g k j t b r hv.1 hv.2.1 hlo hhi good

end Height2307PointRowsCore

end ZMerged_Z6970H2307PointRowsCore

section ZMerged_Z6970H2307PointCompact
set_option Elab.async false

-- merged module Z6970H2307PointRows
section Merged_Z6970H2307PointRows
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedGate6970.Numeric
private theorem foldMax_seed (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem foldMax_mem (xs : List Nat) (a x : Nat) (h : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact (le_max_right a x).trans (foldMax_seed ys (max a x))
    · exact ih (max a y) hrest

private theorem cd_below (rx rh : Fin 3 → Fin 3 → Int) (i k : Fin 3) :
    cd (rx i k) (rh i k) ≤ thNum rx rh := by
  apply foldMax_mem
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, List.mem_map.mpr ⟨k, by simp, rfl⟩⟩

private theorem cd_sound {x y : Int} (hy : 0 < y) :
    (DEN : Int)*x ≤ (cd x y : Int)*y := by
  have hz : 0 < y.toNat := by omega
  have h : ((DEN : Int)*x).toNat ≤ y.toNat * cd x y := by
    simpa only [cd, if_neg (not_le.mpr hy)] using ceil_le ((DEN : Int)*x).toNat y.toNat hz
  have ht : (((DEN : Int)*x).toNat : Int) ≤ (y.toNat : Int) * (cd x y : Int) := by
    exact_mod_cast h
  have hleft : (DEN : Int)*x ≤ (((DEN : Int)*x).toNat : Int) := by omega
  rw [Int.toNat_of_nonneg (le_of_lt hy), mul_comm y (cd x y : Int)] at ht
  exact hleft.trans ht

/-- Positive denominator entries are bounded by the maximum by construction. -/
def thSigns (rx rh : Fin 3 → Fin 3 → Int) : Prop :=
  ∀ i k, 0 < rh i k ∨ (DEN : Int)*rx i k ≤ 0

instance (rx rh : Fin 3 → Fin 3 → Int) : Decidable (thSigns rx rh) := by
  unfold thSigns
  infer_instance

theorem thSigns_iff (rx rh : Fin 3 → Fin 3 → Int) (hn : ∀ i k, 0 ≤ rh i k) :
    thSigns rx rh ↔ thOK rx rh = true := by
  simp only [thOK, decide_eq_true_eq]
  constructor
  · intro h i k
    rcases h i k with hp | hzero
    · have hcd : (cd (rx i k) (rh i k) : Int) ≤ (thNum rx rh : Int) := by exact_mod_cast cd_below rx rh i k
      exact (cd_sound hp).trans (mul_le_mul_of_nonneg_right hcd (hn i k))
    · exact hzero.trans (mul_nonneg (by positivity) (hn i k))
  · intro h i k
    by_cases hp : 0 < rh i k
    · exact Or.inl hp
    · have hz : rh i k = 0 := le_antisymm (not_lt.mp hp) (hn i k)
      exact Or.inr (by simpa only [hz, mul_zero] using h i k)

end ExpandedGate6970.Numeric

namespace Height2307GateDispatch
open K1_13 (Shape)
open Low6969GateCell ExpandedGate6970.Numeric
private theorem mat_nonneg (g : Gt) (i k : Fin 3) : 0 ≤ Gt.mat g i k := by
  fin_cases i <;> fin_cases k <;> simp [Gt.mat]

private def packetSigns (g : Gt) (x : Shape) : Prop :=
  inR g x = true ∧
  if g.lift then thSigns (rayO x) (Gt.mat g)
  else tfB x = true ∧ thSigns (rayT x) (Gt.mat g)

private theorem packetSigns_iff (g : Gt) (x : Shape) : packetSigns g x ↔ packetOK g x := by
  unfold packetSigns packetOK
  rw [thSigns_iff _ _ (mat_nonneg g), thSigns_iff _ _ (mat_nonneg g)]

private theorem packet_data_positive (i : Packet) :
    0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 :=
  (show ∀ i : Packet, 0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 by decide +kernel) i

private theorem signs_of_zero_zero (i : Packet) (ray : Fin 3 → Fin 3 → Int) (h : ray 0 0 = 0) :
    thSigns ray (Gt.mat (data i)) := by
  obtain ⟨h01, h02, h11, h12, h22⟩ := packet_data_positive i
  intro a b
  fin_cases a <;> fin_cases b <;> simp [Gt.mat, h, h01, h02, h11, h12, h22]

private theorem rayT_zero_zero (x : Shape) : rayT x 0 0 = 0 := by
  simp [rayT, Low6969GateBilinear.TP.ray, Low6969GateBilinear.TP.cone,
    Low6969GateBilinear.TP.eval, Low6969GateBilinear.Nt]

private theorem rayO_zero_zero (x : Shape) : rayO x 0 0 = 0 := by
  simp [rayO, Low6969GateBilinear.OP.ray, Low6969GateBilinear.OP.cone, Low6969GateBilinear.No]

private def fitsBox (i : Packet) (x : Shape) : Prop :=
  inR (data i) x = true ∧ (if (data i).lift then True else tfB x = true)

private theorem fitsBox_iff (i : Packet) (x : Shape) : fitsBox i x ↔ packetOK (data i) x := by
  rw [← packetSigns_iff]
  have ht := signs_of_zero_zero i (rayT x) (rayT_zero_zero x)
  have ho := signs_of_zero_zero i (rayO x) (rayO_zero_zero x)
  unfold fitsBox packetSigns
  split <;> simp [ht, ho]

def gatedFast (k : ℕ) (x : Shape) : Decidable (Gated k x) := by
  unfold Gated
  split
  · infer_instance
  · rename_i i hi
    letI : Decidable (fitsBox i x) := by unfold fitsBox; infer_instance
    exact decidable_of_iff (fitsBox i x) (fitsBox_iff i x)

end Height2307GateDispatch

namespace Height2307PointCertificates
open K1_13 (Shape)
open Height2307Bands (Band)
open Height2307PointRowsCore (Method Tile order book)

abbrev G := Height2307GateDispatch.G
abbrev Gated := Height2307GateDispatch.Gated
abbrev gates : Height2307PointRowsCore.Gates := ⟨G,Gated,Height2307GateDispatch.gatedFast⟩
abbrev paid := Height2307PointRowsCore.paid gates
abbrev Row := Height2307PointRowsCore.Row gates
abbrev Point := Height2307PointRowsCore.Point gates

theorem of_rows {k : Band} (rs : List (Row k))
    (rowKeys : rs.map (Height2307PointRowsCore.key gates) = Height2307PointRowsCore.keys k)
    (x : Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox ((Height2307Bands.start k).plus x) (Low6969Prices.fullCap 16)) :
    Point k x :=
  Height2307PointRowsCore.of_rows gates rs rowKeys x hv strong fit

export Height2307PointRowsCore (Method Tile order book)
end Height2307PointCertificates

end Merged_Z6970H2307PointRows

-- merged module Z6970H2307PointCompact
section Merged_Z6970H2307PointCompact
set_option Elab.async false

set_option autoImplicit false

namespace Height2307PointCertificates
open Height2307Bands (Band)
open Height2307PointRowsCore (beginWidth covers endWidth)

inductive Segment where
  | tile (value : Tile)
  | gateRun (first last order bucket : Nat)

def Segment.tiles : Segment → List Tile
  | .tile value => [value]
  | .gateRun first last order bucket =>
    (List.range (last + 1 - first)).map fun i =>
      ⟨first + i, first + i, order, .gate, none, bucket⟩

structure RowData where
  t : Nat
  j : Nat
  segments : List Segment

def RowData.tiles (r : RowData) : List Tile := r.segments.flatMap Segment.tiles

def RowData.check (k : Band) (r : RowData) : Bool :=
  covers (endWidth k) (beginWidth r.j r.t) r.tiles && r.tiles.all (paid k r.j r.t)

def RowData.toRow {k : Band} (r : RowData) (h : r.check k = true) : Row k :=
  ⟨r.t, r.j, r.tiles, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

def checkedRows {k : Band} (rs : List RowData) (h : rs.all (RowData.check k) = true) :
    List (Row k) :=
  rs.attach.map fun r => r.1.toRow (List.all_eq_true.mp h r.1 r.2)

open Height2307PointRowsCore (checkOrder checkOrder_mono geom room covers beginWidth endWidth)
open Height2307Bands (Band)

def runCheck (k : Band) (j t : Nat) : Segment → Bool
  | .tile r => paid k j t r
  | .gateRun lo hi m bucket =>
    (decide (0 < m) && checkOrder k bucket lo j m) &&
      (List.range (hi + 1 - lo)).all (fun i =>
        let r : Tile := ⟨lo+i,lo+i,m,.gate,none,bucket⟩
        decide (geom gates k j t r ∧ room gates k j t r))

theorem runCheck_sound (k : Band) (j t : Nat) (s : Segment) (h : runCheck k j t s = true) :
    s.tiles.all (paid k j t) = true := by
  cases s with
  | tile r => simpa [Segment.tiles, runCheck] using h
  | gateRun lo hi m bucket =>
    obtain ⟨hm, ho⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hg := (Bool.and_eq_true_iff.mp h).2
    simp only [Segment.tiles, List.all_map, Function.comp_def, List.all_eq_true]
    intro i hi
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨hm, checkOrder_mono k bucket lo (lo+i) j m (Nat.le_add_right lo i) ho⟩,
      List.all_eq_true.mp hg i hi⟩

def checkShared (k : Band) (row : RowData) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles && row.segments.all (runCheck k row.j row.t)

theorem checkShared_sound (k : Band) (row : RowData) (h : checkShared k row = true) :
    row.check k = true := by
  obtain ⟨hcover, hpaid⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcover, ?_⟩
  simp only [RowData.tiles, List.all_flatMap]
  exact List.all_eq_true.mpr fun seg hs => runCheck_sound k row.j row.t seg (List.all_eq_true.mp hpaid seg hs)

def checkedSharedRows {k : Band} (rs : List RowData) (h : rs.all (checkShared k) = true) :
    List (Row k) :=
  checkedRows rs (List.all_eq_true.mpr fun row hr =>
    checkShared_sound k row (List.all_eq_true.mp h row hr))

end Height2307PointCertificates

end Merged_Z6970H2307PointCompact

end ZMerged_Z6970H2307PointCompact

section ZMerged_Z6970H2307GateQuoteFast
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-! Nat-only evaluator for the gate quote `G` (sign-split polynomial rays), with bridge to `G`. -/
namespace Height2307GateFast
open K1_13 (Shape)
open Low6969GateCell ExpandedGate6970.Numeric Low6969GateBilinear Height2307GateDispatch

def cdN (p m n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.mul 10000000 p) (Nat.mul 10000000 m)) n) 1) n

theorem cd_sub (p m n : ℕ) : cd ((p : ℤ) - (m : ℤ)) (n : ℤ) = cdN p m n := by
  unfold cd cdN
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : ¬ ((n : ℤ) ≤ 0) := by omega
    have h2 : (((DEN : ℤ) * ((p : ℤ) - (m : ℤ))).toNat) = 10000000 * p - 10000000 * m := by
      unfold DEN; omega
    rw [if_neg h1, if_neg hn, h2, Int.toNat_natCast]
    rfl

def tP00 (B J t : ℕ) : ℕ := 0
def tM00 (B J t : ℕ) : ℕ := 0
def tP01 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul t 102464778238080)) (Nat.mul J (Nat.mul t 102465290401920)))
def tM01 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul t (Nat.mul t 153697935602880)) (Nat.mul J 68309596077120))
def tP02 (B J t : ℕ) : ℕ := (Nat.add 68309852171520 (Nat.mul J (Nat.mul J 51232645200960)))
def tM02 (B J t : ℕ) : ℕ := (Nat.mul J 102464009993280)
def tP10 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul t 102464778238080)) (Nat.mul J (Nat.mul t 102465290401920)))
def tM10 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul t (Nat.mul t 153697935602880)) (Nat.mul J 68309596077120))
def tP11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 102464778238080) (Nat.mul J (Nat.mul t 51232645200960))) (Nat.mul B (Nat.mul t 102465290401920)))
def tM11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463037120 (Nat.mul t (Nat.mul t 128081613002400))) (Nat.mul J 34154798038560)) (Nat.mul B 68309596077120))
def tP12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 204929556476160) (Nat.mul J (Nat.mul t 204930580803840))) (Nat.mul B (Nat.mul J 102465290401920)))
def tM12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463031360 (Nat.mul t (Nat.mul t 307395871205760))) (Nat.mul J (Nat.add 102464394115680 (Nat.mul J 25616322600480)))) (Nat.mul B 102464009993280))
def tP20 (B J t : ℕ) : ℕ := (Nat.add 68309852171520 (Nat.mul J (Nat.mul J 51232645200960)))
def tM20 (B J t : ℕ) : ℕ := (Nat.mul J 102464009993280)
def tP21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul t 204929556476160) (Nat.mul J (Nat.mul t 204930580803840))) (Nat.mul B (Nat.mul J 102465290401920)))
def tM21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17077463031360 (Nat.mul t (Nat.mul t 307395871205760))) (Nat.mul J (Nat.add 102464394115680 (Nat.mul J 25616322600480)))) (Nat.mul B 102464009993280))
def tP22 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 85387315225920 (Nat.mul J (Nat.mul J 25616322600480))) (Nat.mul B (Nat.mul J 307395871205760)))
def tM22 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul J 102463625870880) (Nat.mul B 307392029979840))

theorem kT_val : kT = 133375 := by decide

theorem bent1 (p : Shape) (h : 2 ≤ p.t) : (Low6969Prices.bentLift kT p).2 = 133376 := by
  have hk := kT_val
  unfold Low6969Prices.bentLift
  simp only [hk]
  omega

theorem bent2 (p : Shape) (h : 2 ≤ p.t) : (Low6969Prices.bentLift (kT + 1) p).2 = 133377 := by
  have hk := kT_val
  unfold Low6969Prices.bentLift
  simp only [hk]
  omega

theorem rayT00_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 0) = (tP00 B J t : ℤ) - (tM00 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP00, tM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT01_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 1) = (tP01 B J t : ℤ) - (tM01 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP01, tM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT02_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 0 2) = (tP02 B J t : ℤ) - (tM02 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP02, tM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT10_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 0) = (tP10 B J t : ℤ) - (tM10 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP10, tM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT11_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 1) = (tP11 B J t : ℤ) - (tM11 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP11, tM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT12_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 1 2) = (tP12 B J t : ℤ) - (tM12 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP12, tM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT20_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 0) = (tP20 B J t : ℤ) - (tM20 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP20, tM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT21_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 1) = (tP21 B J t : ℤ) - (tM21 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP21, tM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT22_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133375, 133376, 133377⟩ 2 2) = (tP22 B J t : ℤ) - (tM22 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP22, tM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT_tp (p : Shape) (h : 2 ≤ p.t) :
    tpOf p kT (Low6969Prices.bentLift kT p).2 (Low6969Prices.bentLift (kT + 1) p).2 =
      ⟨((p.b - 1 : ℕ) : ℤ), ((p.j - 2 : ℕ) : ℤ), (p.t : ℤ), 133375, 133376, 133377⟩ := by
  rw [bent1 p h, bent2 p h, kT_val]
  simp [tpOf]

theorem rayT00_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 0 = (tP00 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM00 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT00_core _ _ _

theorem rayT01_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 1 = (tP01 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM01 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT01_core _ _ _

theorem rayT02_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 2 = (tP02 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM02 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT02_core _ _ _

theorem rayT10_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 0 = (tP10 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM10 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT10_core _ _ _

theorem rayT11_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 1 = (tP11 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM11 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT11_core _ _ _

theorem rayT12_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 2 = (tP12 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM12 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT12_core _ _ _

theorem rayT20_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 0 = (tP20 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM20 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT20_core _ _ _

theorem rayT21_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 1 = (tP21 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM21 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT21_core _ _ _

theorem rayT22_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 2 = (tP22 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM22 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT22_core _ _ _

def oP00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oM00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.add (Nat.mul w2 8) (Nat.mul w1 16))) (Nat.mul z2 (Nat.mul w3 8))) (Nat.mul z1 (Nat.mul w3 16)))
def oM11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 40))
def oP12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z2 (Nat.add (Nat.mul w2 8) (Nat.mul w1 48))) (Nat.mul z1 (Nat.mul w2 48)))
def oM22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0

theorem rayO00_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 0) =
      (oP00 z1 z2 z3 w1 w2 w3 : ℤ) - (oM00 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP00, oM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO01_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 1) =
      (oP01 z1 z2 z3 w1 w2 w3 : ℤ) - (oM01 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP01, oM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO02_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 2) =
      (oP02 z1 z2 z3 w1 w2 w3 : ℤ) - (oM02 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP02, oM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO10_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 0) =
      (oP10 z1 z2 z3 w1 w2 w3 : ℤ) - (oM10 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP10, oM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO11_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 1) =
      (oP11 z1 z2 z3 w1 w2 w3 : ℤ) - (oM11 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP11, oM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO12_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 2) =
      (oP12 z1 z2 z3 w1 w2 w3 : ℤ) - (oM12 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP12, oM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO20_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 0) =
      (oP20 z1 z2 z3 w1 w2 w3 : ℤ) - (oM20 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP20, oM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO21_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 1) =
      (oP21 z1 z2 z3 w1 w2 w3 : ℤ) - (oM21 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP21, oM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO22_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 2) =
      (oP22 z1 z2 z3 w1 w2 w3 : ℤ) - (oM22 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP22, oM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)
theorem rayO00_eq (x : Shape) :
    rayO x 0 0 =
      (oP00 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM00 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO00_core _ _ _ _ _ _

theorem rayO01_eq (x : Shape) :
    rayO x 0 1 =
      (oP01 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM01 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO01_core _ _ _ _ _ _

theorem rayO02_eq (x : Shape) :
    rayO x 0 2 =
      (oP02 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM02 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO02_core _ _ _ _ _ _

theorem rayO10_eq (x : Shape) :
    rayO x 1 0 =
      (oP10 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM10 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO10_core _ _ _ _ _ _

theorem rayO11_eq (x : Shape) :
    rayO x 1 1 =
      (oP11 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM11 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO11_core _ _ _ _ _ _

theorem rayO12_eq (x : Shape) :
    rayO x 1 2 =
      (oP12 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM12 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO12_core _ _ _ _ _ _

theorem rayO20_eq (x : Shape) :
    rayO x 2 0 =
      (oP20 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM20 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO20_core _ _ _ _ _ _

theorem rayO21_eq (x : Shape) :
    rayO x 2 1 =
      (oP21 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM21 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO21_core _ _ _ _ _ _

theorem rayO22_eq (x : Shape) :
    rayO x 2 2 =
      (oP22 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM22 (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).b (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).j
        (K1_13.chart (Low6969Prices.taylorLength + 1) x.chamber).t (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).b
        (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).j (K1_13.chart (Low6969Prices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO22_core _ _ _ _ _ _

private def mxPt (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private theorem mxPt_eq (a b : ℕ) : mxPt a b = max a b := by
  unfold mxPt; rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, if_pos h]; rfl
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
    rw [hb, if_neg h]; rfl

def numTcore (B J t m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt 0
    (cdN (tP00 B J t) (tM00 B J t) m00))
    (cdN (tP01 B J t) (tM01 B J t) m01))
    (cdN (tP02 B J t) (tM02 B J t) m02))
    (cdN (tP10 B J t) (tM10 B J t) m01))
    (cdN (tP11 B J t) (tM11 B J t) m11))
    (cdN (tP12 B J t) (tM12 B J t) m12))
    (cdN (tP20 B J t) (tM20 B J t) m02))
    (cdN (tP21 B J t) (tM21 B J t) m12))
    (cdN (tP22 B J t) (tM22 B J t) m22)

def numTF (G : Gt) (x : Shape) : ℕ :=
  cond (Nat.ble 2 x.t) (numTcore (Nat.sub x.b 1) (Nat.sub x.j 2) x.t G.m00 G.m01 G.m02 G.m11 G.m12 G.m22) (numT G x)

def numOcore (z1 z2 z3 w1 w2 w3 m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt (mxPt 0
    (cdN (oP00 z1 z2 z3 w1 w2 w3) (oM00 z1 z2 z3 w1 w2 w3) m00))
    (cdN (oP01 z1 z2 z3 w1 w2 w3) (oM01 z1 z2 z3 w1 w2 w3) m01))
    (cdN (oP02 z1 z2 z3 w1 w2 w3) (oM02 z1 z2 z3 w1 w2 w3) m02))
    (cdN (oP10 z1 z2 z3 w1 w2 w3) (oM10 z1 z2 z3 w1 w2 w3) m01))
    (cdN (oP11 z1 z2 z3 w1 w2 w3) (oM11 z1 z2 z3 w1 w2 w3) m11))
    (cdN (oP12 z1 z2 z3 w1 w2 w3) (oM12 z1 z2 z3 w1 w2 w3) m12))
    (cdN (oP20 z1 z2 z3 w1 w2 w3) (oM20 z1 z2 z3 w1 w2 w3) m02))
    (cdN (oP21 z1 z2 z3 w1 w2 w3) (oM21 z1 z2 z3 w1 w2 w3) m12))
    (cdN (oP22 z1 z2 z3 w1 w2 w3) (oM22 z1 z2 z3 w1 w2 w3) m22)

def numOF (G : Gt) (x : Shape) : ℕ :=
  let p := x.chamber
  let c1 := K1_13.chart (Low6969Prices.taylorLength + 1) p
  let c2 := K1_13.chart (Low6969Prices.taylorLength + 2) p
  numOcore c1.b c1.j c1.t c2.b c2.j c2.t G.m00 G.m01 G.m02 G.m11 G.m12 G.m22

def quoteF (G : Gt) (x : Shape) : ℕ :=
  Ax (if G.lift then numOF G x else numTF G x) G.A

theorem mat00 (G : Gt) : Gt.mat G 0 0 = (G.m00 : ℤ) := rfl
theorem mat01 (G : Gt) : Gt.mat G 0 1 = (G.m01 : ℤ) := rfl
theorem mat02 (G : Gt) : Gt.mat G 0 2 = (G.m02 : ℤ) := rfl
theorem mat10 (G : Gt) : Gt.mat G 1 0 = (G.m01 : ℤ) := rfl
theorem mat11 (G : Gt) : Gt.mat G 1 1 = (G.m11 : ℤ) := rfl
theorem mat12 (G : Gt) : Gt.mat G 1 2 = (G.m12 : ℤ) := rfl
theorem mat20 (G : Gt) : Gt.mat G 2 0 = (G.m02 : ℤ) := rfl
theorem mat21 (G : Gt) : Gt.mat G 2 1 = (G.m12 : ℤ) := rfl
theorem mat22 (G : Gt) : Gt.mat G 2 2 = (G.m22 : ℤ) := rfl

theorem thNum_unfold (rx rh : Fin 3 → Fin 3 → ℤ) :
    thNum rx rh = List.foldl max 0 [cd (rx 0 0) (rh 0 0), cd (rx 0 1) (rh 0 1), cd (rx 0 2) (rh 0 2),
      cd (rx 1 0) (rh 1 0), cd (rx 1 1) (rh 1 1), cd (rx 1 2) (rh 1 2),
      cd (rx 2 0) (rh 2 0), cd (rx 2 1) (rh 2 1), cd (rx 2 2) (rh 2 2)] := by
  rfl

theorem numTF_eq (G : Gt) (x : Shape) : numTF G x = numT G x := by
  unfold numTF
  by_cases h : 2 ≤ x.t
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true]
    unfold numT numTcore
    rw [thNum_unfold]
    simp only [mxPt_eq, rayT00_eq x h, mat00, rayT01_eq x h, mat01, rayT02_eq x h, mat02, rayT10_eq x h, mat10, rayT11_eq x h, mat11, rayT12_eq x h, mat12, rayT20_eq x h, mat20, rayT21_eq x h, mat21, rayT22_eq x h, mat22, cd_sub, Nat.sub_eq]
    rfl
  · have hb : Nat.ble 2 x.t = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
    rw [hb, Bool.cond_false]

theorem numOF_eq (G : Gt) (x : Shape) : numOF G x = numO G x := by
  unfold numOF numO numOcore
  rw [thNum_unfold]
  simp only [mxPt_eq, rayO00_eq x, mat00, rayO01_eq x, mat01, rayO02_eq x, mat02, rayO10_eq x, mat10, rayO11_eq x, mat11, rayO12_eq x, mat12, rayO20_eq x, mat20, rayO21_eq x, mat21, rayO22_eq x, mat22, cd_sub]
  rfl

theorem quoteF_eq (G : Gt) (x : Shape) : quoteF G x = quote G x := by
  unfold quoteF quote
  rw [numOF_eq, numTF_eq]

def GF (x : Shape) : ℕ :=
  match select x with
  | none => 0
  | some i => quoteF (data i) x

theorem GF_eq : GF = G := by
  funext x
  unfold GF G
  cases h : select x with
  | none => simp only [h]
  | some i => simp only [h, quoteF_eq]

end Height2307GateFast

end ZMerged_Z6970H2307GateQuoteFast

section ZMerged_Z6970H2307PointFeeFast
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

/-- Factored 5.1x-fewer-mul `mixFN`: computes `8 * (mixPos8 - mixNeg8)` in 34 `Nat.mul`s instead of 172! -/
def mixPosN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ :=
  let a1 := Nat.add (Nat.mul pb qj) (Nat.mul pj qb)
  let a2 := Nat.add (Nat.mul pb qt) (Nat.mul pt qb)
  let a3 := Nat.mul pj qj
  let a4 := Nat.add (Nat.mul pj qt) (Nat.mul pt qj)
  let a5 := Nat.mul pt qt
  let b1 := Nat.add (Nat.mul rb sj) (Nat.mul rj sb)
  let b2 := Nat.add (Nat.mul rb st) (Nat.mul rt sb)
  let b3 := Nat.mul rj sj
  let b4 := Nat.add (Nat.mul rj st) (Nat.mul rt sj)
  let b5 := Nat.mul rt st
  Nat.mul 8 (Nat.add (Nat.add (Nat.add
    (Nat.mul 2 (Nat.add (Nat.add (Nat.add (Nat.mul a4 b1) (Nat.mul a3 b2)) (Nat.mul a2 b3)) (Nat.mul a1 b4)))
    (Nat.mul 18 (Nat.add (Nat.mul a5 b2) (Nat.mul a2 b5))))
    (Nat.mul 7 (Nat.add (Nat.add (Nat.mul a5 b3) (Nat.mul a4 b4)) (Nat.mul a3 b5))))
    (Nat.mul 27 (Nat.mul a5 b5)))

def mixNegN (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ :=
  let a1 := Nat.add (Nat.mul pb qj) (Nat.mul pj qb)
  let a2 := Nat.add (Nat.mul pb qt) (Nat.mul pt qb)
  let a3 := Nat.mul pj qj
  let a4 := Nat.add (Nat.mul pj qt) (Nat.mul pt qj)
  let a5 := Nat.mul pt qt
  let b1 := Nat.add (Nat.mul rb sj) (Nat.mul rj sb)
  let b2 := Nat.add (Nat.mul rb st) (Nat.mul rt sb)
  let b3 := Nat.mul rj sj
  let b4 := Nat.add (Nat.mul rj st) (Nat.mul rt sj)
  let b5 := Nat.mul rt st
  Nat.mul 8 (Nat.add (Nat.add
    (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.mul a5 b1) (Nat.mul a4 b2)) (Nat.mul a2 b4)) (Nat.mul a1 b5)))
    (Nat.mul 3 (Nat.add (Nat.mul a4 b3) (Nat.mul a3 b4))))
    (Nat.mul 15 (Nat.add (Nat.mul a5 b4) (Nat.mul a4 b5))))

def mixFN (p q r s : Shape) : ℕ :=
  let a1 := Nat.add (Nat.mul p.b q.j) (Nat.mul p.j q.b)
  let a2 := Nat.add (Nat.mul p.b q.t) (Nat.mul p.t q.b)
  let a3 := Nat.mul p.j q.j
  let a4 := Nat.add (Nat.mul p.j q.t) (Nat.mul p.t q.j)
  let a5 := Nat.mul p.t q.t
  let b1 := Nat.add (Nat.mul r.b s.j) (Nat.mul r.j s.b)
  let b2 := Nat.add (Nat.mul r.b s.t) (Nat.mul r.t s.b)
  let b3 := Nat.mul r.j s.j
  let b4 := Nat.add (Nat.mul r.j s.t) (Nat.mul r.t s.j)
  let b5 := Nat.mul r.t s.t
  let p8 := Nat.add (Nat.add (Nat.add
    (Nat.mul 2 (Nat.add (Nat.add (Nat.add (Nat.mul a4 b1) (Nat.mul a3 b2)) (Nat.mul a2 b3)) (Nat.mul a1 b4)))
    (Nat.mul 18 (Nat.add (Nat.mul a5 b2) (Nat.mul a2 b5))))
    (Nat.mul 7 (Nat.add (Nat.add (Nat.mul a5 b3) (Nat.mul a4 b4)) (Nat.mul a3 b5))))
    (Nat.mul 27 (Nat.mul a5 b5))
  let n8 := Nat.add (Nat.add
    (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.mul a5 b1) (Nat.mul a4 b2)) (Nat.mul a2 b4)) (Nat.mul a1 b5)))
    (Nat.mul 3 (Nat.add (Nat.mul a4 b3) (Nat.mul a3 b4))))
    (Nat.mul 15 (Nat.add (Nat.mul a5 b4) (Nat.mul a4 b5)))
  Nat.mul 8 (Nat.sub p8 n8)

theorem mixFN_eq (p q r s : Shape) : mixFN p q r s = mixF p q r s := by
  unfold mixFN mixF mix4 mixPos mixNeg
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.mul_sub_left_distrib]
  congr 1 <;> ring

private def mnPt (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

private theorem mnPt_eq (a b : ℕ) : mnPt a b = min a b := by
  unfold mnPt; rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, if_pos h]; rfl
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
    rw [hb, if_neg h]; rfl

private def cdPt (n d : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add n d) 1) d

private theorem cdPt_eq (n d : ℕ) : cdPt n d = ceilDiv n d := rfl

private def tailCommonN (x : Shape) : ℕ × ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let cont := cdPt (Nat.mul (Nat.mul (Nat.mul (Nat.add errors (Nat.mul 2 incidenceGap)) x.b) q.b)
      (chart (Nat.add taylorLength 1) p).b) incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := Nat.add (mixFN p q auxBox h) (Nat.mul (Nat.mul 2 x.t) (mixFN p p p h))
  let points := Nat.add (mixFN p q auxBox p) (Nat.mul (Nat.mul 2 x.t) (mixFN p p p p))
  let tail := Nat.add (Nat.mul (Nat.mul 2 physicalDegree) (Nat.mul x.b q.b))
    (cdPt (Nat.add (Nat.mul errors curves) (Nat.mul (Nat.mul 2 incidenceGap) points))
      (Nat.mul 32 incidenceGap))
  (cont, tail)

def surfaceNumerator32N (p q : Shape) : ℕ :=
  let L := taylorLength
  let pj1 := Nat.add p.j 1
  let g : Shape := ⟨cond (Nat.ble p.b pj1) pj1 p.b, pj1, mnPt (Nat.add p.t 1) (Nat.div pj1 3)⟩
  let a := liftedChart (Nat.add L 1) p
  let b := liftedChart (Nat.add L 2) p
  mnPt (mixFN p q (chart (Nat.add L 1) p) (chart (Nat.add L 2) p))
    (Nat.add (Nat.add (mixFN p q a b) (Nat.mul (Nat.add L 1) (mixFN p q g b)))
      (Nat.mul (Nat.add L 2) (mixFN p q g a)))

def physicalPriceOldN (x : Shape) (l : ℕ) : ℕ :=
  let (cont, tail) := tailCommonN x
  Nat.add (cdPt (Nat.add (cdPt (surfaceNumerator32N x.chamber primaryBox) 32) cont) l) tail

def physicalPriceWithN (x : Shape) (l surface : ℕ) : ℕ :=
  let (cont, tail) := tailCommonN x
  Nat.add (cdPt (Nat.add (cdPt surface 1920) cont) l) tail

def physicalPriceN (x : Shape) (l K : ℕ) : ℕ :=
  let p := x.chamber
  let (cont, tail) := tailCommonN x
  let sOld := cdPt (surfaceNumerator32N p primaryBox) 32
  let sBest :=
    if tiltedFits x then
      let tf := tiltF p primaryBox
      let sTilt := cdPt tf 1920
      let base := mnPt sOld sTilt
      if activeFitsPrice x K then
        mnPt base (cdPt (Nat.sub tf (activeLoss (activeClips p K))) 1920)
      else base
    else sOld
  Nat.add (cdPt (Nat.add sBest cont) l) tail

def chargeN (x : Shape) (l scale S : ℕ) : ℕ :=
  let (cont, tail) := tailCommonN x
  Nat.add (cdPt (Nat.add (cdPt S scale) cont) l) tail

def fourSurfaceN (p q : Shape) : ℕ :=
  mixFN p q (chart (Nat.add taylorLength 1) p) (chart (Nat.add taylorLength 2) p)

def contractedPriceN (x h : Shape) (l active : ℕ) : ℕ :=
  let p := x.chamber
  let q := Low6969RetainedCut.chamberHull (Low6969RetainedCut.residualBox h l)
  let (cont, tail) := tailCommonN x
  let sOld := cdPt (surfaceNumerator32N p primaryBox) 32
  let tFits := decide (tiltedFits x)
  let sPhys :=
    cond tFits
      (let tf := tiltF p primaryBox
       let base := mnPt sOld (cdPt tf 1920)
       if activeFitsPrice x active then
         mnPt base (cdPt (Nat.sub tf (activeLoss (activeClips p active))) 1920)
       else base)
      sOld
  let sFour := cond (Nat.blt 0 q.t) (mnPt sPhys (cdPt (fourSurfaceN p q) 32)) sPhys
  let sAll := cond tFits (mnPt sFour (cdPt (tiltF p q) 1920)) sFour
  Nat.add (cdPt (Nat.add sAll cont) l) tail

def surfaceN (kind : Surface) (f q : Shape) : ℕ :=
  match kind with
  | .ordinary =>
    let p := f.chamber
    mixFN p q (chart (Nat.add taylorLength 1) p) (chart (Nat.add taylorLength 2) p)
  | .tilted => tiltF f.chamber q

def weightsN (kind : Surface) (f : Shape) : Shape :=
  let b := surfaceN kind f ⟨1,0,0⟩
  let j := Nat.sub (surfaceN kind f ⟨1,1,0⟩) b
  let t := Nat.sub (surfaceN kind f ⟨3,3,1⟩) (Nat.mul 3 (Nat.add b j))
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
  let (cont, tail) := tailCommonN x
  Nat.add (cdPt cont l) tail

def priceN (x : Shape) (l K : ℕ) (u : Rate) : ℕ :=
  let p := x.chamber
  let (cont, tail) := tailCommonN x
  let sOld := cdPt (surfaceNumerator32N p primaryBox) 32
  let sBest :=
    if tiltedFits x then
      let tf := tiltF p primaryBox
      let base := mnPt sOld (cdPt tf 1920)
      if activeFitsPrice x K then
        mnPt base (cdPt (Nat.sub tf (activeLoss (activeClips p K))) 1920)
      else base
    else sOld
  let phys := Nat.add (cdPt (Nat.add sBest cont) l) tail
  let addB := Nat.add (cdPt cont l) tail
  Nat.add (cdPt (Nat.add (Nat.add (Nat.add phys (Nat.mul u.split addB)) (Nat.mul u.split u.amount)) 1)
    (Nat.add u.split 1)) (Low6969SharedPrice.nonsharedFee x l)

private theorem cdPt_mono (a b l : ℕ) (h : a ≤ b) : cdPt a l ≤ cdPt b l := by
  simp only [cdPt, Nat.add_eq, Nat.sub_eq, Nat.div_eq]
  exact Nat.div_le_div_right (by omega)

private theorem cdPt_min (a b cont l : ℕ) :
    cdPt (min a b + cont) l = min (cdPt (a + cont) l) (cdPt (b + cont) l) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h, Nat.min_eq_left (cdPt_mono _ _ _ (by omega))]
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (cdPt_mono _ _ _ (by omega))]

private theorem min_add_r (a b c : ℕ) : min (a + c) (b + c) = min a b + c := by omega

theorem surfaceNumerator32N_eq (p q : Shape) : surfaceNumerator32N p q = surfaceNumerator32F p q := by
  unfold surfaceNumerator32N surfaceNumerator32F
  have hmx : cond (Nat.ble p.b (Nat.add p.j 1)) (Nat.add p.j 1) p.b = max p.b (p.j + 1) := by
    rw [Nat.max_def]
    by_cases h : p.b ≤ p.j + 1
    · rw [Nat.ble_eq_true_of_le (show p.b ≤ Nat.add p.j 1 from h), if_pos h]; rfl
    · have hb : Nat.ble p.b (Nat.add p.j 1) = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
      rw [hb, if_neg h]; rfl
  simp only [mnPt_eq, hmx, mixFN_eq, Nat.add_eq, Nat.mul_eq]
  rfl

theorem physicalPriceOldN_eq (x : Shape) (l : ℕ) : physicalPriceOldN x l = physicalPriceOldF x l := by
  unfold physicalPriceOldN physicalPriceOldF tailCommonN
  simp only [cdPt_eq, surfaceNumerator32N_eq, mixFN_eq, Nat.add_eq, Nat.mul_eq]
  ring

theorem physicalPriceWithN_eq (x : Shape) (l s : ℕ) : physicalPriceWithN x l s = physicalPriceWithF x l s := by
  unfold physicalPriceWithN physicalPriceWithF tailCommonN
  simp only [cdPt_eq, mixFN_eq, Nat.add_eq, Nat.mul_eq]
  ring

theorem physicalPriceN_eq (x : Shape) (l K : ℕ) : physicalPriceN x l K = physicalPriceF x l K := by
  have h1 := physicalPriceOldN_eq x l
  have h2 := fun s => physicalPriceWithN_eq x l s
  unfold physicalPriceN physicalPriceF
  rw [← h1, ← h2, ← h2]
  unfold physicalPriceOldN physicalPriceWithN
  generalize tailCommonN x = ct; rcases ct with ⟨cont, tail⟩
  dsimp only
  simp only [mnPt_eq, Nat.add_eq, Nat.sub_eq]
  split_ifs <;> simp only [min_add_r, cdPt_min]

theorem chargeN_eq (x : Shape) (l scale S : ℕ) : chargeN x l scale S = chargeF x l scale S := by
  unfold chargeN chargeF tailCommonN
  simp only [cdPt_eq, mixFN_eq, Nat.add_eq, Nat.mul_eq]
  ring

theorem fourSurfaceN_eq (p q : Shape) : fourSurfaceN p q = fourSurfaceF p q := by
  unfold fourSurfaceN fourSurfaceF; simp only [mixFN_eq, Nat.add_eq]

theorem contractedPriceN_eq (x h : Shape) (l active : ℕ) :
    contractedPriceN x h l active = contractedPriceF x h l active := by
  have hp := physicalPriceN_eq x l active
  have hc := fun sc S => chargeN_eq x l sc S
  unfold contractedPriceN contractedPriceF
  simp only [← hp, ← hc, ← fourSurfaceN_eq]
  unfold physicalPriceN chargeN
  generalize tailCommonN x = ct; rcases ct with ⟨cont, tail⟩
  dsimp only
  simp only [mnPt_eq, Nat.add_eq, Nat.sub_eq, Nat.blt_eq, Bool.cond_eq_ite, decide_eq_true_eq]
  split_ifs <;> simp only [min_add_r, cdPt_min]

theorem surfaceN_eq (kind : Surface) (f q : Shape) : surfaceN kind f q = surfaceF kind f q := by
  cases kind <;> simp only [surfaceN, surfaceF, mixFN_eq, Nat.add_eq]

theorem weightsN_eq (kind : Surface) (f : Shape) : weightsN kind f = weightsF kind f := by
  simp only [weightsN, weightsF, surfaceN_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq]

theorem rateFitsN_iff (f : Shape) (u : Rate) : RateFitsN f u ↔ RateFitsF f u := by
  simp only [RateFitsN, RateFitsF, weightsN_eq]

theorem additiveBaseN_eq (x : Shape) (l : ℕ) : additiveBaseN x l = additiveBaseF x l := by
  unfold additiveBaseN additiveBaseF tailCommonN
  simp only [cdPt_eq, mixFN_eq, Nat.add_eq, Nat.mul_eq]
  ring

theorem priceN_eq (x : Shape) (l K : ℕ) (u : Rate) : priceN x l K u = priceF x l K u := by
  unfold priceN priceF
  rw [← physicalPriceN_eq, ← additiveBaseN_eq]
  unfold physicalPriceN additiveBaseN
  generalize tailCommonN x = ct; rcases ct with ⟨cont, tail⟩
  dsimp only
  simp only [cdPt_eq, Nat.add_eq, Nat.mul_eq]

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

end ZMerged_Z6970H2307PointFeeFast

section ZMerged_Z6970H2307PointFast
set_option Elab.async false

set_option autoImplicit false

/-! Fast row checker: explicit-Nat fee/geometry/room and the Nat-only gate quote, with bridges to `checkShared`. -/
namespace Height2307PointCertificates
open Height2307Bands (Band)
open Height2307PointRowsCore (beginWidth covers endWidth checkOrder geom room Gates paidN geomN roomN paidN_eq' decN_eq)

def runCheckN (k : Band) (j t : Nat) : Segment → Bool
  | .tile r => paidN k j t r
  | .gateRun lo hi m bucket =>
    (decide (0 < m) && checkOrder k bucket lo j m) &&
      (List.range (hi + 1 - lo)).all (fun i =>
        let r : Tile := ⟨lo+i,lo+i,m,.gate,none,bucket⟩
        decide (geomN k j t r ∧ roomN k j t r))

def checkSharedN (k : Band) (row : RowData) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles && row.segments.all (runCheckN k row.j row.t)

def RowData.checkN (k : Band) (r : RowData) : Bool :=
  covers (endWidth k) (beginWidth r.j r.t) r.tiles && r.tiles.all (paidN k r.j r.t)

theorem runCheckN_eq (k : Band) (j t : Nat) (s : Segment) : runCheckN k j t s = runCheck k j t s := by
  cases s with
  | tile r => exact paidN_eq' gates gatesF_eq.symm k j t r
  | gateRun lo hi m bucket =>
    unfold runCheckN runCheck
    refine congrArg (fun b => (decide (0 < m) && checkOrder k bucket lo j m) && b) ?_
    refine congrArg (List.all _) ?_
    funext i
    exact decN_eq gates gatesF_eq.symm k j t _

theorem checkSharedN_eq (k : Band) (row : RowData) : checkSharedN k row = checkShared k row := by
  have h : runCheckN k row.j row.t = runCheck k row.j row.t := funext (runCheckN_eq k row.j row.t)
  unfold checkSharedN checkShared
  rw [h]

theorem checkN_eq (k : Band) (r : RowData) : RowData.checkN k r = RowData.check k r := by
  have h : paidN k r.j r.t = paid k r.j r.t := funext (paidN_eq' gates gatesF_eq.symm k r.j r.t)
  unfold RowData.checkN RowData.check
  rw [h]

theorem all_of_fast {k : Band} (rs : List RowData) (h : rs.all (checkSharedN k) = true) :
    rs.all (checkShared k) = true := by
  have : checkSharedN k = checkShared k := funext (checkSharedN_eq k)
  rw [this] at h
  exact h

theorem all_of_fastRows {k : Band} (rs : List RowData) (h : rs.all (RowData.checkN k) = true) :
    rs.all (RowData.check k) = true := by
  have : RowData.checkN k = RowData.check k := funext (checkN_eq k)
  rw [this] at h
  exact h

end Height2307PointCertificates

end ZMerged_Z6970H2307PointFast
