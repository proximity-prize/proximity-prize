import ProximityPrize.SubmissionLower.CP_LowJoinPointCheck
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCachedReserve_1f04f2fd1119ae19
import ProximityPrize.SubmissionLower.Z6970H2307PointOrderBuckets
set_option Elab.async false

-- merge9 module CP_LowJoinTile
section Merged_CP_LowJoinTile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace LowJoinTile
open K1_13 (Shape InBox)
open K1_13_8 (Valid)
open K1_13_8_2 (Chamber mixed_mono)
open Height2307Bands
open Height2307Allocation (residual)
open LowJoinAllocation (Quote allowance)
open LowJoinFastFees
open LowJoinOrdinary (contractedPrice cutPrice fourSurface chamberHull residualBox hull_valid)
open LowJoinOrdinaryPrices (physicalPrice physicalPriceOld tiltedSurface tiltedFits)
open Low6969Monotone (box_refl normalize_mono normalize_chamber chart_mono chart_chamber)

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
  | old | four | tilt | direct | shared (rate : LowJoinSharedPrice.Rate) | gate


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
  | .old => physicalPriceOldN y r.m
  | .four => chargeN y r.m 32 (fourSurfaceN y.chamber (hull k r.m))
  | .tilt => chargeN y r.m 1920 (tiltF y.chamber (hull k r.m))
  | .direct => contractedPriceN y (start k) r.m 179
  | .shared u => priceN y r.m 179 u
  | .gate => additiveBaseN y r.m + preciseFee y r.m + LowJoinGateQuote.GF y

def geom (k : Band) (j t : ℕ) (r : Tile) : Prop :=
  match r.how with
  | .old => True
  | .four => 0 < (hull k r.m).t
  | .tilt => tiltedFits ⟨r.lo,j,t⟩
  | .direct => r.lo = r.hi
  | .shared u => r.lo = r.hi ∧ RateFitsN ⟨r.hi,j,t⟩ u
  | .gate => r.lo = r.hi ∧ LowJoinGateQuote.Gated k.val ⟨r.hi,j,t⟩

instance (k : Band) (j t : ℕ) (r : Tile) : Decidable (geom k j t r) := by
  cases r with
  | mk lo hi m how debt bucket =>
    cases how with
    | gate =>
      unfold geom
      letI : Decidable (LowJoinGateQuote.Gated k.val ⟨hi,j,t⟩) := LowJoinGateQuote.gatedFast _ _
      infer_instance
    | _ => unfold geom; infer_instance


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


private theorem contracted_old (x h : Shape) (m : ℕ) :
    contractedPrice x h m 179 ≤ physicalPriceOld x m := by
  apply le_trans _ (LowJoinOrdinaryMono.physicalPrice_le_old x m 179)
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
    (h : geom k j t r) {ret : Shape} (lower : InBox (start k) ret) :
    Quote LowJoinGateQuote.G LowJoinGateQuote.Gated k ret ⟨b,j,t⟩ r.m (fee k j t r) := by
  obtain ⟨lo,hi,m,how,debt⟩ := r
  dsimp at hlo hhi
  let x : Shape := ⟨b,j,t⟩
  let y : Shape := ⟨hi,j,t⟩
  have hbox : InBox x y := ⟨hhi,le_rfl,le_rfl⟩
  cases how with
  | old =>
    refine Or.inl ⟨start k,lower,?_⟩
    simp only [fee, old_eq]
    exact (contracted_old x (start k) m).trans (LowJoinOrdinaryMono.physical_mono hbox hj hj m)
  | four =>
    refine Or.inl ⟨start k,lower,?_⟩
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
    simp only [fee, four_eq, charge_eq]
    exact hc.trans (by
      rw [LowJoinTileRectangle.cut_eq, LowJoinTileRectangle.cut_eq]
      exact LowJoinTileRectangle.charge_mono hbox hj hj m 32 hsurf)
  | tilt =>
    refine Or.inl ⟨start k,lower,?_⟩
    obtain ⟨hj',hb'⟩ : 3*t+3≤j ∧ j+1≤lo := h
    have hx : tiltedFits x := ⟨hj',hb'.trans hlo⟩
    have hc : contractedPrice x (start k) m 179 ≤ cutPrice x m 1920 (tiltedSurface x.chamber (hull k m)) := by
      unfold contractedPrice
      dsimp only
      rw [if_pos hx]
      exact min_le_right _ _
    simp only [fee, tiltF_eq, charge_eq]
    exact hc.trans (by
      rw [LowJoinTileRectangle.cut_eq, LowJoinTileRectangle.cut_eq]
      exact LowJoinTileRectangle.charge_mono hbox hj hj m 1920
        (LowJoinTileWidthAffine.tilted_width_mono _ (hb'.trans hlo) hhi ht hj'))
  | direct =>
    have eq : b = hi := by have : lo = hi := h; omega
    subst b
    exact Or.inl ⟨start k,lower,by simp only [fee,direct_eq,le_refl]⟩
  | shared u =>
    obtain ⟨e,fit⟩ : lo = hi ∧ RateFitsN y u := h
    have eq : b=hi := by omega
    subst b
    exact Or.inr (Or.inl ⟨u,(fits_eq y u).mp fit,by simp only [fee,shared_eq,le_refl]⟩)
  | gate =>
    obtain ⟨e,gate⟩ : lo = hi ∧ LowJoinGateQuote.Gated k.val y := h
    have eq : b=hi := by omega
    subst b
    exact Or.inr (Or.inr ⟨gate,by simp only [fee,additive_eq,LowJoinOrdinaryCount.gatePrice,precise_eq,LowJoinGateQuote.GF_eq,le_refl]⟩)



/-- A common fee for an interval, checked at the upper end of the tariff
and the lower end of the allocation weight. -/
def weightedRoom (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Prop :=
  fee k j t tile ≤ (LowJoinAllocation.budget-LowJoinLeading.lowerCap (r.t+t)-LowJoinCachedReserve.get k r.b) *
    pricingWeight k tile.lo j t / pricingDenom k

instance (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Decidable (weightedRoom k r j t tile) := by
  unfold weightedRoom
  infer_instance

def debtRoom (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  tile.lo == tile.hi && match LowJoinCompanion.book k (residual k ⟨tile.hi,j,t⟩) with
    | none => false
    | some d => decide (fee k j t tile+d+LowJoinCachedReserve.get k r.b+LowJoinLeading.lowerCap (r.t+t) ≤
      LowJoinAllocation.budget)

def paid (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (decide (0 < tile.m) && checkOrder k tile.bucket tile.lo j tile.m) &&
    (decide (geom k j t tile) && (decide (weightedRoom k r j t tile) || debtRoom k r j t tile))

theorem paid_sound {k : Band} {r : Shape} (hr : Admits k r) {j t b : ℕ} {tile : Tile}
    (ht : 0<t) (hj : 3*t≤j) (hlo : tile.lo≤b) (hhi : b≤tile.hi)
    (ok : paid k r j t tile = true) :
    ∃ l fee, LowJoinPointCheck.admission k r ⟨b,j,t⟩ l fee := by
  obtain ⟨checks, hroom⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hpos, hord⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨geo,money⟩ := Bool.and_eq_true_iff.mp hroom
  refine ⟨tile.m,fee k j t tile,of_decide_eq_true hpos,?_,
    quote_of_geom k j t b tile ht hj hlo hhi (of_decide_eq_true geo) (admits_floor hr),?_⟩
  · exact (checkOrder_sound _ _ _ _ _ hord).trans (lookup_mono hlo (Height2307Orders.thresholds k))
  · rcases Bool.or_eq_true_iff.mp money with weighted | debt
    · left
      have paid : weightedRoom k r j t tile := of_decide_eq_true weighted
      rw [weightedRoom,LowJoinCachedReserve.get_eq hr,Retained.price_eq] at paid
      exact paid.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (weight_mono k hlo le_rfl le_rfl)))
    · right
      unfold debtRoom at debt
      obtain ⟨one,book⟩ := Bool.and_eq_true_iff.mp debt
      have eq : tile.lo=tile.hi := beq_iff_eq.mp one
      have same : b=tile.hi := by omega
      subst b
      cases booked : LowJoinCompanion.book k (residual k ⟨tile.hi,j,t⟩) with
      | none => simp [booked] at book
      | some d =>
        rw [booked] at book
        have paid := of_decide_eq_true book
        rw [LowJoinCachedReserve.get_eq hr,Retained.price_eq] at paid
        exact ⟨d,rfl,paid⟩

end LowJoinTile

end Merged_CP_LowJoinTile

-- merge9 module CP_LowJoinTileTable
section Merged_CP_LowJoinTileTable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

namespace LowJoinTileTable
open K1_13 (Shape InBox)
open K1_13_8 (Valid)
open Height2307Bands
open LowJoinTile

def checkWidth (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) (b : ℕ) : Bool :=
  if 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16 then
    paid k r j t {tile with lo := b,hi := b} ||
      (LowJoinPointCheck.route k r ⟨b,j,t⟩).isSome
  else true

private def scanWidths (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (List.range (tile.hi+1-tile.lo)).all (fun i => checkWidth k r j t tile (tile.lo+i))

private def checkRange (k : Band) (r : Shape) (j t : ℕ) : ℕ → Tile → Bool
  | 0,tile => paid k r j t tile || scanWidths k r j t tile
  | fuel+1,tile => paid k r j t tile ||
      if tile.lo < tile.hi then
        let mid := (tile.lo+tile.hi)/2
        checkRange k r j t fuel {tile with hi := mid} &&
          checkRange k r j t fuel {tile with lo := mid+1}
      else checkWidth k r j t tile tile.lo

def checkTile (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  if r.b+tile.lo>143 then true
  else checkRange k r j t 8 {tile with hi := min tile.hi (143-r.b)}

private theorem checkWidth_sound {k : Band} {r : Shape} (hr : Admits k r)
    {j t b : ℕ} {tile : Tile}
    (legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16)
    (found : checkWidth k r j t tile b = true) :
    ∃ l fee, LowJoinPointCheck.admission k r ⟨b,j,t⟩ l fee := by
  rw [checkWidth,if_pos legal] at found
  rcases Bool.or_eq_true_iff.mp found with original | alt
  · exact paid_sound hr legal.1 legal.2.1 le_rfl le_rfl original
  · exact LowJoinPointCheck.route_sound alt

private theorem scanWidths_sound {k : Band} {r : Shape} (hr : Admits k r)
    {j t b : ℕ} {tile : Tile} (ok : scanWidths k r j t tile = true)
    (lo : tile.lo≤b) (hi : b≤tile.hi)
    (legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16) :
    ∃ l fee, LowJoinPointCheck.admission k r ⟨b,j,t⟩ l fee := by
  have mem : b-tile.lo ∈ List.range (tile.hi+1-tile.lo) := List.mem_range.mpr (by omega)
  have found := List.all_eq_true.mp ok _ mem
  have eq : tile.lo+(b-tile.lo)=b := by omega
  rw [eq] at found
  exact checkWidth_sound hr legal found

private theorem checkRange_sound {k : Band} {r : Shape} (hr : Admits k r)
    {j t b fuel : ℕ} {tile : Tile} (ok : checkRange k r j t fuel tile = true)
    (lo : tile.lo≤b) (hi : b≤tile.hi)
    (legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16) :
    ∃ l fee, LowJoinPointCheck.admission k r ⟨b,j,t⟩ l fee := by
  induction fuel generalizing tile with
  | zero =>
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact paid_sound hr legal.1 legal.2.1 lo hi h
    · exact scanWidths_sound hr h lo hi legal
  | succ fuel ih =>
    simp only [checkRange] at ok
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact paid_sound hr legal.1 legal.2.1 lo hi h
    · by_cases splitWidth : tile.lo < tile.hi
      · rw [if_pos splitWidth] at h
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
        by_cases side : b≤(tile.lo+tile.hi)/2
        · exact ih left lo side
        · exact ih right (by change (tile.lo+tile.hi)/2+1≤b; omega) hi
      · rw [if_neg splitWidth] at h
        have eq : b=tile.lo := by omega
        subst b
        exact checkWidth_sound hr legal h

theorem checkTile_sound {k : Band} {r : Shape} (hr : Admits k r)
    {j t b : ℕ} {tile : Tile} (checked : checkTile k r j t tile = true)
    (lo : tile.lo≤b) (hi : b≤tile.hi)
    (legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16) :
    ∃ l fee, LowJoinPointCheck.admission k r ⟨b,j,t⟩ l fee := by
  have legalWidth := legal.2.2.2.2.1
  unfold checkTile at checked
  rw [if_neg (by omega)] at checked
  have hi' : b≤min tile.hi (143-r.b) := le_min hi (by omega)
  exact checkRange_sound hr checked lo hi' legal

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
  pay : ∀ (b : Fin 28), (start k).b≤b.val → b.val≤Height2307Bands.endWidth k →
    tiles.all (checkTile k ⟨b.val,(start k).j,(start k).t⟩ j t) = true

def key {k : Band} (r : Row k) : ℕ × ℕ := (r.t,r.j)

def keys (k : Band) : List (ℕ × ℕ) :=
  ((List.range (16-(start k).t)).map (·+1)).flatMap fun t =>
    ((List.range (61-(start k).j-3*t)).map (·+3*t)).map fun j => (t,j)

theorem of_rows {k : Band} (rs : List (Row k)) (rowKeys : rs.map key = keys k)
    {r : Shape} (hr : Admits k r)
    (x : Shape) (hv : Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission k r x l fee := by
  obtain ⟨b,j,t⟩ := x
  change r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16 at fit
  have floors := admits_floor hr
  have legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16 :=
    ⟨hv.1,hv.2.1,hv.2.2,strong,fit.1,fit.2.1,fit.2.2⟩
  have bounds : (start k).b+b≤143 ∧ (start k).j+j≤60 ∧ (start k).t+t≤16 := by
    obtain ⟨a,b',c⟩ := floors
    omega
  change 0<t ∧ 3*t≤j ∧ j≤3*b at hv
  change j≤2*b+t at strong
  have present : (t,j) ∈ keys k := by
    apply List.mem_flatMap.mpr
    refine ⟨t,?_,?_⟩
    · apply List.mem_map.mpr
      exact ⟨t-1,List.mem_range.mpr (by omega),by omega⟩
    · apply List.mem_map.mpr
      refine ⟨j,List.mem_map.mpr ⟨j-3*t,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  have mem : (t,j) ∈ rs.map key := by rw [rowKeys]; exact present
  obtain ⟨row,haveRow,he⟩ := List.mem_map.mp mem
  have ht : row.t=t := congrArg Prod.fst he
  have hj : row.j=j := congrArg Prod.snd he
  have lb : beginWidth row.j row.t ≤ b := by unfold beginWidth; rw [ht,hj]; omega
  have ub : b≤endWidth k := by unfold endWidth; omega
  obtain ⟨r',inside,hlo,hhi⟩ := pick row.cover lb ub
  have width : Height2307Bands.endWidth k < 28 := by fin_cases k <;> decide
  have rb : r.b < 28 := hr.2.1.trans_lt width
  let h : Shape := ⟨r.b,(start k).j,(start k).t⟩
  have eq : h = r := by
    obtain ⟨b,j,t⟩ := r
    exact congrArg₂ (fun a c => (⟨b,a,c⟩ : Shape)) hr.2.2.1.symm hr.2.2.2.symm
  have good := (List.all_eq_true.mp (row.pay ⟨r.b,rb⟩ hr.1 hr.2.1)) r' inside
  change checkTile k h row.j row.t r' = true at good
  rw [eq,ht,hj] at good
  exact checkTile_sound hr good hlo hhi legal

end LowJoinTileTable

namespace LowJoinTileTable

theorem of_bands (rows : ∀ k : Height2307Bands.Band, List (Row k))
    (exactKeys : ∀ k, (rows k).map key = keys k) :
    LowJoinAllocation.PointTable LowJoinCompanion.order LowJoinCompanion.book
      LowJoinGateQuote.G LowJoinGateQuote.Gated := by
  intro k r hr x valid strong fit
  exact of_rows (rows k) (exactKeys k) hr x valid strong fit

end LowJoinTileTable

namespace LowJoinTileTable
open Height2307Bands
open LowJoinTile

/-- Encoded stock tile data is untrusted. Coverage and each retuned invoice are
checked on the decoded geometry. -/
def unpack (n : ℕ) : Tile :=
  let tag := n / 2147483648 % 8
  let how := match tag with
    | 0 => Method.old
    | 1 => .four
    | 2 => .tilt
    | 3 => .direct
    | 4 => .gate
    | _ =>
      .shared ⟨if n / 17179869184 % 2 = 0 then .ordinary else .tilted,
        ⟨(n / 34359738368 % 4)%3,Nat.mod_lt _ (by decide)⟩,n / 137438953472 % 64,
        n / 8796093022208 % 2 == 1,n / 17592186044416⟩
  ⟨n%256,n/256%256,n/65536%256,how,none,n/16777216%128⟩

structure RawRow where
  t : ℕ
  j : ℕ
  packed : List ℕ

def RawRow.tiles (row : RawRow) : List Tile := row.packed.map unpack

def RawRow.OK (k : Band) (row : RawRow) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles &&
    (List.range (Height2307Bands.endWidth k+1-(start k).b)).all fun i =>
      row.tiles.all (checkTile k ⟨(start k).b+i,(start k).j,(start k).t⟩ row.j row.t)

def RawRow.certify {k : Band} {row : RawRow} (checked : row.OK k = true) : Row k where
  t := row.t
  j := row.j
  tiles := row.tiles
  cover := (Bool.and_eq_true_iff.mp checked).1
  pay := by
    intro b lo hi
    have h := (Bool.and_eq_true_iff.mp checked).2
    have mem : b.val-(start k).b ∈ List.range (Height2307Bands.endWidth k+1-(start k).b) :=
      List.mem_range.mpr (by omega)
    have ok := List.all_eq_true.mp h _ mem
    have eq : (start k).b+(b.val-(start k).b)=b.val := by omega
    simpa only [eq] using ok

def certified (k : Band) (rows : List RawRow) (checked : rows.all (RawRow.OK k) = true) :
    List (Row k) :=
  rows.attach.map fun row =>
    RawRow.certify (List.all_eq_true.mp checked row.1 row.2)

theorem certified_keys (k : Band) (rows : List RawRow) (checked : rows.all (RawRow.OK k) = true) :
    (certified k rows checked).map key = rows.map (fun row => (row.t,row.j)) := by
  simp only [certified,List.map_map]
  change rows.attach.map (fun row => (row.val.t,row.val.j)) = _
  simp

end LowJoinTileTable

namespace LowJoinTileTable
open K1_13 (Shape chart liftedChart ceilDiv)
open LowJoinOrdinaryPrices (primaryBox taylorLength physicalDegree errors incidenceGap)
open LowJoinFastFees
open Height2307Bands
open LowJoinTile
set_option maxRecDepth 30000
set_option linter.unusedVariables false
noncomputable section


def mixPosF (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul pb (Nat.add (Nat.mul qj (Nat.add (Nat.mul rj (Nat.mul 16 st)) (Nat.mul rt (Nat.mul 16 sj)))) (Nat.mul qt (Nat.add (Nat.mul rj (Nat.mul 16 sj)) (Nat.mul rt (Nat.mul 144 st)))))) (Nat.mul pj (Nat.add (Nat.add (Nat.mul qb (Nat.add (Nat.mul rj (Nat.mul 16 st)) (Nat.mul rt (Nat.mul 16 sj)))) (Nat.mul qj (Nat.add (Nat.mul rb (Nat.mul 16 st)) (Nat.mul rt (Nat.add (Nat.mul 16 sb) (Nat.mul 56 st)))))) (Nat.mul qt (Nat.add (Nat.add (Nat.mul rb (Nat.mul 16 sj)) (Nat.mul rj (Nat.add (Nat.mul 16 sb) (Nat.mul 56 st)))) (Nat.mul rt (Nat.mul 56 sj))))))) (Nat.mul pt (Nat.add (Nat.add (Nat.mul qb (Nat.add (Nat.mul rj (Nat.mul 16 sj)) (Nat.mul rt (Nat.mul 144 st)))) (Nat.mul qj (Nat.add (Nat.add (Nat.mul rb (Nat.mul 16 sj)) (Nat.mul rj (Nat.add (Nat.mul 16 sb) (Nat.mul 56 st)))) (Nat.mul rt (Nat.mul 56 sj))))) (Nat.mul qt (Nat.add (Nat.add (Nat.mul rb (Nat.mul 144 st)) (Nat.mul rj (Nat.mul 56 sj))) (Nat.mul rt (Nat.add (Nat.mul 144 sb) (Nat.mul 216 st))))))))
def mixNegF (pb pj pt qb qj qt rb rj rt sb sj st : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul pb (Nat.add (Nat.mul qj (Nat.mul rt (Nat.mul 48 st))) (Nat.mul qt (Nat.add (Nat.mul rj (Nat.mul 48 st)) (Nat.mul rt (Nat.mul 48 sj)))))) (Nat.mul pj (Nat.add (Nat.add (Nat.mul qb (Nat.mul rt (Nat.mul 48 st))) (Nat.mul qj (Nat.add (Nat.mul rj (Nat.mul 24 st)) (Nat.mul rt (Nat.mul 24 sj))))) (Nat.mul qt (Nat.add (Nat.add (Nat.mul rb (Nat.mul 48 st)) (Nat.mul rj (Nat.mul 24 sj))) (Nat.mul rt (Nat.add (Nat.mul 48 sb) (Nat.mul 120 st)))))))) (Nat.mul pt (Nat.add (Nat.add (Nat.mul qb (Nat.add (Nat.mul rj (Nat.mul 48 st)) (Nat.mul rt (Nat.mul 48 sj)))) (Nat.mul qj (Nat.add (Nat.add (Nat.mul rb (Nat.mul 48 st)) (Nat.mul rj (Nat.mul 24 sj))) (Nat.mul rt (Nat.add (Nat.mul 48 sb) (Nat.mul 120 st)))))) (Nat.mul qt (Nat.add (Nat.add (Nat.mul rb (Nat.mul 48 sj)) (Nat.mul rj (Nat.add (Nat.mul 48 sb) (Nat.mul 120 st)))) (Nat.mul rt (Nat.mul 120 sj)))))))
def mixFF (p q r s : Shape) : ℕ := Nat.sub (mixPosF p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t) (mixNegF p.b p.j p.t q.b q.j q.t r.b r.j r.t s.b s.j s.t)
theorem mixFF_eq (p q r s : Shape) : mixFF p q r s = mixFN p q r s := by
  obtain ⟨pb,pj,pt⟩ := p; obtain ⟨qb,qj,qt⟩ := q; obtain ⟨rb,rj,rt⟩ := r; obtain ⟨sb,sj,st⟩ := s
  simp only [mixFF, mixFN, mixPosF, mixNegF, mixPosN, mixNegN, Nat.add_eq, Nat.mul_eq]
  congr 1 <;> ring

@[inline] def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
@[inline] def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h, Nat.max_def]
theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn; by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have : Nat.ble a b = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [this, h, Nat.min_def]
@[inline] def cdiv (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a b) 1) b
theorem cdiv_eq (a b : ℕ) : cdiv a b = ceilDiv a b := rfl

def chartF (L : ℕ) (p : Shape) : Shape :=
  let i := Nat.add (Nat.add (Nat.mul (Nat.mul 2 L) (Nat.sub p.j 3)) L) 3
  ⟨mx (Nat.add 1 (Nat.mul (Nat.mul 2 L) (Nat.sub p.b 1))) i, i,
   mn (Nat.add (Nat.add (Nat.mul (Nat.mul 2 L) (Nat.sub p.t 1)) L) 1) (Nat.div i 3)⟩
theorem chartF_eq (L : ℕ) (p : Shape) : chartF L p = chart L p := by
  simp only [chartF, chart, mx_eq, mn_eq]; rfl
def liftedF (L : ℕ) (p : Shape) : Shape :=
  let i := Nat.add 4 (Nat.mul (Nat.sub L 5) (Nat.sub p.j 2))
  ⟨mx (Nat.add 1 (Nat.mul (Nat.sub L 5) (Nat.sub p.b 1))) i, i,
   mn (Nat.add 2 (Nat.mul (Nat.sub L 5) p.t)) (Nat.div i 3)⟩
theorem liftedF_eq (L : ℕ) (p : Shape) : liftedF L p = liftedChart L p := by
  simp only [liftedF, liftedChart, mx_eq, mn_eq]; rfl

def surfF (p q : Shape) : ℕ :=
  let a := liftedF 133367 p
  let b := liftedF 133368 p
  let g : Shape := ⟨mx p.b (Nat.add p.j 1), Nat.add p.j 1, mn (Nat.add p.t 1) (Nat.div (Nat.add p.j 1) 3)⟩
  mn (mixFF p q (chartF 133367 p) (chartF 133368 p))
    (Nat.add (Nat.add (mixFF p q a b) (Nat.mul 133367 (mixFF p q g b))) (Nat.mul 133368 (mixFF p q g a)))
theorem surfF_eq (p q : Shape) : surfF p q = surfaceNumerator32N p q := by
  simp only [surfF, surfaceNumerator32N, mixFF_eq, chartF_eq, liftedF_eq, mx_eq, mn_eq]; rfl

def chargeF (b j t l scale S : ℕ) : ℕ :=
  let p : Shape := ⟨mx b j, j, t⟩
  let q : Shape := ⟨4024,1679,500⟩
  let h := chartF 133366 p
  let numerator := Nat.add (cdiv S scale)
    (cdiv (Nat.mul (Nat.mul (Nat.mul (Nat.add 82424 (Nat.mul 2 46355)) b) 4024) (chartF 133367 p).b) 46355)
  let auxBox : Shape := ⟨Nat.add 4024 (Nat.mul 4 p.b), Nat.add 1679 (Nat.mul 4 p.j), Nat.add 500 (Nat.mul 4 p.t)⟩
  let curves := Nat.add (mixFF p q auxBox h) (Nat.mul (Nat.mul 2 t) (mixFF p p p h))
  let points := Nat.add (mixFF p q auxBox p) (Nat.mul (Nat.mul 2 t) (mixFF p p p p))
  Nat.add (Nat.add (cdiv numerator l) (Nat.mul (Nat.mul (Nat.mul 2 133365) b) 4024))
    (cdiv (Nat.add (Nat.mul 82424 curves) (Nat.mul (Nat.mul 2 46355) points)) (Nat.mul 32 46355))
theorem chargeF_eq (x : Shape) (l scale S : ℕ) : chargeF x.b x.j x.t l scale S = chargeN x l scale S := by
  obtain ⟨b,j,t⟩ := x
  simp only [chargeF, chargeN, mixFF_eq, chartF_eq, mx_eq, cdiv_eq]
  rfl
def oldF (b j t l : ℕ) : ℕ := chargeF b j t l 32 (surfF ⟨mx b j, j, t⟩ ⟨4024,1679,500⟩)
theorem oldF_eq (x : Shape) (l : ℕ) : oldF x.b x.j x.t l = physicalPriceOldN x l := by
  obtain ⟨b,j,t⟩ := x
  have h := chargeF_eq ⟨b,j,t⟩ l 32 (surfaceNumerator32N ⟨max b j, j, t⟩ ⟨4024,1679,500⟩)
  simp only [oldF, surfF_eq, mx_eq]
  refine h.trans ?_
  rfl
def fourF (k : Band) (b j t m : ℕ) : ℕ :=
  chargeF b j t m 32 (mixFF ⟨mx b j, j, t⟩ (LowJoinTile.hull k m) (chartF 133367 ⟨mx b j, j, t⟩) (chartF 133368 ⟨mx b j, j, t⟩))
theorem fourF_eq (k : Band) (y : Shape) (m : ℕ) :
    fourF k y.b y.j y.t m = chargeN y m 32 (fourSurfaceN y.chamber (LowJoinTile.hull k m)) := by
  obtain ⟨b,j,t⟩ := y
  have h := chargeF_eq ⟨b,j,t⟩ m 32 (fourSurfaceN (⟨b,j,t⟩ : Shape).chamber (LowJoinTile.hull k m))
  refine Eq.trans ?_ h
  simp only [fourF, fourSurfaceN, mixFF_eq, chartF_eq, mx_eq]
  rfl


theorem decide_le_eq_ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

def anyF (m b j : ℕ) : List Height2307Orders.Threshold → Bool
  | [] => false
  | p::ps => (Nat.ble m p.m && (Nat.ble p.b b && Nat.ble p.j j)) || anyF m b j ps
theorem anyF_eq (m b j : ℕ) (ps : List Height2307Orders.Threshold) :
    anyF m b j ps = ps.any (fun p => decide (m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [anyF, List.any_cons, ih, Bool.and_eq_true]
    congr 1
def getL {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a::_, 0 => some a
  | _::as, n+1 => getL as n
theorem getL_eq {α : Type} (l : List α) (n : ℕ) : getL l n = l[n]? := by
  induction l generalizing n with
  | nil => simp [getL]
  | cons a as ih => cases n <;> simp [getL, ih]
def checkOrderF (k : Band) (i b j m : ℕ) : Bool :=
  Nat.ble m 1 || match getL (Height2307PointOrder.buckets k.val).toList i with
    | some ps => anyF m b j ps
    | none => false
theorem checkOrderF_eq (k : Band) (i b j m : ℕ) : checkOrderF k i b j m = checkOrder k i b j m := by
  unfold checkOrderF checkOrder LowJoinTile.bucketTest
  rw [getL_eq]
  have : ((Height2307PointOrder.buckets k.val).toList)[i]? = (Height2307PointOrder.buckets k.val)[i]? := by
    simp
  rw [this]
  rw [← decide_le_eq_ble]
  cases (Height2307PointOrder.buckets k.val)[i]? with
  | none => rfl
  | some ps => simp only [anyF_eq]

def feeF (k : Band) (j t : ℕ) (r : Tile) : ℕ :=
  match r.how with
  | .old => oldF r.hi j t r.m
  | .four => fourF k r.hi j t r.m
  | _ => fee k j t r
theorem feeF_eq (k : Band) (j t : ℕ) (r : Tile) : feeF k j t r = fee k j t r := by
  unfold feeF
  cases h : r.how with
  | old => simp only [fee, h]; exact oldF_eq ⟨r.hi,j,t⟩ r.m
  | four => simp only [fee, h]; exact fourF_eq k ⟨r.hi,j,t⟩ r.m
  | _ => simp only [fee, h]

def lookupR (b j : ℕ) (l : List Height2307Orders.Threshold) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun p _ ih =>
    let a := cond (Nat.ble p.b b && Nat.ble p.j j) p.m 1
    cond (Nat.ble a ih) ih a) l

theorem lookupR_eq (b j : ℕ) (ps : List Height2307Orders.Threshold) :
    lookupR b j ps = Height2307Orders.lookup b j ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show cond (Nat.ble (cond (Nat.ble p.b b && Nat.ble p.j j) p.m 1) (lookupR b j ps))
        (lookupR b j ps) (cond (Nat.ble p.b b && Nat.ble p.j j) p.m 1) =
      max (if p.b ≤ b ∧ p.j ≤ j then p.m else 1) (Height2307Orders.lookup b j ps)
    rw [ih]
    by_cases h1 : p.b ≤ b <;> by_cases h2 : p.j ≤ j <;>
      by_cases h3 : (if p.b ≤ b ∧ p.j ≤ j then p.m else 1) ≤ Height2307Orders.lookup b j ps <;>
      simp_all [Nat.ble_eq, Nat.max_def]

theorem lookup_append (b j : ℕ) (xs ys : List Height2307Orders.Threshold) :
    Height2307Orders.lookup b j (xs ++ ys) = max (Height2307Orders.lookup b j xs) (Height2307Orders.lookup b j ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, Height2307Orders.lookup]
    exact (Nat.max_eq_right (one_le_lookup b j ys)).symm
  | cons p xs ih =>
    simp only [List.cons_append, Height2307Orders.lookup, ih]
    exact (Nat.max_assoc _ _ _).symm

def lookupB (b j : ℕ) (ls : List (List Height2307Orders.Threshold)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun l _ ih =>
    let a := lookupR b j l
    cond (Nat.ble ih a) a ih) ls

theorem lookupB_eq (b j : ℕ) (ls : List (List Height2307Orders.Threshold)) :
    lookupB b j ls = Height2307Orders.lookup b j ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    show cond (Nat.ble (lookupB b j ls) (lookupR b j l)) (lookupR b j l) (lookupB b j ls) =
      Height2307Orders.lookup b j (l ++ ls.flatten)
    rw [ih, lookupR_eq, lookup_append]
    by_cases h : Height2307Orders.lookup b j ls.flatten ≤ Height2307Orders.lookup b j l
    · simp [Nat.ble_eq, h, Nat.max_def]
    · simp [Nat.ble_eq, h, Nat.max_def]
      omega

def orderB (k : Band) (b j : ℕ) : ℕ :=
  lookupB b j (Height2307PointOrder.buckets k.val).toList

theorem orderB_eq (k : Band) (x : Shape) : orderB k x.b x.j = LowJoinCompanion.order k x := by
  unfold orderB
  rw [lookupB_eq, Height2307PointOrder.allBuckets]
  rfl

def debtRoomB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  tile.lo == tile.hi && match book k (Height2307Allocation.residual k ⟨tile.hi,j,t⟩) with
    | none => false
    | some d => decide (feeF k j t tile+d+LowJoinCachedReserve.get k r.b+LowJoinLeading.lowerCap (r.t+t) ≤
      LowJoinAllocation.budget)

theorem debtRoomB_eq (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) :
    debtRoomB LowJoinCompanion.book k r j t tile = debtRoom k r j t tile := by
  unfold debtRoomB debtRoom
  rw [feeF_eq]

def paidFB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (decide (0 < tile.m) && checkOrderF k tile.bucket tile.lo j tile.m) &&
    (decide (geom k j t tile) &&
      (Nat.ble (feeF k j t tile) ((LowJoinAllocation.budget-LowJoinLeading.lowerCap (r.t+t)-LowJoinCachedReserve.get k r.b) *
        pricingWeight k tile.lo j t / pricingDenom k) || debtRoomB book k r j t tile))

theorem paidFB_eq (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) :
    paidFB LowJoinCompanion.book k r j t tile = paid k r j t tile := by
  unfold paidFB paid
  rw [checkOrderF_eq, debtRoomB_eq]
  congr 3
  unfold weightedRoom
  rw [feeF_eq]
  rw [← decide_le_eq_ble]

def checkWidthFB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) (b : ℕ) : Bool :=
  if 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16 then
    paidFB book k r j t {tile with lo := b,hi := b} ||
      LowJoinPointCheck.routeL k r ⟨b,j,t⟩ (orderB k b j) (orderB_eq k ⟨b,j,t⟩)
  else true

theorem checkWidthFB_eq : checkWidthFB LowJoinCompanion.book = checkWidth := by
  funext k r j t tile b
  simp only [checkWidthFB, checkWidth, paidFB_eq, LowJoinPointCheck.routeL_eq]

def scanWidthsFB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (List.range (tile.hi+1-tile.lo)).all (fun i => checkWidthFB book k r j t tile (tile.lo+i))

def checkRangeFB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) : ℕ → Tile → Bool
  | 0,tile => paidFB book k r j t tile || scanWidthsFB book k r j t tile
  | fuel+1,tile => paidFB book k r j t tile ||
      if tile.lo < tile.hi then
        let mid := (tile.lo+tile.hi)/2
        checkRangeFB book k r j t fuel {tile with hi := mid} &&
          checkRangeFB book k r j t fuel {tile with lo := mid+1}
      else checkWidthFB book k r j t tile tile.lo

theorem checkRangeFB_eq (k : Band) (r : Shape) (j t : ℕ) (fuel : ℕ) (tile : Tile) :
    checkRangeFB LowJoinCompanion.book k r j t fuel tile = checkRange k r j t fuel tile := by
  induction fuel generalizing tile with
  | zero => simp only [checkRangeFB, checkRange, scanWidthsFB, scanWidths, paidFB_eq, checkWidthFB_eq]
  | succ fuel ih => simp only [checkRangeFB, checkRange, paidFB_eq, ih, checkWidthFB_eq]

/-- The clip `min tile.hi (143-r.b)` is skipped when it is not needed, so that the `r`-independent
parts of the check see the very same tile term for every retained shape (kernel cache hits). -/
def checkTileFB (book : Band → Shape → Option ℕ) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  if r.b+tile.lo>143 then true
  else if tile.hi ≤ 143-r.b then checkRangeFB book k r j t 8 tile
  else checkRangeFB book k r j t 8 {tile with hi := 143-r.b}

theorem checkTileFB_eq (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) :
    checkTileFB LowJoinCompanion.book k r j t tile = checkTile k r j t tile := by
  unfold checkTileFB checkTile
  by_cases h0 : r.b+tile.lo>143
  · simp only [h0, if_true]
  · simp only [h0, if_false]
    by_cases h : tile.hi ≤ 143-r.b
    · rw [if_pos h, Nat.min_eq_left h, checkRangeFB_eq]
    · rw [if_neg h, Nat.min_eq_right (by omega), checkRangeFB_eq]

theorem checkTileFB_eq' : checkTileFB LowJoinCompanion.book = checkTile := by
  funext k r j t tile; exact checkTileFB_eq k r j t tile

def RawRow.OKFB (book : Band → Shape → Option ℕ) (k : Band) (row : RawRow) : Bool :=
  covers (LowJoinTileTable.endWidth k) (beginWidth row.j row.t) row.tiles &&
    (List.range (Height2307Bands.endWidth k+1-(start k).b)).all fun i =>
      row.tiles.all (checkTileFB book k ⟨(start k).b+i,(start k).j,(start k).t⟩ row.j row.t)

theorem RawRow.OKFB_eq (k : Band) : RawRow.OKFB LowJoinCompanion.book k = RawRow.OK k := by
  funext row
  simp only [RawRow.OKFB, RawRow.OK, checkTileFB_eq']

/-- Fast checker for the standard book. -/
def RawRow.OKF (k : Band) (row : RawRow) : Bool := RawRow.OKFB LowJoinCompanion.book k row

theorem RawRow.all_ok_of_fast {k : Band} {rows : List RawRow} (h : rows.all (RawRow.OKF k) = true) :
    rows.all (RawRow.OK k) = true := by
  have e : RawRow.OKF k = RawRow.OK k := RawRow.OKFB_eq k
  rw [e] at h; exact h

/-- Fast checker with a book supplied in exact form (equal to the standard book). -/
theorem RawRow.all_ok_of_fastB {book : Band → Shape → Option ℕ} (eq : book = LowJoinCompanion.book)
    {k : Band} {rows : List RawRow} (h : rows.all (RawRow.OKFB book k) = true) :
    rows.all (RawRow.OK k) = true := by
  subst book
  rw [RawRow.OKFB_eq] at h; exact h

end

end LowJoinTileTable

end Merged_CP_LowJoinTileTable
