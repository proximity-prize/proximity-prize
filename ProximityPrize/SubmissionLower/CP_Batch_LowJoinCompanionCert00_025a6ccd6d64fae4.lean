import ProximityPrize.SubmissionLower.CP_LowJoinTileTable
set_option Elab.async false

-- merge9 module CP_Batch_LowJoinCompanionEnvelope_a80883ebe545f1c1
section Merged_CP_Batch_LowJoinCompanionEnvelope_a80883ebe545f1c1

/- Transported from Checkpoint.LowJoinCompanionEnvelope. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

namespace LowJoinCompanionEnvelope
open K1_13 (Shape InBox ceilDiv)
open Height2307Bands (Band)
open Height2307Companion (Rule legal)
open LowJoinFastFees (physicalPriceOldN)
open LowJoinTileTable (covers pick)
open LowJoinTile (Tile Method lookup_mono checkOrder)

private theorem one_le_lookup (b j : ℕ) (ps : List Height2307Orders.Threshold) :
    1 ≤ Height2307Orders.lookup b j ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact ih.trans (le_max_right _ _)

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

private theorem checked_order (k : Band) (i b j m : ℕ)
    (h : checkOrder k i b j m = true) : m ≤ Height2307Orders.lookup b j (Height2307Orders.thresholds k) := by
  unfold checkOrder at h
  rcases Bool.or_eq_true_iff.mp h with h₁ | h₂
  · exact (of_decide_eq_true h₁).trans (one_le_lookup b j _)
  · change (match (Height2307PointOrder.buckets k.val)[i]? with
      | some ps => ps.any (fun p => decide (m≤p.m ∧ p.b≤b ∧ p.j≤j))
      | none => false) = true at h₂
    split at h₂
    next ps he =>
      obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp h₂
      obtain ⟨hm,hb,hj⟩ : m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j := of_decide_eq_true hq
      exact bound_of_mem hm hb hj _ (Height2307PointOrder.mem_of_bucket he hp)
    next => simp at h₂

private theorem ceil_antitone (a lo hi : ℕ) (hp : 0<lo) (hm : lo≤hi) :
    ceilDiv a hi ≤ ceilDiv a lo := by
  have hhi : 0<hi := hp.trans_le hm
  let q := ceilDiv a lo
  have bound : a ≤ (q*lo) := by
    have eq := Nat.div_add_mod (a+lo-1) lo
    have rem := Nat.mod_lt (a+lo-1) hp
    dsimp [q,ceilDiv]
    rw [Nat.mul_comm]
    omega
  have upper : a ≤ q*hi := bound.trans (Nat.mul_le_mul_left q hm)
  change (a+hi-1)/hi≤q
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hhi).mpr
  simp only [Nat.succ_mul]
  omega

private theorem fee_antitone (x : Shape) (lo hi : ℕ) (hp : 0<lo) (hm : lo≤hi) :
    physicalPriceOldN x hi ≤ physicalPriceOldN x lo := by
  unfold physicalPriceOldN
  exact Nat.add_le_add_right (Nat.add_le_add_right (ceil_antitone _ lo hi hp hm) _) _

def ruleBand (r : Rule) : Band := ⟨r.band%42,Nat.mod_lt _ (by decide)⟩

def rateAt (r : Rule) (x : Shape) : ℕ :=
  let width := if r.byDegree then x.b else 1
  (physicalPriceOldN x (LowJoinCompanion.order (ruleBand r) x)+width-1)/width

private def inner (r : Rule) (b j acc t : ℕ) : ℕ :=
  if legal ⟨b,j,t⟩ then max acc (rateAt r ⟨b,j,t⟩) else acc
private def middle (r : Rule) (b acc j : ℕ) : ℕ :=
  (List.range (r.cap.t+1)).foldl (inner r b j) acc
private def outer (r : Rule) (acc b : ℕ) : ℕ :=
  (List.range (r.cap.j+1)).foldl (middle r b) acc

private theorem fold_upper {α : Type} {f : ℕ → α → ℕ} {v acc : ℕ} (xs : List α)
    (init : acc≤v) (step : ∀ u≤v, ∀ x∈xs, f u x≤v) : xs.foldl f acc≤v := by
  induction xs generalizing acc with
  | nil => exact init
  | cons x xs ih =>
    exact ih (step acc init x List.mem_cons_self)
      (fun u h y hy => step u h y (List.mem_cons_of_mem _ hy))

theorem upper_of_all (r : Rule) (v : ℕ)
    (h : ∀ x, legal x → InBox x r.cap → rateAt r x ≤ v) :
    LowJoinCompanion.rateFold r ≤ v := by
  change (List.range (r.cap.b+1)).foldl (outer r) 0≤v
  apply fold_upper _ (Nat.zero_le _)
  intro u hu b hb
  apply fold_upper _ hu
  intro y hy j hj
  apply fold_upper _ hy
  intro z hz t ht
  unfold inner
  split
  · exact max_le hz (h _ ‹_› ⟨by simpa using hb,by simpa using hj,by simpa using ht⟩)
  · exact hz

private theorem fold_increase {α : Type} (xs : List α) (f : ℕ → α → ℕ)
    (step : ∀ u x, u≤f u x) (acc : ℕ) : acc≤xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons a xs ih => exact (step acc a).trans (ih _)

private theorem fold_visit {α : Type} (xs : List α) (f : ℕ → α → ℕ)
    (step : ∀ u x, u≤f u x) {a : α} (mem : a∈xs) {v : ℕ}
    (pay : ∀ u, v≤f u a) (acc : ℕ) : v≤xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (pay acc).trans (fold_increase xs f step _)
    · exact ih rest _

theorem lower_of_one (r : Rule) (x : Shape) (hx : legal x) (box : InBox x r.cap) :
    rateAt r x≤LowJoinCompanion.rateFold r := by
  obtain ⟨b,j,t⟩ := x
  change _ ≤ (List.range (r.cap.b+1)).foldl (outer r) 0
  have i (b j a t : ℕ) : a ≤ inner r b j a t := by
    unfold inner
    split
    · exact le_max_left _ _
    · exact le_rfl
  have m (b a j : ℕ) : a≤middle r b a j := fold_increase _ _ (i b j) _
  have o (a b : ℕ) : a≤outer r a b := fold_increase _ _ (m b) _
  exact fold_visit _ (outer r) o (List.mem_range.mpr (Nat.lt_succ_of_le box.1))
    (fun a => fold_visit _ (middle r b) (m b) (List.mem_range.mpr (Nat.lt_succ_of_le box.2.1))
      (fun d => fold_visit _ (inner r b j) (i b j) (List.mem_range.mpr (Nat.lt_succ_of_le box.2.2))
        (fun e => by unfold inner; rw [if_pos hx]; exact le_max_right _ _) d) a) 0

/-- A lower certified order at the left endpoint pays for all narrower
ordinary charges in the interval. For the single per-width rule use singletons. -/
def tileCheck (r : Rule) (v j t : ℕ) (a : Tile) : Bool :=
  decide (0<a.m ∧ (r.byDegree → a.lo=a.hi)) &&
    checkOrder (ruleBand r) a.bucket a.lo j a.m &&
    let width := if r.byDegree then a.hi else 1
    decide ((physicalPriceOldN ⟨a.hi,j,t⟩ a.m+width-1)/width ≤ v)

private theorem tile_sound {r : Rule} {v j t b : ℕ} {a : Tile} (h : tileCheck r v j t a = true)
    (hj : 3*t≤j) (lo : a.lo≤b) (hi : b≤a.hi) :
    rateAt r ⟨b,j,t⟩≤v := by
  obtain ⟨left, paid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ok, orderOK⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨pos, single⟩ : 0<a.m ∧ (r.byDegree → a.lo=a.hi) := of_decide_eq_true ok
  have order : a.m≤LowJoinCompanion.order (ruleBand r) ⟨b,j,t⟩ :=
    (checked_order _ _ _ _ _ orderOK).trans (lookup_mono lo (Height2307Orders.thresholds (ruleBand r)))
  let x : Shape := ⟨b,j,t⟩
  let y : Shape := ⟨a.hi,j,t⟩
  have geometry : physicalPriceOldN x a.m≤physicalPriceOldN y a.m := calc
    _ = LowJoinOrdinaryPrices.physicalPriceOld x a.m := LowJoinFastFees.old_eq x a.m
    _ ≤ LowJoinOrdinaryPrices.physicalPriceOld y a.m :=
      LowJoinOrdinaryMono.physical_mono (x:=x) (y:=y) ⟨hi,le_rfl,le_rfl⟩ hj hj a.m
    _ = _ := (LowJoinFastFees.old_eq y a.m).symm
  have price : physicalPriceOldN x (LowJoinCompanion.order (ruleBand r) x)≤physicalPriceOldN y a.m :=
    (fee_antitone x a.m (LowJoinCompanion.order (ruleBand r) x) pos order).trans geometry
  let width := if r.byDegree then a.hi else 1
  have invoice : (physicalPriceOldN y a.m+width-1)/width≤v := of_decide_eq_true paid
  have norm : (if r.byDegree then x.b else 1)=width := by
    dsimp only [width,x]
    split
    · have eq := single ‹_›
      omega
    · rfl
  change (physicalPriceOldN x (LowJoinCompanion.order (ruleBand r) x) +
    (if r.byDegree then x.b else 1)-1) / (if r.byDegree then x.b else 1) ≤ v
  rw [norm]
  exact (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right price width) 1)).trans invoice

def beginWidth (j t : ℕ) : ℕ := max t ((j-t+1)/2)

structure Row where
  j : ℕ
  t : ℕ
  packed : List ℕ

def rowCheck (r : Rule) (v : ℕ) (row : Row) : Bool :=
  let tiles := row.packed.map LowJoinTileTable.unpack
  covers r.cap.b (beginWidth row.j row.t) tiles && tiles.all (tileCheck r v row.j row.t)

def keys (r : Rule) : List (ℕ × ℕ) :=
  (List.range r.cap.t).flatMap fun i =>
    let t := i+1
    (List.range (r.cap.j+1-3*t)).map fun j => (j+3*t,t)

theorem upper_of_rows {r : Rule} {v : ℕ} (rows : List Row)
    (keyChecked : rows.map (fun row => (row.j,row.t)) = keys r)
    (pay : rows.all (rowCheck r v) = true) : LowJoinCompanion.rateFold r≤v := by
  apply upper_of_all
  intro x legal box
  obtain ⟨b,j,t⟩ := x
  change 1≤t ∧ 3*t≤j ∧ t≤b ∧ j≤2*b+t at legal
  change b≤r.cap.b ∧ j≤r.cap.j ∧ t≤r.cap.t at box
  have mem : (j,t) ∈ keys r := by
    apply List.mem_flatMap.mpr
    have lt : t-1<r.cap.t := by have := legal.1; have := box.2.2; omega
    refine ⟨t-1,List.mem_range.mpr lt,?_⟩
    have eq : t-1+1=t := by have := legal.1; omega
    simp only [eq]
    apply List.mem_map.mpr
    have idx : j-3*t<r.cap.j+1-3*t := by have := box.2.1; have := legal.2.1; omega
    exact ⟨j-3*t,List.mem_range.mpr idx,congrArg (fun z => (z,t)) (Nat.sub_add_cancel legal.2.1)⟩
  rw [←keyChecked] at mem
  obtain ⟨row,inside,eq⟩ := List.mem_map.mp mem
  have index : row.j=j := congrArg Prod.fst eq
  have top : row.t=t := congrArg Prod.snd eq
  have checked := List.all_eq_true.mp pay row inside
  have lower : beginWidth row.j row.t≤b := by
    rw [beginWidth,index,top]
    have := legal.2.2.1
    have := legal.2.2.2
    exact max_le (by assumption) (by omega)
  obtain ⟨tile,mem,lo,hi⟩ := pick (Bool.and_eq_true_iff.mp checked).1 lower box.1
  have bill := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 tile mem
  rw [index,top] at bill
  exact tile_sound bill legal.2.1 lo hi

end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionEval. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

namespace LowJoinCompanionEval
open K1_13 (Shape)
open Height2307Bands (Band start)
open Height2307Allocation (residual)
open LowJoinTile (Tile fee checkOrder geom weightedRoom)
open LowJoinTileTable (RawRow covers beginWidth endWidth)

abbrev Book := Band → Shape → Option ℕ

private def debtRoom (book : Book) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  tile.lo == tile.hi && match book k (residual k ⟨tile.hi,j,t⟩) with
    | none => false
    | some d => decide (fee k j t tile+d+LowJoinCachedReserve.get k r.b+
        LowJoinLeading.lowerCap (r.t+t) ≤ LowJoinAllocation.budget)

private def paid (book : Book) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (decide (0 < tile.m) && checkOrder k tile.bucket tile.lo j tile.m) &&
    (decide (geom k j t tile) && (decide (weightedRoom k r j t tile) || debtRoom book k r j t tile))

private def checkWidth (book : Book) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) (b : ℕ) : Bool :=
  if 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16 then
    paid book k r j t {tile with lo := b,hi := b} ||
      (LowJoinPointCheck.route k r ⟨b,j,t⟩).isSome
  else true

private def scanWidths (book : Book) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  (List.range (tile.hi+1-tile.lo)).all (fun i => checkWidth book k r j t tile (tile.lo+i))

private def checkRange (book : Book) (k : Band) (r : Shape) (j t : ℕ) : ℕ → Tile → Bool
  | 0,tile => paid book k r j t tile || scanWidths book k r j t tile
  | fuel+1,tile => paid book k r j t tile ||
      if tile.lo < tile.hi then
        let mid := (tile.lo+tile.hi)/2
        checkRange book k r j t fuel {tile with hi := mid} &&
          checkRange book k r j t fuel {tile with lo := mid+1}
      else checkWidth book k r j t tile tile.lo

private def checkTile (book : Book) (k : Band) (r : Shape) (j t : ℕ) (tile : Tile) : Bool :=
  if r.b+tile.lo>143 then true else checkRange book k r j t 8 {tile with hi := min tile.hi (143-r.b)}

def checkRow (book : Book) (k : Band) (row : RawRow) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles &&
    (List.range (Height2307Bands.endWidth k+1-(start k).b)).all fun i =>
      row.tiles.all (checkTile book k ⟨(start k).b+i,(start k).j,(start k).t⟩ row.j row.t)

theorem rows_ok {book : Book} (eq : book = LowJoinCompanion.book)
    (k : Band) (rows : List RawRow) (h : rows.all (checkRow book k) = true) :
    rows.all (RawRow.OK k) = true := by
  subst book
  exact h

end LowJoinCompanionEval

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData15Part00. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData15Part00
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨1,3,[752129]⟩,
   ⟨1,4,[68712962]⟩,
   ⟨1,5,[85883394]⟩,
   ⟨1,6,[103119363]⟩,
   ⟨1,7,[120158723]⟩,
   ⟨1,8,[137198084]⟩,
   ⟨1,9,[154171908]⟩,
   ⟨1,10,[171145733]⟩,
   ⟨1,11,[188054021]⟩,
   ⟨1,12,[204962310]⟩,
   ⟨1,13,[154696198]⟩,
   ⟨1,14,[221936135]⟩,
   ⟨1,15,[222001671]⟩,
   ⟨1,16,[188512776]⟩,
   ⟨1,17,[188578312]⟩,
   ⟨1,18,[222198281]⟩,
   ⟨1,19,[255818249]⟩,
   ⟨1,20,[306215434]⟩,
   ⟨1,21,[155220490]⟩,
   ⟨1,22,[255949323]⟩,
   ⟨1,23,[373455371]⟩,
   ⟨1,24,[222460428]⟩,
   ⟨1,25,[407075340]⟩,
   ⟨1,26,[256080397]⟩,
   ⟨1,27,[54753805]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨1,28,[323254798]⟩,
   ⟨1,29,[155482638]⟩,
   ⟨1,30,[440760847]⟩,
   ⟨1,31,[289765903]⟩,
   ⟨1,32,[121993744]⟩,
   ⟨1,33,[524712464]⟩,
   ⟨1,34,[373717521]⟩,
   ⟨1,35,[189168145]⟩,
   ⟨1,36,[71727634]⟩,
   ⟨1,37,[558332434]⟩,
   ⟨1,38,[390560275]⟩,
   ⟨1,39,[222788115]⟩,
   ⟨1,40,[71793172]⟩,
   ⟨1,41,[71793172]⟩,
   ⟨1,42,[591952405]⟩,
   ⟨1,43,[407403029]⟩,
   ⟨1,44,[273185302]⟩,
   ⟨1,45,[71858710]⟩,
   ⟨1,46,[71858711]⟩,
   ⟨1,47,[71858711]⟩,
   ⟨1,48,[675904024]⟩,
   ⟨1,49,[524909080]⟩,
   ⟨1,50,[357136921]⟩,
   ⟨1,51,[189364761]⟩,
   ⟨1,52,[71924250]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨1,53,[71924250]⟩,
   ⟨1,54,[71924251]⟩,
   ⟨1,55,[71924251]⟩,
   ⟨1,56,[759855644]⟩,
   ⟨1,57,[642415132]⟩,
   ⟨2,6,[86276610]⟩,
   ⟨2,7,[120158723]⟩,
   ⟨2,8,[86800899]⟩,
   ⟨2,9,[154171908]⟩,
   ⟨2,10,[120748548]⟩,
   ⟨2,11,[188054021]⟩,
   ⟨2,12,[121010693]⟩,
   ⟨2,13,[154696198]⟩,
   ⟨2,14,[221936134]⟩,
   ⟨2,15,[222001671]⟩,
   ⟨2,16,[188512775]⟩,
   ⟨2,17,[188578312]⟩,
   ⟨2,18,[222198280]⟩,
   ⟨2,19,[255818249]⟩,
   ⟨2,20,[306215433]⟩,
   ⟨2,21,[155220490]⟩,
   ⟨2,22,[255949322]⟩,
   ⟨2,23,[373455371]⟩,
   ⟨2,24,[222460427]⟩,
   ⟨2,25,[407075340]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨2,26,[256080396]⟩,
   ⟨2,27,[54753805]⟩,
   ⟨2,28,[323254797]⟩,
   ⟨2,29,[155482638]⟩,
   ⟨2,30,[440760846]⟩,
   ⟨2,31,[289765903]⟩,
   ⟨2,32,[121993743]⟩,
   ⟨2,33,[524712464]⟩,
   ⟨2,34,[373717520]⟩,
   ⟨2,35,[189168145]⟩,
   ⟨2,36,[71727633]⟩,
   ⟨2,37,[558332434]⟩,
   ⟨2,38,[390560274]⟩,
   ⟨2,39,[222788115]⟩,
   ⟨2,40,[71793171]⟩,
   ⟨2,41,[71793172]⟩,
   ⟨2,42,[591952404]⟩,
   ⟨2,43,[407403029]⟩,
   ⟨2,44,[273185301]⟩,
   ⟨2,45,[71858710]⟩,
   ⟨2,46,[71858710]⟩,
   ⟨2,47,[71858711]⟩,
   ⟨2,48,[675904023]⟩,
   ⟨2,49,[524909080]⟩,
   ⟨2,50,[357136920]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨2,51,[189364761]⟩,
   ⟨2,52,[71924249]⟩,
   ⟨2,53,[71924250]⟩,
   ⟨2,54,[71924250]⟩,
   ⟨2,55,[71924251]⟩,
   ⟨2,56,[759855643]⟩,
   ⟨2,57,[642415132]⟩,
   ⟨3,9,[86997507]⟩,
   ⟨3,10,[120748548]⟩,
   ⟨3,11,[120879620]⟩,
   ⟨3,12,[121010693]⟩,
   ⟨3,13,[154696197]⟩,
   ⟨3,14,[221936134]⟩,
   ⟨3,15,[222001670]⟩,
   ⟨3,16,[188512775]⟩,
   ⟨3,17,[188578311]⟩,
   ⟨3,18,[222198280]⟩,
   ⟨3,19,[255818248]⟩,
   ⟨3,20,[306215433]⟩,
   ⟨3,21,[155220489]⟩,
   ⟨3,22,[255949322]⟩,
   ⟨3,23,[104954378]⟩,
   ⟨3,24,[222460427]⟩,
   ⟨3,25,[54688267]⟩,
   ⟨3,26,[256080396]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw5 : List RawRow :=
  [⟨3,27,[54753804]⟩,
   ⟨3,28,[323254797]⟩,
   ⟨3,29,[155482637]⟩,
   ⟨3,30,[440760846]⟩,
   ⟨3,31,[289765902]⟩,
   ⟨3,32,[121993743]⟩,
   ⟨3,33,[54884879]⟩,
   ⟨3,34,[373717520]⟩,
   ⟨3,35,[189168144]⟩,
   ⟨3,36,[71727633]⟩,
   ⟨3,37,[558332433]⟩,
   ⟨3,38,[390560274]⟩,
   ⟨3,39,[222788114]⟩,
   ⟨3,40,[71793171]⟩,
   ⟨3,41,[71793171]⟩,
   ⟨3,42,[591952404]⟩,
   ⟨3,43,[407403028]⟩,
   ⟨3,44,[273185301]⟩,
   ⟨3,45,[71858709]⟩,
   ⟨3,46,[71858710]⟩,
   ⟨3,47,[71858710]⟩,
   ⟨3,48,[675904023]⟩,
   ⟨3,49,[524909079]⟩,
   ⟨3,50,[357136920]⟩,
   ⟨3,51,[189364760]⟩]

theorem raw5_ok : raw5.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw6 : List RawRow :=
  [⟨3,52,[71924249]⟩,
   ⟨3,53,[71924249]⟩,
   ⟨3,54,[71924250]⟩,
   ⟨3,55,[71924250]⟩,
   ⟨3,56,[759855643]⟩,
   ⟨3,57,[642415131]⟩,
   ⟨4,12,[121010692]⟩,
   ⟨4,13,[154696197]⟩,
   ⟨4,14,[121207301]⟩,
   ⟨4,15,[222001670]⟩,
   ⟨4,16,[188512774]⟩,
   ⟨4,17,[188578311]⟩,
   ⟨4,18,[222198279]⟩,
   ⟨4,19,[255818248]⟩,
   ⟨4,20,[104823304]⟩,
   ⟨4,21,[155220489]⟩,
   ⟨4,22,[255949321]⟩,
   ⟨4,23,[104954378]⟩,
   ⟨4,24,[222460426]⟩,
   ⟨4,25,[54688267]⟩,
   ⟨4,26,[256080395]⟩,
   ⟨4,27,[54753804]⟩,
   ⟨4,28,[323254796]⟩,
   ⟨4,29,[155482637]⟩,
   ⟨4,30,[440760845]⟩]

theorem raw6_ok : raw6.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw7 : List RawRow :=
  [⟨4,31,[289765902]⟩,
   ⟨4,32,[121993742]⟩,
   ⟨4,33,[54884879]⟩,
   ⟨4,34,[373717519]⟩,
   ⟨4,35,[189168144]⟩,
   ⟨4,36,[71727632]⟩,
   ⟨4,37,[558332433]⟩,
   ⟨4,38,[390560273]⟩,
   ⟨4,39,[222788114]⟩,
   ⟨4,40,[71793170]⟩,
   ⟨4,41,[71793171]⟩,
   ⟨4,42,[591952403]⟩,
   ⟨4,43,[407403028]⟩,
   ⟨4,44,[273185300]⟩,
   ⟨4,45,[71858709]⟩,
   ⟨4,46,[71858709]⟩,
   ⟨4,47,[71858710]⟩,
   ⟨4,48,[675904022]⟩,
   ⟨4,49,[524909079]⟩,
   ⟨4,50,[357136919]⟩,
   ⟨4,51,[189364760]⟩,
   ⟨4,52,[71924248]⟩,
   ⟨4,53,[71924249]⟩,
   ⟨4,54,[71924249]⟩,
   ⟨4,55,[71924250]⟩]

theorem raw7_ok : raw7.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw8 : List RawRow :=
  [⟨4,56,[759855642]⟩,
   ⟨4,57,[642415131]⟩,
   ⟨5,15,[87718405]⟩,
   ⟨5,16,[188512774]⟩,
   ⟨5,17,[188578310]⟩,
   ⟨5,18,[222198279]⟩,
   ⟨5,19,[255818247]⟩,
   ⟨5,20,[104823304]⟩,
   ⟨5,21,[155220488]⟩,
   ⟨5,22,[255949321]⟩,
   ⟨5,23,[104954377]⟩,
   ⟨5,24,[222460426]⟩,
   ⟨5,25,[54688266]⟩,
   ⟨5,26,[256080395]⟩,
   ⟨5,27,[54753803]⟩,
   ⟨5,28,[323254796]⟩,
   ⟨5,29,[155482636]⟩,
   ⟨5,30,[440760845]⟩,
   ⟨5,31,[289765901]⟩,
   ⟨5,32,[121993742]⟩,
   ⟨5,33,[54884878]⟩,
   ⟨5,34,[373717519]⟩,
   ⟨5,35,[189168143]⟩,
   ⟨5,36,[71727632]⟩,
   ⟨5,37,[71727632]⟩]

theorem raw8_ok : raw8.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw9 : List RawRow :=
  [⟨5,38,[390560273]⟩,
   ⟨5,39,[222788113]⟩,
   ⟨5,40,[71793170]⟩,
   ⟨5,41,[71793170]⟩,
   ⟨5,42,[591952403]⟩,
   ⟨5,43,[407403027]⟩,
   ⟨5,44,[273185300]⟩,
   ⟨5,45,[71858708]⟩,
   ⟨5,46,[71858709]⟩,
   ⟨5,47,[71858709]⟩,
   ⟨5,48,[675904022]⟩,
   ⟨5,49,[524909078]⟩,
   ⟨5,50,[357136919]⟩,
   ⟨5,51,[189364759]⟩,
   ⟨5,52,[71924248]⟩,
   ⟨5,53,[71924248]⟩,
   ⟨5,54,[71924249]⟩,
   ⟨5,55,[71924249]⟩,
   ⟨5,56,[759855642]⟩,
   ⟨5,57,[642415130]⟩,
   ⟨6,18,[222198278]⟩,
   ⟨6,19,[255818247]⟩,
   ⟨6,20,[104823303]⟩,
   ⟨6,21,[155220488]⟩,
   ⟨6,22,[255949320]⟩]

theorem raw9_ok : raw9.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw10 : List RawRow :=
  [⟨6,23,[104954377]⟩,
   ⟨6,24,[222460425]⟩,
   ⟨6,25,[54688266]⟩,
   ⟨6,26,[256080394]⟩,
   ⟨6,27,[54753803]⟩,
   ⟨6,28,[323254795]⟩,
   ⟨6,29,[155482636]⟩,
   ⟨6,30,[54819340]⟩,
   ⟨6,31,[289765901]⟩,
   ⟨6,32,[121993741]⟩,
   ⟨6,33,[54884878]⟩,
   ⟨6,34,[373717518]⟩,
   ⟨6,35,[189168143]⟩,
   ⟨6,36,[71727631]⟩,
   ⟨6,37,[71727632]⟩,
   ⟨6,38,[390560272]⟩,
   ⟨6,39,[222788113]⟩,
   ⟨6,40,[71793169]⟩,
   ⟨6,41,[71793170]⟩,
   ⟨6,42,[591952402]⟩,
   ⟨6,43,[407403027]⟩,
   ⟨6,44,[273185299]⟩,
   ⟨6,45,[71858708]⟩,
   ⟨6,46,[71858708]⟩,
   ⟨6,47,[71858709]⟩]

theorem raw10_ok : raw10.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw11 : List RawRow :=
  [⟨6,48,[675904021]⟩,
   ⟨6,49,[524909078]⟩,
   ⟨6,50,[357136918]⟩,
   ⟨6,51,[189364759]⟩,
   ⟨6,52,[71924247]⟩,
   ⟨6,53,[71924248]⟩,
   ⟨6,54,[71924248]⟩,
   ⟨6,55,[71924249]⟩,
   ⟨6,56,[759855641]⟩,
   ⟨6,57,[642415130]⟩,
   ⟨7,21,[155220487]⟩,
   ⟨7,22,[255949320]⟩,
   ⟨7,23,[104954376]⟩,
   ⟨7,24,[222460425]⟩,
   ⟨7,25,[54688265]⟩,
   ⟨7,26,[256080394]⟩,
   ⟨7,27,[54753802]⟩,
   ⟨7,28,[323254795]⟩,
   ⟨7,29,[155482635]⟩,
   ⟨7,30,[54819340]⟩,
   ⟨7,31,[289765900]⟩,
   ⟨7,32,[121993741]⟩,
   ⟨7,33,[54884877]⟩,
   ⟨7,34,[373717518]⟩,
   ⟨7,35,[189168142]⟩]

theorem raw11_ok : raw11.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw12 : List RawRow :=
  [⟨7,36,[71727631]⟩,
   ⟨7,37,[71727631]⟩,
   ⟨7,38,[390560272]⟩,
   ⟨7,39,[222788112]⟩,
   ⟨7,40,[71793169]⟩,
   ⟨7,41,[71793169]⟩,
   ⟨7,42,[591952402]⟩,
   ⟨7,43,[407403026]⟩,
   ⟨7,44,[273185299]⟩,
   ⟨7,45,[71858707]⟩,
   ⟨7,46,[71858708]⟩,
   ⟨7,47,[71858708]⟩,
   ⟨7,48,[675904021]⟩,
   ⟨7,49,[524909077]⟩,
   ⟨7,50,[357136918]⟩,
   ⟨7,51,[189364758]⟩,
   ⟨7,52,[71924247]⟩,
   ⟨7,53,[71924247]⟩,
   ⟨7,54,[71924248]⟩,
   ⟨7,55,[71924248]⟩,
   ⟨7,56,[759855641]⟩,
   ⟨7,57,[642415129]⟩,
   ⟨8,24,[222460424]⟩,
   ⟨8,25,[54688265]⟩,
   ⟨8,26,[256080393]⟩]

theorem raw12_ok : raw12.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw13 : List RawRow :=
  [⟨8,27,[54753802]⟩,
   ⟨8,28,[323254794]⟩,
   ⟨8,29,[155482635]⟩,
   ⟨8,30,[54819339]⟩,
   ⟨8,31,[289765900]⟩,
   ⟨8,32,[121993740]⟩,
   ⟨8,33,[54884877]⟩,
   ⟨8,34,[373717517]⟩,
   ⟨8,35,[189168142]⟩,
   ⟨8,36,[71727630]⟩,
   ⟨8,37,[71727631]⟩,
   ⟨8,38,[390560271]⟩,
   ⟨8,39,[222788112]⟩,
   ⟨8,40,[71793168]⟩,
   ⟨8,41,[71793169]⟩,
   ⟨8,42,[71793169]⟩,
   ⟨8,43,[407403026]⟩,
   ⟨8,44,[273185298]⟩,
   ⟨8,45,[71858707]⟩,
   ⟨8,46,[71858707]⟩,
   ⟨8,47,[71858708]⟩,
   ⟨8,48,[71858708]⟩,
   ⟨8,49,[524909077]⟩,
   ⟨8,50,[357136917]⟩,
   ⟨8,51,[189364758]⟩]

theorem raw13_ok : raw13.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw14 : List RawRow :=
  [⟨8,52,[71924246]⟩,
   ⟨8,53,[71924247]⟩,
   ⟨8,54,[71924247]⟩,
   ⟨8,55,[71924248]⟩,
   ⟨8,56,[71924248]⟩,
   ⟨8,57,[642415129]⟩,
   ⟨9,27,[54753801]⟩,
   ⟨9,28,[323254794]⟩,
   ⟨9,29,[155482634]⟩,
   ⟨9,30,[54819339]⟩,
   ⟨9,31,[289765899]⟩,
   ⟨9,32,[121993740]⟩,
   ⟨9,33,[54884876]⟩,
   ⟨9,34,[373717517]⟩,
   ⟨9,35,[189168141]⟩,
   ⟨9,36,[71727630]⟩,
   ⟨9,37,[71727630]⟩,
   ⟨9,38,[390560271]⟩,
   ⟨9,39,[222788111]⟩,
   ⟨9,40,[71793168]⟩,
   ⟨9,41,[71793168]⟩,
   ⟨9,42,[71793169]⟩,
   ⟨9,43,[407403025]⟩,
   ⟨9,44,[273185298]⟩,
   ⟨9,45,[71858706]⟩]

theorem raw14_ok : raw14.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 15) := certified 15 raw0 raw0_ok ++ certified 15 raw1 raw1_ok ++ certified 15 raw2 raw2_ok ++ certified 15 raw3 raw3_ok ++ certified 15 raw4 raw4_ok ++ certified 15 raw5 raw5_ok ++ certified 15 raw6 raw6_ok ++ certified 15 raw7 raw7_ok ++ certified 15 raw8 raw8_ok ++ certified 15 raw9 raw9_ok ++ certified 15 raw10 raw10_ok ++ certified 15 raw11 raw11_ok ++ certified 15 raw12 raw12_ok ++ certified 15 raw13 raw13_ok ++ certified 15 raw14 raw14_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j)) ++ raw5.map (fun row => (row.t,row.j)) ++ raw6.map (fun row => (row.t,row.j)) ++ raw7.map (fun row => (row.t,row.j)) ++ raw8.map (fun row => (row.t,row.j)) ++ raw9.map (fun row => (row.t,row.j)) ++ raw10.map (fun row => (row.t,row.j)) ++ raw11.map (fun row => (row.t,row.j)) ++ raw12.map (fun row => (row.t,row.j)) ++ raw13.map (fun row => (row.t,row.j)) ++ raw14.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData15Part00

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData15Part01. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData15Part01
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨9,46,[71858707]⟩,
   ⟨9,47,[71858707]⟩,
   ⟨9,48,[71858708]⟩,
   ⟨9,49,[524909076]⟩,
   ⟨9,50,[357136917]⟩,
   ⟨9,51,[189364757]⟩,
   ⟨9,52,[71924246]⟩,
   ⟨9,53,[71924246]⟩,
   ⟨9,54,[71924247]⟩,
   ⟨9,55,[71924247]⟩,
   ⟨9,56,[71924248]⟩,
   ⟨9,57,[642415128]⟩,
   ⟨10,30,[54819338]⟩,
   ⟨10,31,[289765899]⟩,
   ⟨10,32,[121993739]⟩,
   ⟨10,33,[54884876]⟩,
   ⟨10,34,[373717516]⟩,
   ⟨10,35,[189168141]⟩,
   ⟨10,36,[71727629]⟩,
   ⟨10,37,[71727630]⟩,
   ⟨10,38,[390560270]⟩,
   ⟨10,39,[222788111]⟩,
   ⟨10,40,[71793167]⟩,
   ⟨10,41,[71793168]⟩,
   ⟨10,42,[71793168]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨10,43,[407403025]⟩,
   ⟨10,44,[273185297]⟩,
   ⟨10,45,[71858706]⟩,
   ⟨10,46,[71858706]⟩,
   ⟨10,47,[71858707]⟩,
   ⟨10,48,[71858707]⟩,
   ⟨10,49,[524909076]⟩,
   ⟨10,50,[357136916]⟩,
   ⟨10,51,[189364757]⟩,
   ⟨10,52,[71924245]⟩,
   ⟨10,53,[71924246]⟩,
   ⟨10,54,[71924246]⟩,
   ⟨10,55,[71924247]⟩,
   ⟨10,56,[71924247]⟩,
   ⟨10,57,[642415128]⟩,
   ⟨11,33,[54884875]⟩,
   ⟨11,34,[373717516]⟩,
   ⟨11,35,[189168140]⟩,
   ⟨11,36,[71727629]⟩,
   ⟨11,37,[71727629]⟩,
   ⟨11,38,[390560270]⟩,
   ⟨11,39,[222788110]⟩,
   ⟨11,40,[71793167]⟩,
   ⟨11,41,[71793167]⟩,
   ⟨11,42,[71793168]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨11,43,[407403024]⟩,
   ⟨11,44,[273185297]⟩,
   ⟨11,45,[71858705]⟩,
   ⟨11,46,[71858706]⟩,
   ⟨11,47,[71858706]⟩,
   ⟨11,48,[71858707]⟩,
   ⟨11,49,[524909075]⟩,
   ⟨11,50,[357136916]⟩,
   ⟨11,51,[189364756]⟩,
   ⟨11,52,[71924245]⟩,
   ⟨11,53,[71924245]⟩,
   ⟨11,54,[71924246]⟩,
   ⟨11,55,[71924246]⟩,
   ⟨11,56,[71924247]⟩,
   ⟨11,57,[642415127]⟩,
   ⟨12,36,[71727628]⟩,
   ⟨12,37,[71727629]⟩,
   ⟨12,38,[390560269]⟩,
   ⟨12,39,[222788110]⟩,
   ⟨12,40,[71793166]⟩,
   ⟨12,41,[71793167]⟩,
   ⟨12,42,[71793167]⟩,
   ⟨12,43,[407403024]⟩,
   ⟨12,44,[273185296]⟩,
   ⟨12,45,[71858705]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨12,46,[71858705]⟩,
   ⟨12,47,[71858706]⟩,
   ⟨12,48,[71858706]⟩,
   ⟨12,49,[524909075]⟩,
   ⟨12,50,[357136915]⟩,
   ⟨12,51,[189364756]⟩,
   ⟨12,52,[71924244]⟩,
   ⟨12,53,[71924245]⟩,
   ⟨12,54,[71924245]⟩,
   ⟨12,55,[71924246]⟩,
   ⟨12,56,[71923990,1514895994]⟩,
   ⟨12,57,[642414871,1481341562]⟩,
   ⟨13,39,[222788109]⟩,
   ⟨13,40,[71793166]⟩,
   ⟨13,41,[71793166]⟩,
   ⟨13,42,[71793167]⟩,
   ⟨13,43,[407403023]⟩,
   ⟨13,44,[273185296]⟩,
   ⟨13,45,[71858704]⟩,
   ⟨13,46,[71858705]⟩,
   ⟨13,47,[71858705]⟩,
   ⟨13,48,[71858706]⟩,
   ⟨13,49,[524909074]⟩,
   ⟨13,50,[357136915]⟩,
   ⟨13,51,[189364755]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨13,52,[71924244]⟩,
   ⟨13,53,[71924244]⟩,
   ⟨13,54,[71924245]⟩,
   ⟨13,55,[71924245]⟩,
   ⟨13,56,[71923990,1514895994]⟩,
   ⟨13,57,[642414614,1481341561]⟩,
   ⟨14,42,[71793166]⟩,
   ⟨14,43,[407403023]⟩,
   ⟨14,44,[273185295]⟩,
   ⟨14,45,[71858704]⟩,
   ⟨14,46,[71858704]⟩,
   ⟨14,47,[71858705]⟩,
   ⟨14,48,[71858705]⟩,
   ⟨14,49,[524909074]⟩,
   ⟨14,50,[357136914]⟩,
   ⟨14,51,[189364755]⟩,
   ⟨14,52,[71924243]⟩,
   ⟨14,53,[71924244]⟩,
   ⟨14,54,[71924244]⟩,
   ⟨14,55,[71924245]⟩,
   ⟨14,56,[71923989,1514895994]⟩,
   ⟨14,57,[642414614,1481341561]⟩,
   ⟨15,45,[71858703]⟩,
   ⟨15,46,[71858704]⟩,
   ⟨15,47,[71858704]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw5 : List RawRow :=
  [⟨15,48,[71858705]⟩,
   ⟨15,49,[524909073]⟩,
   ⟨15,50,[357136914]⟩,
   ⟨15,51,[189364754]⟩,
   ⟨15,52,[71924243]⟩,
   ⟨15,53,[71924243]⟩,
   ⟨15,54,[71924244]⟩,
   ⟨15,55,[71924244]⟩,
   ⟨15,56,[71923989,1514895994]⟩,
   ⟨15,57,[642414613,1481341561]⟩]

theorem raw5_ok : raw5.all (RawRow.OK 15) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 15) := certified 15 raw0 raw0_ok ++ certified 15 raw1 raw1_ok ++ certified 15 raw2 raw2_ok ++ certified 15 raw3 raw3_ok ++ certified 15 raw4 raw4_ok ++ certified 15 raw5 raw5_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j)) ++ raw5.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData15Part01

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData16Part00. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData16Part00
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨1,3,[98561]⟩,
   ⟨1,4,[68190466]⟩,
   ⟨1,5,[68714754]⟩,
   ⟨1,6,[85950723]⟩,
   ⟨1,7,[103055619]⟩,
   ⟨1,8,[103317764]⟩,
   ⟨1,9,[86737156]⟩,
   ⟨1,10,[103710981]⟩,
   ⟨1,11,[87064837]⟩,
   ⟨1,12,[87195910]⟩,
   ⟨1,13,[137658630]⟩,
   ⟨1,14,[221675783]⟩,
   ⟨1,15,[188186887]⟩,
   ⟨1,16,[154697992]⟩,
   ⟨1,17,[154763528]⟩,
   ⟨1,18,[188383497]⟩,
   ⟨1,19,[222003465]⟩,
   ⟨1,20,[272400650]⟩,
   ⟨1,21,[121405706]⟩,
   ⟨1,22,[222134539]⟩,
   ⟨1,23,[54362379]⟩,
   ⟨1,24,[188645644]⟩,
   ⟨1,25,[54427916]⟩,
   ⟨1,26,[222265613]⟩,
   ⟨1,27,[54493453]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨1,28,[306217230]⟩,
   ⟨1,29,[121667854]⟩,
   ⟨1,30,[54558991]⟩,
   ⟨1,31,[289505551]⟩,
   ⟨1,32,[88178960]⟩,
   ⟨1,33,[54624528]⟩,
   ⟨1,34,[373457169]⟩,
   ⟨1,35,[188907793]⟩,
   ⟨1,36,[54690066]⟩,
   ⟨1,37,[54690066]⟩,
   ⟨1,38,[440631571]⟩,
   ⟨1,39,[256082195]⟩,
   ⟨1,40,[71532820]⟩,
   ⟨1,41,[71532820]⟩,
   ⟨1,42,[71532821]⟩,
   ⟨1,43,[541360405]⟩,
   ⟨1,44,[356811030]⟩,
   ⟨1,45,[155484438]⟩,
   ⟨1,46,[71598359]⟩,
   ⟨1,47,[71598359]⟩,
   ⟨1,48,[71598360]⟩,
   ⟨1,49,[71598360]⟩,
   ⟨1,50,[574980377]⟩,
   ⟨1,51,[407208217]⟩,
   ⟨1,52,[189104410]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨1,53,[71663898]⟩,
   ⟨1,54,[71663899]⟩,
   ⟨1,55,[71663899]⟩,
   ⟨1,56,[71663900]⟩,
   ⟨2,6,[85950722]⟩,
   ⟨2,7,[103055619]⟩,
   ⟨2,8,[103317763]⟩,
   ⟨2,9,[86737156]⟩,
   ⟨2,10,[103710980]⟩,
   ⟨2,11,[87064837]⟩,
   ⟨2,12,[87195909]⟩,
   ⟨2,13,[137658630]⟩,
   ⟨2,14,[87392518]⟩,
   ⟨2,15,[188186887]⟩,
   ⟨2,16,[154697991]⟩,
   ⟨2,17,[154763528]⟩,
   ⟨2,18,[188383496]⟩,
   ⟨2,19,[222003465]⟩,
   ⟨2,20,[37454089]⟩,
   ⟨2,21,[121405706]⟩,
   ⟨2,22,[222134538]⟩,
   ⟨2,23,[54362379]⟩,
   ⟨2,24,[188645643]⟩,
   ⟨2,25,[54427916]⟩,
   ⟨2,26,[222265612]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨2,27,[54493453]⟩,
   ⟨2,28,[306217229]⟩,
   ⟨2,29,[121667854]⟩,
   ⟨2,30,[54558990]⟩,
   ⟨2,31,[289505551]⟩,
   ⟨2,32,[88178959]⟩,
   ⟨2,33,[54624528]⟩,
   ⟨2,34,[373457168]⟩,
   ⟨2,35,[188907793]⟩,
   ⟨2,36,[54690065]⟩,
   ⟨2,37,[54690066]⟩,
   ⟨2,38,[440631570]⟩,
   ⟨2,39,[256082195]⟩,
   ⟨2,40,[71532819]⟩,
   ⟨2,41,[71532820]⟩,
   ⟨2,42,[71532820]⟩,
   ⟨2,43,[541360405]⟩,
   ⟨2,44,[356811029]⟩,
   ⟨2,45,[155484438]⟩,
   ⟨2,46,[71598358]⟩,
   ⟨2,47,[71598359]⟩,
   ⟨2,48,[71598359]⟩,
   ⟨2,49,[71598360]⟩,
   ⟨2,50,[574980376]⟩,
   ⟨2,51,[407208217]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨2,52,[189104409]⟩,
   ⟨2,53,[71663898]⟩,
   ⟨2,54,[71663898]⟩,
   ⟨2,55,[71663899]⟩,
   ⟨2,56,[71663899]⟩,
   ⟨3,9,[86737155]⟩,
   ⟨3,10,[103710980]⟩,
   ⟨3,11,[87064836]⟩,
   ⟨3,12,[87195909]⟩,
   ⟨3,13,[137658629]⟩,
   ⟨3,14,[87392518]⟩,
   ⟨3,15,[188186886]⟩,
   ⟨3,16,[154697991]⟩,
   ⟨3,17,[154763527]⟩,
   ⟨3,18,[188383496]⟩,
   ⟨3,19,[222003464]⟩,
   ⟨3,20,[37454089]⟩,
   ⟨3,21,[121405705]⟩,
   ⟨3,22,[222134538]⟩,
   ⟨3,23,[54362378]⟩,
   ⟨3,24,[188645643]⟩,
   ⟨3,25,[54427915]⟩,
   ⟨3,26,[222265612]⟩,
   ⟨3,27,[54493452]⟩,
   ⟨3,28,[306217229]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw5 : List RawRow :=
  [⟨3,29,[121667853]⟩,
   ⟨3,30,[54558990]⟩,
   ⟨3,31,[289505550]⟩,
   ⟨3,32,[88178959]⟩,
   ⟨3,33,[54624527]⟩,
   ⟨3,34,[373457168]⟩,
   ⟨3,35,[188907792]⟩,
   ⟨3,36,[54690065]⟩,
   ⟨3,37,[54690065]⟩,
   ⟨3,38,[440631570]⟩,
   ⟨3,39,[256082194]⟩,
   ⟨3,40,[71532819]⟩,
   ⟨3,41,[71532819]⟩,
   ⟨3,42,[71532820]⟩,
   ⟨3,43,[71532820]⟩,
   ⟨3,44,[356811029]⟩,
   ⟨3,45,[155484437]⟩,
   ⟨3,46,[71598358]⟩,
   ⟨3,47,[71598358]⟩,
   ⟨3,48,[71598359]⟩,
   ⟨3,49,[71598359]⟩,
   ⟨3,50,[574980376]⟩,
   ⟨3,51,[407208216]⟩,
   ⟨3,52,[189104409]⟩,
   ⟨3,53,[71663897]⟩]

theorem raw5_ok : raw5.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw6 : List RawRow :=
  [⟨3,54,[71663898]⟩,
   ⟨3,55,[71663898]⟩,
   ⟨3,56,[71663899]⟩,
   ⟨4,12,[87195908]⟩,
   ⟨4,13,[137658629]⟩,
   ⟨4,14,[87392517]⟩,
   ⟨4,15,[188186886]⟩,
   ⟨4,16,[154697990]⟩,
   ⟨4,17,[154763527]⟩,
   ⟨4,18,[188383495]⟩,
   ⟨4,19,[222003464]⟩,
   ⟨4,20,[37454088]⟩,
   ⟨4,21,[121405705]⟩,
   ⟨4,22,[222134537]⟩,
   ⟨4,23,[54362378]⟩,
   ⟨4,24,[188645642]⟩,
   ⟨4,25,[54427915]⟩,
   ⟨4,26,[222265611]⟩,
   ⟨4,27,[54493452]⟩,
   ⟨4,28,[306217228]⟩,
   ⟨4,29,[121667853]⟩,
   ⟨4,30,[54558989]⟩,
   ⟨4,31,[289505550]⟩,
   ⟨4,32,[88178958]⟩,
   ⟨4,33,[54624527]⟩]

theorem raw6_ok : raw6.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw7 : List RawRow :=
  [⟨4,34,[373457167]⟩,
   ⟨4,35,[188907792]⟩,
   ⟨4,36,[54690064]⟩,
   ⟨4,37,[54690065]⟩,
   ⟨4,38,[440631569]⟩,
   ⟨4,39,[256082194]⟩,
   ⟨4,40,[71532818]⟩,
   ⟨4,41,[71532819]⟩,
   ⟨4,42,[71532819]⟩,
   ⟨4,43,[71532820]⟩,
   ⟨4,44,[356811028]⟩,
   ⟨4,45,[155484437]⟩,
   ⟨4,46,[71598357]⟩,
   ⟨4,47,[71598358]⟩,
   ⟨4,48,[71598358]⟩,
   ⟨4,49,[71598359]⟩,
   ⟨4,50,[574980375]⟩,
   ⟨4,51,[407208216]⟩,
   ⟨4,52,[189104408]⟩,
   ⟨4,53,[71663897]⟩,
   ⟨4,54,[71663641,1162248577]⟩,
   ⟨4,55,[71663130,5390107007]⟩,
   ⟨4,56,[71662874,5306220926]⟩,
   ⟨5,15,[20349189]⟩,
   ⟨5,16,[154697990]⟩]

theorem raw7_ok : raw7.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw8 : List RawRow :=
  [⟨5,17,[154763526]⟩,
   ⟨5,18,[188383495]⟩,
   ⟨5,19,[222003463]⟩,
   ⟨5,20,[37454088]⟩,
   ⟨5,21,[121405704]⟩,
   ⟨5,22,[222134537]⟩,
   ⟨5,23,[54362377]⟩,
   ⟨5,24,[188645642]⟩,
   ⟨5,25,[54427914]⟩,
   ⟨5,26,[222265611]⟩,
   ⟨5,27,[54493451]⟩,
   ⟨5,28,[306217228]⟩,
   ⟨5,29,[121667852]⟩,
   ⟨5,30,[54558989]⟩,
   ⟨5,31,[289505549]⟩,
   ⟨5,32,[88178958]⟩,
   ⟨5,33,[54624526]⟩,
   ⟨5,34,[373457167]⟩,
   ⟨5,35,[188907791]⟩,
   ⟨5,36,[54690064]⟩,
   ⟨5,37,[54690064]⟩,
   ⟨5,38,[440631569]⟩,
   ⟨5,39,[256082193]⟩,
   ⟨5,40,[71532818]⟩,
   ⟨5,41,[71532818]⟩]

theorem raw8_ok : raw8.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw9 : List RawRow :=
  [⟨5,42,[71532819]⟩,
   ⟨5,43,[71532819]⟩,
   ⟨5,44,[356811028]⟩,
   ⟨5,45,[155484436]⟩,
   ⟨5,46,[71598357]⟩,
   ⟨5,47,[71598357]⟩,
   ⟨5,48,[71598358]⟩,
   ⟨5,49,[71598358]⟩,
   ⟨5,50,[574980375]⟩,
   ⟨5,51,[407208215]⟩,
   ⟨5,52,[189104408]⟩,
   ⟨5,53,[71663384,1229357440]⟩,
   ⟨5,54,[71662873,5457215870]⟩,
   ⟨5,55,[71662361,5390107004]⟩,
   ⟨5,56,[71662106,5306220923]⟩,
   ⟨6,18,[188383494]⟩,
   ⟨6,19,[222003463]⟩,
   ⟨6,20,[37454087]⟩,
   ⟨6,21,[121405704]⟩,
   ⟨6,22,[222134536]⟩,
   ⟨6,23,[54362377]⟩,
   ⟨6,24,[188645641]⟩,
   ⟨6,25,[54427914]⟩,
   ⟨6,26,[222265610]⟩,
   ⟨6,27,[54493451]⟩]

theorem raw9_ok : raw9.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw10 : List RawRow :=
  [⟨6,28,[306217227]⟩,
   ⟨6,29,[121667852]⟩,
   ⟨6,30,[54558988]⟩,
   ⟨6,31,[289505549]⟩,
   ⟨6,32,[88178957]⟩,
   ⟨6,33,[54624526]⟩,
   ⟨6,34,[373457166]⟩,
   ⟨6,35,[188907791]⟩,
   ⟨6,36,[54690063]⟩,
   ⟨6,37,[54690064]⟩,
   ⟨6,38,[54690064]⟩,
   ⟨6,39,[256082193]⟩,
   ⟨6,40,[71532817]⟩,
   ⟨6,41,[71532818]⟩,
   ⟨6,42,[71532818]⟩,
   ⟨6,43,[71532819]⟩,
   ⟨6,44,[356811027]⟩,
   ⟨6,45,[155484436]⟩,
   ⟨6,46,[71598356]⟩,
   ⟨6,47,[71598357]⟩,
   ⟨6,48,[71598357]⟩,
   ⟨6,49,[71598358]⟩,
   ⟨6,50,[71598358]⟩,
   ⟨6,51,[407208215]⟩,
   ⟨6,52,[189103895,5591433600]⟩]

theorem raw10_ok : raw10.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw11 : List RawRow :=
  [⟨6,53,[71662872,5524324734]⟩,
   ⟨6,54,[71662360,5457215868]⟩,
   ⟨6,55,[71661849,5390107002]⟩,
   ⟨6,56,[71661337,5306220920]⟩,
   ⟨7,21,[121405703]⟩,
   ⟨7,22,[222134536]⟩,
   ⟨7,23,[54362376]⟩,
   ⟨7,24,[188645641]⟩,
   ⟨7,25,[54427913]⟩,
   ⟨7,26,[222265610]⟩,
   ⟨7,27,[54493450]⟩,
   ⟨7,28,[306217227]⟩,
   ⟨7,29,[121667851]⟩,
   ⟨7,30,[54558988]⟩,
   ⟨7,31,[289505548]⟩,
   ⟨7,32,[88178957]⟩,
   ⟨7,33,[54624525]⟩,
   ⟨7,34,[373457166]⟩,
   ⟨7,35,[188907790]⟩,
   ⟨7,36,[54690063]⟩,
   ⟨7,37,[54690063]⟩,
   ⟨7,38,[54690064]⟩,
   ⟨7,39,[256082192]⟩,
   ⟨7,40,[71532817]⟩,
   ⟨7,41,[71532817]⟩]

theorem raw11_ok : raw11.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw12 : List RawRow :=
  [⟨7,42,[71532818]⟩,
   ⟨7,43,[71532818]⟩,
   ⟨7,44,[356811027]⟩,
   ⟨7,45,[155484435]⟩,
   ⟨7,46,[71598356]⟩,
   ⟨7,47,[71598356]⟩,
   ⟨7,48,[71598357]⟩,
   ⟨7,49,[71598357]⟩,
   ⟨7,50,[71597846,1380352384]⟩,
   ⟨7,51,[407207702,1330020736]⟩,
   ⟨7,52,[189103383,5591433598]⟩,
   ⟨7,53,[71662103,5524324731]⟩,
   ⟨7,54,[71661592,5457215865]⟩,
   ⟨7,55,[71661080,5390106999]⟩,
   ⟨7,56,[71660825,5306220918]⟩,
   ⟨8,24,[188645640]⟩,
   ⟨8,25,[54427913]⟩,
   ⟨8,26,[222265609]⟩,
   ⟨8,27,[54493450]⟩,
   ⟨8,28,[54493450]⟩,
   ⟨8,29,[121667851]⟩,
   ⟨8,30,[54558987]⟩,
   ⟨8,31,[289505548]⟩,
   ⟨8,32,[88178956]⟩,
   ⟨8,33,[54624525]⟩]

theorem raw12_ok : raw12.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw13 : List RawRow :=
  [⟨8,34,[54624525]⟩,
   ⟨8,35,[188907790]⟩,
   ⟨8,36,[54690062]⟩,
   ⟨8,37,[54690063]⟩,
   ⟨8,38,[54690063]⟩,
   ⟨8,39,[256082192]⟩,
   ⟨8,40,[71532816]⟩,
   ⟨8,41,[71532817]⟩,
   ⟨8,42,[71532817]⟩,
   ⟨8,43,[71532818]⟩,
   ⟨8,44,[356811026]⟩,
   ⟨8,45,[155484435]⟩,
   ⟨8,46,[71598355]⟩,
   ⟨8,47,[71598356]⟩,
   ⟨8,48,[71598356]⟩,
   ⟨8,49,[71598101,1413906817]⟩,
   ⟨8,50,[71597589,1380352383]⟩,
   ⟨8,51,[407207190,5624988030]⟩,
   ⟨8,52,[189102870,5591433596]⟩,
   ⟨8,53,[71661847,5524324730]⟩,
   ⟨8,54,[71661335,5457215864]⟩,
   ⟨8,55,[71660824,5390106998]⟩,
   ⟨8,56,[71660312,5306220916]⟩,
   ⟨9,27,[54493449]⟩,
   ⟨9,28,[54493450]⟩]

theorem raw13_ok : raw13.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw14 : List RawRow :=
  [⟨9,29,[121667850]⟩,
   ⟨9,30,[54558987]⟩,
   ⟨9,31,[289505547]⟩,
   ⟨9,32,[88178956]⟩,
   ⟨9,33,[54624524]⟩,
   ⟨9,34,[54624525]⟩,
   ⟨9,35,[188907789]⟩,
   ⟨9,36,[54690062]⟩,
   ⟨9,37,[54690062]⟩,
   ⟨9,38,[54690063]⟩,
   ⟨9,39,[256082191]⟩,
   ⟨9,40,[71532816]⟩,
   ⟨9,41,[71532816]⟩,
   ⟨9,42,[71532817]⟩,
   ⟨9,43,[71532817]⟩,
   ⟨9,44,[356811026]⟩,
   ⟨9,45,[155484434]⟩,
   ⟨9,46,[71598355]⟩,
   ⟨9,47,[71598355]⟩,
   ⟨9,48,[71598356]⟩,
   ⟨9,49,[71597844,1413906816]⟩,
   ⟨9,50,[71597333,1380352382]⟩,
   ⟨9,51,[407206933,5624988029]⟩,
   ⟨9,52,[189102614,5591433595]⟩,
   ⟨9,53,[71661590,5524324729]⟩]

theorem raw14_ok : raw14.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 16) := certified 16 raw0 raw0_ok ++ certified 16 raw1 raw1_ok ++ certified 16 raw2 raw2_ok ++ certified 16 raw3 raw3_ok ++ certified 16 raw4 raw4_ok ++ certified 16 raw5 raw5_ok ++ certified 16 raw6 raw6_ok ++ certified 16 raw7 raw7_ok ++ certified 16 raw8 raw8_ok ++ certified 16 raw9 raw9_ok ++ certified 16 raw10 raw10_ok ++ certified 16 raw11 raw11_ok ++ certified 16 raw12 raw12_ok ++ certified 16 raw13 raw13_ok ++ certified 16 raw14 raw14_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j)) ++ raw5.map (fun row => (row.t,row.j)) ++ raw6.map (fun row => (row.t,row.j)) ++ raw7.map (fun row => (row.t,row.j)) ++ raw8.map (fun row => (row.t,row.j)) ++ raw9.map (fun row => (row.t,row.j)) ++ raw10.map (fun row => (row.t,row.j)) ++ raw11.map (fun row => (row.t,row.j)) ++ raw12.map (fun row => (row.t,row.j)) ++ raw13.map (fun row => (row.t,row.j)) ++ raw14.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData16Part00

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData16Part01. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData16Part01
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨9,54,[71660823,5457215862]⟩,
   ⟨9,55,[71660311,5390106996]⟩,
   ⟨9,56,[71659800,5306220914]⟩,
   ⟨10,30,[54558986]⟩,
   ⟨10,31,[289505547]⟩,
   ⟨10,32,[88178955]⟩,
   ⟨10,33,[54624524]⟩,
   ⟨10,34,[54624524]⟩,
   ⟨10,35,[188907789]⟩,
   ⟨10,36,[54690061]⟩,
   ⟨10,37,[54690062]⟩,
   ⟨10,38,[54690062]⟩,
   ⟨10,39,[256082191]⟩,
   ⟨10,40,[71532815]⟩,
   ⟨10,41,[71532816]⟩,
   ⟨10,42,[71532816]⟩,
   ⟨10,43,[71532817]⟩,
   ⟨10,44,[356811025]⟩,
   ⟨10,45,[155484434]⟩,
   ⟨10,46,[71598354]⟩,
   ⟨10,47,[71598355]⟩,
   ⟨10,48,[71598355]⟩,
   ⟨10,49,[71597844,1413906816]⟩,
   ⟨10,50,[71597076,5675319677]⟩,
   ⟨10,51,[407206677,5624988028]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨10,52,[189102357,5591433594]⟩,
   ⟨10,53,[71661334,5524324728]⟩,
   ⟨10,54,[71660566,5457215861]⟩,
   ⟨10,55,[71660055,5390106995]⟩,
   ⟨10,56,[71659543,5306220913]⟩,
   ⟨11,33,[54624523]⟩,
   ⟨11,34,[54624524]⟩,
   ⟨11,35,[188907788]⟩,
   ⟨11,36,[54690061]⟩,
   ⟨11,37,[54690061]⟩,
   ⟨11,38,[54690062]⟩,
   ⟨11,39,[256082190]⟩,
   ⟨11,40,[71532815]⟩,
   ⟨11,41,[71532815]⟩,
   ⟨11,42,[71532816]⟩,
   ⟨11,43,[71532816]⟩,
   ⟨11,44,[356811025]⟩,
   ⟨11,45,[155484433]⟩,
   ⟨11,46,[71598354]⟩,
   ⟨11,47,[71598354]⟩,
   ⟨11,48,[71598355]⟩,
   ⟨11,49,[71597587,1413906815]⟩,
   ⟨11,50,[71597076,5675319677]⟩,
   ⟨11,51,[407206676,5624988028]⟩,
   ⟨11,52,[189102101,5591433593]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨11,53,[71661077,5524324727]⟩,
   ⟨11,54,[71660566,5457215861]⟩,
   ⟨11,55,[71660054,5390106995]⟩,
   ⟨11,56,[71659287,5306220912]⟩,
   ⟨12,36,[54690060]⟩,
   ⟨12,37,[54690061]⟩,
   ⟨12,38,[54690061]⟩,
   ⟨12,39,[256082190]⟩,
   ⟨12,40,[71532814]⟩,
   ⟨12,41,[71532815]⟩,
   ⟨12,42,[71532815]⟩,
   ⟨12,43,[71532816]⟩,
   ⟨12,44,[356811024]⟩,
   ⟨12,45,[155484433]⟩,
   ⟨12,46,[71598353]⟩,
   ⟨12,47,[71598354]⟩,
   ⟨12,48,[71598354]⟩,
   ⟨12,49,[71597587,1413906815]⟩,
   ⟨12,50,[71596819,5675319676]⟩,
   ⟨12,51,[407206676,5624988028]⟩,
   ⟨12,52,[189102100,5591433593]⟩,
   ⟨12,53,[71661077,5524324727]⟩,
   ⟨12,54,[71660309,5457215860]⟩,
   ⟨12,55,[71659798,5390106994]⟩,
   ⟨12,56,[71659286,5306220912]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨13,39,[256082189]⟩,
   ⟨13,40,[71532814]⟩,
   ⟨13,41,[71532814]⟩,
   ⟨13,42,[71532815]⟩,
   ⟨13,43,[71532815]⟩,
   ⟨13,44,[356811024]⟩,
   ⟨13,45,[155484432]⟩,
   ⟨13,46,[71598353]⟩,
   ⟨13,47,[71598353]⟩,
   ⟨13,48,[71598354]⟩,
   ⟨13,49,[71597586,1413906815]⟩,
   ⟨13,50,[71596819,5675319676]⟩,
   ⟨13,51,[407206675,5624988028]⟩,
   ⟨13,52,[189102100,5591433593]⟩,
   ⟨13,53,[71660820,5524324726]⟩,
   ⟨13,54,[71660309,5457215860]⟩,
   ⟨13,55,[71659797,5390106994]⟩,
   ⟨13,56,[71659030,5306220911]⟩,
   ⟨14,42,[71532814]⟩,
   ⟨14,43,[71532815]⟩,
   ⟨14,44,[356811023]⟩,
   ⟨14,45,[155484432]⟩,
   ⟨14,46,[71598352]⟩,
   ⟨14,47,[71598353]⟩,
   ⟨14,48,[71598353]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨14,49,[71597586,1413906815]⟩,
   ⟨14,50,[71596818,5675319676]⟩,
   ⟨14,51,[407206675,5624988028]⟩,
   ⟨14,52,[189102099,5591433593]⟩,
   ⟨14,53,[71660820,5524324726]⟩,
   ⟨14,54,[71660308,5457215860]⟩,
   ⟨14,55,[71659797,5390106994]⟩,
   ⟨14,56,[71659029,5306220911]⟩,
   ⟨15,45,[155484431]⟩,
   ⟨15,46,[71598352]⟩,
   ⟨15,47,[71598352]⟩,
   ⟨15,48,[71598353]⟩,
   ⟨15,49,[71597841,1413906816]⟩,
   ⟨15,50,[71597074,5675319677]⟩,
   ⟨15,51,[407206674,5624988028]⟩,
   ⟨15,52,[189102099,5591433593]⟩,
   ⟨15,53,[71660819,5524324726]⟩,
   ⟨15,54,[71660308,5457215860]⟩,
   ⟨15,55,[71659540,5390106993]⟩,
   ⟨15,56,[71659029,5306220911]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 16) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 16) := certified 16 raw0 raw0_ok ++ certified 16 raw1 raw1_ok ++ certified 16 raw2 raw2_ok ++ certified 16 raw3 raw3_ok ++ certified 16 raw4 raw4_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData16Part01

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData17Part00. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData17Part00
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨1,3,[101633]⟩,
   ⟨1,4,[67669250]⟩,
   ⟨1,5,[68259074]⟩,
   ⟨1,6,[68717827]⟩,
   ⟨1,7,[69045507]⟩,
   ⟨1,8,[86084868]⟩,
   ⟨1,9,[119901444]⟩,
   ⟨1,10,[86478085]⟩,
   ⟨1,11,[120229125]⟩,
   ⟨1,12,[137137414]⟩,
   ⟨1,13,[19762438]⟩,
   ⟨1,14,[154111239]⟩,
   ⟨1,15,[103845127]⟩,
   ⟨1,16,[87133448]⟩,
   ⟨1,17,[36867336]⟩,
   ⟨1,18,[87264521]⟩,
   ⟨1,19,[120884489]⟩,
   ⟨1,20,[188058890]⟩,
   ⟨1,21,[37063946]⟩,
   ⟨1,22,[104238347]⟩,
   ⟨1,23,[37129483]⟩,
   ⟨1,24,[53972236]⟩,
   ⟨1,25,[53972236]⟩,
   ⟨1,26,[54037773]⟩,
   ⟨1,27,[54037773]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨1,28,[154766606]⟩,
   ⟨1,29,[54103310]⟩,
   ⟨1,30,[54103311]⟩,
   ⟨1,31,[138054927]⟩,
   ⟨1,32,[54168848]⟩,
   ⟨1,33,[54168848]⟩,
   ⟨1,34,[222006545]⟩,
   ⟨1,35,[54234385]⟩,
   ⟨1,36,[54234386]⟩,
   ⟨1,37,[54234386]⟩,
   ⟨1,38,[289180947]⟩,
   ⟨1,39,[87854355]⟩,
   ⟨1,40,[54299924]⟩,
   ⟨1,41,[54299924]⟩,
   ⟨1,42,[54299925]⟩,
   ⟨1,43,[373132565]⟩,
   ⟨1,44,[171805974]⟩,
   ⟨1,45,[71142678]⟩,
   ⟨1,46,[71142679]⟩,
   ⟨1,47,[71142679]⟩,
   ⟨1,48,[71142680]⟩,
   ⟨1,49,[71142680]⟩,
   ⟨1,50,[406752537]⟩,
   ⟨1,51,[205425945]⟩,
   ⟨1,52,[71208218]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨1,53,[71207706,1178570124]⟩,
   ⟨1,54,[71207195,5406428554]⟩,
   ⟨1,55,[71206683,5305765256]⟩,
   ⟨2,6,[68717826]⟩,
   ⟨2,7,[69045507]⟩,
   ⟨2,8,[86084867]⟩,
   ⟨2,9,[119901444]⟩,
   ⟨2,10,[86478084]⟩,
   ⟨2,11,[120229125]⟩,
   ⟨2,12,[19631365]⟩,
   ⟨2,13,[19762438]⟩,
   ⟨2,14,[154111238]⟩,
   ⟨2,15,[103845127]⟩,
   ⟨2,16,[87133447]⟩,
   ⟨2,17,[36867336]⟩,
   ⟨2,18,[87264520]⟩,
   ⟨2,19,[120884489]⟩,
   ⟨2,20,[188058889]⟩,
   ⟨2,21,[37063946]⟩,
   ⟨2,22,[104238346]⟩,
   ⟨2,23,[37129483]⟩,
   ⟨2,24,[53972235]⟩,
   ⟨2,25,[53972236]⟩,
   ⟨2,26,[54037772]⟩,
   ⟨2,27,[54037773]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨2,28,[154766605]⟩,
   ⟨2,29,[54103310]⟩,
   ⟨2,30,[54103310]⟩,
   ⟨2,31,[138054927]⟩,
   ⟨2,32,[54168847]⟩,
   ⟨2,33,[54168848]⟩,
   ⟨2,34,[222006544]⟩,
   ⟨2,35,[54234385]⟩,
   ⟨2,36,[54234385]⟩,
   ⟨2,37,[54234386]⟩,
   ⟨2,38,[289180946]⟩,
   ⟨2,39,[87854355]⟩,
   ⟨2,40,[54299923]⟩,
   ⟨2,41,[54299924]⟩,
   ⟨2,42,[54299924]⟩,
   ⟨2,43,[373132565]⟩,
   ⟨2,44,[171805973]⟩,
   ⟨2,45,[71142678]⟩,
   ⟨2,46,[71142678]⟩,
   ⟨2,47,[71142679]⟩,
   ⟨2,48,[71142679]⟩,
   ⟨2,49,[71142168,1379896716]⟩,
   ⟨2,50,[406752024,1329565068]⟩,
   ⟨2,51,[205424921,5590977930]⟩,
   ⟨2,52,[71206681,5523869064]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨2,53,[71206426,5473537415]⟩,
   ⟨2,54,[71205914,5406428549]⟩,
   ⟨2,55,[71205403,5305765251]⟩,
   ⟨3,9,[2395395]⟩,
   ⟨3,10,[86478084]⟩,
   ⟨3,11,[19500292]⟩,
   ⟨3,12,[19631365]⟩,
   ⟨3,13,[19762437]⟩,
   ⟨3,14,[154111238]⟩,
   ⟨3,15,[103845126]⟩,
   ⟨3,16,[87133447]⟩,
   ⟨3,17,[36867335]⟩,
   ⟨3,18,[87264520]⟩,
   ⟨3,19,[120884488]⟩,
   ⟨3,20,[188058889]⟩,
   ⟨3,21,[37063945]⟩,
   ⟨3,22,[104238346]⟩,
   ⟨3,23,[37129482]⟩,
   ⟨3,24,[53972235]⟩,
   ⟨3,25,[53972235]⟩,
   ⟨3,26,[54037772]⟩,
   ⟨3,27,[54037772]⟩,
   ⟨3,28,[154766605]⟩,
   ⟨3,29,[54103309]⟩,
   ⟨3,30,[54103310]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw5 : List RawRow :=
  [⟨3,31,[138054926]⟩,
   ⟨3,32,[54168847]⟩,
   ⟨3,33,[54168847]⟩,
   ⟨3,34,[222006544]⟩,
   ⟨3,35,[54234384]⟩,
   ⟨3,36,[54234385]⟩,
   ⟨3,37,[54234385]⟩,
   ⟨3,38,[289180946]⟩,
   ⟨3,39,[87854354]⟩,
   ⟨3,40,[54299923]⟩,
   ⟨3,41,[54299923]⟩,
   ⟨3,42,[54299924]⟩,
   ⟨3,43,[373132564]⟩,
   ⟨3,44,[171805973]⟩,
   ⟨3,45,[71142677]⟩,
   ⟨3,46,[71142678]⟩,
   ⟨3,47,[71142422,1447005581]⟩,
   ⟨3,48,[71141655,1413451146]⟩,
   ⟨3,49,[71141143,5674864008]⟩,
   ⟨3,50,[406751000,5624532360]⟩,
   ⟨3,51,[205423896,5590977926]⟩,
   ⟨3,52,[71205657,5523869060]⟩,
   ⟨3,53,[71205145,5473537410]⟩,
   ⟨3,54,[71204634,5406428544]⟩,
   ⟨3,55,[71204378,5305765247]⟩]

theorem raw5_ok : raw5.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw6 : List RawRow :=
  [⟨4,12,[19631364]⟩,
   ⟨4,13,[19762437]⟩,
   ⟨4,14,[19827973]⟩,
   ⟨4,15,[103845126]⟩,
   ⟨4,16,[87133446]⟩,
   ⟨4,17,[36867335]⟩,
   ⟨4,18,[87264519]⟩,
   ⟨4,19,[120884488]⟩,
   ⟨4,20,[188058888]⟩,
   ⟨4,21,[37063945]⟩,
   ⟨4,22,[104238345]⟩,
   ⟨4,23,[37129482]⟩,
   ⟨4,24,[53972234]⟩,
   ⟨4,25,[53972235]⟩,
   ⟨4,26,[54037771]⟩,
   ⟨4,27,[54037772]⟩,
   ⟨4,28,[154766604]⟩,
   ⟨4,29,[54103309]⟩,
   ⟨4,30,[54103309]⟩,
   ⟨4,31,[138054926]⟩,
   ⟨4,32,[54168846]⟩,
   ⟨4,33,[54168847]⟩,
   ⟨4,34,[222006543]⟩,
   ⟨4,35,[54234384]⟩,
   ⟨4,36,[54234384]⟩]

theorem raw6_ok : raw6.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw7 : List RawRow :=
  [⟨4,37,[54234385]⟩,
   ⟨4,38,[289180945]⟩,
   ⟨4,39,[87854354]⟩,
   ⟨4,40,[54299922]⟩,
   ⟨4,41,[54299923]⟩,
   ⟨4,42,[54299923]⟩,
   ⟨4,43,[373132564]⟩,
   ⟨4,44,[171805972]⟩,
   ⟨4,45,[71142677]⟩,
   ⟨4,46,[71142165,926846348]⟩,
   ⟨4,47,[71141398,5121150345]⟩,
   ⟨4,48,[71140886,5708418439]⟩,
   ⟨4,49,[71140119,5674864004]⟩,
   ⟨4,50,[406749975,5624532356]⟩,
   ⟨4,51,[205422872,5590977922]⟩,
   ⟨4,52,[71204632,5523869056]⟩,
   ⟨4,53,[71204121,5473537406]⟩,
   ⟨4,54,[71203609,5406428540]⟩,
   ⟨4,55,[71203354,5305765243]⟩,
   ⟨5,15,[103845125]⟩,
   ⟨5,16,[87133446]⟩,
   ⟨5,17,[36867334]⟩,
   ⟨5,18,[87264519]⟩,
   ⟨5,19,[120884487]⟩,
   ⟨5,20,[188058888]⟩]

theorem raw7_ok : raw7.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw8 : List RawRow :=
  [⟨5,21,[37063944]⟩,
   ⟨5,22,[104238345]⟩,
   ⟨5,23,[37129481]⟩,
   ⟨5,24,[53972234]⟩,
   ⟨5,25,[53972234]⟩,
   ⟨5,26,[54037771]⟩,
   ⟨5,27,[54037771]⟩,
   ⟨5,28,[154766604]⟩,
   ⟨5,29,[54103308]⟩,
   ⟨5,30,[54103309]⟩,
   ⟨5,31,[138054925]⟩,
   ⟨5,32,[54168846]⟩,
   ⟨5,33,[54168846]⟩,
   ⟨5,34,[222006543]⟩,
   ⟨5,35,[54234383]⟩,
   ⟨5,36,[54234384]⟩,
   ⟨5,37,[54234384]⟩,
   ⟨5,38,[289180945]⟩,
   ⟨5,39,[87854353]⟩,
   ⟨5,40,[54299922]⟩,
   ⟨5,41,[54299922]⟩,
   ⟨5,42,[54299923]⟩,
   ⟨5,43,[373132563]⟩,
   ⟨5,44,[171805972]⟩,
   ⟨5,45,[71141908,1027509643]⟩]

theorem raw8_ok : raw8.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw9 : List RawRow :=
  [⟨5,46,[71141397,5221813641]⟩,
   ⟨5,47,[71140629,5121150342]⟩,
   ⟨5,48,[71140118,5708418436]⟩,
   ⟨5,49,[71139350,5674864001]⟩,
   ⟨5,50,[406749207,5624532353]⟩,
   ⟨5,51,[205422103,5590977919]⟩,
   ⟨5,52,[71203864,5523869053]⟩,
   ⟨5,53,[71203352,5473537403]⟩,
   ⟨5,54,[71202841,5406428537]⟩,
   ⟨5,55,[71202329,5305765239]⟩,
   ⟨6,18,[87264518]⟩,
   ⟨6,19,[120884487]⟩,
   ⟨6,20,[36998407]⟩,
   ⟨6,21,[37063944]⟩,
   ⟨6,22,[104238344]⟩,
   ⟨6,23,[37129481]⟩,
   ⟨6,24,[53972233]⟩,
   ⟨6,25,[53972234]⟩,
   ⟨6,26,[54037770]⟩,
   ⟨6,27,[54037771]⟩,
   ⟨6,28,[154766603]⟩,
   ⟨6,29,[54103308]⟩,
   ⟨6,30,[54103308]⟩,
   ⟨6,31,[138054925]⟩,
   ⟨6,32,[54168845]⟩]

theorem raw9_ok : raw9.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw10 : List RawRow :=
  [⟨6,33,[54168846]⟩,
   ⟨6,34,[222006542]⟩,
   ⟨6,35,[54234383]⟩,
   ⟨6,36,[54234383]⟩,
   ⟨6,37,[54234384]⟩,
   ⟨6,38,[289180944]⟩,
   ⟨6,39,[87854353]⟩,
   ⟨6,40,[54299921]⟩,
   ⟨6,41,[54299922]⟩,
   ⟨6,42,[54299922]⟩,
   ⟨6,43,[373132563]⟩,
   ⟨6,44,[171805459,1094618508]⟩,
   ⟨6,45,[71141396,5322476937]⟩,
   ⟨6,46,[71140628,5221813638]⟩,
   ⟨6,47,[71140117,5121150340]⟩,
   ⟨6,48,[71139349,5020487041]⟩,
   ⟨6,49,[71138838,5674863999]⟩,
   ⟨6,50,[406748694,5624532351]⟩,
   ⟨6,51,[205421591,5590977917]⟩,
   ⟨6,52,[71203095,5523869050]⟩,
   ⟨6,53,[71202584,5473537400]⟩,
   ⟨6,54,[71202328,5406428535]⟩,
   ⟨6,55,[71201817,5305765237]⟩,
   ⟨7,21,[37063943]⟩,
   ⟨7,22,[104238344]⟩]

theorem raw10_ok : raw10.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw11 : List RawRow :=
  [⟨7,23,[37129480]⟩,
   ⟨7,24,[53972233]⟩,
   ⟨7,25,[53972233]⟩,
   ⟨7,26,[54037770]⟩,
   ⟨7,27,[54037770]⟩,
   ⟨7,28,[154766603]⟩,
   ⟨7,29,[54103307]⟩,
   ⟨7,30,[54103308]⟩,
   ⟨7,31,[138054924]⟩,
   ⟨7,32,[54168845]⟩,
   ⟨7,33,[54168845]⟩,
   ⟨7,34,[222006542]⟩,
   ⟨7,35,[54234382]⟩,
   ⟨7,36,[54234383]⟩,
   ⟨7,37,[54234383]⟩,
   ⟨7,38,[289180944]⟩,
   ⟨7,39,[87854352]⟩,
   ⟨7,40,[54299921]⟩,
   ⟨7,41,[54299921]⟩,
   ⟨7,42,[54299922]⟩,
   ⟨7,43,[54299154,1178504587]⟩,
   ⟨7,44,[171804947,5389585802]⟩,
   ⟨7,45,[71140883,5322476935]⟩,
   ⟨7,46,[71140372,5221813637]⟩,
   ⟨7,47,[71139604,5121150338]⟩]

theorem raw11_ok : raw11.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw12 : List RawRow :=
  [⟨7,48,[71138837,5020487039]⟩,
   ⟨7,49,[71138325,5674863997]⟩,
   ⟨7,50,[406748182,5624532349]⟩,
   ⟨7,51,[205421078,5590977915]⟩,
   ⟨7,52,[71202583,5523869048]⟩,
   ⟨7,53,[71202071,5473537398]⟩,
   ⟨7,54,[71201560,5406428532]⟩,
   ⟨7,55,[71201304,5305765235]⟩,
   ⟨8,24,[53972232]⟩,
   ⟨8,25,[53972233]⟩,
   ⟨8,26,[54037769]⟩,
   ⟨8,27,[54037770]⟩,
   ⟨8,28,[154766602]⟩,
   ⟨8,29,[54103307]⟩,
   ⟨8,30,[54103307]⟩,
   ⟨8,31,[138054924]⟩,
   ⟨8,32,[54168844]⟩,
   ⟨8,33,[54168845]⟩,
   ⟨8,34,[222006541]⟩,
   ⟨8,35,[54234382]⟩,
   ⟨8,36,[54234382]⟩,
   ⟨8,37,[54234383]⟩,
   ⟨8,38,[289180943]⟩,
   ⟨8,39,[87854352]⟩,
   ⟨8,40,[54299920]⟩]

theorem raw12_ok : raw12.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw13 : List RawRow :=
  [⟨8,41,[54299921]⟩,
   ⟨8,42,[54299665,1228836237]⟩,
   ⟨8,43,[54298898,1178504586]⟩,
   ⟨8,44,[171804690,5389585801]⟩,
   ⟨8,45,[71140627,5322476934]⟩,
   ⟨8,46,[71139859,5221813635]⟩,
   ⟨8,47,[71139348,5121150337]⟩,
   ⟨8,48,[71138580,5020487038]⟩,
   ⟨8,49,[71138069,4869492092]⟩,
   ⟨8,50,[406747669,5624532347]⟩,
   ⟨8,51,[205420566,5590977913]⟩,
   ⟨8,52,[71202326,5523869047]⟩,
   ⟨8,53,[71201815,5473537397]⟩,
   ⟨8,54,[71201303,5406428531]⟩,
   ⟨8,55,[71200792,5305764977,9600732557]⟩,
   ⟨9,27,[54037769]⟩,
   ⟨9,28,[154766602]⟩,
   ⟨9,29,[54103306]⟩,
   ⟨9,30,[54103307]⟩,
   ⟨9,31,[138054923]⟩,
   ⟨9,32,[54168844]⟩,
   ⟨9,33,[54168844]⟩,
   ⟨9,34,[222006541]⟩,
   ⟨9,35,[54234381]⟩,
   ⟨9,36,[54234382]⟩]

theorem raw13_ok : raw13.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw14 : List RawRow :=
  [⟨9,37,[54234382]⟩,
   ⟨9,38,[289180943]⟩,
   ⟨9,39,[87854351]⟩,
   ⟨9,40,[54299920]⟩,
   ⟨9,41,[54299920]⟩,
   ⟨9,42,[54299665,1228836237]⟩,
   ⟨9,43,[54298897,1178504586]⟩,
   ⟨9,44,[171804690,5389585801]⟩,
   ⟨9,45,[71140626,5322476934]⟩,
   ⟨9,46,[71139859,5221813635]⟩,
   ⟨9,47,[71139091,5121150336]⟩,
   ⟨9,48,[71138324,5020487037]⟩,
   ⟨9,49,[71137812,4869492091]⟩,
   ⟨9,50,[406747413,5624532346]⟩,
   ⟨9,51,[205420309,5590977912]⟩,
   ⟨9,52,[71202070,5523869046]⟩,
   ⟨9,53,[71201302,5473537395]⟩,
   ⟨9,54,[71200791,5406428529]⟩,
   ⟨9,55,[71200279,5305764719,9600732300,9600732557]⟩,
   ⟨10,30,[54103306]⟩,
   ⟨10,31,[138054923]⟩,
   ⟨10,32,[54168843]⟩,
   ⟨10,33,[54168844]⟩,
   ⟨10,34,[222006540]⟩,
   ⟨10,35,[54234381]⟩]

theorem raw14_ok : raw14.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 17) := certified 17 raw0 raw0_ok ++ certified 17 raw1 raw1_ok ++ certified 17 raw2 raw2_ok ++ certified 17 raw3 raw3_ok ++ certified 17 raw4 raw4_ok ++ certified 17 raw5 raw5_ok ++ certified 17 raw6 raw6_ok ++ certified 17 raw7 raw7_ok ++ certified 17 raw8 raw8_ok ++ certified 17 raw9 raw9_ok ++ certified 17 raw10 raw10_ok ++ certified 17 raw11 raw11_ok ++ certified 17 raw12 raw12_ok ++ certified 17 raw13 raw13_ok ++ certified 17 raw14 raw14_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j)) ++ raw5.map (fun row => (row.t,row.j)) ++ raw6.map (fun row => (row.t,row.j)) ++ raw7.map (fun row => (row.t,row.j)) ++ raw8.map (fun row => (row.t,row.j)) ++ raw9.map (fun row => (row.t,row.j)) ++ raw10.map (fun row => (row.t,row.j)) ++ raw11.map (fun row => (row.t,row.j)) ++ raw12.map (fun row => (row.t,row.j)) ++ raw13.map (fun row => (row.t,row.j)) ++ raw14.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData17Part00

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinTileData17Part01. -/
section PackedOriginalSource


set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData17Part01
open LowJoinTileTable

def raw0 : List RawRow :=
  [⟨10,36,[54234381]⟩,
   ⟨10,37,[54234382]⟩,
   ⟨10,38,[289180942]⟩,
   ⟨10,39,[87854351]⟩,
   ⟨10,40,[54299919]⟩,
   ⟨10,41,[54299920]⟩,
   ⟨10,42,[54299664,1228836237]⟩,
   ⟨10,43,[54298641,1178504585]⟩,
   ⟨10,44,[171804433,5389585800]⟩,
   ⟨10,45,[71140370,5322476933]⟩,
   ⟨10,46,[71139602,5221813634]⟩,
   ⟨10,47,[71138835,5121150335]⟩,
   ⟨10,48,[71138067,5020487036]⟩,
   ⟨10,49,[71137556,4869492090]⟩,
   ⟨10,50,[71136788,5624532343]⟩,
   ⟨10,51,[205420053,5590977911]⟩,
   ⟨10,52,[71201813,5523869045]⟩,
   ⟨10,53,[71201046,5473537394]⟩,
   ⟨10,54,[71200534,5406428528]⟩,
   ⟨10,55,[71200023,5305764462,9600732043,9600732300,9600732557]⟩,
   ⟨11,33,[54168843]⟩,
   ⟨11,34,[222006540]⟩,
   ⟨11,35,[54234380]⟩,
   ⟨11,36,[54234381]⟩,
   ⟨11,37,[54234381]⟩]

theorem raw0_ok : raw0.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw1 : List RawRow :=
  [⟨11,38,[289180942]⟩,
   ⟨11,39,[87854350]⟩,
   ⟨11,40,[54299919]⟩,
   ⟨11,41,[54299919]⟩,
   ⟨11,42,[54299664,1228836237]⟩,
   ⟨11,43,[54298640,1178504585]⟩,
   ⟨11,44,[171804433,5389585800]⟩,
   ⟨11,45,[71140369,5322476933]⟩,
   ⟨11,46,[71139602,5221813634]⟩,
   ⟨11,47,[71138834,5121150335]⟩,
   ⟨11,48,[71138067,5020487036]⟩,
   ⟨11,49,[71137299,4869492089]⟩,
   ⟨11,50,[71136788,5624532343]⟩,
   ⟨11,51,[205419796,5590977910]⟩,
   ⟨11,52,[71201557,5523869044]⟩,
   ⟨11,53,[71201045,5473537394]⟩,
   ⟨11,54,[71200534,5406428272,9701395853]⟩,
   ⟨11,55,[71199766,5305764205,9600731786,9600732043,9600732300,9600732557]⟩,
   ⟨12,36,[54234380]⟩,
   ⟨12,37,[54234381]⟩,
   ⟨12,38,[54234381]⟩,
   ⟨12,39,[87854350]⟩,
   ⟨12,40,[54299918]⟩,
   ⟨12,41,[54299919]⟩,
   ⟨12,42,[54299663,1228836237]⟩]

theorem raw1_ok : raw1.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw2 : List RawRow :=
  [⟨12,43,[54298896,1178504586]⟩,
   ⟨12,44,[171804432,5389585800]⟩,
   ⟨12,45,[71140369,5322476933]⟩,
   ⟨12,46,[71139601,5221813634]⟩,
   ⟨12,47,[71138834,5121150335]⟩,
   ⟨12,48,[71138066,5020487036]⟩,
   ⟨12,49,[71137299,4869492089]⟩,
   ⟨12,50,[71136787,5624532343]⟩,
   ⟨12,51,[205419796,5590977910]⟩,
   ⟨12,52,[71201556,5523869044]⟩,
   ⟨12,53,[71200789,5473537393]⟩,
   ⟨12,54,[71200277,5406428015,9701395596,9701395853]⟩,
   ⟨12,55,[71199766,5305763949,9600731529,9600731786,9600732043,9600732300,9600732557]⟩,
   ⟨13,39,[87854349]⟩,
   ⟨13,40,[54299918]⟩,
   ⟨13,41,[54299918]⟩,
   ⟨13,42,[54299919]⟩,
   ⟨13,43,[54298895,1178504586]⟩,
   ⟨13,44,[171804688,5389585801]⟩,
   ⟨13,45,[71140368,5322476933]⟩,
   ⟨13,46,[71139601,5221813634]⟩,
   ⟨13,47,[71138833,5121150335]⟩,
   ⟨13,48,[71138066,5020487036]⟩,
   ⟨13,49,[71137298,4869492089]⟩,
   ⟨13,50,[71136787,5624532343]⟩]

theorem raw2_ok : raw2.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw3 : List RawRow :=
  [⟨13,51,[205419795,5590977910]⟩,
   ⟨13,52,[71201300,5523869043]⟩,
   ⟨13,53,[71200788,5473537393]⟩,
   ⟨13,54,[71200277,5406428015,9701395596,9701395853]⟩,
   ⟨13,55,[71199765,5305763949,9600731529,9600731786,9600732043,9600732300,9600732557]⟩,
   ⟨14,42,[54299918]⟩,
   ⟨14,43,[54298895,1178504586]⟩,
   ⟨14,44,[171804687,1094617993,7537069196,7537069453]⟩,
   ⟨14,45,[71140624,5322476934]⟩,
   ⟨14,46,[71139600,5221813634]⟩,
   ⟨14,47,[71138833,5121150335]⟩,
   ⟨14,48,[71138065,5020487036]⟩,
   ⟨14,49,[71137298,4869492089]⟩,
   ⟨14,50,[71136786,5624532343]⟩,
   ⟨14,51,[205419795,5590977910]⟩,
   ⟨14,52,[71201299,5523869043]⟩,
   ⟨14,53,[71200788,5473537393]⟩,
   ⟨14,54,[71200276,5406428015,9701395596,9701395853]⟩,
   ⟨14,55,[71199509,5305763948,9600731529,9600731786,9600732043,9600732300,9600732557]⟩,
   ⟨15,45,[71140623,1027508102,7469959304,7469959561,7469959818,7469960075,7469960332,7469960589]⟩,
   ⟨15,46,[71139856,926844035,7369295237,7369295494,7369295751,7369296008,7369296265,7369296522,7369296779,7369297036,7369297293]⟩,
   ⟨15,47,[71139088,826179968,7268631170,7268631427,7268631684,7268631941,7268632198,7268632455,7268632712,7268632969,7268633226,7268633483,7889456268,7889456525]⟩,
   ⟨15,48,[71138321,5020487037]⟩,
   ⟨15,49,[71137553,4869492090]⟩,
   ⟨15,50,[71136786,5624532343]⟩]

theorem raw3_ok : raw3.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def raw4 : List RawRow :=
  [⟨15,51,[205419794,5590977910]⟩,
   ⟨15,52,[71201555,5523869044]⟩,
   ⟨15,53,[71200787,5473537393]⟩,
   ⟨15,54,[71200276,5406428015,7553911948,7553912205]⟩,
   ⟨15,55,[71199508,5305763948,9600731529,9600731786,9600732043,9600732300,9600732557]⟩]

theorem raw4_ok : raw4.all (RawRow.OK 17) = true :=
  RawRow.all_ok_of_fast (by decide +kernel)

def rows : List (Row 17) := certified 17 raw0 raw0_ok ++ certified 17 raw1 raw1_ok ++ certified 17 raw2 raw2_ok ++ certified 17 raw3 raw3_ok ++ certified 17 raw4 raw4_ok


def sourceKeys : List (ℕ × ℕ) := raw0.map (fun row => (row.t,row.j)) ++ raw1.map (fun row => (row.t,row.j)) ++ raw2.map (fun row => (row.t,row.j)) ++ raw3.map (fun row => (row.t,row.j)) ++ raw4.map (fun row => (row.t,row.j))

theorem rows_sourceKeys : rows.map key = sourceKeys := by
  simp only [rows,sourceKeys,List.map_append,certified_keys]

end LowJoinTileData17Part01

end PackedOriginalSource

end Merged_CP_Batch_LowJoinCompanionEnvelope_a80883ebe545f1c1

-- merge9 module CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4
section Merged_CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4

/- Transported from Checkpoint.LowJoinCompanionCert00. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_0_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624,991245106,1041642804,1075263286,1108884024,1159281723,1192902461,1243300416,1276921155,1310542150,1377717322,1411338573,1461736786,1512135510,1579311452,1629710178,1696886632,1764063344,1831238521]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160,1008087858,1041708596,1092106295,1125726777,1159347515,1209745470,1260143425,1293764420,1344162632,1394560844,1444959312,1495357781,1562533722,1612932704,1680108903,1747285614,1814461303]⟩]
private theorem rows_0_0_ok : rows_0_0.all (rowCheck Height2307Companion.rule0 13905620854393643) = true := by decide +kernel

private def rows_0_1 : List Row :=
  [⟨5,1,[71426,402790424,419633433,436476442,470162203,503782428,520625437,554245662,571088671,604708896,621552161,688726819,705569828,722412837,739256102,789653544,823274025,856894507,907291949,924135214,957755696,1008153650,1058551349,1092172087,1142569786,1176190524,1209811519,1276986691,1327384902,1377783114,1428181582,1478580051,1545755992,1596154974,1663331429,1730508141,1814461302]⟩]
private theorem rows_0_1_ok : rows_0_1.all (rowCheck Height2307Companion.rule0 13905620854393643) = true := by decide +kernel

theorem rate_0 : LowJoinCompanion.rateFold Height2307Companion.rule0 = 13905620854393643 := by
  apply le_antisymm
  · apply upper_of_rows (rows_0_0 ++ rows_0_1)
    · decide +kernel
    · simp only [List.all_append,rows_0_0_ok,rows_0_1_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨23,5,1⟩
    have h : 13905620854393643 ≤ rateAt Height2307Companion.rule0 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule0 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert01. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_1_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624,991245106,1041642804,1075263030]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160,1008087858,1041708596]⟩,
   ⟨5,1,[71426,402790424,419633433,436476442,470162203,503782428,520625437,554245662,571088671,604708896,621552161,688726819,705569828,722412837,739256102,789653544,823274025,856894507,907291949,924135214,957755696,1008153650,1058551349]⟩,
   ⟨6,1,[70659,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598704,1024996403,1058616885]⟩]
private theorem rows_1_0_ok : rows_1_0.all (rowCheck Height2307Companion.rule1 22936125407937435) = true := by decide +kernel

private def rows_1_1 : List Row :=
  [⟨7,1,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974664240,1025061939,1058682421]⟩,
   ⟨8,1,[67844,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506993,1025127731,1075525174]⟩,
   ⟨9,1,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572785,1041970740]⟩,
   ⟨10,1,[118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991638321,1058813492]⟩]
private theorem rows_1_1_ok : rows_1_1.all (rowCheck Height2307Companion.rule1 22936125407937435) = true := by decide +kernel

private def rows_1_2 : List Row :=
  [⟨11,1,[101451013,118294534,151915273,202313228,252710927,286331665,319952404,387127575,454302746,538254877,588652831,655828002,739780389,806955560,874130731,941306158,1008481330,1058879029]⟩,
   ⟨12,1,[135268614,168889354,219287309,252908304,320083476,387258647,454433818,538386461,639116065,723068452,773466663,874196267,941371694,1008547122,1075721782]⟩,
   ⟨13,1,[101844742,152242952,202641164,269816592,336991764,387389975,488119835,588849695,689579555,790309415,874262059,958214703,1025390131]⟩,
   ⟨14,1,[135596807,202772236,269947920,353900565,421076249,555360542,672867874,790374951,874327851,975057968,1059010101]⟩,
   ⟨15,1,[68552455,152505352,219681037,286856722,387586839,505094172,639378721,756886310,891170860,991900977,1075852854]⟩]
private theorem rows_1_2_ok : rows_1_2.all (rowCheck Height2307Companion.rule1 22936125407937435) = true := by decide +kernel

theorem rate_1 : LowJoinCompanion.rateFold Height2307Companion.rule1 = 22936125407937435 := by
  apply le_antisymm
  · apply upper_of_rows (rows_1_0 ++ rows_1_1 ++ rows_1_2)
    · decide +kernel
    · simp only [List.all_append,rows_1_0_ok,rows_1_1_ok,rows_1_2_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨15,7,1⟩
    have h : 22936125407937435 ≤ rateAt Height2307Companion.rule1 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule1 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert02. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_2_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624,991245106,1041642804,1075263286,1108884024,1159281723,1192902461,1243300416,1276921155,1310542150,1377717322,1411338573,1461736786,1512135510,1579311452,1629710178,1696886632,1764063344,1831238777]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160,1008087858,1041708596,1092106295,1125726777,1159347515,1209745470,1260143425,1293764420,1344162632,1394560844,1444959312,1495357781,1562533722,1612932704,1680108903,1747285614,1814461559]⟩]
private theorem rows_2_0_ok : rows_2_0.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_1 : List Row :=
  [⟨5,1,[71426,402790424,419633433,436476442,470162203,503782428,520625437,554245662,571088671,604708896,621552161,688726819,705569828,722412837,739256102,789653544,823274025,856894507,907291949,924135214,957755696,1008153650,1058551349,1092172087,1142569786,1176190524,1209811519,1276986691,1327384902,1377783114,1428181582,1478580051,1545755992,1596154974,1663331429,1730508141,1814461558]⟩,
   ⟨6,1,[70659,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598704,1024996403,1058617141,1109014840,1142635578,1193033789,1260208961,1293829956,1361005384,1394626636,1461802577,1528978519,1596154461,1646553699,1713730411,1797684340]⟩]
private theorem rows_2_1_ok : rows_2_1.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_2 : List Row :=
  [⟨7,1,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974664240,1025061939,1058682677,1109080632,1159478843,1226654015,1260275010,1327450694,1377848907,1445024847,1512200789,1562599771,1629775970,1713729897,1780906866,1864858748]⟩,
   ⟨8,1,[67844,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506993,1025127731,1075525686,1125923641,1176321852,1243497280,1293895748,1361071177,1411469901,1478645843,1545822041,1612998240,1680174951,1764129392,1848081531]⟩]
private theorem rows_2_2_ok : rows_2_2.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_3 : List Row :=
  [⟨9,1,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572785,1041970740,1092368695,1159544122,1209942334,1260340546,1327516230,1394692171,1461868113,1529044311,1596220766,1663397222,1747351662,1848081529]⟩,
   ⟨10,1,[118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991638321,1058813748,1109211960,1176387388,1243562816,1293961284,1361137225,1445090383,1512266581,1579443036,1663396964,1730573933,1814527095]⟩]
private theorem rows_2_3_ok : rows_2_3.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_4 : List Row :=
  [⟨6,2,[70658,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598704,1024996403,1058617141,1109014840,1142635578,1193033789,1260208961,1293829956,1361005384,1394626636,1461802577,1528978519,1596154461,1646553699,1713730411,1797684340]⟩,
   ⟨7,2,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974664240,1025061939,1058682677,1109080632,1159478843,1226654015,1260275010,1327450694,1377848907,1445024847,1512200789,1562599771,1629775970,1713729897,1780906866,1864858748]⟩]
private theorem rows_2_4_ok : rows_2_4.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_5 : List Row :=
  [⟨8,2,[67843,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506993,1025127731,1075525686,1125923641,1176321852,1243497280,1293895748,1361071177,1411469901,1478645843,1545822041,1612998240,1680174951,1764129392,1848081531]⟩,
   ⟨9,2,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572785,1041970740,1092368695,1159544122,1209942334,1260340546,1327516230,1394692171,1461868113,1529044311,1596220766,1663397222,1747351662,1848081529]⟩]
private theorem rows_2_5_ok : rows_2_5.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_6 : List Row :=
  [⟨10,2,[84411396,118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991638321,1058813748,1109211960,1176387388,1243562816,1293961284,1361137225,1445090383,1512266581,1579443036,1663396964,1730573933,1814527095]⟩,
   ⟨9,3,[67306243,100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572785,1041970740,1092368695,1159544122,1209942334,1260340546,1327516230,1394692171,1461868113,1529044311,1596220766,1663397222,1747351662,1848081529]⟩]
private theorem rows_2_6_ok : rows_2_6.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

private def rows_2_7 : List Row :=
  [⟨10,3,[84411396,118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991638321,1058813748,1109211960,1176387388,1243562816,1293961284,1361137225,1445090383,1512266581,1579443036,1663396964,1730573933,1814527095]⟩]
private theorem rows_2_7_ok : rows_2_7.all (rowCheck Height2307Companion.rule2 25256969642453783) = true := by decide +kernel

theorem rate_2 : LowJoinCompanion.rateFold Height2307Companion.rule2 = 25256969642453783 := by
  apply le_antisymm
  · apply upper_of_rows (rows_2_0 ++ rows_2_1 ++ rows_2_2 ++ rows_2_3 ++ rows_2_4 ++ rows_2_5 ++ rows_2_6 ++ rows_2_7)
    · decide +kernel
    · simp only [List.all_append,rows_2_0_ok,rows_2_1_ok,rows_2_2_ok,rows_2_3_ok,rows_2_4_ok,rows_2_5_ok,rows_2_6_ok,rows_2_7_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨15,7,2⟩
    have h : 25256969642453783 ≤ rateAt Height2307Companion.rule2 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule2 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert03. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_3_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624,991245106,1041642548]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160,1008087858,1041708084]⟩]
private theorem rows_3_0_ok : rows_3_0.all (rowCheck Height2307Companion.rule3 7276464170140378) = true := by decide +kernel

theorem rate_3 : LowJoinCompanion.rateFold Height2307Companion.rule3 = 7276464170140378 := by
  apply le_antisymm
  · apply upper_of_rows (rows_3_0)
    · decide +kernel
    · simp only [List.all_append,rows_3_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨26,4,1⟩
    have h : 7276464170140378 ≤ rateAt Height2307Companion.rule3 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule3 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert04. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_4_0 : List Row :=
  [⟨3,1,[67329]⟩,
   ⟨4,1,[67330]⟩,
   ⟨5,1,[67330]⟩,
   ⟨6,1,[67331]⟩,
   ⟨7,1,[67331]⟩,
   ⟨8,1,[67332]⟩,
   ⟨9,1,[100926724,117769990]⟩,
   ⟨10,1,[118032133]⟩]
private theorem rows_4_0_ok : rows_4_0.all (rowCheck Height2307Companion.rule4 16025335244425003) = true := by decide +kernel

theorem rate_4 : LowJoinCompanion.rateFold Height2307Companion.rule4 = 16025335244425003 := by
  apply le_antisymm
  · apply upper_of_rows (rows_4_0)
    · decide +kernel
    · simp only [List.all_append,rows_4_0_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨7,8,1⟩
    have h : 16025335244425003 ≤ rateAt Height2307Companion.rule4 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule4 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert05. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_5_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160]⟩,
   ⟨5,1,[71426,402790424,419633433,436476442,470162203,503782428,520625437,554245662,571088671,604708896,621552161,688726819,705569828,722412837,739256102,789653544,823274025,856894507,907291949,924135214,957755696]⟩,
   ⟨6,1,[70659,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598448]⟩]
private theorem rows_5_0_ok : rows_5_0.all (rowCheck Height2307Companion.rule5 25256969642453783) = true := by decide +kernel

private def rows_5_1 : List Row :=
  [⟨7,1,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974663984]⟩,
   ⟨8,1,[67844,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506737]⟩,
   ⟨9,1,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572273]⟩,
   ⟨10,1,[118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991637809]⟩]
private theorem rows_5_1_ok : rows_5_1.all (rowCheck Height2307Companion.rule5 25256969642453783) = true := by decide +kernel

private def rows_5_2 : List Row :=
  [⟨11,1,[101451013,118294534,151915273,202313228,252710927,286331665,319952404,387127575,454302746,538254877,588652831,655828002,739780389,806955560,874130731,941306158]⟩,
   ⟨12,1,[135268614,168889354,219287309,252908304,320083476,387258647,454433818,538386461,639116065,723068452,773466663,874196267,941371694]⟩,
   ⟨13,1,[101844742,152242952,202641164,269816592,336991764,387389975,488119835,588849695,689579555,790309415,874262059,958214447]⟩,
   ⟨14,1,[135596807,202772236,269947920,353900565,421076249,555360542,672867874,790374951,874327851,975057200]⟩,
   ⟨15,1,[68552455,152505352,219681037,286856722,387586839,505094172,639378721,756886310,891170860,991899953]⟩,
   ⟨16,1,[102238216,169414153,253367311,354097685,488382491,639444513,790506535,908013869]⟩,
   ⟨6,2,[70658,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598448]⟩]
private theorem rows_5_2_ok : rows_5_2.all (rowCheck Height2307Companion.rule5 25256969642453783) = true := by decide +kernel

private def rows_5_3 : List Row :=
  [⟨7,2,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974663984]⟩,
   ⟨8,2,[67843,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506737]⟩,
   ⟨9,2,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572273]⟩,
   ⟨10,2,[84411396,118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991637809]⟩]
private theorem rows_5_3_ok : rows_5_3.all (rowCheck Height2307Companion.rule5 25256969642453783) = true := by decide +kernel

private def rows_5_4 : List Row :=
  [⟨11,2,[101451013,118294534,151915273,202313228,252710927,286331665,319952404,387127575,454302746,538254877,588652831,655828002,739780389,806955560,874130731,941306158]⟩,
   ⟨12,2,[84870405,135268614,168889354,219287309,252908304,320083476,387258647,454433818,538386461,639116065,723068452,773466663,874196267,941371694]⟩,
   ⟨13,2,[101844742,152242952,202641164,269816592,336991764,387389975,488119835,588849695,689579555,790309415,874262059,958214447]⟩,
   ⟨14,2,[85198342,135596807,202772236,269947920,353900565,421076249,555360542,672867874,790374951,874327851,975057200]⟩,
   ⟨15,2,[68552455,152505352,219681037,286856722,387586839,505094172,639378721,756886310,891170860,991899953]⟩,
   ⟨16,2,[102238215,169414153,253367311,354097685,488382491,639444513,790506535,908013869]⟩]
private theorem rows_5_4_ok : rows_5_4.all (rowCheck Height2307Companion.rule5 25256969642453783) = true := by decide +kernel

theorem rate_5 : LowJoinCompanion.rateFold Height2307Companion.rule5 = 25256969642453783 := by
  apply le_antisymm
  · apply upper_of_rows (rows_5_0 ++ rows_5_1 ++ rows_5_2 ++ rows_5_3 ++ rows_5_4)
    · decide +kernel
    · simp only [List.all_append,rows_5_0_ok,rows_5_1_ok,rows_5_2_ok,rows_5_3_ok,rows_5_4_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨15,7,2⟩
    have h : 25256969642453783 ≤ rateAt Height2307Companion.rule5 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule5 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert06. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_6_0 : List Row :=
  [⟨3,1,[65793,66050,66307,66564,66821,67078,67335]⟩,
   ⟨4,1,[66050,66307,66564,66821,67078,67335]⟩,
   ⟨5,1,[66050,66307,66564,66821,67078,67335]⟩,
   ⟨6,1,[66307,66564,66821,67078,67335]⟩,
   ⟨7,1,[66307,66564,66821,67078,67335]⟩,
   ⟨8,1,[66564,66821,67078,67335]⟩,
   ⟨9,1,[100926468,100926725,117769734,117769991]⟩,
   ⟨10,1,[118031621,118031878,118032135]⟩,
   ⟨11,1,[101451013,118294022,118294279]⟩,
   ⟨12,1,[135267846,135268103]⟩,
   ⟨13,1,[101844486,101844743]⟩,
   ⟨14,1,[135595783]⟩,
   ⟨15,1,[68552455]⟩,
   ⟨16,1,[]⟩,
   ⟨17,1,[]⟩,
   ⟨18,1,[]⟩,
   ⟨6,2,[66050,66307,66564,66821,67078,67335]⟩,
   ⟨7,2,[66307,66564,66821,67078,67335]⟩,
   ⟨8,2,[66307,66564,66821,67078,67335]⟩,
   ⟨9,2,[100926468,100926725,117769734,117769991]⟩,
   ⟨10,2,[84411396,118031621,118031878,118032135]⟩,
   ⟨11,2,[101451013,118294022,118294279]⟩,
   ⟨12,2,[84870405,135267846,135268103]⟩,
   ⟨13,2,[101844486,101844743]⟩,
   ⟨14,2,[85198342,135595783]⟩,
   ⟨15,2,[68552455]⟩,
   ⟨16,2,[102237959]⟩,
   ⟨17,2,[]⟩,
   ⟨18,2,[]⟩,
   ⟨9,3,[67306243,100926468,100926725,117769734,117769991]⟩,
   ⟨10,3,[84411396,118031621,118031878,118032135]⟩,
   ⟨11,3,[101450756,101451013,118294022,118294279]⟩]
private theorem rows_6_0_ok : rows_6_0.all (rowCheck Height2307Companion.rule6 6571069410508662) = true := by decide +kernel

private def rows_6_1 : List Row :=
  [⟨12,3,[84870405,135267846,135268103]⟩,
   ⟨13,3,[101844229,101844486,101844743]⟩,
   ⟨14,3,[85198342,135595783]⟩,
   ⟨15,3,[68552198,68552455]⟩,
   ⟨16,3,[102237959]⟩,
   ⟨17,3,[135923463]⟩,
   ⟨18,3,[]⟩,
   ⟨12,4,[84870148,84870405,135267846,135268103]⟩,
   ⟨13,4,[101844229,101844486,101844743]⟩,
   ⟨14,4,[85198085,85198342,135595783]⟩,
   ⟨15,4,[68552198,68552455]⟩,
   ⟨16,4,[102237702,102237959]⟩,
   ⟨17,4,[135923463]⟩,
   ⟨18,4,[102434567]⟩]
private theorem rows_6_1_ok : rows_6_1.all (rowCheck Height2307Companion.rule6 6571069410508662) = true := by decide +kernel

theorem rate_6 : LowJoinCompanion.rateFold Height2307Companion.rule6 = 6571069410508662 := by
  apply le_antisymm
  · apply upper_of_rows (rows_6_0 ++ rows_6_1)
    · decide +kernel
    · simp only [List.all_append,rows_6_0_ok,rows_6_1_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨3,8,2⟩
    have h : 6571069410508662 ≤ rateAt Height2307Companion.rule6 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule6 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

/- Transported from Checkpoint.LowJoinCompanionCert07. -/
section PackedOriginalSource

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace LowJoinCompanionEnvelope

private def rows_7_0 : List Row :=
  [⟨3,1,[72705,520232221,537140766,570760991,587604000,621224225,654844450,671752995,705373476,738993702,772613927,789456936,823077161,839920426,890317868,907161133,940781359,957624624,991245106,1041642804,1075263286,1108884024]⟩,
   ⟨4,1,[72194,469965595,486808604,520428829,537271838,570892063,604577824,621421089,671818531,705438756,722281765,739124774,772744999,789588264,839985706,856828971,907226669,957624111,957690160,1008087858,1041708596,1092106295,1125726777]⟩,
   ⟨5,1,[71426,402790424,419633433,436476442,470162203,503782428,520625437,554245662,571088671,604708896,621552161,688726819,705569828,722412837,739256102,789653544,823274025,856894507,907291949,924135214,957755696,1008153650,1058551349,1092172087,1142569530]⟩,
   ⟨6,1,[70659,335680789,352523798,369366807,402987032,419830041,436673050,470293275,503913500,520756509,554376734,571219743,604839968,621683233,688857891,705701156,756098598,772941863,823339305,840182570,890580268,924200750,974598704,1024996403,1058617141,1109014840,1142635066]⟩]
private theorem rows_7_0_ok : rows_7_0.all (rowCheck Height2307Companion.rule7 22936125407937435) = true := by decide +kernel

private def rows_7_1 : List Row :=
  [⟨7,1,[69379,251793680,285413906,302256915,319099924,335942933,369563158,369628951,403249432,436869658,470489883,504110108,520953373,571350815,604971296,655368738,688989219,722609445,756229926,806627624,840248106,890645804,924266286,974664240,1025061939,1058682677,1109080632]⟩,
   ⟨8,1,[67844,167905802,184749067,218369293,235212558,252055568,268898577,285741842,319362068,336205333,386602775,420223256,437066266,470686747,537861405,554704670,605102368,655500066,705897508,722740773,773138727,857090858,890711340,924332078,991506993,1025127731,1075525686,1125923385]⟩,
   ⟨9,1,[100926724,117769990,151390472,168233738,185077004,235474446,235540495,269160977,302781459,353179157,386799639,420420121,487594779,504438044,554835742,605233440,655631138,706029092,773204007,823601705,857222443,924397614,991572785,1041970740,1092368695,1159543354]⟩]
private theorem rows_7_1_ok : rows_7_1.all (rowCheck Height2307Companion.rule7 22936125407937435) = true := by decide +kernel

private def rows_7_2 : List Row :=
  [⟨10,1,[118032133,151652616,168495882,202116620,252514319,286134801,302978067,353376021,420550936,454171418,504569372,588521503,638919201,689317155,756492070,806890024,874065195,941240366,991638321,1058813748,1109211704]⟩,
   ⟨11,1,[101451013,118294534,151915273,202313228,252710927,286331665,319952404,387127575,454302746,538254877,588652831,655828002,739780389,806955560,874130731,941306158,1008481330,1058879541,1126054457]⟩,
   ⟨12,1,[135268614,168889354,219287309,252908304,320083476,387258647,454433818,538386461,639116065,723068452,773466663,874196267,941371694,1008547122,1075722806]⟩,
   ⟨13,1,[101844742,152242952,202641164,269816592,336991764,387389975,488119835,588849695,689579555,790309415,874262059,958214703,1025390387,1109342776]⟩,
   ⟨14,1,[135596807,202772236,269947920,353900565,421076249,555360542,672867874,790374951,874327851,975057968,1059010869,1159739962]⟩]
private theorem rows_7_2_ok : rows_7_2.all (rowCheck Height2307Companion.rule7 22936125407937435) = true := by decide +kernel

theorem rate_7 : LowJoinCompanion.rateFold Height2307Companion.rule7 = 22936125407937435 := by
  apply le_antisymm
  · apply upper_of_rows (rows_7_0 ++ rows_7_1 ++ rows_7_2)
    · decide +kernel
    · simp only [List.all_append,rows_7_0_ok,rows_7_1_ok,rows_7_2_ok,Bool.and_self]
  · let witness : K1_13.Shape := ⟨15,7,1⟩
    have h : 22936125407937435 ≤ rateAt Height2307Companion.rule7 witness := by decide +kernel
    exact h.trans (lower_of_one Height2307Companion.rule7 witness (by unfold Height2307Companion.legal; decide)
      ⟨by decide,by decide,by decide⟩)
end LowJoinCompanionEnvelope

end PackedOriginalSource

end Merged_CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4
