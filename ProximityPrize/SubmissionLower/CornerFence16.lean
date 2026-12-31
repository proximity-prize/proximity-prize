import ProximityPrize.SubmissionLower.CapPermit7117
import ProximityPrize.SubmissionLower.WideJourney7117
import ProximityPrize.SubmissionLower.CornerSorted16
import ProximityPrize.SubmissionLower.CornerTick7117
import ProximityPrize.SubmissionLower.JetDeals7117
import ProximityPrize.SubmissionLower.JetExtra7117
import ProximityPrize.SubmissionLower.PeakJourney7114
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.FullRebate
import ProximityPrize.SubmissionLower.PeakPrices7114
import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.RevisedInvoice
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.RevisedService
set_option linter.all false
/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {k u : ℚ} {L : List (Ideal R)}
private theorem cornerJetsHigh (b : AxisBounds P F) (hp : Parent P true) (ht : 20 ≤ degreeG P) :
    thirdJet P ≤ 50000000 := by
  have h₀ := degreeG_nn hp
  have hl : 0 ≤ degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P :=
    add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
      (by norm_num [Lines.A,Lines.B]) h₀)
  have hu : degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P ≤ 17750+89*degreeG P := by
    rw [Lines.A,Lines.B]; linarith only [b.maxI,b.maxJ,h₀,b.width]
  have hh := (axis_index hp h₀).trans (sq_le_sq' (by linarith only [hl,hu]) hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2*degreeG P by linarith only [b.one])
  linarith only [hh,mul_le_mul_of_nonneg_right b.width h₀,b.one,ht]
private theorem cornerExtra (h : AxisSums L P F k) (b : AxisBounds P F)
    (hp : Parent P true) (hk : 0 ≤ k) (hjx : degreeJ P ≤ 11500) (hr : k ≤ 90 ∨ k ≤ 190 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 61) : AxisExtra L := by
  have hs : (planeB F:ℚ) ≤ 2330 := by linarith only [b.seedB,b.maxI]
  rcases hr with hk'|⟨hk',ht,hw⟩
  · constructor
    · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
    · linarith only [h.reverse,mul_le_mul hk' hjx b.reverse (by norm_num),
        b.paired]
    linarith only [h.jets,mul_le_mul hk' (b.jets hp)
      (show 0 ≤ thirdJet P from div_nonneg
        (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
      mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
  · constructor
    · exact h.count.trans ((mul_le_mul hk' hw (degreeG_nn hp) (by norm_num)).trans (by norm_num))
    · linarith only [h.reverse,mul_le_mul hk' hjx b.reverse (by norm_num),
        b.paired]
    linarith only [h.jets,mul_le_mul hk' (cornerJetsHigh b hp ht)
      (show 0 ≤ thirdJet P from div_nonneg
        (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
      mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
end Iris71.Geo
end
end
/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Dual.Sheet} {cv : κ → Curve}
variable {w u v : ℚ} {L : List (Ideal R)} {J : Ideal R}
theorem cornerAxisSum (hp : Parent P true) (pk : Packet72 g s t h) (tc : Tuning72 c h)
    (pr : c.L ≤ 72936) (sub : Γ ⊆ t) (onP : On g s P Γ)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hn : ParentProbe P F)
    (b : AxisBounds P F) (hr : AxisRead P F w) (r : AxisRate w u)
    (hx : θ*(planeX F:ℚ) ≤ v) (hy' : (planeY F:ℚ)+1 ≤ v) (hjx : degreeJ P ≤ 11500) (hv : v/θ ≤ 90 ∨ v/θ ≤ 190 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 61) :
    (Γ.card:ℚ) ≤ u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000 := by
  obtain ⟨Q,N,D₀,a,hn⟩ := hn hy
  obtain ⟨L,hL⟩ := proper_cut hp.prime hn (show dim P = 2+1 from hp.size)
  have hs := axis_sums hp a hL hx hy'
  have h₀ : 0 ≤ v := by linarith only [hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have he := cornerExtra hs b hp (div_nonneg h₀ θ_pos.le) hjx hv
  apply le_trans _ (he.total hs (by linarith only [r.seven]))
  have hl := div_sum hL hp.prime hp.size hn onP
    (fun x hx' => a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
    (price:=axisBill u)
  rw [one_mul] at hl
  apply hl
  intro J hJ Δ hΔ hz
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := hL.has J hJ
  obtain ⟨ht,hk⟩ := he.piece (fun M hM => (hL.has M hM).2.2.2) hJ
  rw [one_mul]
  exact axis_piece pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
private theorem cornerAxisBase {v y i b u : ℚ} (hv : 1 ≤ v) (hy : 10751/2000*v ≤ y)
    (hi : i ≤ 1171/1000*(y-10751/2000*v)) (hb : b ≤ 18)
    (h : u*Census.scale ≤ 40*v*Census.p*(2/θ*i+b*v)+3500000000000) :
    u ≤ val 8399*(y+35)*y := by
  have hv' : 0 ≤ v := by linarith only [hv]
  have hy' : 0 ≤ y := by linarith only [hv,hy]
  have hm : 2/θ*i+b*v ≤ 714/100*y-203/10*v := by
    rw [θ];linarith only [mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
  have hp := mul_le_mul_of_nonneg_left hm hv'
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,sq_nonneg (714*y-4060*v),hy,hv,(show (50:ℚ) ≤ 2*y^2 by nlinarith only [hv,hy])]
end Iris71.Geo
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
variable {p : Tariff} {w : Span} {e : Entry} {k l u cap top q : ℕ} {m : Program} {x : Part} {v y : ℕ}

def cornerSupplement (a : Price) (k l u upper : ℕ) : Price :=
  let fee := if k=9 then 417619641 else 265*unit
  let sz := max (portion unit fee) (portion a.q (upper*500000))
  let b := max a.direct (u+times (l/2) sz)
  {a with direct := b, h := if k=9 then 0 else b, fee := fee}

theorem cornerSupplement_ok (f : Curve p w e k l u cap top q) (c : Component p w e)
    (ht : top = if k=9 then 417619641 else 265*unit) :
    (cornerSupplement (p.direct w k l u cap top q) k l u p.hi).Covers e := by
  let a := p.direct w k l u cap top q
  let sz := max (portion unit top) (portion q (p.hi*500000))
  have b := f.covers c
  have hs : val unit*e.N ≤ e.N := by norm_num [unit,val,rat]
  have hq : e.Q ≤ value (p.hi*500000) := c.pay.trans_eq (by unfold value rat;push_cast;ring)
  have hc : val sz*e.N ≤ 1 := more_portion (portion_bound c.points hs f.population)
    (portion_bound c.points f.child hq)
  have hd : val (max a.direct (u+times (l/2) sz))*e.N ≤ e.H := by
    apply maximum c.points b.direct
    rw [val_add,add_mul]
    have hl := mul_le_mul_of_nonneg_right (times_le (l/2) sz) c.points
    rw [mul_assoc] at hl
    have hv := hl.trans (mul_le_mul_of_nonneg_left hc (val_nn _))
    linarith only [hv,f.under,f.g,val_half l]
  unfold cornerSupplement
  dsimp only
  rw [←ht]
  refine ⟨b.nonneg,b.late,b.child,b.base,?_,hd,b.reverse,b.jet,b.height,f.population,b.first,?_⟩
  · change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hd.trans_eq (f.front (by assumption)).1.symm
  change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N ≤ val (if k=10 then w.h else if k=11 then w.J else w.H)
  split
  · simp only [val_zero,zero_mul]
    exact val_nn _
  exact hd.trans (f.front (by assumption)).2

theorem cornerCurveCover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) : (m.price x k v y).Covers e := by
  by_cases hw : k ≤ 11
  · have hx : ¬k ≤ 3 := by omega
    have hy : ¬k < 9 := by omega
    simp only [Evaluated,if_neg hx,if_neg hy,numbers,if_pos hw] at h
    unfold Program.price
    simp only [if_pos (And.intro hk hw),Sheet.ticket,if_neg hx,if_neg hy,Tariff.curvePrice,if_pos hw]
    exact cornerSupplement_ok h c rfl
  simp only [Program.price,if_neg (show ¬(9 ≤ k ∧ k ≤ 11) by omega)]
  exact h.covers c

def CornerUses (k : ℕ) := k=10 ∨ 12 ≤ k
instance (k : ℕ) : Decidable (CornerUses k) := by unfold CornerUses;infer_instance

def cornerOrdinaryGrade (k : ℕ) (e : Entry) : Entry :=
  {e with family := if k = 10 then .front else e.family}

theorem cornerOrdinaryGrade.other (h : k ≠ 10) : cornerOrdinaryGrade k e = e := by
  simp [cornerOrdinaryGrade,h]

private theorem corner_cover_front {a₀ : Price} (a : a₀.Covers e) (hh : e.h = e.H) :
    (Program.ordinaryPrice 10 a₀).Covers (cornerOrdinaryGrade 10 e) := by
  simp only [Program.ordinaryPrice,if_pos rfl]
  refine ⟨a.nonneg,a.late,a.child,?_,a.left.trans_eq hh,a.direct,a.reverse,?_,
    a.height.trans_eq hh,a.fee,?_,a.second⟩
  · change value 0 * e.N ≤ 0
    simp [value,rat]
  · change value 0 ≤ 0
    exact val_zero.le
  change value 0 * e.N ≤ _
  rw [show value 0 = 0 by norm_num [value,rat],zero_mul]
  exact val_nn _

theorem cornerOrdinaryCover (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    (Program.ordinaryPrice k (m.price x k v y)).Covers (cornerOrdinaryGrade k e) := by
  have a := cornerCurveCover (m:=m) hk h c
  by_cases he : k = 10
  · subst k
    simp only [Evaluated,if_neg (show ¬10 ≤ 3 by decide),if_neg (show ¬10 < 9 by decide)] at h
    have hh : e.h = e.H := (h.front (by decide)).1
    exact corner_cover_front a hh
  rw [cornerOrdinaryGrade.other he,Program.ordinaryPrice,if_neg he]
  exact a

theorem cornerCurveBid (hk : 9 ≤ k) (h : Evaluated m.sheet x k v y e)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.wideBid x k v y) (cornerOrdinaryGrade k e) (if CornerUses k then e.G else 0) := by
  have a := (cornerCurveCover (m:=m) hk h c).applies c.pay
  have aa := (cornerOrdinaryCover (m:=m) hk h c).applies c.pay
  simp only [Program.wideBid,Program.bid,if_neg (show ¬(3 < k ∧ k < 9) by omega),CornerUses]
  split
  · next hu =>
      have hb : value (m.price x k v y).g * e.N ≤ e.g := (cornerCurveCover (m:=m) hk h c).base
      simp only [Evaluated,if_neg (show ¬k ≤ 3 by omega),if_neg (show ¬k < 9 by omega)] at h
      exact apply_extended aa (hb.trans_eq (h.jet (by omega)).1) h.g
  next hu =>
    rw [cornerOrdinaryGrade.other (show k ≠ 10 by omega)]
    exact apply_extended a (by simp [value,rat]) (by simp [value,rat])

theorem cornerAxisBid (hk : 3 < k) (hu : k < 9)
    (h : Axial m.sheet.law (m.sheet.window x) e (m.sheet.book x.tag)
      (m.sheet.law.wideAxisPrice (m.sheet.window x) (m.sheet.book x.tag) (v%16) (v/16)).q)
    (c : Component m.sheet.law (m.sheet.window x) e) :
    Applies (m.wideBid x k v y) e e.G := by
  have ha : (m.sheet.law.wideAxisPrice (m.sheet.window x) (m.sheet.book x.tag) (v%16) (v/16)).Covers e := h.face c
  have a := ha.applies c.pay
  rw [Program.wideBid,if_pos (And.intro hk hu)]
  exact apply_extended a (maximum c.points h.base ((c.share h.debit _).trans h.degree)) h.degree

def cornerPanelOf (c : Concert) : QuotePanel := ⟨c.core.sheet,c.stop,c.scripts⟩

structure CornerLayout (c : Concert) : Prop where
  forest : c.core.sheet.book = boundsCorner
  flags : c.core.flags = flagsCorner
  direct : c.core.screened = false
  index : c.scripts.all (fun s => decide (3 < s.kind → s.kind < 9 → s.first = Corner16.rootOf s.kind)) = true

variable {c : Concert}

theorem cornerMinorPeak {s : Script} {Q : ℕ → Prop} (hs : s ∈ c.scripts) (hd : s.kind ≤ 3)
    (pay : e.Q ≤ rat 200 c.core.sheet.law.hi)
    (h : Assessment c.core.sheet s e Q) : Peak.WideClassified c e 0 := by
  refine Or.inr ⟨s,hs,Q,?_⟩
  rw [Program.forKind_eq _ (by omega)]
  refine ⟨⟨h.split,h.cap,?_,?_⟩,h.start⟩
  · intro p hp
    simp [Program.vacant,Sheet.vacant,hd,not_lt.mpr hd]
  intro p v y hp hy
  have ok := (h.route.prices p v y hp hy).applies pay
  have he : ¬ (9 ≤ s.kind ∧ s.kind ≤ 11) := by omega
  have hh : ¬ (s.kind=10 ∨ 12 ≤ s.kind) := by omega
  simp only [Program.wideBid,Program.bid,Program.price,if_neg he,if_neg hh,
    if_neg (show ¬(3 < s.kind ∧ s.kind < 9) by omega)]
  exact apply_extended ok (by simp [value,rat]) (by simp [value,rat])

theorem cornerMinor (h : Observed (cornerPanelOf c) e) (a : (cornerPanelOf c).well = true)
    (hk : k ∈ kinds) (hu : k ≤ 3) (f : FixedCase (cornerPanelOf c).sheet.law e k) : WideClassified c e 0 := by
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hk
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine cornerMinorPeak (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ v => h.component v
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  exact h.fixed a hw f

theorem cornerSmall (h : Observed (cornerPanelOf c) e) (a : (cornerPanelOf c).well = true)
    (f : Small (cornerPanelOf c).sheet.law.phase e) : WideClassified c e 0 := by
  cases f with
  | front hf he => exact cornerMinor h (k:=1) a (by decide) (by decide) ⟨fun _ => he,by simp,by simp⟩
  | back hf he => exact cornerMinor h (k:=2) a (by decide) (by decide) ⟨by simp,fun _ => he,by simp⟩
  | proper hf he => exact cornerMinor h (k:=3) a (by decide) (by decide) ⟨by simp,by simp,fun _ _ => ⟨hf,he⟩⟩

theorem cornerCurve {s : Script} {P : ℕ → Prop} (hs : s ∈ c.scripts) (hk : 9 ≤ s.kind)
    (f : Assessment (c.core.forKind s.kind).sheet s e P) : WideClassified c (cornerOrdinaryGrade s.kind e) (if CornerUses s.kind then e.G else 0) := by
  have old {x : Part} (hx : x.Holds (c.core.forKind s.kind).sheet s.kind P (cornerOrdinaryGrade s.kind e)) :
      x.Holds (c.core.forKind s.kind).sheet s.kind P e :=
    ⟨hx.order,hx.stop,hx.before,hx.after,hx.path,hx.near,hx.far⟩
  refine Or.inr ⟨s,hs,P,⟨f.split,fun x hx => f.cap x (old hx),?_,?_⟩,
    ⟨f.start.order,f.start.stop,f.start.before,f.start.after,f.start.path,f.start.near,f.start.far⟩⟩
  · intro x hx
    simp [Program.vacant,f.route.occupied (old hx),not_lt.mpr hk]
  exact fun x v y hx hl => cornerCurveBid (m:=(c.core.forKind s.kind)) hk (f.rate x v y (old hx) hl) (f.component x (old hx))


def byKind (c : Concert) (k : Nat) : Concert :=
  {c with core := c.core.forKind k}

theorem frontObs {hcap k : ℕ}
    (obs : Observed (cornerPanelOf (capConcert c hcap)) e)
    (front : k = 11 → 0 < hcap → hcap ≤ 98 → e.family = .front ∧ e.H ≤ 98) :
    Observed (cornerPanelOf (byKind (capConcert c hcap) k)) e := by
  refine ⟨obs.start,obs.stop,obs.count,obs.ceiling,obs.debit,obs.pay,obs.control,obs.degree,
    obs.height,obs.other,obs.low,obs.half,obs.plain,?_⟩
  intro j hj hu
  have hv := obs.rows j hj hu
  let m := (capConcert c hcap).core
  have key : (m.sheet.row 0).start = hcap := by
    by_cases he : hcap = 0
    · subst hcap; rfl
    dsimp only [m]
    rw [capPos c he]
    rfl
  change let w := ((m.forKind k).sheet.row j)
         e.sG ≤ val w.G ∧ e.sH ≤ val (if e.family = .front then w.J else w.H) ∧ e.sJ ≤ val w.J ∧
           e.g ≤ val w.g ∧ e.h ≤ val w.h ∧ e.H ≤ val w.C ∧ e.J ≤ val w.C
  unfold Program.forKind
  rw [key]
  split
  · next hc =>
      obtain ⟨hf,hh⟩ := front hc.1 hc.2.1 hc.2.2
      obtain ⟨hg,he,_,hg',hh',hc₁,hc₂⟩ := hv
      refine ⟨hg,?_,?_,hg',hh',hc₁,hc₂⟩
      · rw [if_pos hf] at he ⊢
        refine le_trans ?_ (val_le.mpr (le_max_right _ _))
        change e.sH ≤ val (min (m.sheet.row j).J (98*unit))
        rw [val_min,val_whole]
        exact le_min he (by simpa [Entry.sH,hf,Family.strongH] using hh)
      · have h₀ : e.sJ = 0 := by simp [Entry.sJ,hf,Family.strongJ]
        rw [h₀]
        exact val_nn _
  exact hv

theorem cornerProfile (h : Observed (cornerPanelOf (byKind c k)) e) (a : (cornerPanelOf (byKind c k)).well = true)
    (u : Profile (cornerPanelOf (byKind c k)).sheet.law e k) : WideClassified c (cornerOrdinaryGrade k e) (if CornerUses k then e.G else 0) := by
  have hk := u.first
  have hl := u.last
  have hmem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script (b:=cornerPanelOf c) a hmem
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup (b:=cornerPanelOf (byKind c s.kind)) a
  refine cornerCurve (c:=c) (e:=e) (P:=fun _ => True) hs hk ⟨?_,?_,?_,?_,?_,?_⟩
  · have hc := (h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
    have hh : e.G ≤ val (2*((cornerPanelOf (byKind c s.kind)).sheet.row (cornerPanelOf (byKind c s.kind)).sheet.n).C) := by
      rw [val_scale];norm_num;linarith only [hc,h.low]
    exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun _ => u.minDegree,fun _ => hh⟩
  · intro i _ h';omega
  · exact fun _ v _ => u.cap (h.window v) h.low
  · intro t _ _ ht;omega
  · exact fun _ v => h.component v
  exact fun _ _ _ hw he => h.direct a u hw he

def AlongCorner (x i : ℕ) : Prop := Path boundsCorner x i ∧ i < 9942

theorem AlongCorner.next {x i : ℕ} (h : AlongCorner x i) (hl : (boundsCorner i).l ≠ 0) :
    AlongCorner x (boundsCorner i).l ∨ AlongCorner x (boundsCorner i).r := by
  have branches := (of_decide_eq_true (allN_eq.mp Corner16.sortedPeak i h.2)).2 hl
  exact (h.1.split hl).imp (fun a => ⟨a,branches.1.1⟩) (fun a => ⟨a,branches.2.1⟩)

structure CornerAlerts (c : Concert) (e : Entry) (tag : ℕ) : Prop where
  third : (flagsCorner tag).testBit 1 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.J ≤ val (c.core.sheet.row j).J
  second : (flagsCorner tag).testBit 2 = true → ∀ j ≤ c.core.sheet.n,
    e.t ≤ val (c.core.sheet.tick j) → e.H ≤ val (c.core.sheet.row j).J
  pair : (flagsCorner tag).testBit 3 = true → c.core.screened = true → val 900001 < e.t

theorem cornerAxis {tag : ℕ} (h : Observed (cornerPanelOf c) e) (ha : (cornerPanelOf c).well = true)
    (cfg : CornerLayout c) (hk : 4 ≤ k) (ht : k ≤ 7)
    (route : Path boundsCorner tag (Corner16.rootOf k))
    (u : PricedAxis c.core.sheet.law (boundsCorner tag) e)
    (alert : CornerAlerts c e tag) : WideClassified c e e.G := by
  have mem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hm,rfl⟩ := QuotePanel.script ha mem
  have hf : s.first = Corner16.rootOf s.kind := (of_decide_eq_true
    (List.all_eq_true.mp cfg.index s hm)) hk (by omega)
  obtain ⟨h₀,ht',_,hc⟩ := QuotePanel.setup ha
  have beginPath : AlongCorner tag s.first := by rw [hf];exact ⟨route,by unfold Corner16.rootOf;split_ifs <;> decide⟩
  have hb (i : ℕ) (hi : AlongCorner tag i) :
      (c.core.sheet.book i).wideReady ∧ PricedAxis c.core.sheet.law (c.core.sheet.book i) e := by
    obtain ⟨hr,hv,_⟩ := Corner16.child hi.1 hi.2
    rw [cfg.forest]
    exact ⟨hr,u.parent h.count hv⟩
  refine Or.inr ⟨s,hm,AlongCorner tag,?_⟩
  rw [Program.forKind_eq _ (by omega)]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i _ _ hi
    rw [cfg.forest]
    exact hi.next
  · intro t _ ht'';omega
  · intro t ht''
    have hw := h.window ht''
    have he := (hb _ ht''.path).2
    have hp := he.possible hw
    have sub := (Corner16.child ht''.path.1 ht''.path.2).2.2
    have hj (hf : (flagsCorner t.tag).testBit 1 = true) :
        (c.core.sheet.book t.tag).J ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.other.trans (alert.third (sub.back hf) t.j ht''.stop ht''.after))
    have hh (hf : (flagsCorner t.tag).testBit 2 = true) :
        (c.core.sheet.book t.tag).H ≤ (c.core.sheet.window t).J :=
      val_le.mp (he.height.trans (alert.second (sub.front hf) t.j ht''.stop ht''.after))
    have hp' (hf : (flagsCorner t.tag).testBit 3 = true) (ha : c.core.screened = true) :
        900001 < (c.core.sheet.window t).time :=
      lt_of_not_ge fun h₀ => (alert.pair (sub.pair hf) ha).not_ge (hw.right.trans (val_le.mpr h₀))
    simp only [Program.vacant,Sheet.vacant,if_neg (show ¬s.kind ≤ 3 by omega),if_pos (show s.kind < 9 by omega),
      hp,Bool.not_true,cfg.flags,Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_false_iff_not]
    <;> simp_all only [Bool.false_eq_true,not_false_eq_true,true_and,not_lt,not_le]
    <;> aesop
  · intro t v y hv hl
    refine cornerAxisBid (m:=c.core) (by omega) (by omega) ?_ (h.component hv)
    have h₁ : ¬ s.kind ≤ 3 := by omega
    have h₂ : s.kind < 9 := by omega
    simp only [Sheet.legal,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
    have ok : Safe c.core.sheet.law (c.core.sheet.book t.tag) (c.core.sheet.window t).r (v%16) (v/16) :=
      hl.imp (fun c => c.1) (fun c => c.2)
    obtain ⟨hr,he⟩ := hb _ hv.path
    refine ⟨?_,he.limit,he.degree,
      he.height,he.other,he.base,he.front,he.reverse,he.wideJet hr (h.window hv),he.wideFrontCap hr (h.window hv)⟩
    by_cases hz : (c.core.sheet.book t.tag).z = 0
    · simp only [Tariff.wideAxisPrice,if_pos hz]
      exact h.plain.local (w:=c.core.sheet.window t) hc h.count h.debit hv.before (fun _ => val_zero.le)
    exact (he.paid hz).widePay hr.1 hr.2.1 hc h.count h.debit hv.before ok
  exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht').ge,beginPath,fun l => by omega,fun l => by omega⟩
end Iris71.Certificate.Corridor.Auction.Peak
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Corner16
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable {x y a k : ℕ} {N : ℚ}

private theorem cornerOutside27 (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265) (hs : 27 ≤ x+2*y) :
    CoveredPeak x y a k N := by
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht27 : x+2*y ≤ 27
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge27
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band27,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(25:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 25 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 28*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(28*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band27] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht28 : x+2*y ≤ 28
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge28
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band28,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(26:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 26 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 29*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(29*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band28] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht29 : x+2*y ≤ 29
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge29
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band29,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(27:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 27 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 30*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(30*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band29] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht30 : x+2*y ≤ 30
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge30
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band30,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(28:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 28 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 31*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(31*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band30] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht31 : x+2*y ≤ 31
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge31
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band31,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(29:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 29 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 32*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(32*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band31] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht32 : x+2*y ≤ 32
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge32
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band32,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(30:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 30 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 33*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(33*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band32] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht33 : x+2*y ≤ 33
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge33
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band33,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(31:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 31 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 34*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(34*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band33] at hf₀; simp [OpenFlags,hf₀]
  obtain ⟨i,hp,hc⟩ := traverse_ok outside
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [outsideRow,val,rat,unit])) (.inl hh),?_⟩
  · change Plane.fee θ (↑(32:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
    rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show numeratorF 32 1 ≤ numeratorF x y by unfold numeratorF; omega)
  simp [visible,outsideRow] at hf₀; simp [OpenFlags,hf₀]

theorem cornerRemote (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) (hc : x=6 → y=6 → k ≤ 60 → N ≤ val (Port.Corner16.cornerRate16 k))
    (he19 : x+2*y = 19 → a ≤ 640 → k ≤ 52 → N ≤ val 25400000000) :
    CoveredPeak x y a k N := by
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht18 : x+2*y ≤ 18
  · have eq₁ : x = 6 := by omega
    have eq₂ : y = 6 := by omega
    subst x; subst y
    by_cases h12 : k ≤ 12
    · have rate : N ≤ val 17586610973 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_pos h12] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner0
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 1 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand0] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h24 : k ≤ 24
    · have rate : N ≤ val 20476952265 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_pos h24] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner1
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 13 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand1] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h28 : k ≤ 28
    · have rate : N ≤ val 21900000000 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_neg h24,if_pos h28] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner2a
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 25 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand2a] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h32 : k ≤ 32
    · have rate : N ≤ val 23400000000 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_neg h24,if_neg h28,if_pos h32] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner2b
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 29 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand2b] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h38 : k ≤ 38
    · have rate : N ≤ val 23600000000 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_neg h24,if_neg h28,if_neg h32,if_pos h38] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner3a
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 33 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand3a] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h46 : k ≤ 46
    · have rate : N ≤ val 24000000000 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_neg h24,if_neg h28,if_neg h32,if_neg h38,if_pos h46] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner3b
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 39 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand3b] at open'; simp [OpenFlags,open'] <;> omega
    by_cases h60 : k ≤ 60
    · have rate : N ≤ val 26394948157 := by
        have paid := hc rfl rfl (by omega); simp only [Port.Corner16.cornerRate16,if_neg h12,if_neg h24,if_neg h28,if_neg h32,if_neg h38,if_neg h46,if_pos h60] at paid; exact paid
      obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner4
      obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
      have open' := of_decide_eq_true hf'
      have b := (test.sound ok).1
      refine ⟨7,i,by decide,by decide,hp,
        b.relax (by positivity) b.cls (le_refl _) ha (show 47 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
      simp [visible,cornerBand4] at open'; simp [OpenFlags,open'] <;> omega
    have rate : N ≤ val 26500000000 := hn.trans (by norm_num [val,rat,unit])
    obtain ⟨i,hp,h⟩ := traverse_ok edgeCorner5
    obtain ⟨ok,hf'⟩ := Bool.and_eq_true_iff.mp h
    have open' := of_decide_eq_true hf'
    have b := (test.sound ok).1
    refine ⟨7,i,by decide,by decide,hp,
      b.relax (by positivity) b.cls (le_refl _) ha (show 61 ≤ k by omega) rate (.inr (.inl (le_refl _))),?_⟩
    simp [visible,cornerBand5] at open'; simp [OpenFlags,open'] <;> omega
  by_cases ht19 : x+2*y ≤ 19
  · by_cases ha640 : a ≤ 640
    · by_cases hk52 : k ≤ 52
      · obtain ⟨i,hp,hc⟩ := traverse_ok edge19b52
        obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
        have b := (test.sound hc).1
        refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (he19 (by omega) ha640 hk52) (.inr (.inr ?_)),?_⟩
        · change Plane.fee θ (↑(17:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
          rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
          exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
        · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
          have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
          have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
          change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
        simp [visible,band19b52] at hf₀; simp [OpenFlags,hf₀]
      · obtain ⟨i,hp,hc⟩ := traverse_ok edge19b53
        obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
        have b := (test.sound hc).1
        refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha (show 53 ≤ k by omega) (hn.trans (by norm_num [band19b53,val,rat,unit])) (.inr (.inr ?_)),?_⟩
        · change Plane.fee θ (↑(17:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
          rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
          exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
        · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
          have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
          have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
          change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
        simp [visible,band19b53] at hf₀; simp [OpenFlags,hf₀]; intro _; exact ⟨hy, Or.inl ⟨by omega, by omega⟩⟩
    · obtain ⟨i,hp,hc⟩ := traverse_ok edge19a641
      obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
      have b := (test.sound hc).1
      refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ (show 641 ≤ a by omega) hb (hn.trans (by norm_num [band19a641,val,rat,unit])) (.inr (.inr ?_)),?_⟩
      · change Plane.fee θ (↑(17:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
        rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast (show numeratorF 17 1 ≤ numeratorF x y by unfold numeratorF; omega)
      · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
        have hv : numeratorF x y ≤ 20*28896 := by unfold numeratorF; omega
        have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
        change (numeratorF x y:ℚ) ≤ ↑(20*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
      simp [visible,band19a641] at hf₀; simp [OpenFlags,hf₀]; intro _; omega
  by_cases ht20 : x+2*y ≤ 20
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge20
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band20,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(18:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 18 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 21*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(21*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band20] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht21 : x+2*y ≤ 21
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge21
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band21,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(19:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 19 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 22*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(22*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band21] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht22 : x+2*y ≤ 22
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge22
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band22,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(20:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 20 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 23*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(23*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band22] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht23 : x+2*y ≤ 23
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge23
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band23,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(21:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 21 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 24*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(24*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band23] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht24 : x+2*y ≤ 24
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge24
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band24,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(22:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 22 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 25*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(25*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band24] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht25 : x+2*y ≤ 25
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge25
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band25,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(23:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 23 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 26*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(26*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band25] at hf₀; simp [OpenFlags,hf₀]
  by_cases ht26 : x+2*y ≤ 26
  · obtain ⟨i,hp,hc⟩ := traverse_ok edge26
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc; obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,b.relax (by positivity) (by rw [hf]; exact b.cls) ?_ ha hb (hn.trans (by norm_num [band26,val,rat,unit])) (.inr (.inr ?_)),?_⟩
    · change Plane.fee θ (↑(24:ℕ)) (↑(1:ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 24 1 ≤ numeratorF x y by unfold numeratorF; omega)
    · apply le_trans _ (Nat.cast_le.mpr hh); rw [fee_num]
      have hv : numeratorF x y ≤ 27*28896 := by unfold numeratorF; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv; norm_num [θ]
      change (numeratorF x y:ℚ) ≤ ↑(27*28896:ℕ) at hq; norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq; linarith only [hq]
    simp [visible,band26] at hf₀; simp [OpenFlags,hf₀]
  exact cornerOutside27 hy hx ha hb hn (by omega)

open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo.Ruling Iris71.Geo.Flow
variable {P : Ideal R} {F : R} {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

private theorem cash16 {N : ℚ} {n : ℕ} (hc : N*Census.scale ≤ Γ.card) (q : Γ.card ≤ n*10000000) :
    N ≤ Dual.val n := by
  have hq : (Γ.card:ℚ) ≤ (n:ℚ)*10000000 := by exact_mod_cast q
  have h1 := hc.trans hq
  unfold Census.scale at h1
  unfold Dual.val rat Dual.unit
  linarith only [h1]

private theorem round_bound16 (x : ℕ) : x ≤ ((x + 9999999) / 10000000) * 10000000 := by omega

-- 97-box edge19 (x+2y=19, a<=640, b<=52, rate=254) Sea.Cue certificate
private def e19Ticket (i : ℕ) : Ticket := match i with
  | 0 => ⟨17,1,1,640,1,7,25400000000⟩
  | 1 => ⟨17,1,1,640,8,13,25400000000⟩
  | 2 => ⟨17,1,1,640,14,26,25400000000⟩
  | 3 => ⟨17,1,1,640,27,52,25400000000⟩
  | 4 => ⟨15,2,1,640,1,4,25400000000⟩
  | 5 => ⟨15,2,1,640,5,7,25400000000⟩
  | 6 => ⟨15,2,1,640,8,13,25400000000⟩
  | 7 => ⟨15,2,1,640,14,26,25400000000⟩
  | 8 => ⟨15,2,1,640,27,52,25400000000⟩
  | 9 => ⟨13,3,1,640,1,2,25400000000⟩
  | 10 => ⟨13,3,1,640,3,4,25400000000⟩
  | 11 => ⟨13,3,1,640,5,7,25400000000⟩
  | 12 => ⟨13,3,1,640,8,13,25400000000⟩
  | 13 => ⟨13,3,1,640,14,26,25400000000⟩
  | 14 => ⟨13,3,1,640,27,39,25400000000⟩
  | 15 => ⟨13,3,1,640,40,52,25400000000⟩
  | 16 => ⟨11,4,1,640,1,1,25400000000⟩
  | 17 => ⟨11,4,1,640,2,2,25400000000⟩
  | 18 => ⟨11,4,1,640,3,4,25400000000⟩
  | 19 => ⟨11,4,1,640,5,7,25400000000⟩
  | 20 => ⟨11,4,1,640,8,13,25400000000⟩
  | 21 => ⟨11,4,1,640,14,20,25400000000⟩
  | 22 => ⟨11,4,1,640,21,26,25400000000⟩
  | 23 => ⟨11,4,1,640,27,33,25400000000⟩
  | 24 => ⟨11,4,1,640,34,39,25400000000⟩
  | 25 => ⟨11,4,1,640,40,46,25400000000⟩
  | 26 => ⟨11,4,1,640,47,52,25400000000⟩
  | 27 => ⟨9,5,1,20,1,1,25400000000⟩
  | 28 => ⟨9,5,1,20,2,2,25400000000⟩
  | 29 => ⟨9,5,1,20,3,4,25400000000⟩
  | 30 => ⟨9,5,1,20,5,7,25400000000⟩
  | 31 => ⟨9,5,1,20,8,13,25400000000⟩
  | 32 => ⟨9,5,1,20,14,20,25400000000⟩
  | 33 => ⟨9,5,1,20,21,26,25400000000⟩
  | 34 => ⟨9,5,1,20,27,33,25400000000⟩
  | 35 => ⟨9,5,1,20,34,39,25400000000⟩
  | 36 => ⟨9,5,1,20,40,46,25400000000⟩
  | 37 => ⟨9,5,1,20,47,52,25400000000⟩
  | 38 => ⟨9,5,21,640,1,1,25400000000⟩
  | 39 => ⟨9,5,21,640,2,2,25400000000⟩
  | 40 => ⟨9,5,21,640,3,4,25400000000⟩
  | 41 => ⟨9,5,21,640,5,7,25400000000⟩
  | 42 => ⟨9,5,21,640,8,13,25400000000⟩
  | 43 => ⟨9,5,21,640,14,20,25400000000⟩
  | 44 => ⟨9,5,21,640,21,26,25400000000⟩
  | 45 => ⟨9,5,21,640,27,33,25400000000⟩
  | 46 => ⟨9,5,21,640,34,39,25400000000⟩
  | 47 => ⟨9,5,21,640,40,46,25400000000⟩
  | 48 => ⟨9,5,21,640,47,52,25400000000⟩
  | 49 => ⟨7,6,1,20,1,1,25400000000⟩
  | 50 => ⟨7,6,1,20,2,2,25400000000⟩
  | 51 => ⟨7,6,1,20,3,4,25400000000⟩
  | 52 => ⟨7,6,1,20,5,7,25400000000⟩
  | 53 => ⟨7,6,1,20,8,10,25400000000⟩
  | 54 => ⟨7,6,1,20,11,13,25400000000⟩
  | 55 => ⟨7,6,1,20,14,17,25400000000⟩
  | 56 => ⟨7,6,1,20,18,20,25400000000⟩
  | 57 => ⟨7,6,1,20,21,23,25400000000⟩
  | 58 => ⟨7,6,1,20,24,26,25400000000⟩
  | 59 => ⟨7,6,1,20,27,28,25400000000⟩
  | 60 => ⟨7,6,1,20,29,30,25400000000⟩
  | 61 => ⟨7,6,1,20,31,33,25400000000⟩
  | 62 => ⟨7,6,1,20,34,36,25400000000⟩
  | 63 => ⟨7,6,1,20,37,39,25400000000⟩
  | 64 => ⟨7,6,1,20,40,41,25400000000⟩
  | 65 => ⟨7,6,1,20,42,43,25400000000⟩
  | 66 => ⟨7,6,1,20,44,45,25400000000⟩
  | 67 => ⟨7,6,1,20,46,46,25400000000⟩
  | 68 => ⟨7,6,1,20,47,48,25400000000⟩
  | 69 => ⟨7,6,1,20,49,49,25400000000⟩
  | 70 => ⟨7,6,1,20,50,51,25400000000⟩
  | 71 => ⟨7,6,1,20,52,52,25400000000⟩
  | 72 => ⟨7,6,21,640,1,1,25400000000⟩
  | 73 => ⟨7,6,21,640,2,2,25400000000⟩
  | 74 => ⟨7,6,21,640,3,4,25400000000⟩
  | 75 => ⟨7,6,21,640,5,7,25400000000⟩
  | 76 => ⟨7,6,21,640,8,10,25400000000⟩
  | 77 => ⟨7,6,21,640,11,13,25400000000⟩
  | 78 => ⟨7,6,21,640,14,17,25400000000⟩
  | 79 => ⟨7,6,21,640,18,20,25400000000⟩
  | 80 => ⟨7,6,21,640,21,23,25400000000⟩
  | 81 => ⟨7,6,21,640,24,26,25400000000⟩
  | 82 => ⟨7,6,21,640,27,28,25400000000⟩
  | 83 => ⟨7,6,21,640,29,30,25400000000⟩
  | 84 => ⟨7,6,21,640,31,33,25400000000⟩
  | 85 => ⟨7,6,21,640,34,36,25400000000⟩
  | 86 => ⟨7,6,21,640,37,38,25400000000⟩
  | 87 => ⟨7,6,21,640,39,39,25400000000⟩
  | 88 => ⟨7,6,21,640,40,41,25400000000⟩
  | 89 => ⟨7,6,21,640,42,43,25400000000⟩
  | 90 => ⟨7,6,21,640,44,45,25400000000⟩
  | 91 => ⟨7,6,21,640,46,46,25400000000⟩
  | 92 => ⟨7,6,21,640,47,48,25400000000⟩
  | 93 => ⟨7,6,21,640,49,49,25400000000⟩
  | 94 => ⟨7,6,21,640,50,50,25400000000⟩
  | 95 => ⟨7,6,21,640,51,51,25400000000⟩
  | 96 => ⟨7,6,21,640,52,52,25400000000⟩
  | _ => ⟨17,1,1,640,1,1,25400000000⟩
private def e19Cue (i : ℕ) : Sea.Cue := match i with
  | 0 => ⟨3285890,154386,17024570,154473094,717401589,246149519410,317558784,1037,5,false⟩
  | 1 => ⟨3285890,15472,9164617,140000000,1462503758,270317920490,288485376,1037,5,false⟩
  | 2 => ⟨3285890,9635,4579644,170442405,2429130604,224070176176,349618176,1037,5,false⟩
  | 3 => ⟨3285890,6421,2287158,188062611,4428555675,203911349119,384970752,1037,5,false⟩
  | 4 => ⟨1628499,189130,29784208,188062611,340073053,203911349119,384970752,1175,5,false⟩
  | 5 => ⟨1628499,26585,17011784,140000000,787882494,270317920490,288485376,1175,5,false⟩
  | 6 => ⟨1628499,18954,9151831,140000000,1464547018,270317920490,288485376,1175,5,false⟩
  | 7 => ⟨1628499,11804,4566858,207504381,2018628133,185511454584,423960576,1175,5,false⟩
  | 8 => ⟨1628499,8416,2274372,252625327,3354409593,153422725345,514387968,1175,5,false⟩
  | 9 => ⟨1076035,154386,59571183,154473094,205022848,246149519410,317558784,1355,5,false⟩
  | 10 => ⟨1076035,55957,29768860,154473094,410276160,246149519410,317558784,1355,5,false⟩
  | 11 => ⟨1076035,34847,16996437,170442405,654522674,224070176176,349618176,1355,5,false⟩
  | 12 => ⟨1076035,26585,9136483,207504381,1009008394,185511454584,423960576,1355,5,false⟩
  | 13 => ⟨1076035,13514,4551511,188062611,2225372309,203911349119,384970752,1355,5,false⟩
  | 14 => ⟨1076035,7351,3023187,207504381,3049360836,185511454584,423960576,1355,5,false⟩
  | 15 => ⟨1076035,4578,2259024,228956027,3712987095,168727710244,466960384,917,5,false⟩
  | 16 => ⟨799803,176757,119162903,154473094,102493757,246149519410,317558784,1445,5,false⟩
  | 17 => ⟨799803,89854,59558259,140000000,225044974,270317920490,288485376,1445,5,false⟩
  | 18 => ⟨799803,52296,29755936,140000000,450440773,270317920490,288485376,1445,5,false⟩
  | 19 => ⟨799803,32567,16983512,140000000,789194061,270317920490,288485376,1445,5,false⟩
  | 20 => ⟨799803,28446,9123559,207504381,1010437707,185511454584,423960576,425,17,false⟩
  | 21 => ⟨799803,14460,5914078,207504381,1558787023,185511454584,423960576,1445,5,false⟩
  | 22 => ⟨799803,11804,4538587,252625327,1680958249,153422725345,514387968,1033,7,false⟩
  | 23 => ⟨799803,9005,3566017,252625327,2139410792,153422725345,514387968,1033,7,false⟩
  | 24 => ⟨799803,6000,3010262,228956027,2786377717,168727710244,466960384,1201,5,false⟩
  | 25 => ⟨799803,5608,2545120,228956027,3295611586,168727710244,466960384,1123,5,false⟩
  | 26 => ⟨799803,4578,2246100,228956027,3734351525,168727710244,466960384,917,5,false⟩
  | 27 => ⟨21275283,144286,119157388,140000000,112483893,270317920490,288485376,1157,5,false⟩
  | 28 => ⟨21275283,73348,59552743,140000000,225065818,270317920490,288485376,1157,5,false⟩
  | 29 => ⟨21275283,73348,29750421,252625327,256439237,153422725345,514387968,341,17,false⟩
  | 30 => ⟨21275283,26585,16977997,140000000,789450417,270317920490,288485376,1157,5,false⟩
  | 31 => ⟨21275283,21701,9118044,188062611,1110853001,203911349119,384970752,1157,5,false⟩
  | 32 => ⟨21275283,11804,5908563,188062611,1714258872,203911349119,384970752,1157,5,false⟩
  | 33 => ⟨21275283,8416,4533071,188062611,2234424862,203911349119,384970752,1157,5,false⟩
  | 34 => ⟨21275283,6421,3560501,207504381,2589182825,185511454584,423960576,1157,5,false⟩
  | 35 => ⟨21275283,4578,3004747,207504381,3068074629,185511454584,423960576,917,5,false⟩
  | 36 => ⟨21275283,4278,2539604,188062611,3988340915,203911349119,384970752,857,5,false⟩
  | 37 => ⟨21275283,3492,2240585,207504381,4114455839,185511454584,423960576,699,5,false⟩
  | 38 => ⟨634064,144286,119157388,140000000,112483893,270317920490,288485376,1157,5,false⟩
  | 39 => ⟨634064,73348,59552743,140000000,225065818,270317920490,288485376,1157,5,false⟩
  | 40 => ⟨634064,42689,29750421,140000000,450524274,270317920490,288485376,1157,5,false⟩
  | 41 => ⟨634064,26585,16977997,140000000,789450417,270317920490,288485376,1157,5,false⟩
  | 42 => ⟨634064,21701,9118044,207504381,1011048865,185511454584,423960576,1157,5,false⟩
  | 43 => ⟨634064,11804,5908563,188062611,1714258872,203911349119,384970752,1157,5,false⟩
  | 44 => ⟨634064,8416,4533071,207504381,2033673869,185511454584,423960576,1157,5,false⟩
  | 45 => ⟨634064,6421,3560501,207504381,2589182825,185511454584,423960576,1157,5,false⟩
  | 46 => ⟨634064,4898,3004747,188062611,3370934904,203911349119,384970752,981,5,false⟩
  | 47 => ⟨634064,4278,2539604,207504381,3630010047,185511454584,423960576,857,5,false⟩
  | 48 => ⟨634064,3492,2240585,228956027,3743543297,168727710244,466960384,699,5,false⟩
  | 49 => ⟨17724587,189130,119164180,188062611,84998752,203911349119,384970752,965,5,false⟩
  | 50 => ⟨17724587,89854,59559536,188062611,170061878,203911349119,384970752,965,5,false⟩
  | 51 => ⟨17724587,45677,29757213,140000000,450421443,270317920490,288485376,965,5,false⟩
  | 52 => ⟨17724587,30437,16984789,154473094,719081854,246149519410,317558784,965,5,false⟩
  | 53 => ⟨17724587,17714,11875820,154473094,1028430337,246149519410,317558784,965,5,false⟩
  | 54 => ⟨17724587,12630,9124836,154473094,1338484721,246149519410,317558784,965,5,false⟩
  | 55 => ⟨17724587,11032,6967202,170442405,1596703152,224070176176,349618176,965,5,false⟩
  | 56 => ⟨17724587,7865,5915355,170442405,1880623123,224070176176,349618176,965,5,false⟩
  | 57 => ⟨17724587,6870,5137903,207504381,1794270549,185511454584,423960576,965,5,false⟩
  | 58 => ⟨17724587,6870,4539864,252625327,1680485419,153422725345,514387968,965,5,false⟩
  | 59 => ⟨17724587,6870,4212365,188062611,2404541521,203911349119,384970752,965,5,false⟩
  | 60 => ⟨17724587,6421,3928534,188062611,2578266229,203911349119,384970752,965,5,false⟩
  | 61 => ⟨17724587,6870,3567294,228956027,2351285585,168727710244,466960384,689,7,false⟩
  | 62 => ⟨17724587,6000,3266260,228956027,2567991207,168727710244,466960384,689,7,false⟩
  | 63 => ⟨17724587,5608,3011539,228956027,2785196194,168727710244,466960384,689,7,false⟩
  | 64 => ⟨17724587,4898,2862434,207504381,3220611562,185511454584,423960576,965,5,false⟩
  | 65 => ⟨17724587,4578,2727200,207504381,3380312422,185511454584,423960576,917,5,false⟩
  | 66 => ⟨17724587,4578,2603986,207504381,3540260215,185511454584,423960576,917,5,false⟩
  | 67 => ⟨17724587,3998,2546397,207504381,3620326303,185511454584,423960576,801,5,false⟩
  | 68 => ⟨17724587,4278,2438418,228956027,3439823262,168727710244,466960384,857,5,false⟩
  | 69 => ⟨17724587,3998,2387733,207504381,3860895685,185511454584,423960576,801,5,false⟩
  | 70 => ⟨17724587,4278,2292328,228956027,3659043103,168727710244,466960384,613,7,false⟩
  | 71 => ⟨17724587,3998,2247377,207504381,4102021172,185511454584,423960576,801,5,false⟩
  | 72 => ⟨523571,189130,119164180,188062611,84998752,203911349119,384970752,965,5,false⟩
  | 73 => ⟨523571,96144,59559536,188062611,170061878,203911349119,384970752,965,5,false⟩
  | 74 => ⟨523571,45677,29757213,154473094,410436743,246149519410,317558784,965,5,false⟩
  | 75 => ⟨523571,30437,16984789,154473094,719081854,246149519410,317558784,965,5,false⟩
  | 76 => ⟨523571,17714,11875820,154473094,1028430337,246149519410,317558784,965,5,false⟩
  | 77 => ⟨523571,12630,9124836,154473094,1338484721,246149519410,317558784,965,5,false⟩
  | 78 => ⟨523571,11032,6967202,170442405,1596703152,224070176176,349618176,965,5,false⟩
  | 79 => ⟨523571,7865,5915355,188062611,1712290563,203911349119,384970752,965,5,false⟩
  | 80 => ⟨523571,7351,5137903,207504381,1794270549,185511454584,423960576,965,5,false⟩
  | 81 => ⟨523571,6870,4539864,252625327,1680485419,153422725345,514387968,965,5,false⟩
  | 82 => ⟨523571,6870,4212365,207504381,2188506465,185511454584,423960576,965,5,false⟩
  | 83 => ⟨523571,6421,3928534,207504381,2346622948,185511454584,423960576,965,5,false⟩
  | 84 => ⟨523571,6870,3567294,228956027,2351285585,168727710244,466960384,285,17,false⟩
  | 85 => ⟨523571,6421,3266260,228956027,2567991207,168727710244,466960384,371,13,false⟩
  | 86 => ⟨523571,5241,3091977,207504381,2981518956,185511454584,423960576,965,5,false⟩
  | 87 => ⟨523571,4578,3011539,188062611,3363332350,203911349119,384970752,917,5,false⟩
  | 88 => ⟨523571,4898,2862434,207504381,3220611562,185511454584,423960576,965,5,false⟩
  | 89 => ⟨523571,4898,2727200,207504381,3380312422,185511454584,423960576,965,5,false⟩
  | 90 => ⟨523571,4578,2603986,228956027,3221110620,168727710244,466960384,917,5,false⟩
  | 91 => ⟨523571,4278,2546397,207504381,3620326303,185511454584,423960576,857,5,false⟩
  | 92 => ⟨523571,4578,2438418,228956027,3439823262,168727710244,466960384,655,7,false⟩
  | 93 => ⟨523571,3998,2387733,228956027,3512841243,168727710244,466960384,801,5,false⟩
  | 94 => ⟨523571,3998,2339077,228956027,3585913144,168727710244,466960384,801,5,false⟩
  | 95 => ⟨523571,3998,2292328,228956027,3659043103,168727710244,466960384,801,5,false⟩
  | 96 => ⟨523571,3998,2247377,228956027,3732229599,168727710244,466960384,801,5,false⟩
  | _ => ⟨1,1,1,1,1,1,1,1,1,false⟩
private def e19Tilt (i : ℕ) : ℕ := match i with
  | 0 => 1
  | 4 => 1
  | 9 => 1
  | 13 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 74 => 1
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | _ => 0
private def e19Check (i : ℕ) : Bool :=
  if e19Tilt i = 1 then
    @Sea.Cue.fasttiltTest mode (e19Cue i) (e19Ticket i) mode.start 1081
  else
    @Sea.Cue.fasttest mode (e19Cue i) (e19Ticket i) mode.start 1081
private def e19Range (lo n : ℕ) : Bool := allN n (fun j => e19Check (lo + j))
private theorem e19Range_ok {lo n : ℕ} (h : e19Range lo n = true) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + n) :
    e19Check i = true := by
  have h' := allN_eq.mp h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega] at h'
private theorem e19_b0 : e19Range 0 27 = true := by decide +kernel
private theorem e19_b1 : e19Range 27 22 = true := by decide +kernel
private theorem e19_b2 : e19Range 49 23 = true := by decide +kernel
private theorem e19_b3 : e19Range 72 25 = true := by decide +kernel
private theorem e19All {i : ℕ} (hi : i < 97) : e19Check i = true := by
  by_cases h1 : i < 27
  · exact e19Range_ok e19_b0 (by omega) (by omega)
  by_cases h2 : i < 49
  · exact e19Range_ok e19_b1 (by omega) (by omega)
  by_cases h3 : i < 72
  · exact e19Range_ok e19_b2 (by omega) (by omega)
  exact e19Range_ok e19_b3 (by omega) (by omega)
private def e19Off (s : ℕ) : ℕ := match s with | 0 => 0 | 1 => 4 | 2 => 9 | 3 => 16 | 4 => 27 | 5 => 38 | 6 => 49 | 7 => 72 | _ => 0
private def e19Len (s : ℕ) : ℕ := match s with | 0 => 4 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 11 | 5 => 11 | 6 => 23 | 7 => 25 | _ => 0
private def e19X (s : ℕ) : ℕ := match s with | 0 => 17 | 1 => 15 | 2 => 13 | 3 => 11 | 4 => 9 | 5 => 9 | 6 => 7 | 7 => 7 | _ => 17
private def e19Y (s : ℕ) : ℕ := match s with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 5 | 6 => 6 | 7 => 6 | _ => 1
private def e19Al (s : ℕ) : ℕ := match s with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 21 | 6 => 1 | 7 => 21 | _ => 1
private def e19Ah (s : ℕ) : ℕ := match s with | 0 => 640 | 1 => 640 | 2 => 640 | 3 => 640 | 4 => 20 | 5 => 640 | 6 => 20 | 7 => 640 | _ => 640
private def e19CoversSeg (lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: rest =>
    if Nat.ble a lo && Nat.ble lo b then
      if Nat.ble hi b then true
      else e19CoversSeg (b + 1) hi rest
    else e19CoversSeg lo hi rest
private theorem e19CoversSeg_sound {lo hi x : ℕ} {L : List (ℕ × ℕ)}
    (h : e19CoversSeg lo hi L = true) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2 := by
  induction L generalizing lo with
  | nil => simp [e19CoversSeg] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [e19CoversSeg] at h
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, Nat.ble_eq] at hab
      split at h
      · rename_i hhi
        rw [Nat.ble_eq] at hhi
        exact ⟨(a, b), List.mem_cons_self .., by omega, by omega⟩
      · rename_i hhi
        by_cases hxb : x ≤ b
        · exact ⟨(a, b), List.mem_cons_self .., by omega, hxb⟩
        · obtain ⟨q, hq, hq1, hq2⟩ := ih h (by omega)
          exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
    · obtain ⟨q, hq, hq1, hq2⟩ := ih h hx1
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
private theorem e19CoverOk : allN 8 (fun s =>
    allN (e19Len s) (fun j => decide (e19Off s + j < 97 ∧
      (e19Ticket (e19Off s + j)).x = e19X s ∧ (e19Ticket (e19Off s + j)).y = e19Y s ∧
      (e19Ticket (e19Off s + j)).al = e19Al s ∧ (e19Ticket (e19Off s + j)).ah = e19Ah s ∧
      (e19Ticket (e19Off s + j)).rate = 25400000000)) &&
    e19CoversSeg 1 52 ((List.range (e19Len s)).map fun j =>
      ((e19Ticket (e19Off s + j)).bl, (e19Ticket (e19Off s + j)).bh))) = true := by decide +kernel

theorem edge19Price16 (st : @Sea.Site mode g w t h) (hi : h ≤ 1081)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (hy : 1 ≤ planeY F) (hxy : planeY F ≤ planeX F)
    (ha0 : 1 ≤ planeA F) (ha1 : planeA F ≤ 640)
    (hb0 : 1 ≤ planeB F) (hb1 : planeB F ≤ 52)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (h19 : planeX F + 2*planeY F = 19) :
    N ≤ val 25400000000 := by
  have hs : ∃ s < 8, planeX F = e19X s ∧ planeY F = e19Y s ∧ e19Al s ≤ planeA F ∧ planeA F ≤ e19Ah s := by
    by_cases h1 : planeY F = 1
    · exact ⟨0, by decide, by show planeX F = 17; omega, h1, ha0, ha1⟩
    by_cases h2 : planeY F = 2
    · exact ⟨1, by decide, by show planeX F = 15; omega, h2, ha0, ha1⟩
    by_cases h3 : planeY F = 3
    · exact ⟨2, by decide, by show planeX F = 13; omega, h3, ha0, ha1⟩
    by_cases h4 : planeY F = 4
    · exact ⟨3, by decide, by show planeX F = 11; omega, h4, ha0, ha1⟩
    by_cases h5 : planeY F = 5
    · by_cases ha20 : planeA F ≤ 20
      · exact ⟨4, by decide, by show planeX F = 9; omega, h5, ha0, ha20⟩
      · exact ⟨5, by decide, by show planeX F = 9; omega, h5, show 21 ≤ planeA F by omega, ha1⟩
    · have h6 : planeY F = 6 := by omega
      by_cases ha20 : planeA F ≤ 20
      · exact ⟨6, by decide, by show planeX F = 7; omega, h6, ha0, ha20⟩
      · exact ⟨7, by decide, by show planeX F = 7; omega, h6, show 21 ≤ planeA F by omega, ha1⟩
  obtain ⟨s, hs8, hsx, hsy, hsa1, hsa2⟩ := hs
  have hok := Bool.and_eq_true_iff.mp (allN_eq.mp e19CoverOk s hs8)
  obtain ⟨q, hqm, hqb1, hqb2⟩ := e19CoversSeg_sound hok.2 hb0 hb1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hqm
  have hj' : j < e19Len s := List.mem_range.mp hj
  have him := of_decide_eq_true (allN_eq.mp hok.1 j hj')
  let idx := e19Off s + j
  have hck : (if e19Tilt idx = 1 then @Sea.Cue.fasttiltTest mode (e19Cue idx) (e19Ticket idx) mode.start 1081
              else @Sea.Cue.fasttest mode (e19Cue idx) (e19Ticket idx) mode.start 1081) = true :=
    e19All him.1
  have hres := useCue16 (r := e19Ticket idx) (u := e19Cue idx) (tilt := e19Tilt idx)
    st hi hck sub hon p v lt
    (hsx.trans him.2.1.symm) (hsy.trans him.2.2.1.symm)
    (him.2.2.2.1.symm ▸ hsa1) (him.2.2.2.2.1.symm ▸ hsa2) hqb1 hqb2 hn hu hc
    (fun hx4 _ _ => by omega) (fun _ ht => by unfold tinyFee at ht; split at ht <;> omega)
  rwa [him.2.2.2.2.2] at hres


theorem cap_price16 {r : Ticket} (hi : h ≤ 1081) (hs : 0 ≤ m)
    (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : r.covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (j633 : Iris71.Geo.Radial.Sextic.High.Six33 g w t)
    (j71 : Iris71.Geo.Radial.Sextic.High.SevenOne g w t)
    (j7 : Iris71.Geo.Radial.Sextic.High.PeakSeven g w t)
    (j735 : Iris71.Geo.Radial.Sextic.High.Seven35 g w t)
    (j8 : Iris71.Geo.Radial.Sextic.High.PeakEight g w t)
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost mode.start (planeX F) (planeY F) (planeB F))
    (base : N ≤ Dual.val r.rate) : N ≤ Dual.val (discount r) := by
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have cheap (n : ℕ) (q : Γ.card ≤ n*10000000) : N ≤ Dual.val (min r.rate n) := by
    rcases le_total r.rate n with l|l
    · rwa [min_eq_left l]
    rw [min_eq_right l]
    exact cash16 hc q
  have branch {u : Prop} [Decidable u] {x y : ℕ} (a : u → N ≤ Dual.val x)
      (b : N ≤ Dual.val y) : N ≤ Dual.val (if u then x else y) := by
    by_cases h : u
    · rw [if_pos h]; exact a h
    rw [if_neg h]; exact b
  unfold discount
  refine branch ?_ ?_
  · intro u
    refine cheap _ ?_
    have cost := q₄ (hx.trans u.1) (hy.trans u.2)
    exact cost.trans ((Nat.mul_le_mul_left 392000 (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (round_bound16 _))
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pb⟩ := u
    have cap := p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
    rw [show Quintic.Catalog.tightBand h m = true by unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at cap
    have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤ Quintic.Catalog.charge true r.ah r.bh := by
      unfold Quintic.Catalog.charge; split_ifs <;> omega
    apply cheap; rw [mul_assoc]; exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pb⟩ := u
    have cap := p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
    rw [show Quintic.Catalog.tightBand h m = true by unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at cap
    have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤ 980 := by
      simp only [Quintic.Catalog.charge, if_true]; split_ifs <;> decide
    apply cheap
    exact cap.le.trans (by have h := Nat.mul_le_mul_right 100000000000000 mono; omega)
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pb⟩ := u
    have cap := p6 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
    have mono : Sextic.Catalog.charge (planeA F) ≤ Sextic.Catalog.charge r.ah := by
      unfold Sextic.Catalog.charge; split_ifs <;> omega
    apply cheap; rw [mul_assoc]; exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pa,pbl,pbh⟩ := u
    exact cheap 5939000000 (j633 sub hon p v lt (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) (pbl.trans hb) (hb'.trans pbh)).le
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pa,pb⟩ := u
    exact cheap 4800000000 (j71 sub hon p v lt (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans (by omega))).le
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pa,pb⟩ := u
    exact cheap 7100000000 (j7 sub hon p v lt (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans pb)).le
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pa,pbl,pb⟩ := u
    exact cheap 6268000000 (j735 sub hon p v lt (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) (by omega) (hb'.trans (by omega))).le
  refine branch ?_ ?_
  · intro u; obtain ⟨px,py,pa,pb⟩ := u
    exact cheap 12000000000 (j8 sub hon p v lt (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans pb)).le
  refine branch ?_ ?_
  · intro u
    exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound16 _))
  refine branch ?_ ?_
  · intro u
    exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound16 _))
  refine branch ?_ ?_
  · intro u
    refine cheap _ ((q₃ (hy ▸ u.1) (by rw [hx, hy]; exact u.2)).trans ?_)
    letI : Sea.Mode := mode
    exact (small_mono 1032 (planeX F) (planeY F) hb').trans (by rw [hx, hy]; exact round_bound16 _)
  exact base

theorem cornerToForest {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t h) (hi : h ≤ 1081) (hs : 0 ≤ m)
    (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (cornerDesk j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (j633 : Iris71.Geo.Radial.Sextic.High.Six33 g w t)
    (j71 : Iris71.Geo.Radial.Sextic.High.SevenOne g w t)
    (j7 : Iris71.Geo.Radial.Sextic.High.PeakSeven g w t)
    (j735 : Iris71.Geo.Radial.Sextic.High.Seven35 g w t)
    (j8 : Iris71.Geo.Radial.Sextic.High.PeakEight g w t)
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost mode.start (planeX F) (planeY F) (planeB F)) :
    CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N := by
  have paid := deskPrice16 (show j < 4873 from hj) st hi sub hon p v lt cov hn hu hc q₄ q₃
  apply transport hj cov
  intro r hr he
  exact cap_price16 hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₄ q₄₂ q₅₂ j633 j71 j7 j735 j8 q₃ (he.symm ▸ paid)
end Iris71.Certificate.Corridor.Auction.Port.Corner16
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}

variable {ls : List Bin}
theorem cornerSizes (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hp : Surface J) (hm : i.hi ≤ 9000) (he : E ≤ 18)
    (ht : value 900000 < τ) (hh : c.hours J = τ-value 215000) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have hnn (a) (ha : a ∈ c.nodes) :=
    secondProjection.pay_nn s.survey.scale.large (show 0 ≤ value 170000 by norm_num [value,rat])
      (c.nonneg a ha) (c.valid a ha)
  have h := (single_le_sum hnn hj).trans ((max_lt_iff.mp (c.bothList s)).2.le.trans
    (show rat 200 i.hi ≤ 9000/200 by unfold rat; norm_num; linarith only [show (i.hi:ℚ) ≤ 9000 by exact_mod_cast hm]))
  rw [hd,hh] at h
  change (τ-value 215000)*((surfaceJ J+Lines.A*surfaceN J)/(4*Lines.A*Lines.V*E)) ≤ (9000/200) at h
  have ha : 0 < Lines.A := by norm_num [Lines.A]
  have hv : 0 < Lines.V := by norm_num [Lines.V]
  have he' := s.survey.scale.large
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  have h₁ : 0 ≤ surfaceJ J := secondProjection.surf_nn hp
  have h₂ : 0 ≤ surfaceN J := surfaceN_nn hp.size.le
  have hw : 685/100000 ≤ τ-value 215000 := by
    norm_num [value,rat] at ht ⊢
    linarith only [ht]
  have h' := (mul_le_mul_of_nonneg_right hw (add_nonneg h₁ (mul_nonneg ha.le h₂))).trans h
  norm_num [Lines.A,Lines.V,p7000] at h' ⊢
  constructor <;> linarith only [h₁,h₂,h',he]

theorem cornerCartesian (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hp : Surface J) (hm : i.hi ≤ 9000)
    (hM : 5411000 ≤ M) (ht : value 900000 < τ) (hh : c.hours J = τ-value 215000)
    (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (hf : Frame p.sheet.law.phase E) (hg : Γ ⊆ t) (hon : On g w J Γ) :
    Card.Cartesian (surfaceSheet J hp.size.le Γ.card) p.sheet.law.phase E τ := by
  obtain ⟨hH,hn⟩ := cornerSizes s c hj hd hp hm hf.slope ht hh
  have hlate := c.later J hj
  rw [hd,hh] at hlate
  have hstop := c.stop J hj
  rw [hh] at hstop
  have hc := hstop.trans (clock_range s.located.valid).2.2.1
  have hu : τ ≤ value 5411000 := by norm_num [value,rat] at hc ⊢;linarith only [hc]
  have hgap : τ ≤ value 215000+value j.gap := by
    have hs := hc.trans (clock_range s.located.valid').2.2.2
    linarith only [hs]
  have hread := s.survey.reading72 hp hlate (hu.trans (Dual.val_le.mpr hM)) hgap hu ht
  exact hp.cartesian72 hread hH hn hon pk tune hg hf.bound hf.slope ht

end Iris71.Certificate.Corridor.Auction.Sheets
end

namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Bin} {p : QuotePanel} {P : Ideal R} {F : R} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t : Finset K} {e : Entry} {c : Children N C i j} {a : Bounds} {J : Ideal R}

theorem Batch.cornerPanel (u : Batch c g w t E e) (s : Selection N G C E L f (cb0::cornerLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (he : i.hi ≤ 9000) (hM : 5411000 ≤ M)
    (hj : J ∈ u.nodes) (hd : c.dim J = 1) (ht : value 900000 < e.t) :
    Panel72 J p.sheet.law.phase g w (u.fibre J) := by
  have h₀ := c.valid J (u.some hj)
  rw [hd] at h₀
  have hp : Surface J := (h₀.resolve_left (by simp)).2
  have hz := u.time J hj
  obtain ⟨hH,hn⟩ := Sheets.cornerSizes s c (u.some hj) hd hp he frame.slope ht hz
  have cart := Sheets.cornerCartesian s c (u.some hj) hd hp he hM ht hz pk tune frame (u.subset J hj) (u.onCurve J hj)
  refine ⟨hp.prime,hp.size,hp.seeds,hH,hn,u.onCurve J hj,⟨t,h,pk,tune,u.subset J hj⟩,frame.bound,?_⟩
  apply cart.1.mono
  rw [show Dual.val 101000000 = 101/100 by norm_num [Dual.val,rat,Dual.unit]]
  exact cartesian_size72 frame.slope ht

theorem Batch.payCorner (u : Batch c g w t E e) (s : Selection N G C E L f (cb0::cornerLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (ht : i.hi ≤ 9000) (hM : 5411000 ≤ M)
    (srv : Service g w t N C i j E p)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay srv he
  intro J hj hd r hr m hm hm' z hz
  have π := u.cornerPanel s frame tune pk ht hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  have cart := Sheets.cornerCartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'
end Iris71.Certificate.Corridor.Auction
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Atlas71.Last Settlement Auction
open Iris71.Certificate.Interval Iris71.Dual Iris71.Geo.Radial Live72
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M f h d : ℕ} {E z : ℚ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {t Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
variable {P : Ideal R} {F : R} {H : Raw} {r R₀ : Entry} {v : Family} {c : Peak.Concert}
variable {p b : QuotePanel} {D : Interval.Terms E}

theorem corner_gates : Gates72 billCorner := ⟨rfl,rfl⟩
theorem corner_gates0 : Gates72 billCorner0 := ⟨rfl,rfl⟩

def CornerFifthUse (P : Ideal R) (r : Entry) (z : ℚ) :=
  z ≠ 0 → P ≠ ⊥ ∧ z = r.G ∧ baseProjection.Screen mZCorner P ∧ mZCorner.f*z ≤ r.N ∧
    Weak.ZSite baseProjection mZCorner P

structure CornerValueAt (c : Peak.Concert) (P : Ideal R) (r : Entry) (z : ℚ) : Prop where
  grade : AdmitGrade billCorner P r
  site : r.g ≠ 0 → Weak.Site baseProjection billCorner.g P
  extra : CornerFifthUse P r z
  bounded : z ≤ 2*r.H
  route : Peak.WideClassified c r z

def CornerChoiceAt (c : Peak.Concert) (P : Ideal R) (r : Entry) :=
  ∃ (v : Family) (z : ℚ), (P = ⊥ → v = .base) ∧ CornerValueAt c P (WithGrade r v) z

theorem Measured.minorCorner (h : Measured (Peak.cornerPanelOf c) r) (a : (Peak.cornerPanelOf c).well = true)
    (side : val (Peak.cornerPanelOf c).sheet.law.tax.s * r.Q ≤ r.H) {kind : ℕ}
    (hk : kind = 1 ∨ kind = 2) (h₁ : kind = 1 → r.N ≤ val 6000000*r.H)
    (h₂ : kind = 2 → r.N ≤ val 3030000*r.J) :
    Peak.WideClassified c r 0 := by
  have mem : kind ∈ kinds := by rcases hk with rfl|rfl <;> decide
  have hu : kind ≤ 3 := by omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a mem
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup a
  refine Peak.cornerMinorPeak (c:=c) (Q:=fun _ => True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
      h.stop.trans (congrArg Dual.val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ u => ⟨h.count,h.ceiling,u.after,h.pay,side,h.degree,h.height,h.other,h.half⟩
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  refine ⟨h.plain.local (w:=(Peak.cornerPanelOf c).sheet.window t) hc h.count h.debit hw.before (fun _ => val_zero.le),
    ?_,fun hj => inverse_charge h.other (h₂ hj),?_⟩
  · intro hj
    exact inverse_charge h.height ((h₁ hj).trans
      (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
  intro hx hy;omega

theorem Measured.chooseCorner (h : Measured (Peak.cornerPanelOf c) r) (a : (Peak.cornerPanelOf c).well = true)
    (side : r.t < val c.stop → val c.core.sheet.law.tax.s * r.Q ≤ r.H)
    (handle : OpenGroup (Peak.cornerPanelOf c) r → CornerChoiceAt c P r) : CornerChoiceAt c P r := by
  let b := Peak.cornerPanelOf c
  have base (hk : Peak.WideClassified c (WithGrade r .base) 0) : CornerChoiceAt c P r := by
    refine ⟨.base,0,fun _ => rfl,?_,fun h => (h rfl).elim,?_,?_,hk⟩
    · simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
    · exact fun h₀ => (h₀ rfl).elim
    exact mul_nonneg (by norm_num) h.height
  have free (hh : val b.free.q*r.N ≤ r.Q) : CornerChoiceAt c P r := by
    have hv : r.N ≤ Dual.val (265*Dual.unit) := by rw [val_whole];norm_num;exact h.ceiling
    have hz : val 0*r.N=0 := by simp
    have hh' : val 0*r.N ≤ val 0 := hz.le.trans val_zero.ge
    have ok : b.free.Covers (WithGrade r .base) :=
      ⟨h.count,h.stop,hh,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
       val_zero.le,val_zero.le,hv,hh',hh'⟩
    apply base; left
    exact Peak.apply_extended (ok.applies h.pay) (by simp [value,rat]) (by simp [value,rat])
  rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
  · exact free cost
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup a
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine free ?_; simp only [QuotePanel.free]; exact hv
  have hm (v : Family) : Measured (Peak.cornerPanelOf c) (WithGrade r v) :=
    ⟨h.start,h.stop,h.count,h.ceiling,h.debit,h.pay,h.degree,h.height,h.other,h.low,h.half,h.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact base ((hm .base).minorCorner (c:=c) a (side he) (kind:=1) (.inl rfl) (fun _ => hf) (by intro;omega))
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact base ((hm .base).minorCorner (c:=c) a (side he) (kind:=2) (.inr rfl) (by intro;omega) (fun _ => hb))
  exact handle ⟨cost,he,hf,hb⟩

theorem accumulatedCorner {pool : Finset (Ideal R)} {active : Ideal R → Bool} {row : Ideal R → Entry}
    {weights : Ideal R → ℚ} {tab : Layers (value 11130545)}
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (reg : Register N C (14977/1000) i pool active row)
    (inv : Lens.Invoices mgCorner pool id (fun P => (row P).N))
    (ok : ∀ P ∈ pool, CornerFifthUse P (row P) (weights P)) :
    Peak.FifthCorner tab i pool row weights := by
  have ss := s.survey
  have thin := Lens.flight_thin
  have hy : baseProjection.coeff * 3 ≤ mZCorner.Y := by norm_num [baseProjection,mZCorner]
  have hc : baseProjection.Compatible mZCorner (14977/1000) := by
    constructor <;> norm_num [baseProjection,mZCorner,topRate,Dual.V]
  have hz : Lens.Invoices mZCorner pool id (fun P => (row P).N) := inv
  have free : baseProjection.Rebates mZCorner pool id weights := by
    apply Weak.rebates_z (ax:=active)
      (by norm_num [mZCorner,topRate]) (by norm_num [mZCorner]) (by norm_num [mZCorner,Dual.V])
    intro P hp hw
    obtain ⟨hn,he,_,_,site⟩ := ok P hp hw
    exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),site⟩
  apply ss.tightBase s.located.lower (F:=mZCorner)
  apply baseProjection.source_tight (M:=id) (ax:=active) thin hy ss.weights ss.scale hc ss.inside _ _ _ _ _ hz free
  · intro P hp
    by_cases hw : weights P = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ok P hp hw
    rw [he,reg.jet P hp hn]
    exact baseProjection.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp; exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : weights P = 0
    · rw [hw,mul_zero]; exact reg.samples P hp
    exact (ok P hp hw).2.2.2.1
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ok P hp hw
  exact ⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hs,(reg.start P hp hn).1⟩

theorem admitCorner (hv : Admissible72 v P) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) : AdmitGrade billCorner P (WithGrade R₀ v) := by
  have hf := o.2.2.1
  norm_num [Dual.val,Dual.unit,rat] at hf
  obtain ⟨hg,hh⟩ := hv.directions corner_gates
  constructor
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        change 3/100*R₀.G ≤ R₀.N
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      change 303/10000*R₀.H ≤ R₀.N
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

theorem fifthScreenCorner (hv : Admissible72 v P) (h : v.useG = true) :
    baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions corner_gates).1 h
  exact ⟨⟨F,d,p,le_trans (show mZCorner.Y ≤ billCorner.g.Y by norm_num [mZCorner,billCorner,mgCorner]) y⟩,
    Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZCorner.gain*mZCorner.Y ≤ billCorner.g.Y by
      norm_num [mZCorner,billCorner,mgCorner]) y⟩⟩

theorem baseSiteCorner (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billCorner.g P)
    (hr : (WithGrade R₀ v).g ≠ 0) : Weak.Site baseProjection billCorner.g P := by
  have h : v.useG = true := by
    by_contra hn; exact hr (by simp [WithGrade,Entry.g,hn])
  cases v with
  | full =>
    change Iris71.Geo.Classified .full P at hv
    rcases hv with h|⟨F,d,p,hy⟩
    · contradiction
    exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billCorner.g.gain*billCorner.g.Y ≤ topRate by
      norm_num [billCorner,mgCorner,topRate]) hy⟩
  | weak => exact hg rfl
  | _ => contradiction

theorem chooseRawCorner (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (ha : AdmitGrade billCorner P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.WideClassified c (WithGrade R₀ v) z) : CornerChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1; norm_num [Dual.val,Dual.unit,rat] at hf; linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz]; exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFromCorner (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.WideClassified c (WithGrade R₀ v) z) : CornerChoiceAt c P R₀ :=
  chooseRawCorner hp o h (admitCorner hv o h) (baseSiteCorner hv hg) values u

def ordinaryPanelCorner (c : Peak.Concert) : QuotePanel :=
  {Peak.cornerPanelOf c with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCaseCorner {hcap : ℕ} (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P) (ok : (Peak.cornerPanelOf c).well = true)
    (obs : Observed (Peak.cornerPanelOf (Peak.capConcert c hcap)) (WithGrade R₀ v))
    (front : 0 < hcap → hcap ≤ 98 → v = .front → R₀.H ≤ 98)
    (it : Item (ordinaryPanelCorner c) (WithGrade R₀ v)) :
    CornerChoiceAt (Peak.capConcert c hcap) P R₀ := by
  let b := Peak.capConcert c hcap
  have hm : Measured (Peak.cornerPanelOf b) R₀ := Measured.capConcert (c:=c) h hcap
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he; subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFromCorner (c:=b) hp o hm hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.cornerSmall (c:=b) obs ok hs)
  | @curve k hk =>
    have route := Peak.cornerProfile (k:=k) (c:=b)
      (Peak.frontObs (c:=c) (hcap:=hcap) (k:=k) obs (by
        rintro rfl hlo hhi
        exact ⟨hk.kind,front hlo hhi hk.kind⟩)) ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billCorner P (WithGrade R₀ .front) := ⟨fun h => (h rfl).elim,(admitCorner hv o h).2⟩
      change Peak.WideClassified b (WithGrade R₀ .front) R₀.G at route
      exact chooseRawCorner (c:=b) hp o hm hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreenCorner hv rfl⟩) route
    rw [Peak.cornerOrdinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']; simp [face,he]; split_ifs <;> simp
    apply chooseFromCorner (c:=b) hp o hm hv (fun h => (hn h).elim) _ route
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreenCorner hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]; unfold Peak.CornerUses at hu; unfold face; split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
      have hn : R₀.N ≤ Dual.val 0 := charge.limit
      have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
      exact (hp.not_ge (hn.trans val_zero.le)).elim

theorem chooseRawCornerVal (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (ha : AdmitGrade billCorner P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.WideClassified c (WithGrade R₀ v) z) : CornerValueAt c P (WithGrade R₀ v) z := by
  refine ⟨ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1; norm_num [Dual.val,Dual.unit,rat] at hf; linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz]; exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFromCornerVal (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billCorner.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZCorner P ∧ Weak.ZSite baseProjection mZCorner P)
    (u : Peak.WideClassified c (WithGrade R₀ v) z) : CornerValueAt c P (WithGrade R₀ v) z :=
  chooseRawCornerVal hp o h (admitCorner hv o h) (baseSiteCorner hv hg) values u

def ordinaryOutGrade (v : Family) : Family := if v = .weak then .front else v

theorem ordinaryOutGrade_useH (v : Family) : (ordinaryOutGrade v).useH = v.useH := by
  cases v <;> rfl

theorem noAxisCaseCornerVal {hcap : ℕ} (hp : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) R₀)
    (h : Measured (Peak.cornerPanelOf c) R₀) (hv : Admissible72 v P) (ok : (Peak.cornerPanelOf c).well = true)
    (obs : Observed (Peak.cornerPanelOf (Peak.capConcert c hcap)) (WithGrade R₀ v))
    (front : 0 < hcap → hcap ≤ 98 → v = .front → R₀.H ≤ 98)
    (it : Item (ordinaryPanelCorner c) (WithGrade R₀ v)) :
    ∃ z, CornerValueAt (Peak.capConcert c hcap) P (WithGrade R₀ (ordinaryOutGrade v)) z := by
  let b := Peak.capConcert c hcap
  have hm : Measured (Peak.cornerPanelOf b) R₀ := Measured.capConcert (c:=c) h hcap
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he; subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    rw [show ordinaryOutGrade v = v by simp [ordinaryOutGrade, hn]]
    exact ⟨0, chooseFromCornerVal (c:=b) hp o hm hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.cornerSmall (c:=b) obs ok hs)⟩
  | @curve k hk =>
    have route := Peak.cornerProfile (k:=k) (c:=b)
      (Peak.frontObs (c:=c) (hcap:=hcap) (k:=k) obs (by
        rintro rfl hlo hhi
        exact ⟨hk.kind,front hlo hhi hk.kind⟩)) ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billCorner P (WithGrade R₀ .front) := ⟨fun h => (h rfl).elim,(admitCorner hv o h).2⟩
      change Peak.WideClassified b (WithGrade R₀ .front) R₀.G at route
      exact ⟨R₀.G, chooseRawCornerVal (c:=b) hp o hm hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreenCorner hv rfl⟩) route⟩
    rw [Peak.cornerOrdinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']; simp [face,he]; split_ifs <;> simp
    rw [show ordinaryOutGrade v = v by simp [ordinaryOutGrade, hn]]
    refine ⟨if Peak.CornerUses k then R₀.G else 0, chooseFromCornerVal (c:=b) hp o hm hv (fun h => (hn h).elim) ?_ route⟩
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreenCorner hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]; unfold Peak.CornerUses at hu; unfold face; split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
    have hn : R₀.N ≤ Dual.val 0 := charge.limit
    have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
    exact (hp.not_ge (hn.trans val_zero.le)).elim

theorem fullObservationCorner {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured (Peak.cornerPanelOf c) u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 (Peak.cornerPanelOf c) P u) (hv : Eligible72 v P) :
    Observed (Peak.cornerPanelOf c) (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem Regular.cornerItem (q : Regular N C i j g w Γ Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j) (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w Γ h) (limit : i.hi ≤ 9000) (hM : 5411000 ≤ M)
    (srv : Service g w Γ N C i j E p) (cz : CornerLimits M D)
    (boundJ : (postedRow N C i D Δ cut P).J ≤ 1460)
    (a : ParentCase p (WithGrade (postedRow N C i D Δ cut P) v) P) :
    Item p (WithGrade (postedRow N C i D Δ cut P) v) := by
  cases a with
  | small hs => exact .small hs
  | axis hk hu route bound => exact .axis hk hu route bound
  | @curve k b =>
    let e := WithGrade (postedRow N C i D Δ cut P) v
    let B := (q.batch (D:=D) s hp).graded v
    have ep : 0 < e.G := (Dual.val_pos (by decide : 0 < 15000000)).trans_le b.minDegree
    have he := s.survey.scale.large
    have par := (q.sponsor hp hn).1
    rw [b.ordinary] at par
    have hdeg : degreeG P = e.G := by
      simp [e,WithGrade,postedRow,registerRow,hn,b.ordinary,multiplier]
    have hs : Screen B p := ⟨srv,frame,
      fun J hj hd => B.cornerPanel s frame tune pk limit hM hj hd,ep,by
        simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        exact first_half P _ he par⟩
    have hv : Incident B N G C M P L := by
      refine ⟨s.survey,par,ep,hdeg,?_,?_⟩
      · intro J hj
        exact ((mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
      intro r hr
      have hlo : value 215000 < closeTime i N C P :=
        (show value 215000 < value 900000 by norm_num [value,rat]).trans hr.1
      have ht : r ≤ closeTime i N C P - value 215000 := hr.2.2
      rw [closeTime,if_neg hn] at hlo ht
      rcases lt_max_iff.mp hlo with u|u
      · exact (lt_irrefl _ u).elim
      rw [max_eq_right u.le] at ht
      linarith only [ht]
    have hw : Widths P e := by
      refine ⟨b.view,?_,?_,(boundJ.trans (by norm_num))⟩
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeI P ≤ 4*Lines.B*(1*(degreeG P/2 + degreeI P/(4*Lines.B)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.B ≠ 0 by norm_num [Lines.B])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.B])
          (div_nonneg (degreeG_nn par) (by norm_num)))
      · simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
        change degreeJ P ≤ 4*Lines.A*(1*(degreeG P/2 + degreeJ P/(4*Lines.A)))
        rw [one_mul,mul_add,mul_div_cancel₀ _ (show 4*Lines.A ≠ 0 by norm_num [Lines.A])]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num [Lines.A])
          (div_nonneg (degreeG_nn par) (by norm_num)))
    apply Item.curve (b.profile hv hs hw _)
    simp only [e,WithGrade,postedRow,registerRow,ite_eq_right hn,b.ordinary]
    exact second_half P _ he par

theorem Regular.allowanceCorner (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    let y := postedRow N C i D Δ cut P
    y.N*Settlement.scale+586300000000*y.H+41700000000*y.J ≤ (fiber Δ (home N C i cut) P).card := by
  let y := postedRow N C i D Δ cut P
  have ha : 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A := by
    apply sum_nonneg
    intro A hA
    have hc := q.kid (mem_filter.mp hA).1
    unfold adjustment
    split
    · exact surfaceLoss_nn hc.2.2.1
    next hn =>
      have hd := (hc.2.2.2.resolve_right (fun h => hn h.1)).2.size
      have h₁ : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
      have h₂ := lineN_nn hd.le
      have h₃ := lineH_nn hd.le
      have h₄ : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        have h₅ := (seated N C i A).low q.time hc.1 hc.2.2.1
        norm_num [timeL,lastAt,value,rat] at h₅ ⊢; linarith only [h₅]
      unfold lineError; positivity
  have hb : 0 ≤ y.H := by
    simp only [y,postedRow,registerRow,ite_eq_right hn]
    exact firstProjection.actual_nn s.survey.scale.large (q.sponsor hp hn).1
  have hy : 0 < y.N := (mul_nonneg (Dual.val_nn _) hb).trans_lt o.2.2.1
  have hv : reserveAt E P = 586300000000*y.H + 41700000000*y.J := by
    simp only [y,postedRow,registerRow,reserveAt,posted,ite_eq_right hn]
  have hc : 586300000000*y.H + 41700000000*y.J ≤ max 0 (chargedAt N C i E Δ cut P) :=
    hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
  dsimp only; rw [add_assoc]
  apply (add_le_add le_rfl hc).trans
  unfold y at hy; unfold postedRow registerRow at hy ⊢; simp only at hy ⊢; unfold netSamples at hy ⊢
  rw [max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
  rw [div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne',sub_add_cancel]

theorem Regular.liveCorner (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (cb0::cornerLane) i j) (d : CornerLimits M D)
    (ha : Tuned.Agreement g w t h) (hs : Span72 h) (he : 10751/1000 ≤ E)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    ((postedRow N C i D Δ cut P).H ≤ 1460 ∧ (postedRow N C i D Δ cut P).J ≤ 1460) →
    Live72 g w t (fiber Δ (home N C i cut) P) h P (postedRow N C i D Δ cut P) := by
  have p := (q.sponsor hp hn).1
  intro hl
  have h₀ := s.survey.scale.large
  have h₁ := degreeG_nn p
  have hm : 1 ≤ multiplier (isAxis P) E := by unfold multiplier;split <;> first | exact le_rfl | linarith only [he]
  have h₂ : 0 ≤ degreeI P := by
    change 0 ≤ firstProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) p.size.le) (by norm_num)
  have h₃ : 0 ≤ degreeJ P := by
    change 0 ≤ secondProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) p.size.le) (by norm_num)
  refine ⟨p,q.sponsors_on,fun z hz => q.sub (fiber_mem.mp hz).1,ha,hs,?_,q.allowanceCorner s hp hn o,?_,?_,?_,?_,?_,?_,
    hl.1,hl.2,o.2.2.1,o.2.2.2,?_⟩
  · exact (le_div_iff₀ Settlement.Frame.scale_pos).mp (netSamples_le _ _)
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact le_mul_of_one_le_left h₁ hm
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeI P ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₂ hm).trans_eq; change u*degreeI P = _; norm_num [Lines.B]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeJ P ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₃ hm).trans_eq; change u*degreeJ P = _; norm_num [Lines.A]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    intro ax
    have ht : 10751/1000 ≤ multiplier (isAxis P) E := by rw [multiplier,if_pos ax];exact he
    let u := multiplier (isAxis P) E
    refine ⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
    · change _ ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
      apply (mul_le_mul_of_nonneg_right ht h₂).trans_eq; change u*degreeI P = _; norm_num [Lines.B]; ring
    change _ ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (mul_le_mul_of_nonneg_right ht h₃).trans_eq; change u*degreeJ P = _; norm_num [Lines.A]; ring
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact first_half P _ h₀ p
  · simp only [postedRow,registerRow,ite_eq_right hn]; exact second_half P _ h₀ p
  intro no
  simp only [postedRow,registerRow,ite_eq_right hn,no]
  refine ⟨(one_mul _).symm,?_,?_⟩
  · change degreeI P = 4*Lines.B*(1*(degreeG P/2+degreeI P/(4*Lines.B))-1*degreeG P/2); norm_num [Lines.B]; ring
  change degreeJ P = 4*Lines.A*(1*(degreeG P/2+degreeJ P/(4*Lines.A))-1*degreeG P/2); norm_num [Lines.A]; ring

theorem Live72.tinyCorner (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F) (hp : 0 < tinyFee (planeX F) (planeY F)) :
    Γ.card ≤ Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
      (2130706433*planeB F+11010+2000000*planeY F) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  have hs : Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G) := by
    change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
    rw [l.width,l.slope]; unfold Quartz72.Pressure.Tiny.Small; unfold tinyFee at hp; split at hp <;> omega
  have hc := Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  have he : Quartz72.jetDegree G = planeX F := l.width
  rw [he,l.slope] at hc; exact hc

theorem Live72.quarticCorner (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F) (hx : planeX F = 4) (hy : planeY F = 1) :
    Γ.card ≤ 392000*(2130706433*planeB F+30100) := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
    (l.first.trans_le (ha.trans (by decide))) (l.second.symm ▸ hb) l.second.le l.samples

theorem Live72.budgetCorner (q : Live72 g w t Γ h P r) (tot : 264940000000000000 = t.card) :
    0 ≤ r.N ∧ r.N ≤ 265 := by
  have h₁ := (mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
  have h₂ := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
  rw [← tot] at h₂; norm_num [Settlement.scale] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩

structure CornerFence (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 10751/1000 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1200
  right : r.J ≤ 1200
  wide : 14977/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 910
  first : Iris71.Geo.Classified .front P → r.H ≤ 595
  second : Iris71.Geo.Classified .back P → r.J ≤ 595

namespace CornerFence
variable (a : CornerFence r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree; have h₁ := a.front; have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    have he := a.wide
    have hs := mul_le_mul_of_nonneg_right he h₀
    have ht := mul_le_mul_of_nonneg_right he hi
    have hu := mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,h₀]
    linarith only [hu,h₂,a.right,hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        have he := a.wide
        have hs := mul_le_mul_of_nonneg_right he h₀
        have hu := mul_le_mul_of_nonneg_right he hj
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

theorem proper {φ : Phase} (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8399*(r.H+35)*r.H) ∨
    (((Iris71.Geo.Classified .full P ∧ (2 ≤ planeY F ∨ 7 ≤ planeX F ∨ (6 ≤ planeX F ∧ 1 ≤ planeB F))) ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front; norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 10751/2000*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 1171/1000*(r.H-10751/2000*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 14977/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])
  by_cases h : 2 ≤ planeY F ∨ 7 ≤ planeX F ∨ (6 ≤ planeX F ∧ 1 ≤ planeB F)
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,by omega⟩)
    have hjx : degreeJ P ≤ 11500 := by
      have hr := a.back
      norm_num [Lines.A] at hr
      linarith only [hr,a.right,hg,mul_le_mul_of_nonneg_right a.wide h₀,mul_le_mul_of_nonneg_right a.wide b.reverse,h₀]
    have hv' : degreeG P ≤ 61 := by
      linarith only [mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 ∨ (degreeG P+1)/θ ≤ 190 ∧ 20 ≤ degreeG P ∧ degreeG P ≤ 61 := by
      rw [θ]
      rcases le_total (degreeG P) 20 with ht|ht
      · left;linarith
      exact Or.inr ⟨by linarith only [hv'],ht,hv'⟩
    have hs := cnt.trans (Iris71.Geo.cornerAxisSum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hjx hk)
    exact .inr ⟨.inl ⟨hc,h⟩,fun _ h => (room' a.wide).large b.seedB hs h⟩
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ; linarith only [show (planeX F:ℚ) ≤ 6 by exact_mod_cast (show planeX F ≤ 6 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega]; norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (Iris71.Geo.cornerAxisBase b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
  exact .inr ⟨.inr hc,fun _ h => (room' a.wide).medium b.seedB hs h⟩

theorem floors (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢; linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢; linarith only [hg,hh]

theorem byProbe (q : Live72 g w t Γ h P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (cfg : b.sheet.law.phase.L ≤ 72936 ∧ 8399 ≤ b.sheet.law.phase.proper ∧ 157 ≤ b.sheet.law.phase.curve) (tune : Tuning72 b.sheet.law.phase h) :
    ∃ v, Eligible72 v P ∧ Small b.sheet.law.phase (WithGrade r v) ∧ (v = .full → ¬ PlaneEscape P) := by
  have hc : b.sheet.law.phase.L ≤ 72936 := cfg.1
  have hh := q.degrees.2.2.1
  rcases a.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv',hb⟩
  · refine ⟨.base,⟨trivial,by simp⟩,.front rfl ?_,by simp⟩
    intro x h; change r.H ≤ x at h
    have h₁ : val 8399*(r.H+35) ≤ val b.sheet.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (val_nn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) : r.N ≤ b.sheet.law.phase.curveFee x*r.H :=
    (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2) (sq_nonneg _)) hh)
  rcases hv' with hv'|hv'
  · refine ⟨.full,⟨hv'.1,by simp⟩,.proper (.inr rfl) (fun x _ hx => hl x hx),?_⟩
    intro _ he
    obtain ⟨hy₁,hx₁,_,_,hc⟩ := q.escapeShape hv p he
    have hz := hv'.2
    by_cases hB : 1 ≤ planeB F
    · have := hc hB
      omega
    omega
  exact ⟨.front,⟨hv',by simp⟩,.proper (.inl rfl) (fun x _ hx => hl x hx),by simp⟩

omit a in
theorem endpoints (cfg : (c.core.sheet.row c.core.sheet.n).C ≤ 1200*unit ∧ (c.core.sheet.row c.core.sheet.n).G ≤ 910*unit ∧
      (c.core.sheet.row c.core.sheet.n).H ≤ 595*unit ∧ (c.core.sheet.row c.core.sheet.n).J ≤ 595*unit)
    (last : Ends72 (Peak.cornerPanelOf c))
    (o : OpenGroup (Peak.cornerPanelOf c) r) (cap : AllGrades72 (Peak.cornerPanelOf c) P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (Iris71.Geo.Classified .full P → r.G ≤ 910) ∧
      (Iris71.Geo.Classified .front P → r.H ≤ 595) ∧ (Iris71.Geo.Classified .back P → r.J ≤ 595) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg,hh,hj⟩ := cfg
  have u := cap .base trivial (by simp) _ le_rfl ht
  have cv := (val_le.mpr hc).trans (show Dual.val (1200*unit) ≤ 1200 by norm_num [Dual.val,unit,rat])
  have hv := (val_le.mpr hj).trans (show Dual.val (595*unit) ≤ 595 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans cv,u.2.2.2.2.2.2.trans cv,
    fun h => (cap .full h (by simp) _ le_rfl ht).1.trans ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat])),
    fun h => (cap .front h (by simp) _ le_rfl ht).2.1.trans hv,
    fun h => (cap .back trivial (fun _ => h) _ le_rfl ht).2.2.1.trans hv⟩
end CornerFence

theorem Live72.moreCorner (q : Live72 g w t Γ h P r) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (v : InGraph P F H)
    (a : CornerFence r P E) (ha : planeA F ≤ 11000) (hb : 1 ≤ planeB F)
    (hy : planeY F = 2) : 4 ≤ planeX F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < tinyFee (planeX F) (planeY F) := by
    rw [hy]; rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.tinyCorner p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*planeB F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [Settlement.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.floors hv p
  have hf : 2 ≤ Plane.fee θ (planeX F) (planeY F) :=
    (show (2:ℚ) ≤ planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (planeB F))
  unfold Port.height floorG at hb'
  norm_num [Plane.a,θ,Lines.B] at hb'
  unfold θ at hf'
  have hw := a.wide
  have h₂ := mul_le_mul_of_nonneg_right hw hm
  linarith only [hh,he,hb',hf',h₂,hw,hm]

theorem Live72.cornerGraphRoute {m : ℕ} (q : Live72 g w t Γ h P r)
    (f : CornerFence r P (14977/1000))
    (hl : 1032 ≤ h) (hu : h ≤ 1081)
    (hs : (if h ≤ 1042 then 951 else 978) ≤ m) (hm : m ≤ h)
    (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Tight5 g w t h m) (pr6 : Sextic.Catalog.Price6 g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → (if h ≤ 1042 then 47236 else 47275)+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Port.Corner16.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.moreCorner hv p v f ha' hb (by omega)
  obtain ⟨hn,ht⟩ := q.budgetCorner tot
  have hm951 : 951 ≤ m := by split_ifs at hs <;> omega
  have lf47275 : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C := by
    intro C τ h1 h2 h3
    apply lf C τ h1 h2
    split_ifs <;> omega
  have site := Port.Corner16.site16 q.data hl hu hs hm lf
  by_cases hbr : planeX F + 2*planeY F ≤ 18 ∧ planeY F ≤ 5
  · have st : Radial.Site (planeX F) (planeY F) (planeA F) (planeB F) :=
      ⟨by have := p.xy;unfold firstColumn;split <;> omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,cov⟩ := Port.Peak.coverage st
    have cov' : (Port.Corner16.cornerDesk j).covers (planeX F) (planeY F) (planeA F) (planeB F) := by
      simpa [Port.Corner16.cornerDesk, Port.Peak.ridgeOffer, Ticket.covers] using cov
    obtain ⟨r₀,B₀,V₀,f₀,a₀,ch,agree,he⟩ := q.data
    have hp_t := samples72 ch agree he (by omega) (by omega) (Finset.Subset.refl t)
    have hμ_nn := weight_nn72 h
    have hw_r := (Quintic.Catalog.weight_rate h).le
    have j633 : Iris71.Geo.Radial.Sextic.High.Six33 g w t := Iris71.Geo.Radial.Sextic.High.six33 (by omega) (by omega) (by omega) hm hp_t hμ_nn hw_r ch agree he lf47275
    have j71 : Iris71.Geo.Radial.Sextic.High.SevenOne g w t := Iris71.Geo.Radial.Sextic.High.sevenOne (by omega) (by omega) (by omega) hm hp_t hμ_nn hw_r ch agree he lf47275
    have j7 : Iris71.Geo.Radial.Sextic.High.PeakSeven g w t := Iris71.Geo.Radial.Sextic.High.peakSeven (by omega) (by omega) (by omega) hm hp_t hμ_nn hw_r ch agree he lf47275
    have j735 : Iris71.Geo.Radial.Sextic.High.Seven35 g w t := Iris71.Geo.Radial.Sextic.High.seven35 (by omega) (by omega) (by omega) hm hp_t hμ_nn hw_r ch agree he lf47275
    have j8 : Iris71.Geo.Radial.Sextic.High.PeakEight g w t := Iris71.Geo.Radial.Sextic.High.peakEight (by omega) (by omega) (by omega) hm hp_t hμ_nn hw_r ch agree he lf47275
    refine Port.Corner16.cornerToForest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov' ha ha' hb hn ht q.count
      (q.quarticCorner p v ha' hb) (q.pair42Bound p v ha') (q.pair52Bound p v ha') j633 j71 j7 j735 j8 ?_
    intro _ hf
    unfold smallCost
    rw [min_eq_left]
    all_goals try exact hb'
    exact q.tinyCorner p v ha' hb hf
  exact Port.Corner16.cornerRemote hy p.xy ha hb ht hbr
    (Port.Corner16.cornerPrice16 site hu q.subset q.cover p v lt ha ha' hb hn ht q.count)
    (fun h19 ha640 hk52 => Port.Corner16.edge19Price16 site hu q.subset q.cover p v lt hy p.xy ha ha640 hb hk52 hn ht q.count h19)

theorem cornerClosed {c : Peak.Concert} (cfg : Peak.CornerLayout c) (ok : (Peak.cornerPanelOf c).well = true)
    (q : Live72 g w t Γ h P r)
    (f : CornerFence r P (14977/1000))
    (hne : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) r) (meas : Measured (Peak.cornerPanelOf c) r)
    (ctr : val c.core.sheet.law.tax.s*r.Q ≤ r.H) (caps : AllGrades72 (Peak.cornerPanelOf c) P r)
    (pay : Physical72 (Peak.cornerPanelOf c) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H)
    (hcap : ℕ) (permit : CapPermit hcap P r.H)
    (chosen : Port.Corner16.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N) :
    CornerChoiceAt (Peak.capConcert c hcap) P r := by
  let b := Peak.capConcert c hcap
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := f.floors hv p
  have hb := (Radial.seed_positive p v f.par.light hy).2
  let fam := Radial.family (planeX F) (planeY F) (planeB F)
  have elig : Eligible72 fam P := by
    constructor
    · unfold fam Radial.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam Radial.family; split_ifs <;> simp
  have obs : Observed (Peak.cornerPanelOf b) (WithGrade r fam) :=
    Peak.capObserved (c:=c) (hcap:=hcap) (fullObservationCorner meas ctr caps elig)
      (permit.bound (v:=fam) fun h => (q.axisCap hv p hb h).2)
  have layout : Peak.CornerLayout b := ⟨cfg.forest,cfg.flags,cfg.direct,cfg.index⟩
  have fee : PricedAxis c.core.sheet.law (Peak.boundsCorner i) (WithGrade r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.paid.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : Peak.CornerAlerts b (WithGrade r fam) i := by
    constructor
    · intro h j hj ht
      dsimp only [b]
      rw [Peak.capJ]
      exact (caps .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      dsimp only [b]
      rw [Peak.capJ]
      exact (caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    intro _ he
    change c.core.screened = true at he
    rw [cfg.direct] at he; contradiction
  have anchor : fam = .weak → Weak.Site baseProjection billCorner.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he; split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZCorner P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZCorner,weakTop])
  exact chooseFromCorner (c:=b) hne o (Measured.capConcert (c:=c) meas hcap) elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,by have h := p.peak_z (by omega); norm_num [mZCorner] at *; exact h⟩,site⟩) (Peak.cornerAxis (c:=b) obs ok layout hk ht path fee alert)

theorem cornerClosedVal {c : Peak.Concert} (cfg : Peak.CornerLayout c) (ok : (Peak.cornerPanelOf c).well = true)
    (q : Live72 g w t Γ h P r)
    (f : CornerFence r P (14977/1000))
    (hne : P ≠ ⊥) (o : OpenGroup (Peak.cornerPanelOf c) r) (meas : Measured (Peak.cornerPanelOf c) r)
    (ctr : val c.core.sheet.law.tax.s*r.Q ≤ r.H) (caps : AllGrades72 (Peak.cornerPanelOf c) P r)
    (pay : Physical72 (Peak.cornerPanelOf c) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H)
    (hcap : ℕ) (permit : (Radial.family (planeX F) (planeY F) (planeB F)).useH = true → CapPermit hcap P r.H)
    (chosen : Port.Corner16.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N) :
    ∃ z, CornerValueAt (Peak.capConcert c hcap) P (WithGrade r (Radial.family (planeX F) (planeY F) (planeB F))) z := by
  let b := Peak.capConcert c hcap
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := chosen
  obtain ⟨hG,hH,hJ⟩ := f.floors hv p
  have hb := (Radial.seed_positive p v f.par.light hy).2
  let fam := Radial.family (planeX F) (planeY F) (planeB F)
  have elig : Eligible72 fam P := by
    constructor
    · unfold fam Radial.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam Radial.family; split_ifs <;> simp
  have obs : Observed (Peak.cornerPanelOf b) (WithGrade r fam) :=
    Peak.capObserved (c:=c) (hcap:=hcap) (fullObservationCorner meas ctr caps elig)
      (fun hnz hf => (permit (by change fam = .full at hf; change fam.useH = true; rw [hf]; rfl)).bound (v:=fam) (fun h => (q.axisCap hv p hb h).2) hnz hf)
  have layout : Peak.CornerLayout b := ⟨cfg.forest,cfg.flags,cfg.direct,cfg.index⟩
  have fee : PricedAxis c.core.sheet.law (Peak.boundsCorner i) (WithGrade r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.paid.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : Peak.CornerAlerts b (WithGrade r fam) i := by
    constructor
    · intro h j hj ht
      dsimp only [b]
      rw [Peak.capJ]
      exact (caps .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      dsimp only [b]
      rw [Peak.capJ]
      exact (caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    intro _ he
    change c.core.screened = true at he
    rw [cfg.direct] at he; contradiction
  have anchor : fam = .weak → Weak.Site baseProjection billCorner.g P := by
    intro he
    have hxy : planeX F = 5 ∧ planeY F = 1 := by
      unfold fam Radial.family at he; split_ifs at he <;> first | contradiction | omega
    exact Weak.Site.of_graph p v hv hxy.1 hxy.2
  have site : Weak.ZSite baseProjection mZCorner P :=
    Weak.ZSite.from_graph p v hv hy (by norm_num [mZCorner,weakTop])
  exact ⟨r.G, chooseFromCornerVal (c:=b) hne o (Measured.capConcert (c:=c) meas hcap) elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,by have h := p.peak_z (by omega); norm_num [mZCorner] at *; exact h⟩,site⟩) (Peak.cornerAxis (c:=b) obs ok layout hk ht path fee alert)⟩
end Iris71.Certificate.Corridor.Section
end
end
