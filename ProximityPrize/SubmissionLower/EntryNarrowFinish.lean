import ProximityPrize.SubmissionLower.AtlasMinimum
import ProximityPrize.SubmissionLower.EntryNarrowTrail
import ProximityPrize.SubmissionLower.EntryStripLicense
import ProximityPrize.SubmissionLower.EntryShortLicense
import ProximityPrize.SubmissionLower.EntryDuetSheet119
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Factors
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{G J:Form k}{B U p d:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
/-- For index u the least valid uniform projected degree is max B (u+1). -/
def projectedOK(B U p:ℕ):Prop:=
 ∀i:Fin (U+1),let m:=max B (i.val+1);
  mid_projectedCost m i.val (2*(m-1)) (2*i.val-1)≤((p*i.val*1000000000000:ℕ):ℚ)

instance:Decidable (projectedOK B U p):=by unfold projectedOK;dsimp only;infer_instance

/-- Both factors in a nontrivial conjugate pair have at most half of each degree. -/
def pairedOK(B U p:ℕ):Prop:=
 ∀i:Fin (U/2+1),mid_discard (B/2) i.val≤((p*(2*i.val)*1000000000000:ℕ):ℚ)

instance:Decidable (pairedOK B U p):=by unfold pairedOK;infer_instance






set_option maxHeartbeats 26000000 in
theorem narrow_105_40:projectedOK 105 40 155∧pairedOK 105 40 261:=Kq

set_option maxHeartbeats 26000000 in
theorem narrow_145_60:projectedOK 145 60 316∧pairedOK 145 60 853:=Kq

end Aster71.Contact.Entry
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m c p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail
variable {N P i j l h : ℕ}

def enough (A U p q : ℕ) : Prop :=
  (176 ≤ q ∨ (A ≤ 176 ∧ 105 ≤ q) ∨ (A ≤ 48 ∧ 26 ≤ q)) ∧
  (U ≤ 125 ∨ 1344 ≤ q ∨ (20 ≤ p ∧ 1298 ≤ q) ∨ (55 ≤ p ∧ 1265 ≤ q) ∨
    (80 ≤ p ∧ 1170 ≤ q) ∨ (120 ≤ p ∧ 1075 ≤ q))

instance : Decidable (enough A U p q) := by unfold enough; infer_instance

private def wideBox (l h u low high : ℕ) : Prop :=
  let B := max high (u+1)
  Auto.cheapWall B u (2*(B-1)) (2*u-1) ((l*low+h*u)*1000000000000)

private instance {low high : ℕ} : Decidable (wideBox l h u low high) := by
  unfold wideBox;dsimp only;infer_instance

private def wideWall (p q : ℕ) : Prop :=
  ∀ i : Fin 3, let v := i.val+126
               wideBox p q v 0 218 ∧ wideBox p q v 219 266 ∧
               wideBox p q v 267 285 ∧ wideBox p q v 286 291 ∧
               wideBox p q v 292 292

private instance : Decidable (wideWall p q) := by unfold wideWall;dsimp only;infer_instance

private theorem wallSound {m u i j z : ℕ} (h : Auto.cheapWall m u i j z) :
    mid_projectedCost m u i j ≤ (z:ℚ) := by
  unfold Auto.cheapWall at h
  have hc : 7729500000*(2*(m:ℚ)*j^2+4*u*j*i) ≤
      4*(z:ℚ)+7729500000*(3*u*j^2) := by exact_mod_cast h
  unfold mid_projectedCost mid_planeFee
  push_cast
  linarith only [hc]

private def lowWall (b q : ℕ) : Prop :=
  ∀ i : Fin 15, wideBox 0 q i.val 0 b

private instance : Decidable (lowWall b q) := by unfold lowWall; infer_instance

private theorem wrapHigh (hp : l ≤ p) (hq : h ≤ q) (hb : b ≤ 292)
    (hu : 126 ≤ u) (hv : u ≤ 128) (hs : wideWall l h) :
    ∃ m : ℕ, b ≤ m ∧ u+1 ≤ m ∧ m ≤ 593 ∧
    mid_projectedCost m u (2*(m-1)) (2*u-1) ≤ (↑((p*b+q*u)*1000000000000:ℕ):ℚ) := by
  have hz := hs ⟨u-126, by omega⟩
  dsimp only at hz
  rw [Nat.sub_add_cancel hu] at hz
  obtain ⟨h1,h2,h3,h4,h5⟩ := hz
  obtain ⟨low,high,hl,hr,hb',hw⟩ : ∃ low high : ℕ, low ≤ b ∧ b ≤ high ∧ high ≤ 292 ∧
      wideBox l h u low high := by
    by_cases i : b ≤ 218
    · exact ⟨0,218,by omega,i,by decide,h1⟩
    by_cases j : b ≤ 266
    · exact ⟨219,266,by omega,j,by decide,h2⟩
    by_cases k : b ≤ 285
    · exact ⟨267,285,by omega,k,by decide,h3⟩
    by_cases v : b ≤ 291
    · exact ⟨286,291,by omega,v,by decide,h4⟩
    exact ⟨292,292,by omega,hb,by decide,h5⟩
  let v := 2*u-1
  let B := max high (u+1)
  let s := 2*(B-1)
  refine ⟨B,hr.trans (le_max_left ..),le_max_right ..,by unfold B;omega,?_⟩
  unfold wideBox at hw
  exact (wallSound hw).trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul hp hl) (Nat.mul_le_mul_right _ hq))))

private theorem light (a : Selected k f jets T G H A U p q)
    (g : MidConcrete k f jets) (hi : 3 ∉ (toE H).vars)
    (hb : H.totalDegree ≤ b) (hh : b ≤ 292) (hv : Raw.index H ≤ 14)
    (hq : l ≤ q) (hs : lowWall b l) : False := by
  have he := a.projected g hi (max b (Raw.index H+1)) (hb.trans (le_max_left ..))
    (le_max_right ..) (by omega)
  have hy := wallSound (hs ⟨Raw.index H,by omega⟩)
  dsimp only at hy
  rw [Nat.zero_mul,Nat.zero_add] at hy
  exact he.not_ge (hy.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hq).trans (Nat.le_add_left ..)))))

private theorem activeBounds (a : Selected k f jets T G H A U p q)
    (g : MidConcrete k f jets) (hi : 3 ∉ (toE H).vars)
    (hA : A ≤ 292) (hU : U ≤ 128) (hs : enough A U p q) :
    15 ≤ Raw.index H ∧ Raw.index H ≤ 125 := by
  have hb := a.degree.trans hA
  have hw := a.weight.trans hU
  constructor
  · by_contra! hl
    rcases hs.1 with h | ⟨ha,h⟩ | ⟨ha,h⟩
    · exact light a g hi hb le_rfl (by omega) h Kq
    · exact light a g hi (a.degree.trans ha) (by decide) (by omega) h Kq
    exact light a g hi (a.degree.trans ha) (by decide) (by omega) h Kq
  by_contra! hu
  have step : ¬ ∃ m : ℕ, H.totalDegree ≤ m ∧ Raw.index H+1 ≤ m ∧ m ≤ 593 ∧
      mid_projectedCost m (Raw.index H) (2*(m-1)) (2*Raw.index H-1) ≤
        (↑((p*H.totalDegree+q*Raw.index H)*1000000000000:ℕ):ℚ) := by
    rintro ⟨m,hm,hu',hm',hp⟩
    exact (a.projected g hi m hm hu' hm').not_ge hp
  apply step
  rcases hs.2 with h | h | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact False.elim (hu.not_ge (a.weight.trans h))
  · exact wrapHigh (Nat.zero_le _) h hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  · exact wrapHigh x y hb hu hw Kq
  exact wrapHigh x y hb hu hw Kq

variable {g : MidConcrete k f (fieldJet E ρ f)} {σ : ℚ}

theorem low (a : Selected k f jets (Raw.rest f jets D) G H A U p q)
    (w : Bundle (k:=k) (E:=E) g D σ)
    (hr : r ≤ D.totalDegree) (ht : t ≤ Raw.index D)
    (hz : σ*1000000 ≤ (↑(1000000-P:ℕ))*midLongSum)
    (hA : A ≤ 292) (hU : U ≤ 128) (hs : enough A U p q)
    (hc : Auto.StripLicense A U r t P p q 15) :
    3 ∈ (toE H).vars ∧ Raw.index H ≤ 14 := by
  have hD : ∀ x ∈ locus jets (Raw.rest f jets D) H, eval (jets x) (toE D) ≠ 0 :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  have hpay := a.pay
  unfold mixture at hpay
  have hn : (p*H.totalDegree+q*Raw.index H)*1000000000000 <
      (locus jets (Raw.rest f jets D) H).card := by omega
  by_cases hi : 3 ∈ (toE H).vars
  · refine ⟨hi,?_⟩
    by_contra! h
    exact hc.deny w (a.ready hA hU hi) a.degree (j:=0) a.weight h (by decide)
      hr ht hD hz hn (fun hj => (hj rfl).elim)
  obtain ⟨hl,hu⟩ := activeBounds a g hi hA hU hs
  obtain ⟨R,u',hw,hh,hR⟩ := Incidence.activate_ready g a.inc a.box (a.degree.trans hA) hu a.positive hi
  have eq : u'-(u'-Raw.index H) = Raw.index H := by omega
  exfalso
  refine hc.deny w hR a.degree (j:=u'-Raw.index H) (by rw [eq];exact a.weight)
    (by omega) (by omega) hr ht hD hz (by rw [eq];exact hn) ?_
  unfold Auto.ActiveLimit
  rw [eq]
  exact fun _ => a.projected g hi

end Trail
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Auto.Chord
section
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow

variable {b h u price p q z:ℕ}
def moveSlot (K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
 (H : ℕ → ℕ → ℕ → ℕ) (v y x σ b u r t n m L₀ s f κ ε p q B j:ℕ) :=
 let k:=K b u s b u
 let c:=K b u s r t
 let z:=K b u s 144503 63003
 Nat.blt 0 b && Nat.blt 0 u && Nat.ble (33 *ₙ v) s && Nat.ble x (s +ₙ σ) && Nat.ble k κ &&
  Nat.blt 0 q && Nat.ble (144503 *ₙ 20 *ₙ q) (p *ₙ s) && Nat.ble (63003 *ₙ q) (p *ₙ v) &&
  Nat.ble (y *ₙ z *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ κ *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)) (ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 6 *ₙ f)) &&
  dueB 0 (H b u s) k c (z +ₙ ε) (720 *ₙ n) f κ
    (depthBound 144500 r 0 L₀) m B j

def moveWindow (K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
 (H : ℕ → ℕ → ℕ → ℕ) (v y:ℕ) (x:ℕ→ℕ) (σ : ℕ) (D : Window) (u r t n f B:ℕ):=
 let κ:=max (K D.lo u D.left D.lo u) (K D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let q:=s *ₙ v
 Nat.ble D.hi 292 && Nat.blt 0 D.eps &&
  moveSlot K H v y (x D.lo) σ D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first &&
  moveSlot K H v y (x D.hi) σ D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last

def extraB (b h u price p q z:ℕ) :=
 let n:=fastpayVolume b u p q 0
 let P:=fastbill b h u n z
 Nat.ble 3 u && Nat.blt 0 n && Nat.ble price 1000000 && Nat.beq P.kind 0 &&
  moveWindow fastmv fasthv (fastvRate u) 117768 (fun b=>40 *ₙ b) 40
    P.win u 0 0 n (117768 ^ₙ 2) (fastpayBudget price)

theorem extra_ok (hc:extraB b h u price p q z=true) :
    Pay 1 b h u 0 0 price p q 0 z := by
 simp only [extraB,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,and_assoc] at hc
 obtain ⟨hu,hn,hp,hk,hw⟩:=hc
 refine ⟨hu,hn,hp,?_⟩
 change (fastbill b h u (fastpayVolume b u p q 0) z).extValid u 0 0 (fastpayVolume b u p q 0)
   (fastpayBudget price)
 rw[Port.extValid,if_neg (by omega),Port.valid,if_pos hk]
 simp only [moveWindow,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at hw
 obtain ⟨hh,he,h₁,h₂⟩:=hw
 simp only [moveSlot,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at h₁ h₂
 refine ⟨hh,he,?_,?_⟩
 · obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₁
   exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (Nat.le_refl 0) hv⟩
 obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₂
 exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (Nat.le_refl 0) hv⟩

end
end Auto.Chord

namespace Trail

open Auto

variable {s v : Cell} {n i l h x y z m : ℕ}

def Answer (s : Cell) (n b u x : ℕ) : Prop :=
  Ruled s b u x ∨
  (0<n ∧ b≤150 ∧ ∃ i j : ℕ, i≤n ∧ j*1000000000000≤x ∧
    MidPair.Duet.Proof s.b s.u i b u j)

def Lower (p q b u : ℕ) := (p*b+q*u)*1000000000000

def Accept (s : Cell) (n p q b u : ℕ) : Prop :=
  ∀ x : ℕ, Lower p q b u < x → x ≤ Highest b u s.cap → Answer s n b u x

def transfer (s v : Cell) (p q b h u z : ℕ) : Prop :=
  s.a ≤ v.a ∧ s.w ≤ v.w ∧ v.b ≤ s.b+b ∧ v.u ≤ s.u+u ∧ s.cap ≤ v.cap ∧
    s.price ≤ v.price ∧ Auto.Chord.extraB b h u (v.price-s.price) p q z = true

instance : Decidable (transfer s v p q b h u z) := by unfold transfer; infer_instance

theorem transfer.route (hc : transfer s v p q l h u z) (hl : l≤b) (hh : b≤h) (hs : Closed v)
    (hn : Lower p q b u < x)
    (hm : x+v.room*1000000000000 ≤ s.room*1000000000000) :
    Answer s n b u x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have h₇ := Auto.Chord.extra_ok h₇
  obtain ⟨σ,hσ,hfee⟩ := h₇.extra hl hh
  exact Or.inl (Or.inr ⟨v,_,_,hs,h₁,h₂,h₃.trans (Nat.add_le_add_left hl _),h₄,h₅,h₇.2.1,
    pay_volume_le hl (by simpa [Lower] using hn),hσ,by
      rw [Nat.cast_sub h₆,sub_mul] at hfee
      linarith only [hfee],hm⟩)

private theorem fill (hc : Auto.Range 0 l h u s.b s.u (1000000-s.price) p q 0 z)
    (hl : l≤b) (hh : b≤h) (hn : Lower p q b u < x) : Answer s n b u x := by
  obtain ⟨a,c,code,ha,hc',hp⟩ := hc.at_degree hl hh
  obtain ⟨hu,hv,_,hz⟩ := hp
  rw [if_pos rfl] at hz
  exact Or.inl (Or.inl ⟨_,_,hv,pay_volume_le ha (by simpa [Lower] using hn),
    Port.extSound0 hz hu (by rw [bill_lo]; exact ha) (by rw [bill_hi]; exact hc'),
    pay_bound _⟩)

inductive Move : Type where
  | w (data : ℕ)
  | e
  | endRow
  | a {v : Cell} (hv : Closed v) (z : ℕ)
  | spread {v : Cell} (hv : Closed v) (z h : ℕ)
  | j {B V i r t m : ℕ} (hc : MidPair.Duet.Proof B V i r t m)
  | c {v : Cell} {B V i r t m : ℕ} (hv : Closed v)
      (hc : MidPair.Duet.Proof B V i r t m) (z : ℕ)

namespace Move

def sn (h : ℕ) : Move → Move
  | @Move.a v hv z => spread hv z h
  | d => d

def top (b : ℕ) : Move → ℕ
  | w data => data%64
  | spread _ _ h => h
  | endRow => 47
  | _ => b

def works (s : Cell) (n p q b u : ℕ) : Move → Bool
  | w data => Auto.Chord.lineTest b (data%64) u s.b s.u (1000000-s.price) p q (data/64)
  | endRow => decide (u ≤ 65 ∧ ticketLimit u < b ∧ 2069*u ≤ p*b+q*u)
  | e => decide (Highest b u s.cap ≤ Lower p q b u)
  | @Move.a v _ z => decide (transfer s v p q b b u z ∧
      Highest b u s.cap+v.room*1000000000000 ≤ s.room*1000000000000)
  | @Move.spread v _ z h => decide (transfer s v p q b h u z) &&
      check (fun i=>Nat.ble (Highest (b+i) u s.cap+v.room*1000000000000)
        (s.room*1000000000000)) (h-b+1)
  | @Move.j B V i r t m _ => decide (0<n ∧ i≤n ∧ s.b=B ∧ s.u=V ∧ b=r ∧ u=t ∧ b≤150 ∧
      m*1000000000000 ≤ Lower p q b u)
  | @Move.c v B V i r t m _ _ z => decide (0<n ∧ i≤n ∧ s.b=B ∧ s.u=V ∧ b=r ∧ u=t ∧ b≤150 ∧
      transfer s v p q b b u z ∧ m+v.room ≤ s.room)

theorem result {d : Move} (hc : works s n p q l u d=true)
    (hl : l≤b) (hh : b≤top l d) : Accept s n p q b u := by
  intro x hn hx
  cases d with
  | w data =>
    rw [works] at hc
    exact fill (Auto.Chord.lineTest_ok hc) hl hh hn
  | endRow =>
    rw [works,decide_eq_true_eq] at hc
    change b ≤ 47 at hh
    have h₁ : b ≤ 150 ∧ u ≤ 65 := ⟨hh.trans (by decide),hc.1⟩
    have h₂ : ¬(u ≤ 17 ∧ edgeBase u ≤ b ∧ b ≤ ticketLimit u) :=
      fun h => (hc.2.1.trans_le hl).not_ge h.2.2
    have he : Highest b u s.cap ≤ 2069*u*1000000000000 := by
      simp only [Highest,if_pos h₁,if_neg h₂]
      split
      · refine (min_le_left ..).trans ?_
        split
        · exact min_le_left ..
        exact le_rfl
      split
      · exact min_le_left ..
      exact le_rfl
    have h₃ : 2069*u ≤ p*b+q*u := hc.2.2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
    exact (hn.not_ge (hx.trans (he.trans (Nat.mul_le_mul_right _ h₃)))).elim
  | e =>
    rw [works,decide_eq_true_eq] at hc
    have he : b=l := Nat.le_antisymm hh hl
    subst b
    exact (hn.not_ge (hx.trans hc)).elim
  | @a v hv z =>
    rw [works,decide_eq_true_eq] at hc
    have he : b=l := Nat.le_antisymm hh hl
    subst b
    exact hc.1.route le_rfl le_rfl hv hn ((Nat.add_le_add_right hx _).trans hc.2)
  | @spread v hv z H =>
    rw [works,Bool.and_eq_true,decide_eq_true_eq] at hc
    change b≤H at hh
    have hraw:=Aster71.Tests.checked hc.2 (show b-l<H-l+1 by omega)
    have he:=Nat.le_of_ble_eq_true hraw
    rw[Nat.add_sub_of_le hl] at he
    exact hc.1.route hl hh hv hn ((Nat.add_le_add_right hx _).trans he)
  | @j B V i r t m hm =>
    rw [works,decide_eq_true_eq] at hc
    have he : b=l := Nat.le_antisymm hh hl
    subst b
    obtain ⟨h₁,h₂,rfl,rfl,rfl,rfl,h₃,h₄⟩ := hc
    exact Or.inr ⟨h₁,h₃,i,m,h₂,h₄.trans hn.le,hm⟩
  | @c v B V i r t m hv hm z =>
    rw [works,decide_eq_true_eq] at hc
    have he : b=l := Nat.le_antisymm hh hl
    subst b
    obtain ⟨h₁,h₂,rfl,rfl,rfl,rfl,h₃,h₄,h₅⟩ := hc
    rcases le_total (m*1000000000000) x with hi|hi
    · exact Or.inr ⟨h₁,h₃,i,m,h₂,hi,hm⟩
    exact h₄.route le_rfl le_rfl hv hn (by omega)

end Move
end Trail
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail

variable {s v : Cell} {L i l h : ℕ} {ds : List Move}

def consume (s : Cell) (n p q : ℕ) : ℕ → ℕ → List Move → Bool
  | i, _, [] => decide (14 < i)
  | i, l, d::ds =>
    let a := Move.top l d
    Move.works s n p q l i d &&
      (if a < (if i ≤ 5 then 47 else 40) then consume s n p q i (a+1) ds
        else consume s n p q (i+1) ((i+3)/3) ds)

theorem consume.ok (hc : consume s n p q i l ds = true)
    (hi : i ≤ u) (hu : u ≤ 14) (hb : b ≤ if u ≤ 5 then 47 else 40) (h₀ : u ≤ 3*b)
    (hl : i=u → l ≤ b) :
    Accept s n p q b u := by
  induction ds generalizing i l with
  | nil =>
    rw [consume,decide_eq_true_eq] at hc
    omega
  | cons d ds ih =>
    rw [consume,Bool.and_eq_true] at hc
    obtain ⟨hp,hnext⟩ := hc
    by_cases he : i=u ∧ b ≤ Move.top l d
    · obtain ⟨rfl,hh⟩ := he
      exact Move.result hp (hl rfl) hh
    by_cases hh : Move.top l d < (if i ≤ 5 then 47 else 40)
    · rw [if_pos hh] at hnext
      exact ih hnext hi (by omega)
    rw [if_neg hh] at hnext
    have hi' : i+1 ≤ u := by
      by_contra! hx
      have heq : i=u := by omega
      subst i
      omega
    exact ih hnext hi' (by omega)

def Checked (s : Cell) (n p q : ℕ) : Prop :=
  ∀ b u : ℕ, 3 ≤ u → u ≤ 14 → u ≤ 3*b → b ≤ (if u ≤ 5 then 47 else 40) → Accept s n p q b u

theorem checked (ds : List Move) (hc : consume s n p q 3 1 ds=true) :
    Checked s n p q := by
  intro b u hl hu hw hb
  exact consume.ok hc hl hu hb hw (by omega)

end Trail
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail

open Auto
variable {s : Cell} {σ : ℚ} {g : MidConcrete k f (fieldJet E ρ f)}
  {N P z : ℕ} {ds : List Move}

def Room (s : Cell) (n p q : ℕ) (ds : List Move) : Prop :=
  s.a ≤ 292 ∧ s.w ≤ 128 ∧ s.price ≤ 1000000 ∧ p*s.a+q*s.w ≤ s.room ∧
  enough s.a s.w p q ∧ consume s n p q 3 1 ds = true

instance : Decidable (Room s n p q ds) := by unfold Room; infer_instance

theorem Board.endgame (w : Board s ρ f E g D σ)
    (hi : Auto.StripLicense s.a s.w s.b s.u P p q 15)
    (lo : Auto.ShortLicense s.a s.w s.b s.u P p q)
    (hP : s.price+P=1000000)
    (check : Room s n p q ds)
    (elim : ∀ G H : Form k, Selected k f jets (Raw.rest f jets D) G H s.a s.w p q →
      3 ∈ (toE H).vars → H.totalDegree ≤ 150 → 0 < n →
      ∀ i j : ℕ, i ≤ n → j*1000000000000 ≤ (locus jets (Raw.rest f jets D) H).card →
        MidPair.Duet.Proof s.b s.u i H.totalDegree (Raw.index H) j → False) :
    False := by
  obtain ⟨ha,hu,hc,hm,he,hcheck⟩ := check
  obtain ⟨I,L,hd,hL⟩ := w.residual
  have hn : I ≠ 0 := fun h => w.paid.nonzero (by rw [h,zero_dvd_iff] at hd;exact hd)
  have hf : (hits f jets D).card + mixture p q s.a s.w < f.labels.card := by
    have h := w.free
    unfold mixture;omega
  obtain ⟨G,H,a⟩ := hL.after hd g hn ha hf
  have hz : σ * 1000000 ≤ (↑(1000000-P:ℕ))*midLongSum := by
    rw [show 1000000-P=s.price by omega]
    exact w.credit
  obtain ⟨hact,ht⟩ := low a w.paid w.deg w.wt hz ha hu he hi
  have ready := a.ready ha hu hact
  have hp : Lower p q H.totalDegree (Raw.index H) <
      (locus jets (Raw.rest f jets D) H).card := by
    have h := a.pay
    unfold Lower;unfold mixture at h;omega
  by_cases hb : H.totalDegree ≤ (if Raw.index H ≤ 5 then 47 else 40)
  · have h₀ := w.highest a hact (by split at hb <;> omega) (by omega)
    rcases checked ds hcheck H.totalDegree (Raw.index H) ready.low ht
        a.inc.index_le hb _ hp h₀ with h | ⟨h₁,h₂,i,j,h₃,h₄,h₅⟩
    · exact w.paid_low a ha hu hc hact h
    exact elim G H a hact h₂ h₁ i j h₃ h₄ h₅
  have hD : ∀ x ∈ locus jets (Raw.rest f jets D) H, eval (jets x) (toE D) ≠ 0 :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  exact lo.deny w.paid ready a.degree a.weight (by split at hb <;> omega)
    ready.low (by omega) w.deg w.wt hD hz hp

theorem done (hi : Auto.StripLicense s.a s.w s.b s.u P p q 15)
    (lo : Auto.ShortLicense s.a s.w s.b s.u P p q)
    (ds : List Move) (hc : s.price+P=1000000 ∧ Room s 0 p q ds) : Closed s := by
  intro E _ _ _ k _ _ _ _ ρ f g D σ w
  exact w.endgame hi lo hc.1 hc.2 (fun _ _ _ _ _ hn => (Nat.lt_irrefl 0 hn).elim)

def Rejected (b u n N : ℕ) : Prop :=
  ∀ {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
    {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] {ρ : K →+* k} {f : Family}
    {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k} {F J H : Form k},
    MidConcrete k f (fieldJet E ρ f) → Fits f 132125 →
    JetTrace ρ f D₀ S₀ → 981 ≤ D₀.natDegree → D₀.natDegree ≤ 1042 →
    (∀ R H : Form k, MidPrimeCase f (fieldJet E ρ f) R H → False) →
    f.labels.card=264940000000000000 → RawSeed ρ f F → Leading ρ f E J H 2069 →
    H.totalDegree=b → Raw.index H=u → H.totalDegree ≤ 150 → Raw.index H ≤ 65 →
    (H ∣ F ∨ Eligible H.totalDegree (Raw.index H)) →
    (∀ G L : Form k, Leading ρ f E G L 2069 → L.totalDegree ≤ 150 →
      Raw.index L ≤ 65 → Eligible L.totalDegree (Raw.index L) →
      (hits f (fieldJet E ρ f) L).card ≤ (hits f (fieldJet E ρ f) H).card) →
    n*1000000000000 < (hits f (fieldJet E ρ f) H).card →
    (hits f (fieldJet E ρ f) H).card ≤ N*1000000000000 → False

def startCell (b u A U P N : ℕ) : Cell := ⟨b,u,A,U,1000000-P,N,264939-N⟩

def Prepared (b u A U n N P p q z : ℕ) (ds : List Move) : Prop :=
  P ≤ 1000000 ∧ N ≤ 264939 ∧
    Pay 1 b b u 0 0 (1000000-P) n 0 (n*(b-1)) z ∧
    Room (startCell b u A U P N) n p q ds

instance : Decidable (Prepared b u A U n N P p q z ds) := by unfold Prepared; infer_instance

theorem start (pass : PeakSource b u (n*1000000000000) A U)
    (hi : StripLicense A U b u P p q 15)
    (lo : ShortLicense A U b u P p q)
    (z : ℕ) (ds : List Move) (hc : Prepared b u A U n N P p q z ds) :
    Rejected b u n N := by
  intro E _ _ _ k _ _ _ _ ρ f D₀ S₀ F J H g fit τ hlo hhi stock count raw h he hu hb ht hs hmax hn hN
  subst b u
  obtain ⟨hP,hcap,hpay,hroom⟩ := hc
  obtain ⟨I,L,hd,hL⟩ := pass.opening g fit τ hlo hhi raw h hb hs hn
  have hready : ReadyFactor k f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
      H.totalDegree (Raw.index H) (hits f (fieldJet E ρ f) H) :=
    ⟨h.incidence,h.active,h.degree,h.weight,h.box,h.access g le_rfl hb ht⟩
  have hb₀ : 0 < H.totalDegree := by have := h.incidence.index_le;have := h.positive;omega
  have hcard : payVolume H.totalDegree (Raw.index H) n 0 (n*(H.totalDegree-1)) ≤
      (hits f (fieldJet E ρ f) H).card := by
    unfold payVolume
    rw [Nat.mul_sub,Nat.mul_one,Nat.zero_mul,Nat.add_zero,
      Nat.sub_sub_self (by simpa using Nat.mul_le_mul_left n hb₀)]
    exact hn.le
  obtain ⟨σ,hcost,hcredit⟩ := hpay.extra (b:=H.totalDegree) le_rfl le_rfl
  have hw := Bundle.empty.append (g:=g) hready (by simp) hpay.2.1 hcard hcost
  rw [one_mul,zero_add] at hw
  let a := startCell H.totalDegree (Raw.index H) A U P N
  have board : Board a ρ f E g H σ := by
    refine ⟨fit,⟨D₀,S₀,τ,hlo,hhi⟩,stock,?_,⟨I,L,hd,hL⟩,hw,hcredit,le_rfl,le_rfl,?_⟩
    · exact fun G L hG h₁ h₂ h₃ => (hmax G L hG h₁ h₂ h₃).trans hN
    simp only [a,startCell];omega
  exact board.endgame hi lo (by change 1000000-P+P=1000000;omega) hroom
    (fun _ _ a hact hr _ _ _ h₁ h₂ h₃ =>
      a.pair g fit τ hlo hhi h hact hb hr ((Nat.mul_le_mul_right _ h₁).trans hn.le) h₂ h₃)

end Trail
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail
open Auto
variable {N z x i j : ℕ}

/-- Once the first factor is too costly in tags, its own fee suffices. -/
theorem solo (b u n N z : ℕ) (hc : Pay 0 b b u 0 0 1000000 n 0 (n*(b-1)) z) :
    Rejected b u n N := by
  intro E _ _ _ k _ _ _ _ ρ f D₀ S₀ F J H g fit τ hlo hhi stock count raw h he hu hb ht hs hmax hn hN
  subst b u
  have hready : ReadyFactor k f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
      H.totalDegree (Raw.index H) (hits f (fieldJet E ρ f) H) :=
    ⟨h.incidence,h.active,h.degree,h.weight,h.box,h.access g le_rfl hb ht⟩
  have hb₀ : 0 < H.totalDegree := by have := h.incidence.index_le; have := h.positive; omega
  refine hc.deny (Bundle.empty (g:=g)) hready le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
    (by simp) (by simp) ?_
  rw [Nat.zero_mul,Nat.add_zero,show n*H.totalDegree=n*(H.totalDegree-1)+n by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hb₀]
    rw [Nat.mul_add,Nat.mul_one],Nat.add_mul]
  rw [Nat.add_comm (n*(H.totalDegree-1)*1000000000000)]
  exact Nat.add_lt_add_right hn _

inductive Piece : Type where
  | mark {b u n N : ℕ} (proof : Rejected b u n N)

def splice (b u n : ℕ) : List Piece → Bool
  | [] => decide (narrowCap b u ≤ n*1000000000000)
  | @Piece.mark r t i j _ :: ps => decide (r=b ∧ t=u ∧ i≤n) && splice b u j ps

def columns (u : ℕ) (l : ℕ) : List (List Piece) → Bool
  | [] => decide (ticketLimit u < l)
  | ps :: qs => splice l u (2069*u) ps && columns u (l+1) qs

def first (u : ℕ) := max ((u+2)/3) (edgeBase u)

def ledger (i : ℕ) : List (List (List Piece)) → Bool
  | [] => decide (17 < i)
  | qs :: rs => columns i (first i) qs && ledger (i+1) rs

def Gone (b u x : ℕ) :=
  ∀ n N : ℕ, Rejected b u n N → n*1000000000000<x → x≤N*1000000000000 → False

private theorem splice.ok {ps : List Piece} (h : splice b u n ps=true)
    (hn : n*1000000000000 < x) (hx : x ≤ narrowCap b u) (hg : Gone b u x) : False := by
  induction ps generalizing n with
  | nil =>
    rw [splice,decide_eq_true_eq] at h
    omega
  | cons v ps ih =>
    cases v with
    | @mark r t i j hv =>
      rw [splice,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,hi⟩,ht⟩ := h
      rcases le_or_gt x (j*1000000000000) with hh|hh
      · exact hg i j hv ((Nat.mul_le_mul_right _ hi).trans_lt hn) hh
      exact ih ht hh

private theorem columns.ok {qs : List (List Piece)} (h : columns u l qs=true)
    (hl : l ≤ b) (h₀ : NarrowRange b u x) (hg : Gone b u x) : False := by
  induction qs generalizing l with
  | nil =>
    rw [columns,decide_eq_true_eq] at h
    exact h.not_ge (hl.trans h₀.high)
  | cons ps qs ih =>
    rw [columns,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with he|ht
    · subst l
      exact splice.ok h.1 h₀.first h₀.last hg
    exact ih h.2 ht

private theorem ledger.ok {rs : List (List (List Piece))} (h : ledger i rs=true)
    (hi : i ≤ u) (h₀ : NarrowRange b u x) (hg : Gone b u x) : False := by
  induction rs generalizing i with
  | nil =>
    rw [ledger,decide_eq_true_eq] at h
    exact h.not_ge (hi.trans h₀.upper)
  | cons qs rs ih =>
    rw [ledger,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with he|ht
    · subst i
      have := h₀.feasible
      exact columns.ok h.1 (max_le (by omega) h₀.low) h₀ hg
    exact ih h.2 ht

def Complete := ∀ b u x : ℕ, NarrowRange b u x → Gone b u x → False

theorem finish (rs : List (List (List Piece))) (h : ledger 3 rs=true) : Complete :=
  fun _ _ _ c d => ledger.ok h c.lower c d

end Trail

theorem Leading.small_resolved_of (a : Leading ρ f E J H 2069)
    (g : MidConcrete k f jets) (fit : Fits f 132125)
    (τ : JetTrace ρ f D₀ S₀) (hlo : 981 ≤ D₀.natDegree) (hhi : D₀.natDegree ≤ 1042)
    (stock : ∀ R H : Form k, MidPrimeCase f jets R H → False)
    (count : f.labels.card = 264940000000000000) (s : RawSeed ρ f F)
    (hb : H.totalDegree ≤ 150) (hu : Raw.index H ≤ 65)
    (branch : H ∣ F ∨ Eligible H.totalDegree (Raw.index H))
    (hmax : ∀ G L : Form k, Leading ρ f E G L 2069 → L.totalDegree ≤ 150 →
      Raw.index L ≤ 65 → Eligible L.totalDegree (Raw.index L) →
      (hits f jets L).card ≤ (hits f jets H).card)
    (hc : Trail.Complete) : False := by
  apply hc _ _ _ (a.narrow_range g fit τ hlo hhi stock hb hu)
  intro n N hr
  exact hr g fit τ hlo hhi stock count s a rfl rfl hb hu branch hmax

end Aster71.Contact.Entry
end
end
