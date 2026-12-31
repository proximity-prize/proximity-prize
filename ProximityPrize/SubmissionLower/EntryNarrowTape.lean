import ProximityPrize.SubmissionLower.EntryShortLicense
import ProximityPrize.SubmissionLower.EntryNarrowTrail
import ProximityPrize.SubmissionLower.EntryStripLicense
import ProximityPrize.SubmissionLower.EntryDuetSheet1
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
