import ProximityPrize.SubmissionLower.P16BevelBank
import ProximityPrize.SubmissionLower.P17LabelStopGroup
import ProximityPrize.SubmissionLower.P17CreditClearGroup
import ProximityPrize.SubmissionLower.P17TaxRankGroup
import ProximityPrize.SubmissionLower.P16CreditCrown

section PartP16CreditWidth
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}

open Contact Banner

theorem focus (F : MvPolynomial Coord E) :
    3*idx F ≤ 3*F.totalDegree + 2*Banner.width F := by
  rw [mul_comm 3 (idx F),←Nat.le_div_iff_mul_le (by decide : 0<3)]
  apply cap_equiv.mpr
  intro x hx
  have hh : tail x ≤ Banner.width F := highest Banner.scale F _ hx
  have hd : x.degree ≤ F.totalDegree := le_totalDegree hx
  change ord x ≤ _
  rw [tail_eq] at hh
  rw [deg_eq] at hd
  rw [ord_eq]
  omega

end Pine71.Credits
end
end PartP16CreditWidth

section PartP16CreditBand
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

variable [CharP E 2130706433] [Infinite E]

def Band (b u p e v n : ℕ) :=
  ∀q,3≤q → q≤u → 3*u≤3*b+2*q → ∀s,3≤s → s≤v → 3*v≤3*e+2*s →
  ∃ j r i t σ ns,j≤q ∧ q≤r ∧ i≤s ∧ s≤t ∧ Worth b u p e v n j r i t σ ns

theorem Band.false_of [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Full fam jets L₁ b u T₁) (g : Full fam jets L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Concrete k fam jets)
    (hp : p<T₁.card) (hn : n<T₂.card) (hv : Band b u p e v n) : False := by
  have hb := Credits.focus L₁
  have he := Credits.focus L₂
  rw [h.degree,h.index] at hb
  rw [g.degree,g.index] at he
  obtain ⟨_,_,_,_,_,_,h₀,h₁,h₂,h₃,hv⟩ :=
    hv _ (Plane.partial_width h.derivative) ((width_bound _).trans h.index.le) hb
      _ (Plane.partial_width g.derivative) ((width_bound _).trans g.index.le) he
  exact reject τ h g hc hr hp hn h₀ h₁ h₂ h₃ hv

end Pine71.Port
end
end PartP16CreditBand

section PartP16LabelFleet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

variable {X₀ X₁ : Spec} {σ : Scale}
variable [CharP E 2130706433] [Infinite E]
local notation "ζ" => (RingHom.comp (lifted E) ρ)

namespace Rapid
def run (x y : Spec) (s : Scale) : List ℕ→ℕ→ℕ→ℤ
  | [],a,w => fareEnd s a w
  | n::ns,a,w => if served x y n a w then sprint x y s n a w +
      run x y s ns (a-n*(x.b+y.b)) (w-n*(x.u+y.u)) else fareEnd s a w

def profit (x y : Spec) (σ : Scale) (ns : List ℕ) (a w m : ℕ) :=
  σ.ok ∧ x.b*a<2130706433 ∧ y.b*a<2130706433 ∧ Profitable a w σ.length m (run x y σ ns a w).toNat

instance (x y : Spec) (σ : Scale) (ns : List ℕ) (a w m : ℕ) : Decidable (profit x y σ ns a w m) := by
  unfold profit Scale.ok Profitable
  infer_instance

theorem combined (x : Covers fam J T₁ L₁ X₀) (y : Covers fam J T₂ L₂ X₁)
    (hx : ∀z∈T₁,eval (J z) L₂≠0) (hy : ∀z∈T₂,eval (J z) L₁≠0)
    (g : Concrete k fam J) (hs : σ.ok)
    (h₀ : X₀.b*a<2130706433) (h₁ : X₁.b*a<2130706433)
    (ns : List ℕ) (w : ℕ) (ρ : K→+*k) :
    Settled ((lifted E).comp ρ) J (T₁∪T₂) a w σ.length 0 (run X₀ X₁ σ ns a w) := by
  have he : (T₁∪T₂).Nonempty := x.full.nonempty.mono subset_union_left
  have hz : ∀z∈T₁∪T₂,Exact (J z) (L₁*L₂) 1 := by
    intro z h
    rcases mem_union.mp h with h|h
    · exact (Exact.regular (x.full.vanishes _ h) (x.regular _ h)).mul (Exact.absent (hx _ h))
    exact (Exact.absent (hy _ h)).mul (Exact.regular (y.full.vanishes _ h) (y.regular _ h))
  have hr : 0<X₀.b+X₁.b := by
    have := x.full.degree_pos
    omega
  have ht : 0<X₀.u+X₁.u := by have := x.full.low;omega
  have base (a w) : Settled ((lifted E).comp ρ) J (T₁∪T₂) a w σ.length 0 (fareEnd σ a w) := by
    rw [fareEnd,massN_eq]; exact settle_last _ _ he _ _ _ _
  induction ns generalizing a w with
  | nil => exact base _ _
  | cons n ns ih =>
    rw [run]
    split
    · rename_i h
      obtain ⟨hn,ha,hw⟩ := h
      have hw' : 0<w := (Nat.mul_pos hn ht).trans_le hw
      have hb (i) (hi : i<n) : X₁.b ≤ a-i*(X₀.b+X₁.b)-X₀.b ∧ X₀.b ≤ a-i*(X₀.b+X₁.b) := by
        have h := (Nat.mul_le_mul_right (X₀.b+X₁.b) hi).trans ha
        rw [Nat.succ_mul] at h;omega
      have hu (i) (hi : i<n) : X₁.u ≤ w-i*(X₀.u+X₁.u)-X₀.u ∧ X₀.u ≤ w-i*(X₀.u+X₁.u) := by
        have h := (Nat.mul_le_mul_right (X₀.u+X₁.u) hi).trans hw
        rw [Nat.succ_mul] at h;omega
      have hnext := ih (a:=a-n*(X₀.b+X₁.b)) ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_lt h₀)
        ((Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans_lt h₁) (w-n*(X₀.u+X₁.u))
      rw [sprint_eq _ _ _ hr ht ha hw]
      exact split_bill hz subset_union_left subset_union_right hy hr ht ha hw
        (rates_region X₀ σ _ _ _ a w 0 0) (rates_region X₁ σ _ _ _ a w X₀.b X₀.u)
        (fun i hi => rates_bill x g hs (X₀.b+X₁.b) (X₀.u+X₁.u) n 0 0 (Nat.sub_le ..) (Nat.sub_le ..) hw' (hb i hi).2 (hu i hi).2 h₀ ρ)
        (fun i hi => rates_bill y g hs (X₀.b+X₁.b) (X₀.u+X₁.u) n X₀.b X₀.u ((Nat.sub_le ..).trans (Nat.sub_le ..))
          ((Nat.sub_le ..).trans (Nat.sub_le ..)) hw' (hb i hi).1 (hu i hi).1 h₁ ρ)
        hnext
    exact base _ _

theorem exclude_pair [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (x : Covers fam jets T₁ L₁ X₀) (y : Covers fam jets T₂ L₂ X₁)
    (hx : ∀z∈T₁,eval (jets z) L₂≠0) (hy : ∀z∈T₂,eval (jets z) L₁≠0)
    (g : Concrete k fam jets) {ns : List ℕ}
    (hv : profit X₀ X₁ σ ns a w m) : False := by
  obtain ⟨hs,h₀,h₁,hf⟩ := hv
  obtain ⟨c,hc,he⟩ := combined x y hx hy g hs h₀ h₁ ns w ρ
  have ht : c≤(run X₀ X₁ σ ns a w).toNat := by
    simp only [Nat.cast_zero,zero_mul,add_zero] at he
    omega
  exact impossible τ hf ((hc.larger ht).restrict (union_subset x.full.inside y.full.inside))



def Worth (b u p e v n q t s r : ℕ) (σ : Scale) (ns : List ℕ) :=
  0<clearCount b u p e v ∧ 0<clearCount e v n b u ∧
  profit (allot b u p e v q t) (allot e v n b u s r) σ ns 147500 63000 109872

instance (b u p e v n q t s r : ℕ) (σ : Scale) (ns : List ℕ) :
    Decidable (Worth b u p e v n q t s r σ ns) := by
  unfold Worth;infer_instance

theorem reject [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Full fam jets L₁ b u T₁) (g : Full fam jets L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Concrete k fam jets)
    (hp : p<T₁.card) (hn : n<T₂.card)
    (hq : q≤Banner.width L₁) (ht : Banner.width L₁≤t)
    (hs : s≤Banner.width L₂) (hw : Banner.width L₂≤r)
    {ns : List ℕ} (hV : Worth b u p e v n q t s r σ ns) : False := by
  obtain ⟨hl,hm,ho⟩ := hV
  exact exclude_pair τ (cover_visible h g hc hr.toSetup hp hl hq ht)
    (cover_visible g h hc.symm hr.toSetup hn hm hs hw)
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2) hr ho
def Band (b u p e v n : ℕ) :=
  ∀q,3≤q → q≤u → 3*u≤3*b+2*q → ∀s,3≤s → s≤v → 3*v≤3*e+2*s →
  ∃ j r i t σ ns,j≤q ∧ q≤r ∧ i≤s ∧ s≤t ∧ Worth b u p e v n j r i t σ ns

theorem Band.false_of [CharP k 2130706433] (τ : Swell.Trace ρ fam D S)
    (h : Full fam jets L₁ b u T₁) (g : Full fam jets L₂ e v T₂)
    (hc : IsRelPrime L₁ L₂) (hr : Concrete k fam jets)
    (hp : p<T₁.card) (hn : n<T₂.card) (hv : Band b u p e v n) : False := by
  have hb := Credits.focus L₁
  have he := Credits.focus L₂
  rw [h.degree,h.index] at hb
  rw [g.degree,g.index] at he
  obtain ⟨_,_,_,_,_,_,h₀,h₁,h₂,h₃,hv⟩ :=
    hv _ (Plane.partial_width h.derivative) ((width_bound _).trans h.index.le) hb
      _ (Plane.partial_width g.derivative) ((width_bound _).trans g.index.le) he
  exact reject τ h g hc hr hp hn h₀ h₁ h₂ h₃ hv


end Rapid

end Flex

end Pine71.Port
end
end PartP16LabelFleet

section PartP16LabelTickets
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Port
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact Biv Banner
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x : Shape} {P : Labels k}
  {fam : Family} {ρ : K →+* k} {z : K}
  {D : Polynomial k} {S : Axis k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {ξ : K→+*E} {J : K→Coord→E}
  {T T₁ T₂ : Finset K} {U : Submodule E (Scroll E)} {p₀ : Scroll E}
  {L L₁ L₂ : JetRing E}
open Tests Swell
variable {α β γ A W I B : ℕ} {x₀ y₀ x₁ y₁ θ : ℚ}
variable {χ ψ : ℤ}

namespace Flex

namespace Rapid

def gain (l c : ℕ) :=
  decide (147500≤l ∧ 2111343086134501385066737434375+c < (l+1)*84435125858006538456432787)

theorem gain_ok (hg : gain l c) : Profitable 147500 63000 l 109872 c := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true hg
  refine ⟨by decide,hl,?_⟩
  have one : 131071*degFast 147500 63000+262144*costFast 147500 63000 109872+
      1069*derFast 147500 63000+84435125858006538456432787=109872*178305*massFast 147500 63000 := by decide +kernel
  have two : 1069*poleFast 147500 63000=2111343086134501385066737434375 := by decide +kernel
  rw [←one]
  rw [←two] at hh
  linarith only [hh]

structure Ticket where
  q : ℕ
  t : ℕ
  s : ℕ
  r : ℕ
  blocks : ℕ
  stride : ℕ
  levels : List ℕ

def Ticket.scale (T : Ticket) : Scale := ⟨T.blocks,T.stride,0⟩

def Ticket.good (b u p e v n : ℕ) (T : Ticket) : Bool :=
  let x := allot b u p e v T.q T.t
  let y := allot e v n b u T.s T.r
  let σ := T.scale
  decide (0<clearCount b u p e v ∧ 0<clearCount e v n b u ∧
    0<σ.blocks*σ.stride ∧ σ.length<2130706433 ∧ b*147500<2130706433 ∧ e*147500<2130706433) &&
    gain σ.length (run x y σ T.levels 147500 63000).toNat

theorem Ticket.sound {T : Ticket} (h : T.good b u p e v n) :
    Worth b u p e v n T.q T.t T.s T.r T.scale T.levels := by
  obtain ⟨hi,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hi
  exact ⟨h₁,h₂,⟨h₃,h₄⟩,h₅,h₆,gain_ok hg⟩

def coversWidth (ts : List Ticket) (q s : ℕ) :=
  ts.any (fun T => decide (T.q≤q ∧ q≤T.t ∧ T.s≤s ∧ s≤T.r))

def windowed (b u e v : ℕ) (ts : List Ticket) :=
  (List.range (u+1)).all fun q => if 3≤q ∧ 3*u≤3*b+2*q then
    (List.range (v+1)).all fun s => if 3≤s ∧ 3*v≤3*e+2*s then coversWidth ts q s else true
  else true

def floorQ (b u : ℕ) := max 3 ((3*u+1-3*b)/2)

def monoWidth (b u e v : ℕ) (T : Ticket) :=
  decide (T.q≤floorQ b u ∧ u≤T.t ∧ T.s≤floorQ e v ∧ v≤T.r)

def widthCheck (b u e v : ℕ) : List Ticket → Bool
  | [T] => monoWidth b u e v T
  | ts => windowed b u e v ts

theorem width_ok {ts : List Ticket} (h : widthCheck b u e v ts)
    (hq : 3≤q) (h₁ : q≤u) (h₂ : 3*u≤3*b+2*q)
    (hs : 3≤s) (h₃ : s≤v) (h₄ : 3*v≤3*e+2*s) : coversWidth ts q s := by
  unfold widthCheck at h
  split at h
  · rename_i T
    have := of_decide_eq_true h
    unfold floorQ at this
    simp [coversWidth];omega
  have he := List.all_eq_true.mp h q (List.mem_range.mpr (Nat.lt_succ_of_le h₁))
  rw [if_pos ⟨hq,h₂⟩] at he
  have hx := List.all_eq_true.mp he s (List.mem_range.mpr (Nat.lt_succ_of_le h₃))
  rwa [if_pos ⟨hs,h₄⟩] at hx

def inspect (b u p e v n : ℕ) (ts : List Ticket) :=
  widthCheck b u e v ts && ts.all (Ticket.good b u p e v n)

theorem examine {ts : List Ticket} (h : inspect b u p e v n ts) : Band b u p e v n := by
  intro q hq h₁ h₂ s hs h₃ h₄
  obtain ⟨hw,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨T,ht,ho⟩ := List.any_eq_true.mp (width_ok hw hq h₁ h₂ hs h₃ h₄)
  obtain ⟨ha',hb,hc,hd⟩ := of_decide_eq_true ho
  exact ⟨_,_,_,_,_,_,ha',hb,hc,hd,Ticket.sound (List.all_eq_true.mp ha T ht)⟩

def solo (b u e v N f : ℕ) (ns : List ℕ) : Ticket :=
   ⟨floorQ b u,u,floorQ e v,v,N,f,ns⟩
end Rapid

end Flex

end Pine71.Port
end
end PartP16LabelTickets

section PartP16CreditMenu
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

open Port.Flex.Rapid

structure Menu (b u p : ℕ) where
  bids : List Bid
  card : Option (List Ticket)

def Menu.test (T : Menu b u p) (e v x : ℕ) : Bool :=
  match T.card with
  | none => false
  | some ts => forceN (x/1000000000000*1000000000000) fun q => inspect b u p e v q ts

def Menu.ok (T : Menu b u p) (n e v A U x : ℕ) :=
  let result := climb b u p n e v A U x T.bids
  decide (rival b u n e v ≤ result) || T.test e v result

theorem Menu.refute (τ : Swell.Trace ρ f D S) (g : Concrete k f jets)
    (hr : Seed f jets R) (h : Rich f jets R H p) (hQ : Rich f jets R Q x)
    (hc : IsRelPrime (toE H) (toE Q)) (hd : H*Q ∣ R)
    (ha : R.totalDegree ≤ A+H.totalDegree) (hu : ix R ≤ U+ix H)
    (hn : (hits f jets H).card ≤ n)
    (hb : (hits f jets Q).card ≤ rival H.totalDegree (ix H) n Q.totalDegree (ix Q))
    {T : Menu H.totalDegree (ix H) p} (ho : T.ok n Q.totalDegree (ix Q) A U x) : False := by
  have he := reach g hr h hQ hc hd ha hu hn T.bids
  rcases Bool.or_eq_true_iff.mp ho with hr'|ht
  · exact he.not_ge (hb.trans (of_decide_eq_true hr'))
  unfold test at ht
  split at ht
  · contradiction
  rw [forceN_eq] at ht
  exact (examine ht).false_of τ h.full hQ.full hc g h.large
    (lt_of_le_of_lt (Nat.div_mul_le_self _ 1000000000000) he)

abbrev Offers (b u p : ℕ) := ℕ → ℕ → Menu b u p

def retag (W : Trial) (d : ℕ) : Trial := {W with c:=d}

def policy (I : Offers b u p) (W : Trial) (d n A U : ℕ) :=
  decide (W.c≤d ∧ 0<A ∧ 0<U ∧ W.r≤b ∧ W.t≤u ∧ Ahead b u p W.z ∧ n+295+(retag W d).price U<target) &&
  limits W (fun e v =>
    decide (InRange e v ∧ Below e v (295+e) (128+v) ((retag W d).price v)) &&
    (I e v).ok n e v A U ((retag W d).price v))

theorem sweep {d : ℕ} (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (cp : Capped f jets R) (rank : Ranked f jets R H)
    (h : Rich f jets R H p) (hn : (hits f jets H).card ≤ n)
    (hs : ∃ F, Seed f jets (H*F) ∧ F.totalDegree ≤ A ∧ ix F ≤ U)
    (hw : Taxed W A U)
    {I : Offers H.totalDegree (ix H) p} (hi : policy I W d n A U) : False := by
  obtain ⟨g⟩ := src.table
  obtain ⟨F,hF,hA,hU⟩ := hs
  have hh : Rich f jets (H*F) H p := ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  have hF' := right_ne_zero_of_mul hF.ne
  have ha : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hF'];omega
  have hu : ix (H*F) ≤ U+ix H := by rw [index_mul h.prime.ne_zero hF'];omega
  obtain ⟨he,hk⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨hle,hb,ht,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true he
  obtain ⟨Q,hq₁⟩ := hF.retry_cap (W:=retag W d) g.toSetup hh.divides hu
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) h₄)
  have hQ : Excess f jets (H*F) H Q W :=
    ⟨hq₁.toAtom,hq₁.joint,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) hq₁.large⟩
  obtain ⟨hq₀,hL⟩ := hQ.focus_tax g hF hw hb ht
    (by rw [limitA,if_neg (Nat.ne_of_gt hb)];exact ha)
    (by rw [limitU,if_neg (Nat.ne_of_gt ht)];exact hu)
    (hh.reserve g.toSetup h₁ h₂ h₃.sound)
  have hq : Rich f jets (H*F) Q ((retag W d).price (ix Q)) :=
    ⟨hq₀.toAtom,hq₀.full,hq₁.large.trans_le (card_le_card (sites_subset ..))⟩
  obtain ⟨hv,ho⟩ := Bool.and_eq_true_iff.mp (limits_sound hk (hq.possible hF hL))
  obtain ⟨hin,hbelow⟩ := of_decide_eq_true hv
  have ret := hq₁.return_to src.seed h.divides g.toSetup hq hbelow
  have hq' : Rich f jets R Q ((retag W d).price (ix Q)) := ⟨ret.toAtom,hq.full,hq.large⟩
  exact Menu.refute τ g hF hh hq hQ.coprime hQ.joint ha hu hn (rival_bound cp rank hn hq' hin) ho

end Pine71.Credits
end
end PartP16CreditMenu

section PartP16FencePrior
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def sharpAhead (b u n z : ℕ) :=
  7736200000 * mv b u (originRate b u) 144500 63000 +
    (z+1)*(7736200000*mv b u (originRate b u) b u) < (z+1)*720*n

instance : Decidable (sharpAhead b u n z) := by unfold sharpAhead;infer_instance

theorem sharpReserve (src : Source ρ f R E)
    (h : Rich f jets R H n)
    (hp : openingLight H.totalDegree (ix H) 0 0 0)
    (hc : sharpAhead H.totalDegree (ix H) n z) :
    Prior (toE H) f.labels jets 144500 63000 H.totalDegree (ix H) z := by
  obtain ⟨g⟩ := src.table
  have mini := tiny_supply (E:=E) ρ f (fun {_} hz => src.fits _ hz)
  have hc' : IsRelPrime (1 : MvPolynomial Coord E) (toE H) := isRelPrime_one_left
  have hx := mini.auxiliary (Prior.none _ _ _ _ 0) h.full.toTypeCap h.full.derivative hc'
    (by decide) (hp.sound le_rfl)
  obtain ⟨G,hG,hdeg,_,hsf,hv⟩ := hx.subset h.full.inside
  obtain ⟨B,l,hB⟩ := origin_gauge h.full.low h.full.small
  have hb := hB.band h.full.toTypeCap h.full.active
  have hj := g.jets_at h.full.inside
  have hr := hb.solid g.rates g.properties hj (h.toAtom.box src.seed) (by decide)
    ⟨G,hG,hdeg.trans (by decide),hsf,hv⟩
  have scene := hb.scene g.rates (by decide) hj (w₀:=fun _ => 1)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact h.full.vanishes z hz))
    (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hr
  apply Prior.of_model (h.full.model hB.toRoom) scene h.full.derivative h.full.inside
  let b := H.totalDegree
  let u := ix H
  have ht : (7736200000:ℚ)*(mv b u (originRate b u) 144500 63000:ℚ) +
      ((z:ℚ)+1)*(7736200000*(mv b u (originRate b u) b u:ℚ)) < ((z:ℚ)+1)*720*n := by
    unfold sharpAhead at hc
    exact_mod_cast hc
  have hs : 33*vRate u ≤ originRate b u := le_max_left ..
  rw [mv_eq hs,mv_eq hs,←hB.mixed_eq,←hB.mixed_eq] at ht
  have ha := renormalize hB.speed.pos B H.totalDegree (ix H) 144500 63000 7736200000
  have hw := renormalize hB.speed.pos B H.totalDegree (ix H) H.totalDegree (ix H) 7736200000
  dsimp [b,u] at ht
  have hn : (n:ℚ) ≤ ((hits f jets H).card:ℚ) := by exact_mod_cast h.large.le
  linarith only [ht,ha,congrArg (fun x : ℚ => ((z:ℚ)+1)*x) hw,mul_le_mul_of_nonneg_left hn (show 0≤(z:ℚ)+1 by positivity)]


end Pine71.Credits
end
end PartP16FencePrior

section PartP16FenceLaunch
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

theorem openRich (h : Raw.Opening f y R H) (g : Concrete k f y) (hr : Seed f y R) (hu : ix H ≤ 22) :
    Rich f y R H (openingPrice H.totalDegree (ix H)) := by
  have he := h.excess
  have hx : bill15 (ix H) ≤ (sites f y 1 H).card := by
    rw [sites_one]
    refine le_trans ?_ h.large.le
    have := index_le_degree H
    unfold openingPrice bill15
    omega
  have hd := Reserve.one (W:=focusOnly) f y R rfl rfl
  have hi := h.toAtom.degree hr
  obtain ⟨hf,_⟩ := Aperture.focus (hr.regular H h.toAtom) g he.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive hi (by omega)
    (h.toAtom.box hr) (by decide) hx
  rw [sites_one] at hf
  exact ⟨h.toAtom,hf,h.large⟩

def NoInside (f : Family) (y : K → Coord → E) (R : Form k) :=
  ∀ Q : Form k, Raw.Opening f y R Q → InRange Q.totalDegree (ix Q) → False

def Cheap (b u n : ℕ) :=
  0<n ∧ openingLight b u 0 0 0 ∧ ∃ x : Window, x.lo=b ∧ x.hi=b ∧
    startWindowI x u 0 0 0 n (peakFee b u)

theorem cheapHits (src : Source ρ f R E)
    (h : Rich f jets R H p)
    (he : Cheap H.totalDegree (ix H) n) :
    (hits f jets H).card ≤ n := by
  obtain ⟨g⟩ := src.table
  obtain ⟨hn,hc,x,hl,hr,hw⟩ := he
  have hd := Reserve.one (W:=focusOnly) f jets R rfl rfl
  have ha := src.seed.regular H h.toAtom h.full.derivative
  exact (h.full.price_start (tiny_supply ρ f (fun {_} hz => src.fits _ hz))
    (early_supply Biv.launch_surplus ρ f (fun {_} hz => src.fits _ hz))
    g hd.prior (by intro z hz;simp) ha (h.toAtom.box src.seed) (by decide)
    hn (Or.inr ⟨hc.sound le_rfl,hw.sound h.full.low hl.le hr.ge⟩) h.full.low).le

def stable (W : Trial) := limits W (fun b u => decide (InRange b u ∧ openingPrice b u ≤ W.price u))

def Strong (b u p n A U : ℕ) (W : Trial) :=
  0<A ∧ 0<U ∧ W.r≤b ∧ W.t≤u ∧
    (Ahead b u p W.z ∨ (openingLight b u 0 0 0 ∧ sharpAhead b u p W.z)) ∧
    n+295+W.price U<target ∧ stable W = true

instance : Decidable (Strong b u p n A U W) := by unfold Strong;infer_instance

theorem cheaper (src : Source ρ f R E) (no : NoInside f jets R)
    (h : Rich f jets R H p) (hn : (hits f jets H).card ≤ n)
    (ha : R.totalDegree ≤ A+H.totalDegree) (hu : ix R ≤ U+ix H)
    (hw : Taxed W A U)
    (he : Strong H.totalDegree (ix H) p n A U W) : False := by
  obtain ⟨g⟩ := src.table
  obtain ⟨ha',hu',hr,ht,h₁,h₂,h₃⟩ := he
  have hd : Reserve f jets R H W := by
    rcases h₁ with hc|⟨hc,hz⟩
    · exact h.reserve g.toSetup hr ht hc.sound
    exact ⟨h.divides,(sharpReserve src h hc hz).narrow le_rfl le_rfl hr ht le_rfl⟩
  obtain ⟨Q,hq⟩ := src.seed.retry_cap (W:=W) g.toSetup h.divides hu
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) h₂)
  obtain ⟨hq',hL⟩ := hq.focus_tax g src.seed hw ha' hu'
    (by rw [limitA,if_neg (Nat.ne_of_gt ha')];exact ha)
    (by rw [limitU,if_neg (Nat.ne_of_gt hu')];exact hu) hd
  unfold stable at h₃
  obtain ⟨hi,hp⟩ := of_decide_eq_true (limits_sound h₃ (hq'.possible src.seed hL))
  exact no Q ⟨hq'.toAtom,hp.trans_lt hq'.large⟩ hi

def Eliminate (b u : ℕ) : Prop :=
  ∀ {k : Type} [Field k] {E : Type} [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {f : Family} {ρ : K →+* k} {R H : Form k},
    Source ρ f R E → NoInside f (fieldJet E ρ f) R →
    H.totalDegree=b → Raw.index H=u →
    Rich f (fieldJet E ρ f) R H (openingPrice b u) → False

theorem directClose (hw : Taxed W A U)
    (ht : Strong b u (openingPrice b u) n A U W)
    (ha : 295≤A+b ∧ 128≤U+u) (hc : Cheap b u n) :
    Eliminate b u := by
  intro k _ E _ _ _ _ _ _ f ρ R H src no hb hu h
  subst b u
  exact cheaper src no h (cheapHits src h hc) (src.seed.degree.trans ha.1)
    (src.seed.order.trans ha.2) hw ht


end Pine71.Credits
end
end PartP16FenceLaunch

section PartP16CreditNine
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Pine71.Port

theorem pairNine6at7 : Band 7 6 10431000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨4,87500,1300⟩,[573,678,878,2071],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at8 : Band 8 6 10722000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨4,87500,1300⟩,[573,678,878,2071],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at2 : Band 2 5 7577000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨5,5,9,9,⟨3,116666,1400⟩,[841,1089,2570],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at3 : Band 3 5 7868000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at4 : Band 4 5 8159000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨4,87500,1300⟩,[614,726,941,2219],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at5 : Band 5 5 8450000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨4,87500,1300⟩,[614,726,941,2219],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at6 : Band 6 5 8741000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨4,87500,1300⟩,[614,726,941,2219],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at7 : Band 7 5 9032000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨4,87500,1300⟩,[614,726,941,2219],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at8 : Band 8 5 9323000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨4,87500,1300⟩,[614,726,941,2219],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at9 : Band 9 5 9614000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at10 : Band 10 5 9905000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at11 : Band 11 5 10196000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at12 : Band 12 5 10425000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine5at13 : Band 13 5 10425000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,5,9,9,⟨5,70000,1300⟩,[484,548,648,840,1980],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at11 : Band 11 6 11595000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨6,58333,1300⟩,[452,511,605,784,1848],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at4 : Band 4 6 9558000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨5,70000,1300⟩,[452,511,605,784,1848],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at5 : Band 5 6 9849000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨4,87500,1300⟩,[573,678,878,2071],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at6 : Band 6 6 10140000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨4,87500,1300⟩,[573,678,878,2071],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at9 : Band 9 6 11013000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨5,70000,1300⟩,[452,511,605,784,1848],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at10 : Band 10 6 11304000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨5,70000,1300⟩,[452,511,605,784,1848],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at12 : Band 12 6 11886000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨6,58333,1300⟩,[318,344,381,431,509,660,1557],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at13 : Band 13 6 12177000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨6,58333,1300⟩,[318,344,381,431,509,660,1557],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at14 : Band 14 6 12468000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  by_cases h : q≤4
  · exact ⟨3,4,9,9,⟨6,58333,1300⟩,[318,344,381,431,509,660,1557],by omega,by omega,by omega,by omega,by decide +kernel⟩
  exact ⟨5,6,9,9,⟨3,116666,1300⟩,[785,1017,2398],by omega,by omega,by omega,by omega,by decide +kernel⟩

theorem pairNine6at15 : Band 15 6 12510000000000000 3 9 73578000000000000 := by
  intro q hq hq' qx s hs hs' sx
  exact ⟨3,6,9,9,⟨8,43750,1300⟩,[277,296,322,356,402,476,617,1454],by omega,by omega,by omega,by omega,by decide +kernel⟩

end Pine71.Port
end PartP16CreditNine
