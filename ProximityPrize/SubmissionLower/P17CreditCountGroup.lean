import ProximityPrize.SubmissionLower.P16Arc020
import ProximityPrize.SubmissionLower.P16BevelBank
import ProximityPrize.SubmissionLower.P16BevelTangent

section PartP16CreditCount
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

theorem row (hp : Prior D f.labels y a w r t z)
    {V : Submodule E (MvPolynomial Coord E)} (h : Stage f.labels y a w j V) :
    finrank E V ≤ debit a w ((j-z)*r) ((j-z)*t) := by
  have he : ∀ p ∈ V,hp.piece j ∣ p :=
    fun p h' => hp.divides (h.cap h') (h.contact p h')
  rw [←extract_eq (hp.piece_ne j) he]
  exact (Envelope.of_extraction h.cap (hp.piece_ne j) (hp.deg j) (hp.wt j)).rank

theorem limit (g : Setup f y) (hp : Prior D f.labels y 144500 63000 r t z) :
    longSum ≤ ((z*debit 144500 63000 0 0 + occupancy 144500 63000 r t 0 0 0 144500:ℕ):ℚ) := by
  let V (j : ℕ) := debit 144500 63000 ((j+1-z)*r) ((j+1-z)*t)
  refine g.supply.lower.trans (Nat.cast_le.mpr ?_)
  refine (sum_le_sum (s:=range 144500) (g:=V)
    (fun j hj => row hp (g.supply.proper _ (mem_range.mp hj)))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ z))
    (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [sum_range_add]
  have h₀ : ∑ j ∈ range z, V j = z*debit 144500 63000 0 0 := by
    trans ∑ _j ∈ range z, debit 144500 63000 0 0
    · apply sum_congr rfl
      intro j hj
      simp [V,Nat.sub_eq_zero_of_le (show j+1≤z from mem_range.mp hj)]
    simp
  rw [h₀]
  apply Nat.add_le_add_left
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  simp [V,roomAt,show z+j+1-z=j+1 by omega]


end Pine71.Credits
end
end PartP16CreditCount

section PartP16CreditLine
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

open Tests

theorem volume : debit 144500 63000 0 0 = 803242424113670751 := by
  have he := debitI_eq 144500 63000 0 0
  have hv : amt (debitI 144500 63000 0 0) = 864*803242424113670751 := by decide +kernel
  omega

def overpaid (z r t : ℕ) :=
  decide (z*803242424113670751 + occI 144500 63000 r t 0 0 0 ≤ 724176572010280097199)

theorem over_reject (g : Setup f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hi : 0 < i) (hj : 0 < j) (hr : i≤r) (ht : j≤t) (hv : overpaid z i j) : False := by
  have h₀ := limit g (hp.narrow le_rfl le_rfl hr ht le_rfl)
  rw [volume] at h₀
  have h₁ := of_decide_eq_true hv
  rw [occI_eq hi hj (by simp) (by simp)] at h₁
  exact (show (724176572010280097199:ℚ) < longSum by norm_num [longSum]).not_ge
    (h₀.trans (by exact_mod_cast h₁))

structure Line where
  delay : ℕ
  degree : ℕ
  width : ℕ
  total : ℕ
  stop : ℕ

namespace Line
def pay (L : Line) (r t : ℕ) := L.degree*r+L.width*t
def floorR (L : Line) (t : ℕ) := (L.total-L.width*t)/L.degree+1
def check (L : Line) :=
  decide (0<L.degree ∧ 0<L.stop) && overpaid L.delay 1 L.stop &&
  (List.range L.stop).all (fun t => decide (t=0) || overpaid L.delay (L.floorR t) t)

variable {L : Line}
theorem safe (h : L.check) (g : Setup f y)
    (hp : Prior D f.labels y 144500 63000 r t L.delay)
    (pos : r=0 ∧ t=0 ∨ 0<r ∧ 0<t) :
    L.pay r t ≤ L.total := by
  rcases pos with ⟨rfl,rfl⟩|⟨hr,ht⟩
  · simp [pay]
  obtain ⟨he',hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨he,hx⟩ := Bool.and_eq_true_iff.mp he'
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true he
  have hs : t<L.stop := lt_of_not_ge fun h' => over_reject g hp (by decide) h₂ hr h' hx
  have ho : overpaid L.delay (L.floorR t) t := by
    have hu := List.all_eq_true.mp hl t (List.mem_range.mpr hs)
    simpa [ht.ne'] using hu
  by_contra! hbig
  unfold pay at hbig
  refine over_reject g hp (Nat.succ_pos _) ht ?_ le_rfl ho
  apply Nat.div_lt_iff_lt_mul h₁ |>.mpr
  rw [mul_comm r]
  have hi := Nat.mul_pos h₁ hr
  omega

theorem add (L : Line) (i j r t : ℕ) :
    L.pay (i+r) (j+t) = L.pay i j + L.pay r t := by unfold pay;ring

end Line

end Pine71.Credits
end
end PartP16CreditLine

section PartP16CreditFund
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

open Raw Tests
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def feeAt (b u p : ℕ) (L : Line) :=
  if Ahead b u p L.delay then L.pay b u else 0

def budget (ls : List Line) : ℕ := (ls.map Line.total).sum
def allocation (ls : List Line) (b u p : ℕ) : ℕ := (ls.map (feeAt b u p)).sum

def permits (b u base : ℕ) : List Line → ℕ
  | [] => base
  | L::ls =>
    let v := permits b u base ls
    v + feeAt b u v L

theorem feeAt_mono (L : Line) (h : i≤j) : feeAt b u i L ≤ feeAt b u j L := by
  unfold feeAt
  have hh : Ahead b u i L.delay → Ahead b u j L.delay :=
    fun ht => lt_of_lt_of_le ht (Nat.mul_le_mul_left ((L.delay+1)*720) h)
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | contradiction | grind

theorem permits_le (ls : List Line) (b u p n : ℕ) :
    min (n+1) (permits b u p ls) ≤ p + allocation ls b u n := by
  induction ls with
  | nil => simpa [permits,allocation] using (min_le_right (n+1) p)
  | cons L ls ih =>
    rw [permits,show allocation (L::ls) b u n = feeAt b u n L+allocation ls b u n by simp [allocation]]
    by_cases h : permits b u p ls ≤ n
    · have h₀ := feeAt_mono (b:=b) (u:=u) L h
      omega
    omega

def Backed (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord E)
    (L : Line) (n : ℕ) : Prop :=
  ∃ r t, Prior D f.labels y 144500 63000 r t L.delay ∧
    (r=0 ∧ t=0 ∨ 0<r ∧ 0<t) ∧ n=L.pay r t

theorem Backed.add (ha : Backed f y D L i) (hb : Backed f y G L j) (hc : IsRelPrime D G) :
    Backed f y (D*G) L (i+j) := by
  obtain ⟨r,t,h₀,h₁,rfl⟩ := ha
  obtain ⟨a,w,h₂,h₃,rfl⟩ := hb
  exact ⟨r+a,t+w,h₀.two h₂ hc,by omega,(L.add ..).symm⟩

theorem Backed.free (h : D≠0) : Backed f y D L 0 := by
  refine ⟨0,0,⟨h,Nat.zero_le _,Nat.zero_le _,fun j => ?_⟩,Or.inl ⟨rfl,rfl⟩,by simp [Line.pay]⟩
  exact ⟨1,one_dvd _,by simp,by simp,fun _ _ => one_dvd _⟩

theorem Backed.rich (h : Rich f y R H n) (g : Setup f y) :
    Backed f y (toE H) L (feeAt H.totalDegree (Raw.index H) n L) := by
  unfold feeAt
  split
  · rename_i ho
    exact ⟨_,_,h.prior g ho.sound,Or.inr ⟨h.toAtom.degree_pos,h.positive⟩,rfl⟩
  exact free h.full.prime.ne_zero

def Fund (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord E)
    (ls : List Line) (m : ℕ) :=
  ∃ cost : Line → ℕ, (∀ L ∈ ls, Backed f y D L (cost L)) ∧ m=(ls.map cost).sum

theorem Fund.bound (h : Fund f y D ls m) (g : Setup f y) (hc : ls.all Line.check) :
    m ≤ budget ls := by
  obtain ⟨x,hx,rfl⟩ := h
  induction ls with
  | nil => exact le_rfl
  | cons L ls ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨r,t,hp,ho,he⟩ := hx L (by simp)
    simp only [budget,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (he.le.trans (Line.safe h₁ g hp ho))
      (ih h₂ (fun l hl => hx l (by simp [hl])))

theorem Fund.add (h : Fund f y D ls i) (h' : Fund f y G ls j) (hc : IsRelPrime D G) :
    Fund f y (D*G) ls (i+j) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := h'
  refine ⟨fun L => x L + a L,fun L hL => (hx L hL).add (ha L hL) hc,?_⟩
  clear hx ha
  induction ls with
  | nil => rfl
  | cons L ls ih => simp only [List.map_cons,List.sum_cons];omega

theorem Fund.rich (h : Rich f y R H n) (g : Setup f y) (ls : List Line) :
    Fund f y (toE H) ls (allocation ls H.totalDegree (Raw.index H) n) :=
  ⟨feeAt _ _ _,fun _ _ => Backed.rich h g,rfl⟩

end Pine71.Credits
end
end PartP16CreditFund

section PartP16CreditBuy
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
open Raw Tests
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)} {W : Trial}

theorem restrict (h : Excess f y R P Q W) (hd : H ∣ P) :
    Excess f y R H Q W := by
  have hw : H*Q ∣ P*Q := by
    obtain ⟨J,rfl⟩ := hd
    exact ⟨J,by ring⟩
  refine ⟨h.toAtom,hw.trans h.joint,h.large.trans_le (card_le_card ?_)⟩
  intro x hx
  obtain ⟨⟨hx,hp⟩,hq⟩ := site_mem.mp hx
  exact site_mem.mpr ⟨⟨hx,ne_zero_of_dvd_ne_zero hp (map_dvd (eval (y x)) (map_dvd toE hd))⟩,hq⟩

def Bounds (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    (W : Trial) (ls : List Line) :=
  ∀ Q, Excess f y R H Q W →
    Rich f y R Q (W.price (Raw.index Q)) ∧
    (hits f y Q).card ≤ permits Q.totalDegree (Raw.index Q) (W.price (Raw.index Q)) ls

theorem acquire (g : Setup f y) (ok : Bounds f y R H W ls) (h : Excess f y R P Q W)
    (hd : H ∣ P) :
    ∃ n, Fund f y (toE Q) ls n ∧ (hits f y Q).card ≤ W.price (Raw.index Q)+n := by
  obtain ⟨hr,he⟩ := ok Q (restrict h hd)
  let m := (hits f y Q).card-1
  have hn : m+1=(hits f y Q).card := by have := hr.large;unfold m;omega
  have h₀ : Rich f y R Q m := ⟨hr.toAtom,hr.full,by omega⟩
  refine ⟨_,Fund.rich h₀ g ls,?_⟩
  have h₁ := permits_le ls Q.totalDegree (Raw.index Q) (W.price (Raw.index Q)) m
  rw [hn,min_eq_left he] at h₁
  exact h₁

theorem collect (g : Setup f y) (hr : Seed f y R) (ok : Bounds f y R H W ls)
    (hc : ls.all Line.check)
    (w : ℕ) (hd : H ∣ P) (hd' : P ∣ R)
    (hu : Raw.index R ≤ w + Raw.index P)
    (hf : Fund f y (toE P) ls n)
    (hm : (hits f y P).card + 295 + W.price w + budget ls < target + n) : False := by
  induction w using Nat.strong_induction_on generalizing P n with
  | ind w step =>
    have h₀ := hf.bound g hc
    obtain ⟨Q,hq⟩ := hr.retry_cap (W:=W) g hd' hu (by omega)
    have h₁ := index_factor hr.ne hq.joint
    have hp := ne_zero_of_dvd_ne_zero hr.ne hd'
    rw [index_mul hp hq.prime.ne_zero] at h₁
    have h₂ := hq.positive
    obtain ⟨m,hg,h₃⟩ := acquire g ok hq hd
    have he := hf.add hg hq.coprime
    rw [←map_mul] at he
    refine step (w-Raw.index Q) (by omega) (dvd_mul_of_dvd_left hd _) hq.joint ?_ he ?_
    · rw [index_mul hp hq.prime.ne_zero]
      omega
    have hs : W.price w = W.price (w-Raw.index Q) + W.price (Raw.index Q) := by
      rw [←Trial.price_add,Nat.sub_add_cancel (by omega)]
    have hh : (hits f y (P*Q)).card ≤ (hits f y P).card+(hits f y Q).card := by
      unfold hits
      rw [locus_mul]
      exact card_union_le .. 
    omega

theorem exclude (g : Setup f y) (hr : Seed f y R) (ok : Bounds f y R H W ls)
    (hc : ls.all Line.check) (h : Rich f y R H i)
    (hu : Raw.index R ≤ w + Raw.index H) (hn : (hits f y H).card ≤ n)
    (hm : n+295+W.price w + budget ls < target + allocation ls H.totalDegree (Raw.index H) i) :
    False :=
  collect g hr ok hc w dvd_rfl h.divides hu (Fund.rich h g ls) (by omega)

end Pine71.Credits
end
end PartP16CreditBuy

section PartP16CreditInitial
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

def initialBank : List Line := [
  ⟨60,504000000000000,2830000000000000,59586000000000000,20⟩,
  ⟨125,489000000000000,2932000000000000,65494000000000000,22⟩,
  ⟨236,74000000000000,439000000000000,11518000000000000,25⟩,
  ⟨362,77000000000000,422000000000000,13941000000000000,31⟩,
  ⟨523,45000000000000,221000000000000,10762000000000000,44⟩]

set_option maxHeartbeats 6000000 in
theorem initialChecked : initialBank.all Line.check := by decide +kernel

theorem costNine : permits 3 9 8415000000000000 initialBank = 73578000000000000 := by decide +kernel

end Pine71.Credits
end
end PartP16CreditInitial
