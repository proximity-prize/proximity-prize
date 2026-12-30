import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Scalar024
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
open Aster71

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def graphSpeed (b u : ℕ) := max (b-1) (u-2)

structure GraphStop (b u n : ℕ) (both : Bool) : Prop where
  low : 3 ≤ u
  high : u ≤ 5
  degree : b ≤ 18
  main : 521100000000000*firstCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n
  mixed : both = true → u=5 →
     521100000000000*secondCost (graphSpeed b u) (↑(u-2:ℕ))+discard b u ≤ n

def mixedLead (L : Type) [Field L] [Algebra (Polynomial k) L]
    (H : MvPolynomial Coord (Polynomial k)) :=
  pderiv 2 (pderiv 3 (MvPolynomial.map (algebraMap (Polynomial k) L) H)) ≠ 0

namespace Rich
variable (h : Rich f y R H m)
include h

theorem graph {both : Bool} (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) n both)
    (hb : mixedLead E H → both = true) : (hits f y H).card ≤ n := by
  let u := index H
  let b := H.totalDegree
  let A := ((n:ℚ)-discard b u)/521100000000000
  have hu : 3 ≤ u := hx.low
  have hu' : u ≤ 5 := hx.high
  have h₀ : b ≤ 18 := hx.degree
  have h₁ : firstCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.main]
  have h₂ (hd : pderiv 2 (pderiv 3 (toE H)) ≠ 0) (hv : 3 ≤ u-2) :
      secondCost (graphSpeed b u) (↑(u-2:ℕ)) ≤ A := by
    unfold A b u
    linarith only [hx.mixed (hb hd) (show u=5 by omega)]
  have ht := h.full.graph_count g (h.toAtom.short hr)
    (show u=u-2+2 by omega) (show graphSpeed b u ≤ 17 by unfold graphSpeed;omega)
    (by omega) (by omega) (by change b ≤ _;unfold graphSpeed;omega) (le_max_right ..) h₁ h₂
  apply Nat.cast_le (α:=ℚ) |>.mp
  exact ht.trans_eq (by unfold A b u;ring)

theorem reject (g : Concrete k f y) (hr : Seed f y R)
    (hx : GraphStop H.totalDegree (index H) m true) : False :=
  h.large.not_ge (h.graph g hr hx (fun _ => rfl))

end Rich
end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def primary : Trial := ⟨2564,0,0,0,[16,13,7]⟩

def possible (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 39 ∧ u ≤ 3*b ∧ b ≤ W.limit u

theorem Rich.possible (h : Rich f y R H n) (hr : Seed f y R)
    (hw : H.totalDegree ≤ W.limit (index H)) :
    possible W H.totalDegree (index H) :=
  ⟨h.full.low,h.toAtom.bound hr,index_le_degree _,hw⟩

def Favored (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  index H ≤ 4 → ∀ G,Atom R G → 5 ≤ index G →
    (hits f y G).card ≤ primary.price (index G)

structure Leader (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible primary H.totalDegree (index H)
  choice : Favored f y R H

theorem Seed.initial (hr : Seed f y R) (g : Setup f y) :
    ∃ H,Excess f y R 1 H primary := by
  apply hr.retry g (one_dvd _)
  have he : hits f y (1 : MvPolynomial Coord (Polynomial k)) = ∅ :=
    locus_unit isUnit_one _ _
  rw [he,card_empty]
  exact lt_of_le_of_lt (Nat.add_le_add_left
    (primary.price_mono (Nat.sub_le 39 _)) _) (by decide)

theorem Seed.select (hr : Seed f y R) (g : Concrete k f y) (hp : primary.Checked) :
    ∃ H,Leader f y R H := by
  have hh : ∃ H,Excess f y R 1 H primary ∧ Favored f y R H := by
    by_cases hn : ∃ H,Excess f y R 1 H primary ∧ 5 ≤ index H
    · obtain ⟨H,h₁,h₂⟩ := hn
      exact ⟨H,h₁,fun h => False.elim (by omega)⟩
    obtain ⟨H,hH⟩ := hr.initial g.toSetup
    refine ⟨H,hH,fun _ G hG hg => le_of_not_gt fun he => ?_⟩
    exact hn ⟨G,⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩,hg⟩
  obtain ⟨H,hH,hc⟩ := hh
  obtain ⟨h₁,h₂⟩ := hH.focus g hr hp (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible hr h₂,hc⟩

end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

variable {V : Trial} {e v j₀ : ℕ}

structure Pair (W V : Trial) (b u n e v : ℕ) : Prop where
  degree : V.r ≤ b+e
  order : V.t ≤ u+v
  first : Offset b u (primary.price u) V.z
  second : Offset e v (W.price v) V.z
  fee : ∃ m : ℕ,n+m+97+V.price (39-u-v) < target ∧
    (GraphStop e v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

structure Cascade (W V : Trial) (b u n : ℕ) : Prop where
  degree : W.r ≤ b
  order : W.t ≤ u
  initial : Offset b u (primary.price u) W.z
  need : n+97+W.price (39-u) < target
  candidates : ∀ e v,possible W e v → GraphStop e v (W.price v) true ∨ Pair W V b u n e v
  last : ∀ e v,possible V e v → GraphStop e v (V.price v) true

namespace Leader
variable (h : Leader f y R H) (hr : Seed f y R)
include h hr

theorem second_fee (g : Concrete k f y)
    (hg : Rich f y R G (W.price (index G)))
    (hp : Pair W V H.totalDegree (index H) n G.totalDegree (index G)) :
    ∃ m : ℕ,(hits f y G).card ≤ m ∧
      n+m+97+V.price (39-index H-index G) < target := by
  obtain ⟨m,hm,hg'⟩ := hp.fee
  refine ⟨m,?_,hm⟩
  rcases hg' with he|⟨hu,hv,he⟩
  · exact hg.graph g hr he (fun _ => rfl)
  exact (h.choice hu G hg.toAtom hv).trans he

theorem accumulate (g : Concrete k f y) (hw : W.Checked) (hv : V.Checked)
    (hc : Cascade W V H.totalDegree (index H) n) : Rich f y R H n := by
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve g.toSetup hc.degree hc.order hc.initial
  obtain ⟨G,hG⟩ := hr.retry g.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 97) _) hc.need)
  obtain ⟨hg,hg'⟩ := hG.focus g hr hw hd
  rcases hc.candidates _ _ (hg.possible hr hg') with he|hp
  · exact hg.reject g hr he
  obtain ⟨m,hm,hl⟩ := h.second_fee hr g hg hp
  have hd' := hG.reserve g.toSetup h.toRich hg hp.degree hp.order hp.first hp.second
  obtain ⟨Q,hQ⟩ := hr.retry_two g.toSetup hG h.toRich hn hm hl
  obtain ⟨hq,hq'⟩ := hQ.focus g hr hv hd'
  exact hq.reject g hr (hc.last _ _ (hq.possible hr hq'))

end Leader
end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def hv (b u s : ℕ) :=
  let v := vRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def mv (b u s a w : ℕ) :=
  let v := vRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)

def fee (b u a w : ℕ) := 117790^2*mv b u (originRate b u) a w

theorem hv_eq (hs : 33*vRate u ≤ s) (b : ℕ) : (hv b u s:ℚ) = costH b u s := by
  have he : 220*u*vRate u ≤ 120*b*vRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*vRate u),Nat.zero_le (b*vRate u)]
  unfold hv costH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem mv_eq (hs : 33*vRate u ≤ s) (b a w : ℕ) :
    (mv b u s a w:ℚ) = costM b u s a w := by
  have he : 220*u*w*vRate u ≤ 20*vRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*vRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*vRate u)]
  unfold mv costM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem fee_eq (b u a w : ℕ) : (fee b u a w:ℚ) = 720*slice b u a w := by
  rw [fee,Nat.cast_mul,mv_eq (show 33*vRate u ≤ originRate b u from le_max_left ..),Layers.slice]
  push_cast
  ring

def Below (b u a w n : ℕ) := fee b u a w < 720*n
def Ahead (b u n z : ℕ) :=
  fee b u 148213 63000 + (z+1)*fee b u b u < (z+1)*720*n

instance : Decidable (Below b u a w n) := by unfold Below;infer_instance
instance : Decidable (Ahead b u n z) := by unfold Ahead;infer_instance

theorem Below.sound (h : Below b u a w n) : slice b u a w < n := by
  have he : (fee b u a w:ℚ) < 720*n := by exact_mod_cast (show fee b u a w < 720*n from h)
  rw [fee_eq] at he
  linarith only [he]

theorem Ahead.sound (h : Ahead b u n z) : Offset b u n z := by
  have he : (fee b u 148213 63000:ℚ)+((z:ℚ)+1)*fee b u b u < ((z:ℚ)+1)*720*n := by
    unfold Ahead at h
    exact_mod_cast h
  rw [fee_eq,fee_eq] at he
  unfold Offset Layers.discard
  linarith only [he]

end Scalar7109.Tests
end
end

section

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def graphI (b u n : ℕ) (both : Bool) :=
  let s := graphSpeed b u
  let v := u-2
  3 ≤ u ∧ u ≤ 5 ∧ b ≤ 18 ∧
  521100000000000*180*(6*s*v^2)+fee b u b u ≤
    720*n + 521100000000000*180*(3*v^3) ∧
  (both = true → u = 5 →
    521100000000000*180*(4*s*v^2+(2*v-1)*(4*s*v))+fee b u b u ≤
      720*n + 521100000000000*180*((2*v-1)*(3*v^2)))

instance {both : Bool} : Decidable (graphI b u n both) := by
  unfold graphI
  dsimp only
  infer_instance

theorem graph_cleared {p q : ℕ}
    (h : 521100000000000*180*p+fee b u b u ≤ 720*n+521100000000000*180*q) :
    521100000000000*(((p:ℚ)-q)/4)+Layers.discard b u ≤ n := by
  have he : (521100000000000:ℚ)*180*p+fee b u b u ≤ 720*n+521100000000000*180*q := by
    exact_mod_cast h
  rw [fee_eq] at he
  unfold Layers.discard
  linarith only [he]

theorem graph_sound {both : Bool} (h : graphI b u n both) :
    GraphStop b u n both := by
  obtain ⟨hu,hv,hb,h₁,h₂⟩ := h
  refine ⟨hu,hv,hb,?_,fun he hs => ?_⟩
  · have ht := graph_cleared h₁
    push_cast at ht
    exact ht
  have ht := graph_cleared (h₂ he hs)
  push_cast at ht
  rw [Nat.cast_sub (by omega : 1 ≤ 2*(u-2))] at ht
  push_cast at ht
  unfold secondCost
  linarith only [ht]

def projectedI (b u s v n : ℕ) (hit : Bool) :=
  let w := if hit then (3:ℕ) else 2
  stripFee s v*((6*u+6*w*b)*v+12*u*w*s)*v <
    36*n + stripFee s v*(11*u*w*v)*v

instance {hit : Bool} : Decidable (projectedI b u s v n hit) := by
  unfold projectedI
  dsimp only
  infer_instance

theorem projected_sound {hit : Bool} (h : projectedI b u s v n hit) :
    Scalar7109.Census.projectedCost b u s v hit < n := by
  let w := if hit then (3:ℕ) else 2
  have ht : (stripFee s v:ℚ)*((6*u+6*w*b)*v+12*u*w*s)*v <
      36*n+stripFee s v*(11*u*w*v)*v := by
    unfold projectedI at h
    dsimp only at h
    exact_mod_cast h
  unfold Scalar7109.Census.projectedCost
  dsimp only
  unfold w at ht
  linarith only [ht]

end Scalar7109.Tests
end
end

open Aster71

section

section

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def limits (W : Trial) (p : ℕ → ℕ → Bool) :=
  check (fun i =>
    let u := i+3
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 37

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 37 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    [false,true].all (fun hit =>
      let s := 2*(W.width u hit-1)
      let v := W.spanV u hit
      decide (v < s ∧ projectedI (W.width u hit) u s v (W.price u) hit))) (39-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 39) :
    ∀ hit : Bool, W.spanV u hit < 2*(W.width u hit-1) ∧
    Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 39-W.t by omega)
  intro hit
  dsimp only at hh
  have ha := List.all_eq_true.mp hh hit (by cases hit <;> simp)
  exact ⟨(of_decide_eq_true ha).1,projected_sound (of_decide_eq_true ha).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+97+V.price (39-u-v)
  let m := target-burden-1
  V.r ≤ b+a ∧ V.t ≤ u+v ∧ Ahead b u (primary.price u) V.z ∧
    Ahead a v (W.price v) V.z ∧ burden < target ∧
    (graphI a v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

instance : Decidable (pairI W V b u n a v) := by
  unfold pairI
  dsimp only
  infer_instance

theorem pair_sound (h : pairI W V b u n a v) : Pair W V b u n a v := by
  obtain ⟨hb,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+97+V.price (39-u-v))-1,by omega,?_⟩
  exact h₄.imp_left graph_sound

end Scalar7109.Tests
end
end

section

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def backup : Trial := ⟨1583,2,3,23,[]⟩
def corner : Trial := ⟨931,8,3,22,[]⟩
def sixth : Trial := ⟨857,5,4,60,[]⟩
def medium : Trial := ⟨1070,4,4,28,[]⟩
def fifth : Trial := ⟨882,2,5,96,[]⟩
def thirdBand : Trial := ⟨833,11,3,37,[]⟩
def upperFourth : Trial := ⟨857,9,4,101,[]⟩
def trials := [primary,backup,corner,sixth,medium,fifth,thirdBand,upperFourth]
def Complete := ∀ W ∈ trials,W.Checked

def cascadeI (W V : Trial) (b u n : ℕ) :=
  W ∈ trials ∧ V ∈ trials ∧ W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    n+97+W.price (39-u) < target ∧
    limits W (fun e v => decide (graphI e v (W.price v) true ∨ pairI W V b u n e v)) = true ∧
    limits V (fun e v => decide (graphI e v (V.price v) true)) = true

instance : Decidable (cascadeI W V b u n) := by unfold cascadeI;infer_instance

theorem cascade_sound (h : cascadeI W V b u n) (hc : Complete) :
    W.Checked ∧ V.Checked ∧ Cascade W V b u n := by
  obtain ⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he => ?_,fun e v he => ?_⟩
  · exact (of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
  exact graph_sound (of_decide_eq_true (limits_sound h₄ he))

def reserveFor (b u : ℕ) :=
  if u = 3 ∧ 8 ≤ b then corner else if u = 4 ∧ b = 4 then medium else backup

def scalarCap (b u : ℕ) :=
  target-98-(reserveFor b u).price (39-u)

def doneI (b u : ℕ) :=
  (b=10 ∧ u=4) ∨ (b=11 ∧ u=4) ∨ (b=5 ∧ u=5) ∨ (b=6 ∧ u=5) ∨ (b=12 ∧ u=4) ∨ (b=7 ∧ u=5) ∨ (b=2 ∧ u=5) ∨ (b=3 ∧ u=5) ∨ (b=4 ∧ u=5) ∨ (b=11 ∧ u=3) ∨ (b=12 ∧ u=3) ∨ (b=13 ∧ u=3) ∨ (b=14 ∧ u=3) ∨ (b=15 ∧ u=3) ∨ (b=16 ∧ u=3) ∨ (b=13 ∧ u=4) ∨ (b=6 ∧ u=4) ∨ (b=7 ∧ u=4) ∨ (b=8 ∧ u=4) ∨ (b=9 ∧ u=4) ∨ (b=5 ∧ u=4) ∨ graphI b u (primary.price u) true ∨
    (cascadeI (reserveFor b u) backup b u (scalarCap b u) ∧ graphI b u (scalarCap b u) true)

instance : Decidable (doneI b u) := by unfold doneI;infer_instance

def finalI (b u : ℕ) : Bool := decide (doneI b u)

theorem allocation_table : limits primary finalI = true := by decide +kernel

theorem allocation_done (ha : possible primary b u) : doneI b u := by
  exact of_decide_eq_true (limits_sound allocation_table ha)

end Scalar7109.Tests
end
end

section
noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
theorem scalar_exclusion (hr : Seed f y R) (g : Concrete k f y) (hc : Complete)
    (grid10 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=10 → index H=4 → False)
    (grid : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=11 → index H=4 → False)
    (grid5 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=5 → index H=5 → False)
    (grid6 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=6 → index H=5 → False)
    (grid12 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=12 → index H=4 → False)
    (grid7 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=7 → index H=5 → False)
    (grid2 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=2 → index H=5 → False)
    (grid3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=3 → index H=5 → False)
    (grid4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=4 → index H=5 → False)
    (grid11_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=11 → index H=3 → False)
    (grid12_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=12 → index H=3 → False)
    (grid13_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=13 → index H=3 → False)
    (grid14_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=14 → index H=3 → False)
    (grid15_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=15 → index H=3 → False)
    (grid16_3 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=16 → index H=3 → False)
    (grid13 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=13 → index H=4 → False)
    (grid6_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=6 → index H=4 → False)
    (grid7_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=7 → index H=4 → False)
    (grid8 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=8 → index H=4 → False)
    (grid9 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=9 → index H=4 → False)
    (grid5_4 : ∀ H, Rich f y R H 7000000000000000 → H.totalDegree=5 → index H=4 → False) :
    False := by
  obtain ⟨H,h⟩ := hr.select g (hc primary (by decide))
  rcases allocation_done h.cap with ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | ⟨hb,hu⟩ | h₀ | ⟨h₁,h₂⟩
  · have test : cascadeI upperFourth backup 10 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid10 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 11 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 5 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid5 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 6 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid6 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 12 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid12 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 7 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid7 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 2 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid2 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 3 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI fifth backup 4 5 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade fifth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 11 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid11_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 12 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid12_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 13 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid13_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 14 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid14_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 15 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid15_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI thirdBand backup 16 3 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade thirdBand backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid16_3 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 13 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid13 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 6 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid6_4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 7 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid7_4 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 8 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid8 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI upperFourth backup 9 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade upperFourth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid9 H (h.accumulate hr g hw hv plan) hb hu
  · have test : cascadeI sixth backup 5 4 7000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade sixth backup H.totalDegree (index H) 7000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid5_4 H (h.accumulate hr g hw hv plan) hb hu
  · exact h.toRich.reject g hr (graph_sound h₀)
  obtain ⟨hw,hv,hh⟩ := cascade_sound h₁ hc
  have hrich := h.accumulate hr g hw hv hh
  exact hrich.reject g hr (graph_sound h₂)

end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

theorem complete_projection (ht : trials.all checkProjection = true) (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 39 →
      ∀ hit : Bool, W.spanV u hit < 2*(W.width u hit-1) ∧
      Scalar7109.Census.projectedCost (W.width u hit) u (↑(2*(W.width u hit-1):ℕ)) (W.spanV u hit) hit < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp ht W hw) hu hv

end Scalar7109.Tests
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

theorem ramp_raw (m s n : ℕ) (h : ∀ i : ℕ,i<n → i*s ≤ m) :
    (2*n*m-n*(n-1)*s)/2 = ∑ i ∈ range n,(m-i*s) := by
  have he : (∑ i ∈ range n,(m-i*s))+(∑ i ∈ range n,i)*s=n*m := by
    rw [sum_mul,←sum_add_distrib]
    conv_rhs => rw [←card_range n,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))
  have hf := congrArg (fun z => z*s) (sum_range_id_mul_two n)
  have hg : 2*n*m = 2*(∑ i ∈ range n,(m-i*s))+n*(n-1)*s := by
    linarith only [he,hf]
  rw [hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (hs : 0 < s) (m n : ℕ) :
    ramp m s n = ∑ i ∈ range n,(m-i*s) := by
  let j := min n (m/s+1)
  have he (i : ℕ) : i < j ↔ i<n ∧ i*s ≤ m := by
    rw [show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
  refine (ramp_raw m s j (fun i hi => ((he i).mp hi).2)).trans ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  rw [he] at hn
  omega

theorem cut_range (f : ℕ → ℕ) (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ range n,f i = ((∑ i ∈ range l,f i)+(∑ i ∈ range (m-l),f (l+i)))+
      ∑ i ∈ range (n-m),f (m+i) := by
  rw [←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))

end Scalar7109.Contact
end
end

end
