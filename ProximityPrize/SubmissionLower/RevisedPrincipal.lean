import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedCut
import ProximityPrize.SubmissionLower.RevisedMoves
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedPayment
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset
def ceiling (n d : ℕ) := (n + d - 1) / d

/-- Upper bounds on the jet moments in the three exceptional ranges. -/
def quota (group horizon : ℕ) :=
  match group with
  | 1 => if horizon = 5400000 then 12175514329490000 else
         if horizon = 5000000 then 10270927734375000 else 0
  | 2 => if horizon = 5600000 then 15759884622465000 else 0
  | 3 => if horizon = 5400000 then 10941160156250000 else 0
  | _ => 0

variable {ι : Type*} {I : Finset ι} {r : ι → Dual.Entry}
variable {a : Lot} {n k : ℕ}

theorem ceil_ge (x d : ℕ) (hd : 0 < d) : x ≤ ceiling x d * d := by
  have h := Nat.mod_add_div (x+d-1) d
  have h' := Nat.mod_lt (x+d-1) hd
  rw [ceiling,Nat.mul_comm]
  omega

theorem sum_steps (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.units (r i))*a.denom ≤ (a.steps+1)*n := by
  have bound (i : ι) (h' : i ∈ I) :
      (a.units (r i):ℚ)*budget a.denom ≤ ((a.steps:ℚ)+1)*a.pay (r i) := by
    by_cases hu : a.units (r i) = 0
    · rw [hu,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (h.1 i h')
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
      unfold Lot.units at *
      omega
    exact ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp
      (Nat.lt_ceil.mp hlt)).le
  have hq := sum_le_sum bound
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at hq
  have hx := hq.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold budget at hx
  push_cast at hx ⊢
  linarith only [hx]

def squeeze (a : Lot) (n : ℕ) :=
  if a.steps = 0 then a.weight*ceiling n 100000000
  else ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)

theorem shrink (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.collect (r i)) ≤ budget (squeeze a n) := by
  unfold Lot.collect squeeze
  by_cases hs : a.steps=0
  · simp only [hs,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hi (Dual.val_nn _)) ?_
    have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight (ceil_ge n 100000000 (by decide)))
    unfold value rat budget
    push_cast at hu ⊢
    linarith only [hu]
  simp only [hs,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hh := Nat.mul_le_mul_left (a.weight*100000000) (sum_steps h hd hi)
  have hc := ceil_ge (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)
    (Nat.mul_pos hd (Nat.pos_of_ne_zero hs))
  have hl : a.weight*100000000*(∑ i ∈ I, a.units (r i)) ≤
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*a.steps := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_assoc,show ceiling _ _ * a.steps * a.denom =
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*(a.denom*a.steps) by ring]
    exact hh.trans (by rw [show a.weight*100000000*((a.steps+1)*n) =
      a.weight*100000000*n*(a.steps+1) by ring];exact hc)
  have hu := (Nat.cast_le (α:=ℚ)).mpr hl
  unfold value rat budget
  push_cast at hu ⊢
  linarith only [hu]

def group (lane : ℕ) (i : Bin) := if lane = 0 then
  if 5650 ≤ i.lo ∧ i.lo ≤ 6190 then 1 else
  if 6220 ≤ i.lo ∧ i.lo ≤ 6570 then 2 else
  if 6820 ≤ i.lo ∧ i.lo ≤ 6960 then 3 else 0
  else 0

def Lot.trimmed (g : ℕ) (a : Lot) :=
  if a.slot=0 ∧ 0 < quota g a.stop then min a.price (squeeze a (quota g a.stop)) else a.price

def Lot.Trim (a : Lot) (g : ℕ) (I : Finset ι) (r : ι → Dual.Entry) : Prop :=
  a.slot=0 → 0 < quota g a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (quota g a.stop)

theorem Lot.trim_bound {g : ℕ} (ha : a.Full I r) (hd : 0 < a.denom) (hr : a.Trim g I r) :
    ∑ i ∈ I, a.collect (r i) ≤ budget (a.trimmed g) := by
  unfold trimmed
  split
  · rename_i h
    rcases le_total a.price (squeeze a (quota g a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total ha hd
    rw [min_eq_right hy]
    exact shrink ha hd (hr h.1 h.2)
  exact total ha hd

theorem lots_trim {g : ℕ} {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) (he : ∀ a ∈ l, a.Trim g I r) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map (Lot.trimmed g)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.trimmed g+(l.map (Lot.trimmed g)).sum) =
      budget (a.trimmed g)+budget (l.map (Lot.trimmed g)).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.trim_bound (h a (by simp)) (hd a (by simp)) (he a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)))

def Scheme.thin (s : Scheme) (g upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map (Lot.trimmed g)).sum

theorem Scheme.thin_bound {s : Scheme} {upper limit g : ℕ} (hs : s.valid upper limit = true)
    (hc : s.Covers I r) (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper)
    (hr : ∀ a ∈ s.lots, a.Trim g I r) :
    ∑ i ∈ I, (r i).N ≤ budget (s.thin g upper) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (lots_trim hc.1 hs.2 hr)) ?_
  unfold budget value rat thin
  push_cast
  exact le_of_eq (by ring)

open Settlement
def wide (d : Frame) := d.bill - d.trim +
  max d.trim (max (Frame.four 6-2435/1000*d.pay) (Frame.four 7-2499/1000*d.pay))

def adjust (k M E : ℕ) (i j : Bin) :=
  budget ((fees k i).thin (group k i) i.hi) + wide (mkFrame M E i j) < 25059/100
instance (k M E : ℕ) (i j : Bin) : Decidable (adjust k M E i j) := by unfold adjust;infer_instance

def testWindow (k M E : ℕ) := (lane k).all fun i => (lane k).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then decide (adjust k M E i j) else true

theorem adjust_of_test {k M E : ℕ} {i j : Bin}
    (ok : testWindow k M E = true) (hi : i ∈ lane k) (hj : j ∈ lane k)
    (adjacent : i = j ∨ i.hi = j.lo) :
    adjust k M E i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
theorem tight0 : testWindow 0 11912438 15959 = true := by decide +kernel
theorem tight1 : testWindow 1 12176043 16374 = true := by decide +kernel
theorem tight2 : testWindow 2 12559854 17484 = true := by decide +kernel
theorem tight3 : testWindow 3 12087628 16095 = true := by decide +kernel
theorem tight4 : testWindow 4 13895017 11070 = true := by decide +kernel

end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}
structure Statement (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill ∨
    ((card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+wide (Settlement.mkFrame M slope i j)) ∧
    (∀ b ∈ (fees k i).lots, b.Trim (group k i) roots row)

theorem Statement.bound {slope card : ℕ} (a : Statement N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    (ok : testWindow k M slope = true) → card < 250590000000000000 := by
  intro ok
  have hq := (max_lt_iff.mp (a.children.both s)).1
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers a.roots a.row := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := a.quotes b hb
    exact Quote.charge hx hv hc
  have hu := a.credit.trans hq.le
  rcases a.loss with he|⟨he,ht⟩
  · exact Scheme.below hv cover hu hf he
  have hw := adjust_of_test ok s.located.row s.located.chosen s.located.adjacent
  have ht' := Scheme.thin_bound hv cover hu ht
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold adjust at hw
  unfold Settlement.scale at he
  push_cast
  linarith only [ht',he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

theorem adjusted (h m : ℕ) :
    testWindow (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold band panel
  split_ifs
  · exact tight0
  · exact tight1
  · exact tight2
  · exact tight3
  · exact tight4
def Accounted72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Statement N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude_accounted (hcol : Accounted72) (c : Chord r g t B V f a w)
    (hn : 250590000000000000 = t.card)
    (agree : ∀ z ∈ t, 178353 ≤ (marks r (g z)).card)
    (lo : a + 970 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5460) : False := by
  let h := B.natDegree-a
  have hl : 970 ≤ h := by unfold h;omega
  have hu : h ≤ 5460 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,hl,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf (adjusted h m)).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
end AgMerge_RevisedPayment

section AgMerge_RevisedExchange
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Settlement
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E z : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor

def ceilingFee (d : Settlement.Frame) :=
  max d.trim (max (Settlement.Frame.four 6 - 2435/1000*d.pay)
    (Settlement.Frame.four 7 - 2499/1000*d.pay))

theorem fee_valid (d : Settlement.Frame) (u : ℚ) (h : 0 ≤ d.pay) (hl : d.trim ≤ u)
    (hb : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F →
      6 ≤ wt (seedF slots 1) F → ceilingFee d ≤ u) :
    Available F (d.pay*Settlement.scale) (u*Settlement.scale) := by
  unfold Settlement.Frame.trim at hl
  obtain ⟨ht,hl⟩ := max_le_iff.mp hl
  obtain ⟨h5,h4⟩ := max_le_iff.mp hl
  refine ⟨mul_nonneg h (by norm_num [Settlement.scale]),?_,?_,?_,?_,?_⟩
  · unfold Settlement.scale;linarith only [ht]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h4 ⊢
    linarith only [h4]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h5 ⊢
    linarith only [h5]
  · intro hx hy h₆
    have h6 := (max_le_iff.mp (max_le_iff.mp (hb hx hy h₆)).2).1
    norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h6 ⊢
    linarith only [h6]
  intro hx hy h₇
  have h7 := (max_le_iff.mp (max_le_iff.mp (hb hx hy (by omega))).2).2
  norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h7 ⊢
  linarith only [h7]

theorem charge_of_shadow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha : Available F (d.pay*Settlement.scale) (loss*Settlement.scale) := by
    refine fee_valid d loss hp hl ?_
    intro hx hy h₆
    rcases ss.tagAlternative b with q|q
    · exact hw q
    have hb := (q hf).2 hx hy
    omega
  have h₁ := ha.bound u hs hf.1 (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  refine charge_of_shadow d hp ss b (hr.force ?_) u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedExchange

set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable {h a b G C n r d l : ℕ} {N : Net Ω (Fin 5)} {P : Ideal R}
variable {τ F : Type} [Field F] [Algebra Ω F] [Finite τ]
variable {π : R →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)}
variable {axis : Bool}
theorem Weigh.one4 (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight (J.comap π)) (hd : dim (J.comap π) = 4)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n C, Accounts Q r := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi,hw⟩ : ∃ i, pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let := hj.comap π
    apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (mem_univ i)]
    rw [he,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show 4-4=0 by decide,pow_zero,mul_one]
end Atlas71.Physical
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
abbrev stageBox := paddedBox slots Ω Atlas71.Physical.Revised.limits
def house : ℚ := 20*Settlement.A*Settlement.B*Settlement.V
def area5 (P : Ideal R) (d : ℕ) := deg P stageBox/88024^d
def normal5 (b₁ G C d : ℕ) := C^b₁*G^(5-d-b₁)
def fiveCost (b₁ : ℕ) (E : ℚ) (P : Ideal R) (d : ℕ) :=
  area5 P d/(house*E^(5-d-b₁))
theorem house_pos : 0 < house := by norm_num [house,Settlement.A,Settlement.B,Settlement.V]
theorem area5_nn (P : Ideal R) (d : ℕ) : 0 ≤ area5 P d :=
  div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn (he : 0 < E) : 0 ≤ fiveCost b₁ E P d :=
  div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq : (spaceMass 5 Atlas71.Physical.Revised.limits:ℚ) = house*88024^5 := by
  norm_num [spaceMass,Nat.factorial,Fin.prod_univ_two,house,Settlement.A,Settlement.B,Settlement.V,Atlas71.Physical.Revised.limits]
theorem five_mass (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5) :
    fiveCost b₁ E P d * (spaceMass 5 Atlas71.Physical.Revised.limits:ℚ) / (unitC C)^(5-d) * normal5 b₁ G C d =
      deg P stageBox := by
  rw [fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio,mul_pow,mul_pow]
  have hc := hs.pos
  have he := hs.large
  have hm := house_pos
  have he₁ : (C:ℚ)^(5-d) = C^b₁*C^(5-d-b₁) :=
    by rw [←pow_add,show b₁+(5-d-b₁)=5-d by omega]
  have he₂ : (88024:ℚ)^5 = 88024^d * 88024^(5-d) :=
    by rw [← pow_add,show d+(5-d) = 5 by omega]
  rw [he₁,he₂]
  field_simp
def divLevel (P : Ideal R) := if OneLight P then 1 else 0
def divWeight (E : ℚ) (P : Ideal R) := fiveCost (divLevel P) E P 4

theorem Pick.divSite (h : Pick N C z P) (ss : WindowSurvey N G C E rows) (hd : dim P = 4)
    (hb : z ≤ b) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P b (divWeight E P) 4 (fun _ => a) := by
  have hv : 4+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hp : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 4)) := by
    unfold divLevel
    split
    · obtain ⟨Q,_⟩ := ss.weights.one4 (π:=whole) (restriction_id ..) h.prime (by assumption) hd
        (n:=5) (r:=0) rfl rfl
      simp only [normal5,show 5-4-1=0 from rfl,pow_zero,pow_one,mul_one]
      exact ⟨Q⟩
    letI := h.prime.comap whole
    refine get_probe (u:=univ) (restriction_id ..) h.prime ss.weights.valid
      (solves_all _ _) (fun i _ => ss.weights.high i)
      (by change dim P ≤ _;simp [hd]) (r:=0) rfl (Fintype.card_fin _) ?_
    change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
    simp [normalProduct,hd,normal5]
  refine ⟨hd,fiveCost_nn ss.scale.large,⟨_,hp,(five_mass ss.scale hv).le⟩,?_,?_⟩
  · have ht := h.small
    rw [hd,atDim] at ht
    exact ht.trans hb
  intro J hj hJ hu
  have := dim_strict hj hJ h.prime.ne_top
  omega

theorem principal_cost (hf : F ≠ 0) (hd : dim (Ideal.span {F}) = 4) :
    movingFee F ≤ area5 (Ideal.span {F}) 4/house := by
  have hs : Sharp stageBox (envelope slots F) F :=
    box_sharp slots (D:=88024) (m:=14448) (by decide) _ hf
  have he : Multi.price slots stageBox 4 F = deg (Ideal.span {F}) stageBox := by
    unfold Multi.price deg mixed
    rw [hd,hs.symbol (n:=4) (padded_ample slots Ω Atlas71.Physical.Revised.limits) (padded_good ..)
      (envelope_good ..) (by rw [dim_zero_ideal];decide)]
  have hu := unit5 (E:=slots) Atlas71.Physical.Revised.limits hf
  rw [Multi.normalized,house_eq,he,spaceVolume] at hu
  have hn := area_pos (wt (jetF slots) F) (wt (idxF slots) F)
  norm_num [movingFee,area5,staticFee,Atlas71.Physical.Revised.limits,house,Settlement.A,Settlement.B,Settlement.V] at hu ⊢
  linarith only [hu,hn,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 0) F),
    Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
theorem seed_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) :
    movingFee (∏ P ∈ A₀, φ P) = ∑ P ∈ A₀, movingFee (φ P) := by
  induction A₀ using Finset.induction_on with
  | empty =>
    simp [movingFee,staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF,seedF]
  | @insert a s ha ih =>
    have hr := hs.sub (subset_insert a s)
    have hn := (hs.prime a (mem_insert_self _ _)).ne_zero
    rw [prod_insert ha,sum_insert ha,← ih hr]
    simp only [movingFee,staticFee,area_formula,wt,
      sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (seedF_add slots 1) hn hr.prod_ne,Nat.cast_add]
    ring
theorem fee_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P)
    (th : Bounded N t G C) (hh : 0 < E) (hr : E ≤ 20)
    (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hn : 1/20 < r → ∀ P ∈ A₀, ¬ Fixed (φ P)) :
    r * movingFee (∏ P ∈ A₀, φ P) ≤ ∑ P ∈ A₀, divWeight E P := by
  rw [seed_sum hs,mul_sum]
  refine sum_le_sum fun P hP => ?_
  have hsp := hs.span P hP
  have hdim := (he P hP).2.1
  have hl : movingFee (φ P) ≤ area5 P 4/house := by
    rw [hsp] at hdim
    have hi := principal_cost (hs.prime P hP).ne_zero hdim
    rwa [← hsp] at hi
  have hg : 0 ≤ movingFee (φ P) := movingFee_nonneg _
  rw [divWeight,fiveCost,divLevel]
  split
  · simp only [show 5-4-1=0 from rfl,pow_zero,mul_one]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right h1 hg).trans (by simpa only [one_mul] using hl : 1 * movingFee (φ P) ≤ _)
  rename_i hL
  have hr' : r ≤ 1/20 := by
    by_contra! h
    have hm := hn h P hP
    have hu := early_small (he P hP) th hsp
    have hv (i : Fin 5) (hd : degreeOf i (φ P) ≠ 0) : pderiv i (φ P) ∉ P := by
      have hi := small_deriv hu hd
      intro hq
      have hdv : φ P ∣ pderiv i (φ P) := by
        apply Ideal.mem_span_singleton.mp
        rwa [←hsp]
      exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hi)
    apply hL
    have hz : φ P ∈ P := by
      have hi : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
      rwa [←hsp] at hi
    refine ⟨φ P,hz,?_⟩
    by_cases h₃ : degreeOf 3 (φ P) = 0
    · exact .inr (hv 4 (fun h₄ => hm ⟨h₃,h₄⟩))
    exact .inl (hv 3 h₃)
  rw [show 5-4-0=1 from rfl,pow_one,←div_div]
  apply (le_div_iff₀ hh).mpr
  have hlt := mul_le_mul hr' hr hh.le (by norm_num)
  linarith only [hl,hg,mul_le_mul_of_nonneg_right hlt hg]

end Iris71.Certificate.Corridor.Section
end
end
