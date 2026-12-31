import ProximityPrize.SubmissionLower.TerraceBooks
import ProximityPrize.SubmissionLower.Ridge7117
import ProximityPrize.SubmissionLower.PeakLots7114
import ProximityPrize.SubmissionLower.RevisedMaps
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.RevisedToll
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxRecDepth 16000
noncomputable section
namespace Atlas71.Lift.Mixed7112
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 2200000 in
theorem simultaneous_tight (c : Chord r g t B V F a w)
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h ∧ a ≤ B.natDegree) (cap : h ≤ 5526) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  let nh := min h B.natDegree
  have hd : nh ≤ h := min_le_left _ _
  have hh : h ≤ 2*nh := by unfold nh; omega
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c (show nh ≤ B.natDegree from min_le_right _ _)
  have hdeg : ∀ z ∈ t, (g z).natDegree ≤ 131071+(2*nh-h) := by
    intro z hz
    have hg := c.degree z hz
    unfold nh
    omega
  refine ⟨m,hm.trans hd,fun C τ hl hu ht =>
    ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩

end Atlas71.Lift.Mixed7112
end
end

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem joint_peak (ht : h ≤ 1208) (hl : 1043 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1208 → 0 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  have he0 : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h := by omega
  obtain ⟨m,hm,sharp⟩ := Mixed7112.simultaneous_tight ch (show 951 ≤ h by omega) (by omega) hu
  have lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
    fun C τ h₁ h₂ h₃ => sharp C τ h₁ h₂ (by omega)
  refine ⟨m,hm,?_,fun _ _ => Sextic.Uniform.Catalog.schedule.components hl ht hm ch agree he0 lif,sharp⟩
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  have hp := samples72 ch agree he0 (show 970 ≤ h by omega) hu hs
  rw [show tightBand h m = true by unfold tightBand;exact decide_eq_true ⟨ht,Nat.zero_le _⟩]
  by_cases b : 17 ≤ planeB F
  · exact Uniform.Catalog.schedule.price hl ht hm hx hy ha ha' b hb' on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  have upper : planeB F ≤ 16 := by omega
  by_cases small : m ≤ 820
  · exact Uniform.Catalog.small_price hl ht hm small hx hy ha ha' hb upper on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  by_cases hor : Wide.Orthogonal F H
  · exact Wide.Catalog.Lane.price hor Wide.Catalog.schedule hl hl ht (by omega) hm (by omega)
      hx hy ha ha' hb upper on₀ hp (weight_nn72 h) (weight_ceiling hu)
      hs ch agree he0 lif law graph light (weight_rate h).le
  have narrow := Wide.Catalog.small_price hor (by omega) ht hx hy ha' (by omega) on₀ hs ch agree he law graph light
  refine lt_of_lt_of_le narrow (Nat.mul_le_mul_right _ ?_)
  unfold Catalog.charge
  split_ifs <;> omega


theorem joint_terrace {m : ℕ} (hl : 1026 ≤ h) (hu : h ≤ 1042) (far : m+360 ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧
      h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Tight5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  have hp := samples72 ch agree he (show 970 ≤ h by omega) (show h ≤ 5526 by omega) hs
  rw [show tightBand h m = true by unfold tightBand;exact decide_eq_true ⟨by omega,Nat.zero_le _⟩]
  by_cases b : 17 ≤ planeB F
  · exact Uniform.Terrace.Catalog.schedule.price hl (by omega) (by omega) far hx hy ha ha' b hb' on₀ hp
      (weight_nn72 h) (weight_ceiling (by omega)) hs ch agree he lif law graph light (weight_rate h).le
  exact Uniform.Terrace.Catalog.small_price hl (by omega) (by omega) far hx hy ha ha' hb (by omega) on₀ hp
    (weight_nn72 h) (weight_ceiling (by omega)) hs ch agree he lif law graph light (weight_rate h).le

end Iris71.Geo.Radial.Quintic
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
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}

def remain (price : ℚ) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) (count : ℚ) : Prop :=
  ((keepOnly N C i Γ cut).card:ℚ) ≤ count*scale + (jobs N C i Γ cut + price*scale)

variable {ls : List Bin} {limit : ℕ}
theorem Assignment.balance (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill ∨
      (TagShadow N C (gateTime j) (304/100) ∧
        (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + Auction.wide (mkFrame M e i j)) := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have summary (r : ℚ) (hr : d.trim ≤ r) (ht : TagShadow N C (gateTime j) (304/100) → ceilingFee d ≤ r) :
      (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (d.bill - d.trim + r) := by
    have charge := cost_bound s hs ok sel u hh hn r hr ht
    have cover := sel.cover i
    change _ ≤ paid d+r at charge
    rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
    rw [add_mul,add_mul]
    unfold remain at short
    unfold paid at charge
    unfold Frame.bill
    change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
    have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
    linarith only [charge,short,cover,h₁,h₂,hx]
  by_cases h₀ : TagShadow N C (gateTime j) (304/100)
  · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _ => le_rfl)⟩
  have hl := summary d.trim le_rfl (fun ht => (h₀ ht).elim)
  rw [sub_add_cancel] at hl
  exact Or.inl hl

structure Report (N : Net Ω (Fin 5)) (C e k : ℕ) (i j : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (e/1000) kept cut pick P).N)
  grid : ∀ a ∈ (fees k i).lots, GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
  quotes : ∀ P ∈ sponsors N C i kept cut, ∃ x : Quote,
    x.Applies (registerRow N C i (e/1000) kept cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i)
  trim : TagShadow N C (gateTime j) (304/100) → ∀ a ∈ (fees k i).lots,
    a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)

theorem Report.bound (r : Report N C e k i j Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (hk : k ≤ 4) (hw : testWindow k M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick) := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := r.quotes b hb
    exact Quote.charge hx hv hc
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
  rcases sel.balance s hs ok u hh hn r.debit
    (by unfold Frame.fixedCharge; split <;> norm_num) with h|⟨tag,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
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
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

def Reported72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)

theorem exclude_reported_at (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (hl : 1004 ≤ h) (hu : h ≤ 5526) (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (hm : m ≤ h) (pr : Catalog.Price5 g w t h m ∧ CommonLift g w t h m) : False := by
  have hd := passage_at (by omega) hu c agree he hm pr.2
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn

/-- The part of the upper interval left after the four non-peak panels.
The same index supplies both price bounds and the mixed layer estimate. -/
def Peak7114 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1032 ≤ h ∧ h ≤ 1208 ∧ 704 ≤ m ∧ m ≤ h ∧
    (1062 ≤ h ∨ (1043 ≤ h ∧ m + 51 ≤ h) ∨ (766 ≤ m ∧ ((m + 81 ≤ h ∨ (1033 ≤ h ∧ m + 78 ≤ h)) ∨ (1035 ≤ h ∧ m + 66 ≤ h)))) ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) ∧
    (∃ c : ℕ, View.PeakPicked g w t c)

def Corner7116 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1043 ≤ h ∧ h ≤ 1081 ∧ h - 65 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)

theorem reduce_peak (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (strongBase : 1043 ≤ h) (hu : h ≤ 5526)
    (he24 : (a+1024 ≤ B.natDegree ∧ 1024 ≤ B.natDegree+a) ∧
      h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) :
    Peak7114 ∨ Corner7116 := by
  have hl : 1004 ≤ h := by omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧
      h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by omega
  by_cases clear : 1209 ≤ h
  · obtain ⟨m,hm,h5,h6,lift⟩ := joint_prices clear hu c agree he
    exact (exclude_reported_at hcol c hn agree hl hu he hm ⟨h5.relax,.inl clear,lift⟩).elim
  have ht : h ≤ 1208 := by omega
  obtain ⟨m,hm,h5,h6,sharp⟩ := Iris71.Geo.Radial.Quintic.joint_peak ht strongBase hu c agree he24
  have lift : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w t h τ C :=
    fun C τ ha hb hc => sharp C τ ha hb (by omega)
  by_cases small : m < 704
  · exact (exclude_reported_at hcol c hn agree hl hu he hm
      ⟨h5.relax,.inr (.inl ⟨strongBase,small⟩),fun C τ ha hb hc => lift C τ ha hb (by omega)⟩).elim
  have hs : 0 ≤ m := Nat.zero_le m
  by_cases hi1082 : 1082 ≤ h
  · have ok : peak7114.matches h m := by simp [Panel.matches,peak7114]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peak7114 h m nh := ⟨peak_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,ht,by omega,hm,by omega,h5,h6 (by omega) hs,sharp,
      ⟨peak7114.cost h, view.selectPeak u⟩⟩
  by_cases shift22 : 66 + m ≤ h
  · have ok : peakShift16.matches h m := by simp [Panel.matches,peakShift16]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_shift_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peakShift16 h m nh := ⟨peak_shift_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,ht,by omega,hm,by omega,h5,h6 (by omega) hs,sharp,
      ⟨peakShift16.cost h, view.selectPeakShift16 u⟩⟩
  exact Or.inr ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,by omega,by omega,hm,h5,h6 (by omega) hs,lift⟩

theorem exclude_reported (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (lo : a + 1209 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5526) : False := by
  let h := B.natDegree-a
  have hl : 1209 ≤ h := by unfold h;omega
  have hu : h ≤ 5526 := by unfold h;omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn

/-- The first middle panel covers up to the shift of 89, with the
same simple-root count used for the price bound and the lift. -/
theorem exclude_bridge (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (eq : h = B.natDegree+a) (low : a+1032 ≤ B.natDegree) (hl : 1032 ≤ h) (hu : h ≤ 1042)
    (hm : m+267 ≤ h) (price : Catalog.Price5 g w t h m)
    (sharp : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w t h τ C) : False := by
  refine exclude_reported_at hcol c hn agree (by omega) (by omega)
    ⟨⟨by omega,by omega⟩,by omega,by omega⟩ (m:=m) (by omega) ⟨price,?_,?_⟩
  · exact .inr (.inr ⟨by omega,hu,.inr ⟨hl,hm⟩⟩)
  exact fun C τ ha hb hc => sharp C τ ha hb (by omega)

theorem reduce_ridge (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (eq : h = B.natDegree+a) (low : a+1032 ≤ B.natDegree) (hl : 1032 ≤ h) (hu : h ≤ 1042)
    (ha : a ≤ 5) (hs : B.natDegree+a < 1043) : Ridge7117 := by
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧
      h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by omega
  obtain ⟨m,hm,sharp⟩ := Atlas71.Lift.Mixed7112.simultaneous_tight c
    (show 951 ≤ h by omega) (by omega) (by omega)
  by_cases far : m+360 ≤ h
  · have lift : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m →
        Atlas71.Lift.HasMixedLift g w t h τ C :=
      fun C τ ha hb hc => sharp C τ ha hb (by omega)
    have h5 : Catalog.Tight5 g w t h m := Iris71.Geo.Radial.Quintic.joint_terrace (by omega) hu far c agree he lift
    exact (exclude_reported_at hcol c hn agree (by omega) (by omega) he hm
      ⟨h5.relax,.inr (.inr ⟨by omega,hu,.inl far⟩),lift⟩).elim
  exact ⟨g,w,t,h,m,r,B,V,f,a,c,hn,agree,eq,low,hl,hu,ha,hs,by omega,hm,sharp⟩
end Atlas71.Physical.Mixed.Numeric
end
end
