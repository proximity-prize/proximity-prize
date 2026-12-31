import ProximityPrize.SubmissionLower.P17DualPanel7x17Group

section PartP16LeadFlight
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Finset Module Banner Ladder
open Layers Raw Census
open scoped Classical Pointwise
variable {k : Type} [Field k] {a b c d e i l n p q r s t u w z q₀ L₀ L₁ t₀ r₀ J₀ J₁ : ℕ}
  {H : Form k}
local notation "LC" => Polynomial.C (R:=Form k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
variable {Φ : Type} [Field Φ] [Algebra E Φ] {ρ : Labels k → Polynomial Φ}
  {V : Submodule k (Labels k)}
variable {cap : ℕ → Submodule E Φ} {fees : ℕ → ℕ} {rd : ℕ → ℕ → ℕ}

theorem sieveLead [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+fees t)
    (hV : ∀ P ∈ V,ρ P ∈ Banner.palette l (cap (w+1)))
    (hg : ∑ i∈range (l+1),∑ t∈range (w+1),fees t*rd i t ≤ (l+1)*c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ i≤l,∃ t≤w,¬deduction (cap (t+1)) (cap (w+1))
      (fleet E ρ (Banner.layer V H l a w d n (rd i t))) i := by
  by_contra hx
  let U (r : ℕ) := fleet E ρ (Banner.layer V H l a w d n r)
  have he (r : ℕ) : U r ≤ Banner.palette l (cap (w+1)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact hV P hP.1
  haveI := hf (w+1)
  have hu (r : ℕ) : Module.Finite E (U r) := Submodule.finiteDimensional_of_le (he r)
  have hr (r : ℕ) : finrank E (U r) ≤ Ladder.total l w fees rd r := by
    rw [split_rank (he r)]
    refine sum_le_sum fun i hi => ?_
    apply pay_step h₀ hc hf hm (U:=U r) (fun _ h => (mem_palette.mp (he r h)).2)
    intro t ht hs
    refine deduct_sub (he (rd i t)) (slower hs) ?_
    exact of_not_not fun h => hx ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),t,ht,h⟩
  obtain ⟨B,hB⟩ := Ladder.last l w fees rd
  have hs : ∀ P ∈ Banner.layer V H l a w d n B,LC H ∣ P := by
    have hu' := hr B
    rw [hB,nonpos_iff_eq_zero] at hu'
    have hz' : U B = ⊥ := Submodule.finrank_eq_zero.mp hu'
    intro P hP
    have h : ρ P ∈ U B := enters hP
    rw [hz'] at h
    exact zero_factor hz h
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=Ladder.total l w fees rd) (m:=B) hz (by
      intro r _ t p hp hi
      have hx : Submodule.span E (Set.range fun i => ρ (p i)) ≤ U r := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact enters (hp i)
      have ht := Submodule.finrank_mono hx
      rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
      exact ht.trans (hr r))
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add ((Ladder.total_le ..).trans hg)
    (layer_stopC htop hp₀ hjt hsl hv hs)))
end Pine71.Bevel.Tilt.Four
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}

variable [Fintype ι] [CharP k 2130706433]

local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀


open Ladder
variable {rd : ℕ → ℕ → ℕ}
theorem interpolateLeadFlight {ω : Coord → ℕ} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hjt : topTag H=J₁) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.total μ)
    (hφ : principal φ (toE H))
    (hM : Glide χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
    (home : ∀ P ∈ shelf k l a w z q₀ J₀ L₀, Banner.project k φ P ∈ FourthMotion.roof φ l AB ω (w+1))
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) ω
        (weightedTotalDegree ω (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,∃ U : Submodule E (Polynomial L),U ≤ Banner.palette l (FourthMotion.view φ AB ω (w+1)) ∧
      (U ≤ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) ∧ ¬deduction (FourthMotion.view φ AB ω (t+1)) (FourthMotion.view φ AB ω (w+1)) U i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topTag H≤J₁ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
  have h₁ := archive_flight hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FourthMotion.FrameBounds.allows AB (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
    exact ⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
  have hr (t : ℕ) := FourthMotion.view_increment hφ (base_ne hh.prime.ne_zero) hf₀ t (ω:=ω)
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
    (FourthMotion.view_start φ AB ω) (FourthMotion.view_mono φ AB ω)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => home P (palette_mono le_rfl stock_le (store_le hP))) ht h₁
  refine ⟨i,hi,t,hw,_,?_,?_,hy⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact home P (palette_mono le_rfl stock_le (store_le hP.1))
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel.Tilt.Four
end
end PartP16LeadFlight

section PartP16LeadPear
set_option Elab.async false
set_option linter.all false
section UnitPearOffer
-- PearOffer

set_option autoImplicit false

section PearOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := 234800000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1069*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1069) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1069*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1069*k<y
  cap : y≤1069*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1069*both b u a w l*47234) (k+1) (y-1069*k) y (y/1069)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1069*both b u a w l*hazard u) (k+1) (y-1069*k) e (y/1069)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1069) (y'/1069)=blend θ y y'/1069 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1069*x) (y'-1069*x') = blend θ y y'-1069*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Pine71.Swell.Pear
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1069*k<y ∧ y≤1069*l) &&
    cutTest (fuel b u) m n (1069*m*47234) (k+1) (y-1069*k) y y &&
    cutTest (fuel b u) m n (1069*m*hazard u) (k+1) (y-1069*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1069*m*47234) (k+1:ℚ) (y-1069*k) y (y/1069))
    (hd : Cut c m n (1069*m*t) (k+1:ℚ) (y-1069*k) e (y/1069)) :
    Slash c m n k (1069/max 47234 ((t:ℚ)*y/e)) (y/1069) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1069-k=(y-1069*k)/1069 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1069*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1069*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1069=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1069/κ,y/1069,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Pear
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Pine71.Swell.Pear
end
end

noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Pear
end
end PearOffer

section PearTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1069*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1069/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1069/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1069*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1069*i) (2*i*e) j=true) :
    Turn c m n t i (j-1069*i) e (j/1069) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1069:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1069*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1069*k<y
  cap : y≤1069*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1069*both b u a w l*47234) (k+1) (y-1069*k) (2138*k) (y/1069)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1069*k) e (y/1069)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1069) (y'/1069)=blend θ y y'/1069 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1069*x) (y'-1069*x') = blend θ y y'-1069*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2138*x) (2138*x')=2138*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2138*x by positivity) (show 0<2138*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1069*k<y ∧ y≤1069*l) &&
    cutTest (fuel b u) m n (1069*m*47234) (k+1) (y-1069*k) (2138*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1069*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2138) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1069*k<y) (he : 0<e)
    (hc : Cut c m n (1069*m*47234) (k+1:ℚ) (y-1069*k) (2138*k) (y/1069))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1069*k) e (y/1069)) :
    SlashF c m n k (1069/max 47234 ((t:ℚ)*y/e)) (y/1069) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1069-k=(y-1069*k)/1069 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1069=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1069/κ,y/1069,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Pine71.Swell.Pear
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Pear
end
end PearTurn

section PearCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Pine71.Swell.Pear
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end Pine71.Swell.Pear
end
end PearCard

noncomputable section
namespace Pine71.Swell.Pear
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive hu ht hc'⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Pine71.Swell.Pear
end
end UnitPearOffer

section UnitPearSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    have small : 0<floorCash u₁ := by unfold floorCash;split_ifs <;> omega
    have pay {n x z : ℕ} (ht : 0<n/1000000-(x+719999999)/720000000-z) :
        720*(1000000*((n/1000000-(x+719999999)/720000000-z)+z))+x≤720*n := by omega
    exact pay (n:=budget b u₁) (x:=Tests.fee b u₁ b u₁) (z:=4) (small.trans_le hx)
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117820/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr (mass_tick hx (clear_price h g hn hx).1) he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Pine71.Swell.Pear
end
end
end UnitPearSelect
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell.Pear
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


theorem Offer.pos {w u : ℕ} {y : ℚ} (ho : Offer b u a w l e k y)
    (ht : fuel b u ≤ 2*bill b u a w) : 0<k := by
  by_contra! h
  have he : k = 0 := by omega
  subst k
  have hg := ho.gain
  have h₀ := ho.above
  have h₁ := ho.cap
  unfold Cut at hg
  have hy : 0<y := by simpa using h₀
  have hs : (0:ℚ)<y/1069 := by positivity
  have hd : (both b u a w l:ℚ)/(y/1069)<fuel b u := by
    norm_num at hg
    apply lt_of_le_of_lt _ hg
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rw [div_lt_iff₀ hs] at hd
  have hf : (fuel b u:ℚ)*(y/1069) ≤ 2*bill b u a w*(l:ℚ) :=
    mul_le_mul (by exact_mod_cast ht) (by linarith) hs.le (by positivity)
  have he := hd.trans_le hf
  unfold both at he
  push_cast at he
  linarith

open Ladder Banner
variable {U₀ : Submodule E (Polynomial Φ)}
theorem leadShade {W' T' : Submodule E Φ} [Module.Finite E W'] (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hw : U₀ ≤ Banner.palette s W') (hle : T' ≤ W')
    (hroof₀ : Banner.palette l W' ≤ Banner.roof φ l a w (w+1))
    (hroof' : ∀ j,Banner.palette j T' ≤ Banner.roof φ j a w (n+1))
    (hi : i≤l) (hhw : n≤w) (cashOK : fuel b u₁ ≤ 2*bill b u₁ a w)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀ h∈U₀,∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    deduction T' W' U₀ i := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨ζ₀,hδ⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn page.floor hp hr hφ hf
  have hv : Plane.Multiplicity φ ζ₀ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hδ hSet.model.law (hm rfl)
    · exact Plane.single φ ζ₀
  have hb₀ : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  have hsmall := page.small
  rw [←hh.degree] at hsmall
  have hstrict : i<2130706433 := hi.trans_lt (page.bound.trans (by decide))
  obtain ⟨_,_,hu₀,_,_,_,hs₀,ht₀,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ := ho.pos cashOK
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.combined hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine Ladder.limit hle (fun _ h => (mem_palette.mp (hw h)).2) hstrict hk₀
      (fun l h hr h₀ => Plane.guarded hφ hf hsep hδ hb₀ hsmall hv hu h₀ (r:=l) (hroof' _ hr)) ?_
    intro h hU h₀ hguard
    obtain ⟨hp',hl⟩ := cut_succ.mp hU
    have hroof : h∈Banner.roof φ l a w (w+1) := hroof₀ (mem_palette.mpr ⟨hl.trans hi,(mem_palette.mp (hw hp')).2⟩)
    have hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h := by
      intro z hz i j hij
      have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
      have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
      have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
      have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
      obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
        h₂ hμ.le h₃ h₄ hij
      exact ht h hp' z hz i j h₅ h₆
    have hsum := hSet.facet hf hδ ζ.injective hz
      (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
      le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (page.bound.trans (by decide))
      hμ hk₀ hk hτ hguard hslant
    rw [hB.price_eq,hB.price_eq] at hsum
    exact (hcost.toll hp page.bound hμ hk₀ hk).not_gt (lt_of_lt_of_le (clear_price hh g hn page.floor).1 hsum)
end Pine71.Swell.Pear
end
end PartP16LeadPear

section PartP16LeadPearTabs
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


namespace Pear
open Hemlock
structure Page (b u f v a w z p l d c : ℕ) : Prop extends Basics b u a w l d where
  supply : ∀ q, 6≤q → q≤v → clearAt a w z p b u f q →
    ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l d q t (r t)

theorem page {xs : List Node} (h : pageMix b u a w l d i j xs=true)
    (ok : FourthMotion.zone a w z₀ p (2*z₀) ∧ FourthMotion.zone (a-b) (w-u) (z₀-2) (p-f) (2*z₀-4) ∧
      v≤u ∧ v≤7)
    (hc : test a w z₀ p b u f 6 i j c xs && (if v=7 then test a w z₀ p b u f 7 i j c xs else true) = true) :
    Page b u f v a w z₀ p l d c := by
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',?_⟩
  intro q hq hv hn
  refine ⟨bdr u q i j xs,?_,fun t ht => bdr_mix ha'.positive (hv.trans ok.2.2.1) ht hc'⟩
  have he : test a w z₀ p b u f q i j c xs = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show q=6 ∨ q=7 ∧ v=7 by have := ok.2.2.2;omega) with rfl|⟨rfl,rfl⟩
    · exact hc.1
    simpa using hc.2
  unfold test at he
  split at he
  · contradiction
  rename_i a ha
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (FourthMotion.sound ok.1 ok.2.1 hn) (Nat.zero_le _) (by omega) ha).trans
    (of_decide_eq_true he)


def FourTab (b u f v a w z₀ p d n cost : ℕ) :=
  ∀ q,6≤q → q≤v → clearAt a w z₀ p b u f q → ∃ rd : ℕ → ℕ → ℕ,
    (∑ i∈range n,∑ t∈range (w+1),FourthMotion.increment ⟨a,w,z₀,p,2*z₀⟩ ⟨a-b,w-u,z₀-2,p-f,2*z₀-4⟩ Banner.scale q t*rd i t) ≤ cost ∧
    ∀ i<n,∃ l,i≤l ∧ Basics b u a w l d ∧ ∀ t≤w,Mixed b u a w l d q t (rd i t)

theorem FourTab.nil : FourTab b u f v a w z₀ p d 0 0 := by
  intro q _ _ _
  refine ⟨fun _ _ => 0,by simp,by simp⟩

theorem FourTab.add {cost : ℕ} (ht : FourTab b u f v a w z₀ p d n cost)
    (hc : Page b u f v a w z₀ p l d c) (hl : n≤l+1) :
    FourTab b u f v a w z₀ p d (l+1) (cost+(l+1-n)*c) := by
  intro q hs hq hclear
  obtain ⟨rd,hc₀,hr⟩ := ht q hs hq hclear
  obtain ⟨p,hc₁,hp⟩ := hc.supply q hs hq hclear
  refine ⟨fun i => if i<n then rd i else p,?_,?_⟩
  · rw [←sum_range_add_sum_Ico _ hl]
    refine Nat.add_le_add (le_trans (le_of_eq ?_) hc₀) ?_
    · exact sum_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
    conv_rhs => rw [←Nat.card_Ico n (l+1),←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    simp only [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    exact hc₁
  intro i hi
  dsimp only
  split
  next h => exact hr i h
  exact ⟨l,by omega,hc.toBasics,hp⟩

structure FourCard (b u f v a w z₀ p l d c : ℕ) : Prop where
  big : fuel b u ≤ 2*bill b u a w
  tab : FourTab b u f v a w z₀ p d (l+1) ((l+1)*c)

theorem FourTab.done (ht : FourTab b u f v a w z₀ p d (l+1) n)
    (hm : fuel b u ≤ 2*bill b u a w ∧ n≤(l+1)*c) :
    FourCard b u f v a w z₀ p l d c := by
  refine ⟨hm.1,fun q hs hq hclear => ?_⟩
  obtain ⟨p,hc,hp⟩ := ht q hs hq hclear
  exact ⟨p,hc.trans hm.2,hp⟩

end Pear
end Pine71.Swell
end
end PartP16LeadPearTabs

section PartP16LeadPearPay
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell

open Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {z₀ f i' : ℕ}



def PearAt (b u r f q i j : ℕ) :=
  ∀ (k : Type) [Field k] [CharP k 2130706433]
    {fam : Family} {ρ : K →+* k} {R H : Form k} {D : Polynomial k} {S : Axis k}
    {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP E 2130706433] [Infinite E],
    Trace ρ fam D S → Inlet ρ fam R E → PrimeCase fam (fieldJet E ρ fam) R H →
    Pear.budget H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card →
    Raw.index H ≤ 12 → Raw.index H≠5 →
    H.totalDegree=b → Raw.index H=u → endWeight H=r →
    topPair H=f → Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)=q →
    i≤altitude (131071+D.natDegree) H → altitude (131071+D.natDegree) H<j → False

def PearPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤q → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    PearAt b u r f q (131071*b) ((b+u)*178324+1)

theorem PearAt.join (left : PearAt b u r f q i j) (right : PearAt b u r f q j i') :
    PearAt b u r f q i i' := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hn hu h₅ hb hi ht hf hq lo he
  rcases lt_or_ge (altitude (131071+D.natDegree) H) j with h|h
  · exact left k τ g hh hn hu h₅ hb hi ht hf hq lo h
  exact right k τ g hh hn hu h₅ hb hi ht hf hq h he

theorem Trace.haltPear (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hn : Pear.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (h₅ : Raw.index H≠5) (hp : PearPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have hqr : 3*endWeight H≤Banner.width (toE H) := by
    rw [←Clipped.base_top (E:=E)]
    suffices endWeight (toE H) ≤ Banner.width (toE H)/3 by omega
    refine Finset.sup_le fun x hx => ?_
    rw [Clipped.tag_eq]
    have h : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [Banner.tail_eq] at h
    omega
  exact hp _ _ _ hl hqr hm hw hspan.1 hspan.2.1 hspan.2.2 k τ g hh hn hu h₅ rfl rfl rfl rfl rfl
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd')
    (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324))))

theorem PearAt.lift (hx : ClosedAt b u r f q i j) : PearAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh _ hu h₅ hb hi ht hf hq lo he
  exact hx k τ g hh (hu.trans (by decide)) h₅ hb hi ht hf hq lo he

variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem Trace.pearPay (τ : Trace ρ fam D S) (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (bounds : 3≤sz ∧ sz≤18) (hu : wt=7) (pay : Credit T sz wt (endWeight H) tp 3 (if bw=7 then 3 else min 7 sz)) :
    award T sz alt (131071+D.natDegree) μ := by
  by_cases h : bw=7
  · rw [if_pos h] at pay
    exact τ.receiveBank hh hμ (by omega) bounds.2 (by omega)
      (seven_peak hh.full.prime.ne_zero hu h) ⟨le_rfl,le_rfl⟩ pay
      (fun h => by unfold middleCase at h;omega)
  rw [if_neg h] at pay
  exact τ.bankPay hh hμ bounds hu pay

theorem PearAt.pond (hbounds : 3≤b ∧ b≤18)
    (funds : Credit T b 7 2 f 3 (if q=7 then 3 else min 7 b))
    (page : Pear.FourCard b 7 f v a w z₀ p l d c)
    (walk : Grove T b 7 a w z₀ p 2 f l d c i j) (h₆ : 6≤q) (hv : q≤v) :
    PearAt b 7 2 f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh extra hu h₅ hb hu₇ hz hf hq hi hj
  subst b f q
  have ⟨hs,ht⟩ := slope_range H
  have hd' := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  have payment := τ.pearPay hh hμ hbounds hu₇ (T:=T) (by rw [hu₇,hz];exact funds)
  rw [←hu₇] at page walk

  have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
  have ht₄ := hemlockTag hz hu₇.le
  obtain ⟨t,⟨x,α⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-H.totalDegree) (by omega) _ hi hj
  simp only [Slip.test,if_neg (by decide : ¬(2:ℕ)=1)] at hwin
  dsimp only at hlo hhi he
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.swing_sound hwin τ.short hlo hhi hd'
  have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd' payment
  let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
  have hA : A.allows (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only [A]
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
    exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
  have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
  change ∀ t,(FourthMotion.row _ _ (Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)) t).card ≤ _ at ho
  simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
    SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄] at ho
  obtain ⟨r,hc,hval⟩ := page.tab _ h₆ hv ho
  have charge : ∑ i∈range (l+1),∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)) Banner.scale
      (Banner.width (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)) t*r i t ≤ (l+1)*c := by
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
    exact hc
  have hs' : topSlope H≤H.totalDegree+t := by omega
  have hs₁ : topSlope H = H.totalDegree+t ∨
      a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+t) := by
    rcases he with he|⟨he,hz'⟩
    · exact .inl (by omega)
    have := plan.meter.size
    have := plan.meter.width
    exact .inr (by omega)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.Tilt.Four.interpolateLeadFlight hh.toAtom τ.positive
    hz hpair ht₄ hs' hs₁ (rd:=r) (π:=S.swap l)
    (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan (fun _ hP => FourthMotion.into_roof φ hP) charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hU
  obtain ⟨l',hi',bas,hmix⟩ := hval i (Nat.lt_succ_of_le hi)
  exact had (Pear.leadShade hh.full table extra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (FourthMotion.view_mono φ A Banner.scale (Nat.succ_le_succ hn))
    FourthMotion.ordinary (fun _ => FourthMotion.ordinary) hi' hn page.big bas (hmix n hn) τ.short hstep
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))
end Pine71.Swell
end
end PartP16LeadPearPay
