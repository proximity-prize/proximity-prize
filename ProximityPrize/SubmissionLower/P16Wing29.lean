import ProximityPrize.SubmissionLower.P16UplandFold
import ProximityPrize.SubmissionLower.P16Slateord9_17

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x z c t v : ℕ}

theorem cap_columns {d a w L n : ℕ} (hd : 0 < d) :
    volume a w z p L d n = volume (min a (n/d)) w z p L d n := by
  symm
  unfold volume
  apply sum_subset
  · intro x hx
    rw [tile] at hx ⊢
    exact ⟨le_trans hx.1 (min_le_left ..),hx.2⟩
  intro x hx hy
  rw [tile] at hx hy
  have ht : ¬ x.degree ≤ n/d := fun he => hy ⟨le_min hx.1 he,hx.2⟩
  rw [Nat.le_div_iff_mul_le hd,mul_comm] at ht
  exact Nat.sub_eq_zero_of_le (le_of_not_ge ht)

theorem OnLine.capVolume_hi (h : OnLine p q i j l) (a w z c r d : ℕ) :
    BelowLine p q (volume a w z c r d i) (volume a w z c r d j) (volume a w z c r d l) := by
  simp only [volume,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun t _ => h.cut (OnLine.fixed p q (d*t.degree))

theorem OnLine.capVolume_eq (h : OnLine p q i j l) (z c r : ℕ)
    (hi : d*a ≤ i) (hj : d*a ≤ j) (hl : d*a ≤ l) :
    OnLine p q (volume a w z c r d i) (volume a w z c r d j) (volume a w z c r d l) := by
  simp only [volume,OnLine,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hd := Nat.mul_le_mul_left d (tile.mp ht).1
  exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)

theorem cap_identity (ha : d*a≤n) (hf : Pine71.Bevel.Fit a w z p (a+w-L)) (hm : Model a w z p) :
    volume a w z p L d n + d*valueDegree a w z p L =
    n*valueCount a w z p L := by
  rw [valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_congr (s₁:=tiles a w z p L) (s₂:=tiles a w z p L) rfl
    (f:=fun x => n-d*x.degree+d*x.degree) (g:=fun _ => n)
    (fun x hx => Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]


def wingFit (a w z p c : ℕ) :=
  let y := a+w-c
  decide (2*w≤a ∧ 2*y≤w ∧ y≤2*z ∧ y≤p) && modelTest a w z p
theorem wingFit_sound (h : wingFit a w z p c = true) :
    Pine71.Bevel.Fit a w z p (a+w-c) ∧ Model a w z p := by
  simp only [wingFit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2⟩,modelTest_sound h.2⟩

def wingGain (b u a w z p t q c r d n i δ : ℕ) :=
  262144*δ + volume (a-b) (w-u) (z-t) (p-q) (c-r) d (n-i) < volume a w z p c d n

def wingFee (d L b u a w z p t q c r m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  let v := min (a-b) ((n-L)/d)
  wingFit a w z p c && wingFit v (w-u) (z-t) (p-q) (c-r) &&
  decide (0<d ∧ d*a≤n ∧
    262144*δ+(n-L)*valueCount v (w-u) (z-t) (p-q) (c-r)+d*valueDegree a w z p c <
    n*valueCount a w z p c + d*valueDegree v (w-u) (z-t) (p-q) (c-r))

theorem wingFee_sound (h : wingFee d L b u a w z p t q c r m e δ=true) :
    wingGain b u a w z p t q c r d (Contact.limitAt d L m e) L δ := by
  simp only [wingFee,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hd,ha,hn⟩ := h
  have hv : d*min (a-b) ((Contact.limitAt d L m e-L)/d) ≤ Contact.limitAt d L m e-L := by
    rw [mul_comm,←Nat.le_div_iff_mul_le hd]
    exact min_le_right ..
  have h₃ := cap_identity ha (wingFit_sound h₁).1 (wingFit_sound h₁).2
  have h₄ := cap_identity hv (wingFit_sound h₂).1 (wingFit_sound h₂).2
  unfold wingGain
  rw [cap_columns (a:=a-b) hd]
  omega

def wingSupply (d b u n r L t q : ℕ) :=
  ∃ a w z p c m e δ h, FlexMeter b u a w z p c t q r m e δ ∧
    wingGain b u a w z p t q c r d (Contact.limitAt d L m e) L δ ∧
    Contact.Tight d b u n a w h ∧ Contact.limitAt d L m e ≤ h*178305

def wingAll (d b u n r L : ℕ) :=
  ∀ t q, 3*t≤u → 2*q≤u → t≤q → wingSupply d b u n r L t q

def wingInterval (b u d r n i l a w z p t q c m e δ : ℕ) :=
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e ∧ (let h := (Contact.limitAt d i m e + 178323)/178305
    Contact.Tight d b u n a w h ∧ Contact.limitAt d i m e ≤ h*178305)) &&
  flexMeter b u a w z p c t q r m e δ &&
  wingFee d i b u a w z p t q c r m e δ && wingFee d l b u a w z p t q c r m e δ

theorem wingInterval_sound (h : wingInterval b u d r n i l a w z p t q c m e δ=true)
    (hi : i≤j) (hl : j≤l) : wingSupply d b u n r j t q := by
  simp only [wingInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  obtain ⟨htight,hi'⟩ := hb
  refine ⟨_,_,_,_,_,_,_,_,_,flexMeter_sound hm,?_,htight,le_trans ?_ hi'⟩
  case refine_2 =>
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hi _) _)) _
  obtain ⟨g,k,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed g k d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {K : ℕ} (hk : K≤l) : d*a≤Contact.limitAt d K m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed g k (262144*δ)).below.add
    (he.capVolume_hi (a-b) (w-u) (z-t) (p-q) (c-r) d)
  exact hr.strict (hx.capVolume_eq (w:=w) z p c (ht (hi.trans hl)) (ht hl) hd) hp
    (wingFee_sound h₁) (wingFee_sound h₂)

structure WingGrid (d b u n : ℕ) : Prop where
  tall : Tests.Below b u (275+b) (120+u) n
  supply : ∀ L, d*b≤L → L≤(b+u)*178305 → ∀ r, b≤r → r≤b+u →
    (Contact.RidgeSupply d b u n r L ∨ wingAll d b u n r L) ∨ tight_usable d b u n L

theorem splitWing {ts : List Step} (tall : Tests.Below b u (275+b) (120+u) n)
    (low : ∀ r j, b ≤ r → r ≤ b+u → d*b ≤ j → j ≤ l →
      Contact.RidgeSupply d b u n r j ∨ wingAll d b u n r j)
    (hi : tight_schedule d b u n (l+1) ts = true) : WingGrid d b u n := by
  refine ⟨tall,?_⟩
  intro j hj hj' r hr hr'
  by_cases h : j ≤ l
  · exact Or.inl (low r j hr hr' hj h)
  exact Or.inr (tight_schedule_sound hi (by omega) hj')

end Pine71.Biv
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests

open Pine71.Bevel Pine71.Biv


variable {z₀ p₀ c₀ : ℕ} {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem wing_separate (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hm : FlexMeter H.totalDegree (Raw.index H) a w z₀ p₀ c₀ (Clipped.endWeight H) (topPair H) (topSlope H) m e δ)
    (hg : wingGain H.totalDegree (Raw.index H) a w z₀ p₀ (Clipped.endWeight H) (topPair H) c₀ (topSlope H) d n (altitude d H) δ) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ Bevel.frame k H.totalDegree (Raw.index H) (Clipped.endWeight H) (topPair H) (topSlope H) :=
    joint_box.mpr ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  have h₀ := reserve_boundFlex hm hf hh hp hc d n
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w z₀ p₀ c₀ d n ≤
      multipleC H a w z₀ p₀ c₀ (Clipped.endWeight H) (topPair H) (topSlope H) d n := by
    intro F hF
    obtain ⟨hs,hu⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inl rfl) (.inl rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))

theorem wing_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : FlexMeter H.totalDegree (Raw.index H) a w z₀ p₀ c₀ (Clipped.endWeight H) (topPair H) (topSlope H) m e δ)
    (hg : wingGain H.totalDegree (Raw.index H) a w z₀ p₀ (Clipped.endWeight H) (topPair H) c₀ (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ)
    (ht₀ : Tight d H.totalDegree (Raw.index H) n a w t)
    (hL : limitAt d (altitude d H) m e ≤ t*178305) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Pine71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := wing_separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply tight_section h table g.seed hb hn _ (hh.trans_le hL) ht₀
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh



theorem wing_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : WingGrid d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (topSlope H) hs.1 hs.2 with (⟨a,w,y,m,e,δ,t,hm,hg,ht,hl⟩ | hw) | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact ridge_cost h g hf hm hg ht hl
  · have hq : 2*topPair H ≤ Raw.index H := by
      suffices topPair H ≤ Raw.index H / 2 by omega
      refine Finset.sup_le fun x hx => ?_
      rw [DoubleCut.tag_eq]
      have he : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
      rw [ord_eq] at he
      omega
    have ht : 3*Clipped.endWeight H ≤ Raw.index H := by
      suffices Clipped.endWeight H ≤ Raw.index H / 3 by omega
      refine Finset.sup_le fun x hx => ?_
      rw [Clipped.tag_eq]
      have he : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
      rw [ord_eq] at he
      omega
    have hv : Clipped.endWeight H ≤ topPair H := by
      refine Finset.sup_le fun x hx => ?_
      refine le_trans ?_ (Finset.le_sup (f:=fun x : Shape => Finsupp.weight DoubleCut.tag x) hx)
      rw [Clipped.tag_eq,DoubleCut.tag_eq]
      omega
    obtain ⟨a,w,z₀,p₀,c₀,m,e,δ,t,hm,hg,ht,hl⟩ := hw _ _ ht hq hv
    exact wing_cost h g hf hm hg ht hl
  exact tight_cost h g.seed g.table hf hm hg hc

end Pine71.Contact
end


namespace Pine71.Biv
set_option maxHeartbeats 64000000

structure WingRow where
  a : ℕ
  w : ℕ
  z : ℕ
  p : ℕ
  y : ℕ
  m : ℕ
  e : ℕ
  fee : ℕ

def wingTest (r : ℕ) (f : ℕ → ℕ → WingRow) :=
  Tests.check (fun t => Tests.check (fun q =>
    if t≤q then
      let x := f t q
      wingInterval 29 13 132102 r 195000000000000000 3830958 3931507 x.a x.w x.z x.p t q
        (x.a+x.w-x.y) x.m x.e x.fee
    else true) 7) 5


theorem wingTest_sound {r j : ℕ} {f : ℕ → ℕ → WingRow} (h : wingTest r f=true)
    (lo : 3830958≤j) (hi : j≤3931507) : wingAll 132102 29 13 195000000000000000 r j := by
  intro t q ht hq hv
  unfold wingTest at h
  have h₁ := Tests.checked h (show t < 5 by omega)
  have he := Tests.checked h₁ (show q < 7 by omega)
  simp only [if_pos hv] at he
  exact wingInterval_sound he lo hi

def tray35 : ℕ → ℕ → WingRow
  | 0, 0 => ⟨7448,3265,995,1510,1197,6924,63,169818560252023⟩
  | 0, 1 => ⟨7448,3265,995,1510,1197,6924,63,170056116087574⟩
  | 0, 2 => ⟨7448,3265,995,1510,1197,6924,63,170297786606660⟩
  | 0, 3 => ⟨7448,3265,995,1510,1197,6924,63,170543607617474⟩
  | 0, 4 => ⟨7448,3265,995,1510,1197,6924,63,170793614940458⟩
  | 0, 5 => ⟨7448,3265,995,1510,1197,6924,63,171047844408313⟩
  | 0, 6 => ⟨7448,3265,965,1460,1197,6924,63,170342668352799⟩
  | 1, 1 => ⟨7448,3265,995,1510,1197,6924,63,170239312243788⟩
  | 1, 2 => ⟨7448,3265,995,1510,1197,6924,63,170480982762874⟩
  | 1, 3 => ⟨7448,3265,995,1510,1197,6924,63,170726803773688⟩
  | 1, 4 => ⟨7448,3265,995,1510,1197,6924,63,170976811096672⟩
  | 1, 5 => ⟨7448,3265,995,1510,1197,6924,63,171231040564527⟩
  | 1, 6 => ⟨7448,3265,940,1420,1197,6924,63,169747065296982⟩
  | 2, 2 => ⟨7448,3265,995,1510,1197,6924,63,170668261223716⟩
  | 2, 3 => ⟨7448,3265,995,1510,1197,6924,63,170914082234529⟩
  | 2, 4 => ⟨7448,3265,995,1510,1197,6924,63,171164089557513⟩
  | 2, 5 => ⟨7448,3265,970,1480,1197,6924,63,170798970784807⟩
  | 2, 6 => ⟨7448,3265,940,1420,1197,6924,63,170226343403679⟩
  | 3, 3 => ⟨7448,3265,970,1480,1197,6924,63,170317873599763⟩
  | 3, 4 => ⟨7448,3265,970,1480,1197,6924,63,170710187730646⟩
  | 3, 5 => ⟨7448,3265,950,1450,1197,6924,63,170516873439019⟩
  | 3, 6 => ⟨7448,3265,940,1420,1205,6924,63,170704804848812⟩
  | 4, 4 => ⟨7448,3265,875,1480,1197,6924,63,170316541029021⟩
  | 4, 5 => ⟨7448,3265,940,1420,1197,6924,63,170414484566524⟩
  | 4, 6 => ⟨7380,3235,940,1420,1186,6851,62,165145571253564⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

theorem tray35_ok : wingTest 35 tray35 = true := by decide +kernel

def tray36 : ℕ → ℕ → WingRow
  | 0, 0 => ⟨7448,3265,995,1510,1253,6924,63,169814277473486⟩
  | 0, 1 => ⟨7448,3265,995,1510,1253,6924,63,170051833309036⟩
  | 0, 2 => ⟨7448,3265,995,1510,1253,6924,63,170293503828123⟩
  | 0, 3 => ⟨7448,3265,995,1510,1253,6924,63,170539324838937⟩
  | 0, 4 => ⟨7448,3265,995,1510,1253,6924,63,170789332161921⟩
  | 0, 5 => ⟨7420,3240,950,1450,1235,6903,63,165774543736219⟩
  | 0, 6 => ⟨7420,3240,940,1420,1229,6903,63,165752381119212⟩
  | 1, 1 => ⟨7448,3265,995,1510,1253,6924,63,170235029465250⟩
  | 1, 2 => ⟨7448,3265,995,1510,1253,6924,63,170476699984337⟩
  | 1, 3 => ⟨7448,3265,995,1510,1253,6924,63,170722520995151⟩
  | 1, 4 => ⟨7448,3265,995,1510,1253,6924,63,170972528318135⟩
  | 1, 5 => ⟨7420,3240,950,1450,1235,6903,63,166133843224868⟩
  | 1, 6 => ⟨7448,3265,940,1420,1253,6924,63,169742782518445⟩
  | 2, 2 => ⟨7448,3265,995,1510,1253,6924,63,170663978445178⟩
  | 2, 3 => ⟨7448,3265,995,1510,1253,6924,63,170909799455992⟩
  | 2, 4 => ⟨7448,3265,995,1510,1253,6924,63,171159806778976⟩
  | 2, 5 => ⟨7420,3240,940,1420,1229,6903,63,165897723076773⟩
  | 2, 6 => ⟨7448,3265,940,1420,1253,6924,63,170222060625142⟩
  | 3, 3 => ⟨7448,3265,995,1510,1253,6924,63,171101199439703⟩
  | 3, 4 => ⟨7448,3265,995,1510,1253,6924,63,171351206762688⟩
  | 3, 5 => ⟨7448,3265,950,1450,1253,6924,63,170512590660482⟩
  | 3, 6 => ⟨7448,3265,950,1450,1243,6924,63,171093406380821⟩
  | 4, 4 => ⟨7448,3265,875,1480,1243,6924,63,170314502925817⟩
  | 4, 5 => ⟨7448,3265,940,1420,1243,6924,63,170414537076719⟩
  | 4, 6 => ⟨7380,3235,940,1420,1242,6851,62,165141159750777⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

theorem tray36_ok : wingTest 36 tray36 = true := by decide +kernel

def tray37 : ℕ → ℕ → WingRow
  | 0, 0 => ⟨7448,3265,995,1510,1341,6924,63,169799009570084⟩
  | 0, 1 => ⟨7448,3265,995,1510,1341,6924,63,170036565405635⟩
  | 0, 2 => ⟨7448,3265,995,1510,1341,6924,63,170278235924722⟩
  | 0, 3 => ⟨7448,3265,995,1510,1341,6924,63,170524056935535⟩
  | 0, 4 => ⟨7448,3265,995,1510,1341,6924,63,170774064258520⟩
  | 0, 5 => ⟨7448,3265,995,1510,1341,6924,63,171028293726374⟩
  | 0, 6 => ⟨7448,3265,940,1420,1341,6924,63,169254718326018⟩
  | 1, 1 => ⟨7448,3265,995,1510,1341,6924,63,170219761561849⟩
  | 1, 2 => ⟨7448,3265,995,1510,1341,6924,63,170461432080936⟩
  | 1, 3 => ⟨7448,3265,995,1510,1341,6924,63,170707253091750⟩
  | 1, 4 => ⟨7448,3265,995,1510,1341,6924,63,170957260414734⟩
  | 1, 5 => ⟨7448,3265,970,1480,1341,6924,63,170475812985162⟩
  | 1, 6 => ⟨7448,3265,940,1420,1341,6924,63,169727514615044⟩
  | 2, 2 => ⟨7448,3265,995,1510,1341,6924,63,170648710541777⟩
  | 2, 3 => ⟨7448,3265,995,1510,1341,6924,63,170894531552591⟩
  | 2, 4 => ⟨7448,3265,970,1480,1341,6924,63,170381803126912⟩
  | 2, 5 => ⟨7448,3265,970,1480,1341,6924,63,170779420102868⟩
  | 2, 6 => ⟨7448,3265,940,1420,1303,6924,63,170223290507289⟩
  | 3, 3 => ⟨7448,3265,970,1480,1341,6924,63,170298322917825⟩
  | 3, 4 => ⟨7448,3265,970,1480,1341,6924,63,170690637048707⟩
  | 3, 5 => ⟨7448,3265,950,1450,1303,6924,63,170517692214432⟩
  | 3, 6 => ⟨7380,3235,940,1420,1330,6851,62,164705385627534⟩
  | 4, 4 => ⟨7448,3265,875,1480,1282,6924,63,170320277255142⟩
  | 4, 5 => ⟨7380,3235,875,1480,1292,6851,62,164729001471905⟩
  | 4, 6 => ⟨7380,3235,940,1420,1292,6851,62,165142898196878⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

theorem tray37_ok : wingTest 37 tray37 = true := by decide +kernel

def tray38 : ℕ → ℕ → WingRow
  | 0, 0 => ⟨7448,3265,995,1510,1473,6924,63,169769315356472⟩
  | 0, 1 => ⟨7448,3265,970,1480,1480,6924,63,168584738874427⟩
  | 0, 2 => ⟨7448,3265,970,1480,1473,6924,63,168970711061139⟩
  | 0, 3 => ⟨7448,3265,970,1480,1473,6924,63,169357758549214⟩
  | 0, 4 => ⟨7448,3265,970,1480,1473,6924,63,169750072680097⟩
  | 0, 5 => ⟨7448,3265,950,1450,1449,6924,63,169232257555831⟩
  | 0, 6 => ⟨7448,3265,940,1420,1418,6924,63,169255727058224⟩
  | 1, 1 => ⟨7448,3265,970,1480,1473,6924,63,168887323141480⟩
  | 1, 2 => ⟨7448,3265,970,1480,1473,6924,63,169269140176636⟩
  | 1, 3 => ⟨7448,3265,970,1480,1473,6924,63,169656187664711⟩
  | 1, 4 => ⟨7448,3265,950,1450,1450,6924,63,169068427373109⟩
  | 1, 5 => ⟨7448,3265,940,1420,1419,6924,63,168937951993467⟩
  | 1, 6 => ⟨7448,3265,940,1420,1393,6924,63,169737222138219⟩
  | 2, 2 => ⟨7448,3265,970,1480,1473,6924,63,169572747294342⟩
  | 2, 3 => ⟨7448,3265,970,1480,1473,6924,63,169959794782417⟩
  | 2, 4 => ⟨7448,3265,950,1450,1450,6924,63,169484806950651⟩
  | 2, 5 => ⟨7448,3265,940,1420,1419,6924,63,169417230100163⟩
  | 2, 6 => ⟨7448,3265,940,1420,1393,6924,63,170209159579830⟩
  | 3, 3 => ⟨7448,3265,875,1480,1473,6924,63,168863994605253⟩
  | 3, 4 => ⟨7448,3265,875,1480,1393,6924,63,169299767903960⟩
  | 3, 5 => ⟨7448,3265,940,1420,1393,6924,63,169910392928836⟩
  | 3, 6 => ⟨7380,3235,940,1420,1380,6851,62,164715670646227⟩
  | 4, 4 => ⟨7448,3265,950,1450,1393,6924,63,170361405622514⟩
  | 4, 5 => ⟨7380,3235,940,1420,1396,6851,62,164463742598934⟩
  | 4, 6 => ⟨7380,3235,940,1420,1380,6851,62,165129892387205⟩
  | _, _ => ⟨0,0,0,0,0,0,0,0⟩

theorem tray38_ok : wingTest 38 tray38 = true := by decide +kernel

end Pine71.Biv
