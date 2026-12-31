import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17SpectrumTapGroup
import ProximityPrize.SubmissionLower.P17CreditShiftGroup

section PartP16FenceSolo
set_option Elab.async false
set_option linter.all false
section UnitSoloBound
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}


theorem degreeTwenty : Solo 20 5 145000000000000000 :=
  solo (x:=144969103901) [
    ⟨48000,26880,336000,295011596278622479291,⟨49574,879,2850945,281559763591886505⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨50285,855,3080471,297405589742911456⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨50935,831,3309996,313273891588108436⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨51463,804,3539522,329108821885015653⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨51429,754,3769047,344364603765535086⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨52016,737,3998573,360246532657917993⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩,
    ⟨48000,26880,336000,295011596278622479291,⟨53132,706,4457625,392115448519467992⟩,⟨5870051,9173904,12824109,16619631,20486077,24392368⟩,⟨0,0,0,0,0,0⟩⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Pine71.Contact
end
end UnitSoloBound
end PartP16FenceSolo

section PartP16FenceHeld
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

def Held (f : Family) (y : K → Coord → E) (R : Form k) :=
  ∀ (Q : Form k) {q}, Rich f y R Q q → InRange Q.totalDegree (ix Q) →
    (ix Q≤4 ∨ Q.totalDegree≤court.limit (ix Q)) →
    (hits f y Q).card ≤ ceiling Q.totalDegree (ix Q)

def Start (b u : ℕ) :=
  if special15 b u then 65000000000000000 else openingPrice b u


theorem certify {p : Prop} {d : Decidable p} (h : @decide p d = true) : p := @of_decide_eq_true p d h

theorem held_of (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (low : ∀ b u, InRange b u → u≤4 → court.limit u<b → Summit b u (Start b u))
    (nc : ∀ Q, ¬Winner f jets R Q) : Held f jets R := by
  obtain ⟨g⟩ := src.table
  have hr := src.seed
  intro Q q h hin he
  by_contra! hbig
  unfold ceiling at hbig
  split at hbig
  · rename_i h₀
    have chk := limits_sound testCaps (h.possible hr h₀)
    unfold testCap at chk
    rcases certify chk with h₁ | ⟨hb,hu,h₁⟩ | ⟨hb,hu,ht,h₁,h₂,h₃⟩
    · exact hbig.not_ge (h.graph g hr (graph_sound h₁) (fun _ => rfl))
    · have hq : Solo Q.totalDegree (ix Q) 145000000000000000 := by rw [hb,hu];exact degreeTwenty
      exact hq.reject src ⟨h.toAtom,h.full,h₁.trans_lt hbig⟩ src.fits τ
    apply nc Q
    refine ⟨⟨⟨h.toAtom,h.full,h₁.trans_lt hbig⟩,hb,?_,h₂.sound⟩,hu,ht,hbig⟩
    intro he
    by_contra hbad
    exact hbig.not_ge (h.graph g hr (graph_sound (h₃ he)) (fun he' => (hbad he').elim))
  rename_i h₀
  exact Summit.use (low _ _ hin (he.resolve_right h₀) (lt_of_not_ge h₀)) src rfl rfl ⟨h.toAtom,h.full,hbig⟩

def Moderate (f : Family) (y : K → Coord → E) (R : Form k) :=
  ∀ (Q : Form k) {q}, Rich f y R Q q → 5 ≤ ix Q → ix Q≤8 →
    Q.totalDegree≤court.limit (ix Q) → (hits f y Q).card≤46000000000000000

def Cover (u : ℕ) (f : Family) (y : K → Coord → E) (R : Form k) :=
  Held f y R ∧ (9≤u → Moderate f y R)

def costLimit (u e v : ℕ) := if 9≤u ∧ 5≤v ∧ v≤8 then min (ceiling e v) 46000000000000000 else ceiling e v

theorem Cover.pay (cp : Cover u f y R) (h : Rich f y R Q p) (hin : InRange Q.totalDegree (ix Q))
    (hsub : ix Q≤4 ∨ Q.totalDegree≤court.limit (ix Q)) :
    (hits f y Q).card ≤ costLimit u Q.totalDegree (ix Q) := by
  have hh := cp.1 Q h hin hsub
  unfold costLimit
  split
  · rename_i h₀
    exact le_min hh (cp.2 h₀.1 Q h h₀.2.1 h₀.2.2 (hsub.resolve_left (by omega)))
  exact hh

def Strip (b u p n : ℕ) :=
  ∀ {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {ρ : K →+* k} {f : Family} {R H : Form k} {D : Polynomial k} {S : Banner.Axis k},
    Source ρ f R E → Swell.Trace ρ f D S → Cover u f (fieldJet E ρ f) R →
    Rich f (fieldJet E ρ f) R H p → (hits f (fieldJet E ρ f) H).card ≤ n →
    H.totalDegree=b → Raw.index H=u → False

theorem Strip.join (h : Strip b u p m) (h' : Strip b u q n) (he : q≤m) :
    Strip b u p n := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp hH hn hb hu
  by_cases hm : (hits f (fieldJet E ρ f) H).card ≤ m
  · exact h src τ cp hH hm hb hu
  exact h' src τ cp ⟨hH.toAtom,hH.full,he.trans_lt (lt_of_not_ge hm)⟩ hn hb hu

open Port.Flex.Rapid


def Menu.covers (T : Menu b u p) (n e v A U x : ℕ) :=
  let result := climb b u p n e v A U x T.bids
  decide (costLimit u e v ≤ result) || T.test e v result

theorem Menu.held (τ : Swell.Trace ρ f D S) (g : Concrete k f jets)
    (hr : Seed f jets R) (h : Rich f jets R H p) (hQ : Rich f jets R Q x)
    (hc : IsRelPrime (toE H) (toE Q)) (hd : H*Q ∣ R)
    (ha : R.totalDegree ≤ A+H.totalDegree) (hu : ix R ≤ U+ix H)
    (hn : (hits f jets H).card ≤ n)
    (hb : (hits f jets Q).card ≤ costLimit (ix H) Q.totalDegree (ix Q))
    {T : Menu H.totalDegree (ix H) p} (ho : T.covers n Q.totalDegree (ix Q) A U x) : False := by
  have he := reach g hr h hQ hc hd ha hu hn T.bids
  rcases Bool.or_eq_true_iff.mp ho with hr'|ht
  · exact he.not_ge (hb.trans (of_decide_eq_true hr'))
  unfold test at ht
  split at ht
  · contradiction
  rw [forceN_eq] at ht
  exact (examine ht).false_of τ h.full hQ.full hc g h.large
    (lt_of_le_of_lt (Nat.div_mul_le_self _ 1000000000000) he)

def offer (I : Offers b u p) (W : Trial) (d n A U : ℕ) :=
  decide (W.c≤d ∧ 0<A ∧ 0<U ∧ W.r≤b ∧ W.t≤u ∧ Ahead b u p W.z ∧ n+295+(retag W d).price U<target) &&
  limits W (fun e v =>
    decide (InRange e v ∧ (v≤4 ∨ e≤court.limit v) ∧ Below e v (295+e) (128+v) ((retag W d).price v)) &&
    (I e v).covers n e v A U ((retag W d).price v))

theorem scanHeld {d : ℕ} (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (cp : Cover (ix H) f jets R)
    (h : Rich f jets R H p) (hn : (hits f jets H).card ≤ n)
    (hs : ∃ F, Seed f jets (H*F) ∧ F.totalDegree ≤ A ∧ ix F ≤ U)
    (hw : Taxed W A U)
    {I : Offers H.totalDegree (ix H) p} (hi : offer I W d n A U) : False := by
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
  obtain ⟨hin,hsub,hbelow⟩ := of_decide_eq_true hv
  have ret := hq₁.return_to src.seed h.divides g.toSetup hq hbelow
  have hq' : Rich f jets R Q ((retag W d).price (ix Q)) := ⟨ret.toAtom,hq.full,hq.large⟩
  exact Menu.held τ g hF hh hq hQ.coprime hQ.joint ha hu hn (cp.pay hq' hin hsub) ho

theorem Strip.prove {I : Offers b u p} (hs : TwinPlan b u x A U) (hx : x≤p)
    (ht : Taxed W A U) (hi : offer I W d n A U) : Strip b u p n := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp h hn hb hu
  subst b u
  have h₀ : Rich f (fieldJet E ρ f) R H x := ⟨h.toAtom,h.full,hx.trans_lt h.large⟩
  exact scanHeld src τ cp h hn (hs.seed src h₀ src.fits) ht hi

end Pine71.Credits
end
end PartP16FenceHeld

section PartP16FenceRank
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

set_option maxHeartbeats 3200000 in
theorem guard_first : limits court (fun b u => decide (5≤u → u≤8 →
    b≤broad.limit u ∧ openingPrice b u≤46000000000000000 ∧
    3055<rankCost b u 46000000000000001)) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem guard_last : limits broad (fun b u => decide (
    rankCost b u 46000000000000000 ≤ 3055 ∧
    (3055<rankCost b u 46000000000000001 →
      5≤u ∧ u≤8 ∧ ¬ special15 b u ∧ InRange b u ∧ openingPrice b u≤46000000000000000))) =
    true := by decide +kernel

theorem limit_rank (h : possible broad b u) (hn : 3055<rankCost b u n) :
    46000000000000000<n ∧ 5≤u ∧ u≤8 ∧ ¬ special15 b u ∧ InRange b u ∧
    openingPrice b u≤46000000000000000 := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true (limits_sound guard_last h)
  have he : 46000000000000000<n := lt_of_not_ge (fun hx =>
    hn.not_ge ((rankCost_mono hx).trans hl))
  refine ⟨he,hh ?_⟩
  simpa only [rankCost,he,show 46000000000000000<46000000000000001 by decide] using hn

theorem Paid.moderate (paid : Paid) (src : Source ρ f R E)
    (τ : Swell.Trace ρ f D S) (guard : Guard f jets R) : Moderate f jets R := by
  intro Q q h hl hu hd
  by_contra! hbig
  obtain ⟨g⟩ := src.table
  have hp := h.possible src.seed (W:=court) hd
  obtain ⟨hb,ho,hc⟩ := of_decide_eq_true (limits_sound guard_first hp) hl hu
  have hQ : Raw.Opening f jets R Q := ⟨h.toAtom,ho.trans_lt hbig⟩
  obtain ⟨H,hH,hm,hu₁,pick⟩ := src.seed.start_rank g ⟨Q,hQ,by omega,hb⟩
  have ht := pick.1 Q h.toAtom ⟨by omega,hb⟩ hQ.large
  obtain ⟨large,lo,hi,hs,hin,hop⟩ := limit_rank hm (hc.trans_le ((rankCost_mono hbig).trans ht))
  have hn := guard H hH hin (.inl hi)
  unfold ceiling at hn
  split at hn
  · rename_i h₀
    exact paid _ _ (hH.possible src.seed h₀) lo src τ guard
      (fun he => (large.not_ge he).elim) pick hH hn rfl rfl
  exact hH.large.not_ge hn


end Pine71.Credits
end
end PartP16FenceRank
