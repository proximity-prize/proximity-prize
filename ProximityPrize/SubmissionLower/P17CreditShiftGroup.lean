import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17CreditWidthGroup
import ProximityPrize.SubmissionLower.P17CreditTwinGroup

section PartP16CreditShift
set_option Elab.async false
set_option linter.all false

section UnitSwellTwin
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Shift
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

variable {μ₀ : I → ℕ}
theorem hybrid_fine {o : Fine} (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*(o.cost a w H.totalDegree (Raw.index H) (w/3) (2*w/3)) + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Fine.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨_,_,_,_,hu,hA,hw,_,_,_,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.fineStep (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ x : ℕ) (payment : ℕ),
    0<r ∧ M≤217 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ (∃ o : Fine, o.test b u a w l e x (w/3) (2*w/3)=true ∧ payment=o.cost a w b u (w/3) (2*w/3)) ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    0<p ∧ Cross b u a w l m e payment p
      (262144*δ+q*(132140*degBox A U)+p*262144) (q*r*sizeBox A U)
      (q*(M*178305*sizeBox A U)) L h

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤295 ∧ U+u≤128
  tall : Below b u (295+b) (128+u) n
  care : ∀ L h, h≤1069 → (131071+h)*b≤L → L≤(b+u)*178305 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132140) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132140 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132140 := by have := τ.short; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,x,pm,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hp,hgood⟩ :=
    (s.care L₀ _ τ.short (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132140 (M*178305-r*L₀) := by
    by_contra! hle
    have hcol := (linear_lower A U 132140 (M*178305-r*L₀)).trans
      (Nat.add_le_add_right hle _)
    let t := ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i)
    have hb : t ≤ 262144*(t/262144+1) := by omega
    have h₀ := hgood.use hp hrank hcol
    obtain ⟨g⟩ := src.table
    obtain ⟨o,htest,rfl⟩ := htest
    have hz := hybrid_fine (b:=cap) τ h g hm.degree hx htest hμ had rfl
    exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
      hb hbound h₀)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude d (H^j*F) = j*altitude d H + altitude d F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude d (H^r*F) < M*178305 := by
    rw [hx]
    have := (altitude_mono hd F).trans_lt hh
    change altitude d F < M*178305-r*altitude d H at this
    omega
  have hk : altitude 132140 (H*F) < 219*178305 := by
    rw [altitude_mul hH h0]
    have h₁ := rise τ.short H
    have h₂ := Nat.mul_le_mul_right L₀ (show 1≤r from hr)
    have h₃ := s.reduced.1
    unfold L₀ d at *
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine regular_tail src.seed h.toAtom h0 ht hu
    (by have := s.reduced.1;omega) (by have := s.reduced.2;omega)
    hk ?_
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=178305-d) hz (τ.fits z hz) (by omega)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Arch where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  price : ℕ
  tiers : Fine

def Arch.test (b u n A U i : ℕ) (y : Arch) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩ := y
  decide (0<r ∧ M≤217 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132140*b≤ i) ∧ max i (132140*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    Allows b u 0 0 n x ∧ 0<p) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    (let bound := crossTest b u a w l m e (o.cost a w b u (w/3) (2*w/3)) p
       (262144*δ+q*(132140*degFast A U)+p*262144) (q*r*massFast A U)
       (q*(M*178305*massFast A U))
     bound i 0 && bound (max i (132140*b)) 1069 && bound j 0 && bound j 1069) &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Arch.sound {y : Arch} (hy : y.test b u n A U i=true) (hh : h≤1069)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp⟩,ho⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hy
  change L≤j at hr
  have had : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,x,_,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,⟨o,ho,rfl⟩,
    allowed_down had hr hh,hb,hp,?_⟩
  rw [deg_fast hU,mass_fast hU]
  exact Cross.trapezoid had hi hj (crossTest_sound hw hu h₀)
    (crossTest_sound hw hu h₁) (crossTest_sound hw hu h₂) (crossTest_sound hw hu h₃) hh hl hr hd

def arches (b u n A U j : ℕ) : ℕ → List Arch → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && arches b u n A U j (y.top+1) ys

theorem arches.sound {ys : List Arch} (hy : arches b u n A U j i ys=true) (hh : h≤1069)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [arches,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [arches,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1069 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandFine (ys : List Arch) (hy : arches b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => arches.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤295 ∧ U+u≤128) ∧ Tests.Below b u (295+b) (128+u) n ∧ (b+u)*178305<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

end Pine71.Contact.Shift
end
end UnitSwellTwin
end PartP16CreditShift

section PartP16CreditInterval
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

def Guard (f : Family) (y : K → Coord → E) (R : Form k) :=
  ∀ (Q : Form k) {q}, Rich f y R Q q → InRange Q.totalDegree (ix Q) →
    (ix Q ≤ 8 ∨ Q.totalDegree ≤ court.limit (ix Q)) →
    (hits f y Q).card ≤ ceiling Q.totalDegree (ix Q)


def Guard.limit (W : Trial) := limits W (fun b u => decide (u≤8 ∨ b≤court.limit u))
theorem guard_bound (hc : Guard f y R) (rank : Ranked f y R H)
    (hn : (hits f y H).card ≤ n) (h : Rich f y R Q p) (hin : InRange Q.totalDegree (ix Q))
    (hs : ix Q≤8 ∨ Q.totalDegree≤court.limit (ix Q)) :
    (hits f y Q).card ≤ rival H.totalDegree (ix H) n Q.totalDegree (ix Q) := by
  have he {x : ℕ} (h₁ : ix Q≤12) (h₂ : Q.totalDegree≤broad.limit (ix Q))
      (h₃ : openingPrice Q.totalDegree (ix Q)≤x)
      (h₄ : rankCost H.totalDegree (ix H) n < rankCost Q.totalDegree (ix Q) (x+1)) :
      (hits f y Q).card≤x := by
    by_contra! hbig
    have hr := rank.1 Q h.toAtom ⟨h₁,h₂⟩ (h₃.trans_lt hbig)
    exact h₄.not_ge ((rankCost_mono hbig).trans (hr.trans (rankCost_mono hn)))
  unfold rival
  refine le_min (hc Q h hin hs) ?_
  split
  · rename_i h₀
    exact (rank.2 Q h.toAtom h₀.1 h₀.2).trans hn
  split
  · rename_i h₀
    exact he h₀.1 h₀.2.1 le_rfl h₀.2.2
  split
  · rename_i h₀
    exact he h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2
  exact hc Q h hin hs

variable {D : Polynomial k} {S : Banner.Axis k}

theorem guardSweep {d : ℕ} (src : Source ρ f R E) (τ : Swell.Trace ρ f D S)
    (cp : Guard f jets R) (rank : Ranked f jets R H)
    (h : Rich f jets R H p) (hn : (hits f jets H).card ≤ n)
    (hs : ∃ F, Seed f jets (H*F) ∧ F.totalDegree ≤ A ∧ ix F ≤ U)
    (hw : Taxed W A U) (hl : Guard.limit W=true)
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
  unfold Guard.limit at hl
  have hs := of_decide_eq_true (limits_sound hl (hq.possible hF hL))
  exact Menu.refute τ g hF hh hq hQ.coprime hQ.joint ha hu hn (guard_bound cp rank hn hq' hin hs) ho

def Segment (b u p n : ℕ) :=
  ∀ {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {ρ : K →+* k} {f : Family} {R H : Form k} {D : Polynomial k} {S : Banner.Axis k},
    Source ρ f R E → Swell.Trace ρ f D S → Guard f (fieldJet E ρ f) R →
    ((hits f (fieldJet E ρ f) H).card ≤ 46000000000000000 → Released f (fieldJet E ρ f) R) →
    Ranked f (fieldJet E ρ f) R H →
    Rich f (fieldJet E ρ f) R H p → (hits f (fieldJet E ρ f) H).card ≤ n →
    H.totalDegree=b → Raw.index H=u → False

theorem Segment.join (h : Segment b u p m) (h' : Segment b u q n) (he : q≤m) :
    Segment b u p n := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp rel pick hH hn hb hu
  by_cases hm : (hits f (fieldJet E ρ f) H).card ≤ m
  · exact h src τ cp rel pick hH hm hb hu
  exact h' src τ cp rel pick ⟨hH.toAtom,hH.full,he.trans_lt (lt_of_not_ge hm)⟩ hn hb hu

theorem Segment.low (s : Opening b u p n) : Segment b u p n := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp rel pick hH hn hb hu
  rw [←hb,←hu] at s
  apply s.exclude src τ _ (rel (hn.trans s.afford.2.2.1)) pick hH hn
  intro G h hg hu
  have hc : InRange G.totalDegree (ix G) := by
    rw [hg,hu];decide +kernel
  have hx := cp G h hc (Or.inr (by rw [hg,hu];decide +kernel))
  rw [hg,hu] at hx
  exact h.large.not_ge hx

def Aux (b u p A U : ℕ) := TwinPlan b u p A U ∨ Contact.Shift.JointSeed b u p A U

theorem Segment.high {I : Offers b u p} (hs : Aux b u x A U) (hx : x≤p)
    (ht : Taxed W A U) (hi : policy I W d n A U)
    (hl : Guard.limit W=true := by decide +kernel) : Segment b u p n := by
  intro k E _ _ _ _ _ _ _ ρ f R H D S src τ cp rel rank h hn hb hu
  subst b u
  refine guardSweep src τ cp rank h hn ?_ ht hl hi
  have h₀ : Rich f (fieldJet E ρ f) R H x := ⟨h.toAtom,h.full,hx.trans_lt h.large⟩
  rcases hs with s|s
  · exact s.seed src h₀ src.fits
  exact s.seed src h₀ src.fits τ

def blank : Menu b u p := ⟨[],none⟩

def book (ls : List (ℕ × List (Menu b u p))) : Offers b u p :=
  fun e v =>
    let l := ls[v-3]?.getD (0,[])
    if e<l.1 then blank else l.2[e-l.1]?.getD blank

def lone (x : Bid) : Menu b u p := ⟨[x],none⟩
def duo (x y : Bid) : Menu b u p := ⟨[x,y],none⟩

end Pine71.Credits
end
end PartP16CreditInterval

section PartP16CreditRange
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

structure Receipt where
  degree : ℕ
  height : ℕ
  valid : Segment degree height (openingPrice degree height) (purse degree height)

def invoices (ls : List (ℕ × List Receipt)) (b u : ℕ) :=
  let L := ls[u-5]?.getD (0,[])
  L.2[b-L.1]?

def inventory (ls : List (ℕ × List Receipt)) :=
  limits court fun b u => if u<5 then true else
    match invoices ls b u with
    | none => false
    | some h => decide (h.degree=b ∧ h.height=u)

def Paid := ∀ b u,possible court b u → 5≤u →
  Segment b u (openingPrice b u) (purse b u)

theorem receipts {ls : List (ℕ × List Receipt)} (h : inventory ls) : Paid := by
  intro b u hp hu
  have he := limits_sound h hp
  rw [if_neg (by omega : ¬u<5)] at he
  split at he
  · contradiction
  rename_i a ha
  obtain ⟨hb,ht⟩ := of_decide_eq_true he
  rw [←hb,←ht]
  exact @Receipt.valid a

theorem inCourt (h : possible court b u) : InRange b u := by
  have chk : limits court (fun b u => decide (InRange b u)) = true := by decide +kernel
  exact of_decide_eq_true (limits_sound chk h)

variable {D : Polynomial k} {S : Banner.Axis k}

theorem Paid.close (done : Paid) (src : Source ρ f R E)
    (τ : Swell.Trace ρ f D S) (cp : Capped f jets R) (rel : Released f jets R)
    (pick : Ranked f jets R H) (h : Rich f jets R H (openingPrice H.totalDegree (ix H)))
    (hp : possible court H.totalDegree (ix H)) (hu : 5 ≤ ix H) : False := by
  have hn := cp H h (inCourt hp)
  rw [ceiling,if_pos hp.2.2.2] at hn
  exact done _ _ hp hu src τ (fun Q {_} h hi _ => cp Q h hi) (fun _ => rel) pick h hn rfl rfl

end Pine71.Credits
end
end PartP16CreditRange
