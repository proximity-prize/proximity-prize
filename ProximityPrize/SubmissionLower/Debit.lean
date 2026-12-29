import ProximityPrize.SubmissionLower.SwellTwin
import ProximityPrize.SubmissionLower.Arc181
import ProximityPrize.SubmissionLower.TaxBoard
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
theorem ahead_extend {b u n z w : ℕ} (h : Ahead b u n z) (hz : z≤w) : Ahead b u n w := by
  unfold Ahead at h ⊢
  rw [mul_assoc (z+1)] at h
  rw [mul_assoc (w+1),show w+1 = z+1+(w-z) by omega,add_mul (z+1),add_mul (z+1)]
  have hb : fee b u b u ≤ 720*n := by
    by_contra! neg
    have := Nat.mul_le_mul_left (z+1) neg.le
    omega
  have := Nat.mul_le_mul_left (w-z) hb
  omega

structure LastTax where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  done : limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true

def lastCheck (W : Trial) (A U : ℕ) (L : LastTax) (extra b u : ℕ) :=
  let V := L.plan
  decide (graphI b u (W.price u) true ∨
    (V.r ≤ W.r+b ∧ V.t ≤ W.t+u ∧ W.z ≤ V.z ∧ Ahead b u (W.price u) V.z ∧
     0<L.degree ∧ 0<L.width ∧ A≤L.degree+b ∧ U≤L.width+u ∧
     graphI b u (V.price u + extra) true))

structure Third where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  lastTax : LastTax
  extra : ℕ
  done : limits plan (lastCheck plan degree width lastTax extra) = true

def Third.charge (C : Third) (u : ℕ) :=
  max (C.plan.price u) (C.lastTax.plan.price u + C.extra)

def thirdOK (W : Trial) (C : Third) (A U : ℕ) (b u n floor e v : ℕ) :=
  let V := C.plan
  let burden := n+256+C.charge (U-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (priority b u < priority e v ∧ primary.price v ≤ W.price v) ∨
    (e=b ∧ v=u ∧ n≤W.price v) ∨
    (v≤4 ∧ e≤40 ∧ due v ≤ W.price v) ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤40 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       ((v=6 ∧ 2≤e ∧ e≤21 ∨ v=5 ∧ 15≤e ∧ e≤19) ∧ income e v≤m))))

def paidOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Third)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+256+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (Below e v (256+e) (111+v) (W.price v))) &&
        (listed xs e v (W.price v) || thirdOK W (next e v) A U b u n floor e v))

def Compact (b u floor A U : ℕ) :=
  (0<A ∧ 0<U ∧ Contact.TwinPlan b u floor A U)

structure CompactBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Third),
    (Compact b u floor A U ∨ (0<A ∧ 0<U ∧ Contact.JointSeed b u floor A U)) ∧ Rated W A U ∧
      paidOK W A U next b u n floor xs=true

open Koala73.Geometry Koala73.Loom Koala73.Pivot7101 ProximityPrize.Benchmark Koala73.Protocol Aster71.Contact in
def SeedSupply (b u floor A U : ℕ) : Prop :=
  ∀ {k : Type} [Field k] [CharP k 2130706433]
    {E : Type} [Field E] [CharP E 2130706433] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E]
    {fam : Family} {ρ : K →+* k} {H R : Form k} {D : Polynomial k} {S : Banner.Axis k},
    H.totalDegree = b → Raw.index H = u →
    Contact.Source ρ fam R E → Contact.Fits fam 132078 → Swell.Trace ρ fam D S →
    Rich fam (fieldJet E ρ fam) R H floor →
    ∃ F : Form k, Seed fam (fieldJet E ρ fam) (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U

structure SuppliedBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Third),
    (0<A ∧ 0<U ∧ SeedSupply b u floor A U) ∧ Rated W A U ∧
      paidOK W A U next b u n floor xs=true

inductive Climb (b u : ℕ) : ℕ → Prop where
  | base : Climb b u (primary.price u)
  | step {n floor : ℕ} : Climb b u floor → CompactBill b u n floor → Climb b u n
  | stepSeed {n floor : ℕ} : Climb b u floor → SuppliedBill b u n floor → Climb b u n

def Voucher.mono {b u f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) (v : Voucher b u f₁) : Voucher b u f₂ :=
  ⟨v.degree, v.weight, v.amount, by
    rcases v.proof with h|h
    · left
      refine ⟨by have h1 := h.1; unfold Below at h1 ⊢; omega, h.2.1, fun L hh h1 h2 h3 => ?_⟩
      obtain ⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,hA,hB,hC,hD⟩ := (h.2.2 L hh h1 h2 h3).exists_data
      exact ⟨a,w,l,m,e,δ,i,j,x,y,o,o',by unfold Swell.Allows at hx ⊢; omega,hy,hA,hB,hC,hD⟩
    · right
      refine ⟨by have h1 := h.left; unfold Below at h1 ⊢; omega, h.right, fun L h1 h2 => ?_⟩
      obtain ⟨a,w,m,e,δ,hm,hg,s1,s2⟩ := h.supply L h1 h2
      exact ⟨a,w,m,e,δ,hm,hg,by unfold Below at s1 ⊢; omega,s2⟩⟩

end Aster71.Tests
end
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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


variable {W : Trial} {A U floor : ℕ}

theorem compactSecondAux (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hA : 0<A) (hU : 0<U)
    (hs : ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Rated W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+256+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (256+e) (111+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨F,hF,hbF,huF⟩ := hs
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 256) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_rate q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

theorem compactSecond (src : Source ρ fam R E) (fit : Fits fam 132078)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Compact H.totalDegree (Raw.index H) floor A U) (hw : Rated W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+256+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (256+e) (111+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  exact compactSecondAux src fit h hn hs.1 hs.2.1 (hs.2.2.seed src h fit) hw h₁ h₂ h₃ h₄ hb

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advanceCompactFromSeed {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (xs : List (Voucher H.totalDegree (Raw.index H) floor)) (next : ℕ → ℕ → Third)
    (hseed : 0<A ∧ 0<U ∧ ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U)
    (hw : Rated W A U) (ok : paidOK W A U next H.totalDegree (Raw.index H) n floor xs=true) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  rw [paidOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := compactSecondAux src fit h hn hseed.1 hseed.2.1 hseed.2.2 hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold thirdOK at ht
  rcases of_decide_eq_true ht with he|⟨hp,hh⟩|⟨hdg,hi,hh⟩|⟨hl,hdeg,hh⟩|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  · exact h'.large.not_ge ((pick.1 G h'.toAtom ⟨hu,hb⟩ hp).trans hh)
  · exact h'.large.not_ge ((pick.2 G h'.toAtom hdg hi).trans (hn.trans hh))
  · exact h'.large.not_ge ((early h' hl hdeg).trans hh)
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  have hm : (hits fam jets G).card ≤ target-(n+256+C.charge (U-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hcase,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hcase).trans hc
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+256+C.charge (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+256+C.charge (U-Raw.index G)<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' (lt_of_le_of_lt (Nat.add_le_add_left (le_max_left ..) _) hc)
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  have test := limits_sound C.done (hq.possible hr hq')
  unfold lastCheck at test
  rcases of_decide_eq_true test with hstop|⟨r₁,t₁,hz,hoff,pa',pv',ca',cv',bound⟩
  · exact hq.reject q hr (graph_sound hstop)
  let L := C.lastTax
  let T := L.plan
  have hcard := hq.graph q hr (graph_sound bound) (fun _ => rfl)
  have hprior : Reserve fam jets R₀ (H*G*Q) T := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul,map_mul]
    have oh := (ahead_extend hf₁ hz).sound
    have og := (ahead_extend hf₂ hz).sound
    have hrel := hQ.coprime
    rw [map_mul] at hrel
    exact (((hrH.prior q.toSetup oh).two (hrG.prior q.toSetup og) hg.coprime).two
      (hq.prior q.toSetup hoff.sound) hrel).narrow le_rfl le_rfl
      (r₁.trans (Nat.add_le_add_right hd₁ _)) (t₁.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have htR := index_factor hr.ne hQ.joint
  have hne := mul_ne_zero h.prime.ne_zero h'.prime.ne_zero
  rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero] at htR
  have hu'' : Raw.index R₀ ≤ U-Raw.index G-Raw.index Q + Raw.index (H*G*Q) := by
    rw [index_mul hne hq.prime.ne_zero,index_mul h.prime.ne_zero h'.prime.ne_zero]
    omega
  have hch : (hits fam jets (H*G*Q)).card+256+T.price (U-Raw.index G-Raw.index Q)<target := by
    have hle : (hits fam jets (H*G*Q)).card ≤ (hits fam jets (H*G)).card + (hits fam jets Q).card := by
      rw [hits,locus_mul]; exact card_union_le ..
    have hcost : T.price (U-Raw.index G-Raw.index Q)+T.price (Raw.index Q) ≤ C.charge (U-Raw.index G) := by
      rw [←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_trans (Nat.le_add_right _ C.extra) (le_max_right ..)
    have hcost' : T.price (U-Raw.index G-Raw.index Q)+ (T.price (Raw.index Q)+C.extra) ≤ C.charge (U-Raw.index G) := by
      rw [←add_assoc,←Trial.price_add,Nat.sub_add_cancel (by omega : Raw.index Q ≤ U-Raw.index G)]
      exact le_max_right ..
    change _ ≤ T.price (Raw.index Q)+C.extra at hcard
    omega
  obtain ⟨B,hB⟩ := hr.retry_cap (W:=T) q.toSetup hQ.joint hu'' hch
  change 0<L.degree at pa'
  change 0<L.width at pv'
  change C.degree ≤ L.degree+Q.totalDegree at ca'
  change C.width ≤ L.width+Raw.index Q at cv'
  obtain ⟨hx,hx'⟩ := hB.focus_tax q hr L.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),totalDegree_mul_of_isDomain hne hq.prime.ne_zero,
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),index_mul hne hq.prime.ne_zero,
         index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hprior
  exact hx.reject q hr (graph_sound (of_decide_eq_true (limits_sound L.done (hx.possible hr hx'))))

theorem advanceCompact {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : CompactBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  have hseed : 0<A ∧ 0<U ∧ ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
    rcases hs with hs|hs
    · exact ⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩
    exact ⟨hs.1,hs.2.1,hs.2.2.seed src h fit τ⟩
  exact advanceCompactFromSeed src fit τ h pick early six xs next hseed hw ok

theorem advanceSupplied {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : SuppliedBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  exact advanceCompactFromSeed src fit τ h pick early six xs next
    ⟨hs.1,hs.2.1,hs.2.2 rfl rfl src fit τ h⟩ hw ok

theorem climbRich (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H (primary.price (Raw.index H))) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 40 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : Climb H.totalDegree (Raw.index H) n) :
    Rich fam jets R H n := by
  induction bill with
  | base => exact h
  | step _ ticket ih => exact advanceCompact src fit τ ih pick early six ticket
  | stepSeed _ ticket ih => exact advanceSupplied src fit τ ih pick early six ticket

end Aster71.Contact
end
