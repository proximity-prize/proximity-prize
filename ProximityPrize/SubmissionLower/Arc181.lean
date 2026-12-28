import ProximityPrize.SubmissionLower.Arc033
import ProximityPrize.SubmissionLower.Dues
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false
set_option Elab.async false

section AgMerge_Slateord9_14
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
variable {A U : ℕ}
theorem Seed.search_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu₀ : index R ≤ U+index D)
    (hl : 229 + W.price U < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  have hi := hu₀
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ U by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

theorem Seed.retry_cap (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hu : index R ≤ U+index D)
    (hl : (hits f y D).card + 229 + W.price U < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search_cap g hd hu
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Excess.focus_trim (h : Excess f y R D H W) (g : Concrete k f y) (hr : Seed f y R) (hw : Trimmed W A U)
    (hA : R.totalDegree ≤ limitA W A+D.totalDegree)
    (hU : index R ≤ limitU W U+index D)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have h₁ := (degree_factor hr.ne h.joint).trans hA
  have h₂ := (index_factor hr.ne h.joint).trans hU
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at h₁
  rw [index_mul hn h.prime.ne_zero] at h₂
  obtain ⟨hf,ha,_⟩ := hw.globalCheck.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by change H.totalDegree+W.r≤229;omega) (by change index H+W.t≤98;omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have hl : H.totalDegree ≤ W.limit (index H) := by
    by_contra! hl
    have hp : 0<W.price (index H) := hw.globalCheck.positive h.positive
    exact h.large.not_ge (hf.afford g hd.prior
      (fun _ hx => (site_mem.mp hx).1.2) ha (h.toAtom.box hr) (by decide) hp
      (hw.charge _ _ hf.low h.incidence.index_le (by omega) (by omega) hl)).le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

theorem Excess.return_to {k' : K →+* k} (h : Excess f (Contact.fieldJet E k' f) S D H W)
    (hr : Seed f (Contact.fieldJet E k' f) R) (hd : D ∣ R)
    (g : Setup f (Contact.fieldJet E k' f))
    (h' : Rich f (Contact.fieldJet E k' f) S H n)
    (hb : Below H.totalDegree (index H) (229+H.totalDegree) (98+index H) n)
    [CharP k 2130706433] : Excess f (Contact.fieldJet E k' f) R D H W := by
  have ha := Contact.return_factor hr g h' hb
  refine ⟨⟨h.prime,ha,h.positive⟩,?_,h.large⟩
  have hn : ¬ H ∣ D := by
    intro hh
    obtain ⟨x,hx⟩ := h.incidence.nonempty
    have ht := site_mem.mp hx
    apply ht.1.2
    obtain ⟨T,rfl⟩ := hh
    rw [map_mul,map_mul,ht.2,zero_mul]
  obtain ⟨F,rfl⟩ := hd
  exact mul_dvd_mul_left D ((h.prime.dvd_or_dvd ha).resolve_left hn)

end Aster71.Raw
end
end AgMerge_Slateord9_14

section AgMerge_Arc115
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def goodLast (V : Trial) := V.Checked ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
structure Voucher (b u floor : ℕ) where
  degree : ℕ
  weight : ℕ
  amount : ℕ
  proof : Swell.JointPlan b u floor degree weight amount ∨
    Contact.JointCertificate 132040 b u floor degree weight amount

def listed {b u floor : ℕ} (xs : List (Voucher b u floor)) (e v p : ℕ) :=
  xs.any fun x => decide (x.degree=e ∧ x.weight=v ∧ x.amount≤p)

def secondI (W V : Trial) (b u n floor e v : ℕ) :=
  let burden := n+229+V.price (98-u-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤27 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       (v=6 ∧ 2≤e ∧ e≤5 ∧ income e v≤m))))

def passesI (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Trial)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+229+W.price (if U=0 then 98-u else U) < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (A=0 ∨ Below e v (229+e) (98+v) (W.price v))) &&
        (listed xs e v (W.price v) || secondI W (next e v) b u n floor e v))

def Support (b u floor A U : ℕ) :=
  (A=0 ∧ U=0) ∨ (0<A ∧ 0<U ∧ ∃ s, s≤floor ∧ Contact.TwinPlan b u s A U)

structure Bill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Trial),
    Support b u floor A U ∧ Trimmed W A U ∧ (∀ e v, goodLast (next e v)) ∧
      passesI W A U next b u n floor xs=true

end Aster71.Tests
end
end

noncomputable section
namespace Aster71.Swell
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}


theorem voucher_reject (τ : Trace ρ fam D S) (src : Source ρ fam R E)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    {xs : List (Voucher H.totalDegree (Raw.index H) n)}
    (he : listed xs G.totalDegree (Raw.index G) p=true) : False := by
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp he
  obtain ⟨b,u,m,hp⟩ := x
  change decide (b=G.totalDegree ∧ u=Raw.index G ∧ m≤p)=true at hx
  obtain ⟨rfl,rfl,hm⟩ := of_decide_eq_true hx
  have hg : Rich fam jets R G m := ⟨g.toAtom,g.full,hm.trans_lt g.large⟩
  rcases hp with hp|hp
  · let d := 131071+D.natDegree
    have hd : d≤132040 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
    by_cases ht : (H.totalDegree+Raw.index H)*178353≤altitude d H
    · exact hp.1.sound.not_ge (tall_cost h src ht hd τ.fits).le
    by_cases ht' : (G.totalDegree+Raw.index G)*178353≤altitude d G
    · exact hp.2.1.sound.not_ge (tall_cost hg src ht' hd τ.fits).le
    obtain ⟨q⟩ := src.table
    apply τ.joint h hg hc q
    apply hp.2.2 _ _ τ.short
    · rw [mul_add]
      exact Nat.add_le_add (altitude_degree _ h.prime.ne_zero)
        (altitude_degree _ g.prime.ne_zero)
    · have hlt := Nat.add_lt_add (lt_of_not_ge ht) (lt_of_not_ge ht')
      rw [←Nat.add_mul] at hlt
      rw [show H.totalDegree + G.totalDegree + (Raw.index H + Raw.index G) =
          H.totalDegree + Raw.index H + (G.totalDegree + Raw.index G) by omega]
      exact hlt
  have hf : Contact.Fits fam 132040 :=
    fun z hz => (τ.fits z hz).trans ((Nat.add_le_add_left τ.short 131071).trans (by decide))
  exact joint_reject src h hg hc hp le_rfl hf

end Aster71.Swell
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

theorem getSecond (src : Source ρ fam R E) (fit : Fits fam 132040)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Support H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+229+W.price (if U=0 then 98-Raw.index H else U)<target)
    (hb : ∀ e v, possible W e v → A=0 ∨ Below e v (229+e) (98+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) := by
  obtain ⟨q⟩ := src.table
  rcases hs with ⟨rfl,rfl⟩|⟨hA,hU,s,hs,plan⟩
  · rw [ite_eq_left rfl] at h₄
    obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 229) _) h₄)
    exact ⟨G,hG,hG.focus q src.seed hw.checked (h.reserve q.toSetup h₁ h₂ h₃.sound)⟩
  rw [ite_eq_right (Nat.ne_of_gt hU)] at h₄
  have hr : Rich fam jets R H s := ⟨h.toAtom,h.full,hs.trans_lt h.large⟩
  obtain ⟨F,hF,hbF,huF⟩ := plan.seed src hr fit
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
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 229) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk)).resolve_left (Nat.ne_of_gt hA)
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk⟩

end Aster71.Contact
end
end AgMerge_Arc115

set_option autoImplicit false

section Arc181
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests




theorem Seed.start_max (hr : Seed f y R) (g : Concrete k f y)
    (hit : ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H))) :
    ∃ H,Rich f y R H (primary.price (index H)) ∧ possible broad H.totalDegree (index H) ∧
      index H ≤ 12 ∧ ShortPick f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => priority G.totalDegree (index G)
  let s := (range 16380).filter fun n => ∃ H,Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H)) ∧ grade H = n
  have inside {G} (h : Excess f y R 1 G primary) (hl : (index G ≤ 12 ∧ G.totalDegree ≤ broad.limit (index G))) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
    have := h.toAtom.degree hr
    unfold grade priority
    omega
  obtain ⟨J,hJ,hj⟩ := hit
  have hs : s.Nonempty := ⟨_,inside hJ hj⟩
  obtain ⟨A,hA,hp,ha⟩ := (mem_filter.mp (max'_mem s hs)).2
  let counts := (range (f.labels.card+1)).filter fun c =>
    ∃ G, Atom R G ∧ G.totalDegree = A.totalDegree ∧ index G = index A ∧ (hits f y G).card = c
  have belongs {G} (hG : Atom R G) (hd : G.totalDegree = A.totalDegree)
      (hu : index G = index A) : (hits f y G).card ∈ counts := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),G,hG,hd,hu,rfl⟩
    exact card_le_card (filter_subset _ _)
  have hnonempty : counts.Nonempty := ⟨_,belongs hA.toAtom rfl rfl⟩
  obtain ⟨H,hH₀,hb,hu,hm⟩ := (mem_filter.mp (max'_mem counts hnonempty)).2
  have hi : index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H) := by rwa [hu,hb]
  have hH : Excess f y R 1 H primary := by
    refine ⟨hH₀,by simpa using hH₀.divides,?_⟩
    rw [sites_one,hu,hm]
    have hh := hA.large
    rw [sites_one] at hh
    exact hh.trans_le (le_max' counts _ (belongs hA.toAtom rfl rfl))
  have hh : ShortPick f y R H := by
    constructor
    · intro G hG hgg hlt
      by_contra! h
      have hg : Excess f y R 1 G primary := ⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩
      rw [hb,hu] at hlt
      exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans ha.ge)
    · intro G hG hd hw
      rw [hm]
      exact le_max' counts _ (belongs hG (hd.trans hb) (hw.trans hu))
  obtain ⟨h₁,_⟩ := (show Excess f y R 1 H focusOnly from ⟨hH.toAtom,hH.joint,hH.large⟩).focus g hr
    PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible (W:=broad) hr hi.2,hi.1,hh⟩
end Aster71.Raw
end
end
end Arc181

section BillAdvance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advance {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132040)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 30 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G=6 →
      2 ≤ G.totalDegree → G.totalDegree ≤ 5 →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : Bill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,hv,ok⟩ := bill.ready
  rw [passesI,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk⟩ := getSecond src fit h hn hs hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold secondI at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let V := next G.totalDegree (Raw.index G)
  have hm : (hits fam jets G).card ≤ target-(n+229+V.price (98-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hu' hl hh).trans hc
  have hp := hG.reserve q.toSetup h h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+229+V.price (98-Raw.index H-Raw.index G))-1)+229+
        V.price (98-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed
    (graph_sound (of_decide_eq_true (limits_sound (hv _ _).2 (hq.possible src.seed hq'))))

end Aster71.Contact
end
end BillAdvance
