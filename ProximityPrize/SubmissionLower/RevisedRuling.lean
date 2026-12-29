import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.Sky047
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- IrisRulingScreen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen72
def Agreement (g : Decoders) (s : K) (t : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (U V : Polynomial K) (F : Decoders) (a : ℕ),
    Chord r g t U V F a s ∧ (∀ z ∈ t, 178324 ≤ (marks r (g z)).card) ∧
    (a+1004 ≤ U.natDegree ∧ 1004 ≤ U.natDegree+a) ∧ h ≤ U.natDegree+a ∧ U.natDegree ≤ a+h
def embed : Polynomial K →+* Ω :=
  (algebraMap BaseField Ω).comp ((algebraMap (Polynomial K1_14.L) BaseField).comp
    (Polynomial.mapRingHom (algebraMap K K1_14.L)))
theorem embed_injective : Function.Injective embed :=
  (algebraMap BaseField Ω).injective.comp ((IsFractionRing.injective _ _).comp
    (Polynomial.map_injective _ (algebraMap K K1_14.L).injective))
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
abbrev embedK : K →+* Ω := embed.comp Polynomial.C
def offset (i : I) : Ω := embedK (P1.node i) - embed Polynomial.X
theorem offset_inj : Function.Injective offset :=
  fun _ _ he ↦ P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem offset_ne (i : I) : offset i ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ Polynomial.X_ne_C _ (embed_injective h.symm))
def Reads (x : K → σ → Ω) (g : Decoders) (u : Finset K)
    (B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) (d : ℕ) :=
  ∀ z ∈ u, ∀ l ≤ d, eval (x z) (G l) = eval (x z) B ^ l * embed (Polynomial.hasseDeriv l (g z))
theorem Reads.test (q : Reads x g u B G d) (hz : z ∈ u) (hd : (g z).natDegree ≤ d) (i : I) :
    eval (x z) (tests d offset (embedK ∘ r) B G i) =
      eval (x z) B ^ d * embedK (Polynomial.eval (P1.node i) (g z) - r i) := by
  have hh := congrArg embed (read_taylor (g z) (P1.node i) d hd)
  simp only [map_sum,map_mul,map_pow,map_sub] at hh
  rw [tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
  congr 1
  · change _ = _ * embed _
    rw [hh,Finset.mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hj := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [map_mul,eval_C,map_mul,map_pow,q z hz l hj,←mul_assoc _ _ (embed _)]
    let b := eval (x z) B
    have ht : b^(d-l)*b^l = b^d := by rw [←pow_add,Nat.sub_add_cancel hj]
    rw [ht]
    unfold offset embedK
    simp only [RingHom.comp_apply]
    ring
  · rw [mul_comm]
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ}
theorem Reads.screen (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136556, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 263132 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136556 := by omega
  obtain ⟨y,hy⟩ := except_one71 H.toPacket hcap
  let c := u.filter fun z => z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have h : Koala73.Quoin72.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (mem_filter.mp hz).2,
      fun z hz z' hz' hne => pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v 10 (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  let D := W.trim hu
  have ht : 263121*(↑(1 : ℕ) : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) (hv y) (hL y) (by
      intro z hz hu'
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,hne⟩)
      rw [map_sub,eval_X,eval_C,hzy,sub_self])
    change W.total - ((↑(10 : ℕ) : ℚ)+1) ≤ D.total at hq
    norm_num at hq ⊢
    linarith only [hw,hq]
  have ha (z : K) (hz : z ∈ c) : 20000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    norm_num at he ht
    linarith only [he,ht]
  refine D.contradiction_quoin72 h (by decide) (by decide) (by decide) ht ha
    offset (embedK ∘ r) offset_inj (fun i _ => offset_ne i)
    (fun z hz => hb _ (hu hz)) (fun q hq z hz => hon _ hq _ (hu hz)) ?_ hB hG
  intro z hz i _
  rw [hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
    map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingTariff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen72
variable {g : Decoders} {t u : Finset K} {h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B U : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ} {μ : K → ℚ} {b : ℚ}
def Allowance (u : Finset K) (x : K → σ → Ω) (v : σ → ℕ) (P : Ideal (MvPolynomial σ Ω))
    (μ : K → ℚ) (b : ℚ) : Prop :=
  ∀ {f : MvPolynomial σ Ω} {n : ℕ}, f ∉ P → WeightCap v n f →
    ∀ t : K → ℕ, (∀ z ∈ u, t z ≤ 262144) → (∀ z ∈ u, f ∈ thick (x z) (t z)) →
      4 * (∑ z ∈ u, μ z*t z) ≤ (n : ℚ)*b
theorem Reads.tariff (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136556, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65783*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 263132/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65783*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screen hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (263132:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 263132 = ∑ z ∈ u, 263132/M*μ z
  rw [← Finset.mul_sum]
  exact (div_mul_cancel₀ _ hM.ne').symm
abbrev Sensors := Option Slots71
def ticket : Sensors → ℕ
  | none => 4
  | some i => width71 10 2 i
def inputs (U B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) : Sensors → MvPolynomial σ Ω
  | none => U
  | some none => B
  | some (some i) => G i.val
theorem input_slot {l : ℕ} (hl : l ≤ 136556) :
    inputs U B G (some (slot71 l)) = G l := by
  simp only [slot71,inputs,min_eq_left hl]
theorem Reads.recover (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65783*b := by
  refine Reads.tariff (B := MvPolynomial.X (some none)) (G := fun l => MvPolynomial.X (some (slot71 l)))
    hg hd hs ?_ ?_ (WeightCap.var (w := ticket) (some none))
    (fun l _ => (WeightCap.var (w := ticket) _).mono (price_slot71 10 2 l)) ?_
    none (by decide) ?_ hm hn ha
  · intro z hz l hl
    simp only [eval_X,input_slot hl]
    exact hc z hz _ hl
  · intro z hz
    rw [eval_X]
    exact hb z hz
  · intro f hf z hz
    rw [← mapped_eval (F := inputs U B G) (x := x z) (fun _ => rfl),←aeval_eq_eval]
    exact hon z hz _ hf
  · intro z he
    rw [Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
    exact hv _ he
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingLadder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {n h : ℕ} {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω} {t u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)} {s : K} {g : Decoders}
def Fits (D : Submodule Ω A) (U B : A) (G : ℕ → A) : Prop :=
  ∀ {f : MvPolynomial Sensors Ω} {k : ℕ}, WeightCap ticket k f →
    (aeval (R:=Ω) (inputs U B G) f)^4 ∈ D^k
structure Ladder (P : Ideal A) (D : Submodule Ω A) (B : A) (G : ℕ → A) : Prop where
  good : Good D
  moves : ∀ J : Ideal A, J.IsPrime → P ≤ J → 0 < dim J →
    ∃ U : A, (∀ y : Ω, U - C y ∉ J) ∧ Fits D U B G
theorem thick_four {f : A} {y : σ → Ω} (h : f ∈ thick y n) : f^4 ∈ thick y (4*n) := by
  rw [thick_eq_pow,mul_comm,pow_mul,←thick_eq_pow]
  exact Ideal.pow_mem_pow h _
theorem Ladder.mass_bound (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65783^n * mixed J (List.replicate n D) := by
  induction n generalizing J u with
  | zero =>
    rw [pow_zero,one_mul,List.replicate_zero]
    exact mass_zero hp hdim hi
  | succ n ih =>
    obtain ⟨U,hv,hfit⟩ := q.moves J hp hle (by omega)
    let m z := (probe (x z)).mass (n+1) J
    let v := u.filter (fun z => x z ∈ zeroLocus Ω J)
    have hu : v ⊆ u := filter_subset _ _
    have hon : ∀ z ∈ v, x z ∈ zeroLocus Ω J := fun _ hz => (mem_filter.mp hz).2
    have he : mass x u (n+1) J = ∑ z ∈ v, m z := by
      symm
      refine Finset.sum_subset hu ?_
      intro z hz hn
      exact probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    have hm : ∀ z ∈ v, 0 ≤ m z := fun _ _ => JetTest.nonneg _ hdim.le
    have hl : ProperList (List.replicate n D) := ProperList.replicate q.good n
    have hpos : 0 ≤ 65783^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136556 := fun z hz => hc z (hu hz)
    rw [he,List.replicate_succ,pow_succ',mul_assoc]
    refine hc'.recover hg hd (hu.trans hs) (fun z hz => hb z (hu hz)) hon hv hm hpos ?_
    intro f k hf hf' τ _ hτ
    let a := aeval (R:=Ω) (inputs U B G) f
    have ha : a ∉ J := hf
    have ha' : a^4 ∉ J := fun h => ha (hp.mem_of_pow_mem 4 h)
    have hτ' : ∀ z ∈ v, a^4 ∈ thick (x z) (4*τ z) :=
      fun z hz => thick_four (mapped_thick (F:=inputs U B G) (fun _ => rfl) (hτ z hz))
    have H := mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
      (fun J' hp' hj' hd' => ih (u:=v) (J:=J') (hu.trans hs) hc'
        (fun z hz => hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
      (by positivity) (fun z => 4*τ z) hτ'
    refine le_trans (le_of_eq ?_) H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [m];push_cast;ring
theorem Ladder.total (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65783^n * mixed J (List.replicate n D) := by
  refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n J := Finset.sum_le_sum (fun z hz => probe_lower hp hdim (hon z hz))
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open scoped Classical
variable {σ ι α : Type}
local notation "A" => MvPolynomial σ Ω
variable {P : Ideal (MvPolynomial σ Ω)} {B U f q : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {c : Ω} {d w i j k : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
def spanCost : Sensors → ℕ
  | none => 2
  | some none => 1
  | some (some i) => 5+i.val
theorem ticket_eq (i : Sensors) : ticket i = 2*spanCost i := by
  rcases i with _|(_|i)
  · rfl
  · rfl
  · simp only [ticket,Koala73.Slices.Orbit.QuoinScreen72.width71,spanCost];omega
variable [Fintype σ]
theorem fits_box (hw : w ≤ d) (hU : U ∈ tile E d w a 2)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136556, G l ∈ tile E d w a (5+l)) :
    Fits (tile E d w a 2) U B G := by
  have hh : ∀ i, inputs U B G i ∈ tile E d w a (spanCost i) := by
    rintro (_|(_|i))
    · exact hU
    · exact hB
    · exact hG i.val (Nat.le_of_lt_succ i.isLt)
  intro f k hf
  have hs := tile_subst ticket_eq hh (hf.pow 2)
  rw [map_pow] at hs
  have ht := tile_mul hs hs
  rw [← pow_add] at ht
  rw [tile,box_power_eq E (Nat.mul_le_mul_left 2 hw)]
  simp only [tile,add_mul] at ht
  simpa only [←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end Iris71.Geo.Ruling.Tuned
end
end
