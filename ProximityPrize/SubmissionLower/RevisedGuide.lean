import ProximityPrize.SubmissionLower.North052
import ProximityPrize.SubmissionLower.RevisedNorth055
set_option Elab.async false
set_option linter.all false

section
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
    Chord r g t U V F a s ∧ (∀ z ∈ t, 178315 ≤ (marks r (g z)).card) ∧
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
theorem Reads.screen (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136576, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 263352 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136576 := by omega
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
  have ht : 263340*(↑(1 : ℕ) : ℚ) ≤ D.total := by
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
theorem Reads.tariff (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136576, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65838*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 263352/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65838*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screen hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (263352:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 263352 = ∑ z ∈ u, 263352/M*μ z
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
theorem input_slot {l : ℕ} (hl : l ≤ 136576) :
    inputs U B G (some (slot71 l)) = G l := by
  simp only [slot71,inputs,min_eq_left hl]
theorem Reads.recover (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65838*b := by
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
    (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65838^n * mixed J (List.replicate n D) := by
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
    have hpos : 0 ≤ 65838^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136576 := fun z hz => hc z (hu hz)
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
    (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65838^n * mixed J (List.replicate n D) := by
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
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136576, G l ∈ tile E d w a (5+l)) :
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
end

section
set_option autoImplicit false
/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
def Coverage (P : Ideal A) (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i : σ, MvPolynomial.X i ∈ tile E d w a 2 ∨ ∃ c : Ω, MvPolynomial.X i - C c ∈ P
theorem Coverage.ladder (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136576, G l ∈ tile E d w a (5+l)) :
    Ladder P (tile E d w a 2) B G := by
  refine ⟨box_good ..,?_⟩
  intro J hp hj hd
  by_contra! h'
  have h : ∀ i : σ, ∃ c : Ω, MvPolynomial.X i - C c ∈ J := by
    intro i
    rcases q i with h|⟨c,hc⟩
    · by_contra! hn
      exact h' _ hn (fits_box hw h hB hG)
    · exact ⟨c,hj hc⟩
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem Coverage.price (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136576, G l ∈ tile E d w a (5+l))
    (hg : Agreement g s t h) (hd : h ≤ 5505) (hs : u ⊆ t)
    (hc : Reads x g u B G 136576) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65838^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates (hw : 1 ≤ w) (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, MvPolynomial.X (seedSlot E i) - C c ∈ P) :
    Coverage P E d w a := by
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|i
  · left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inl.injEq,reduceCtorEq,ite_false]
    fin_cases i <;> norm_num <;> omega
  · rcases ha i with h|h
    case inr => exact Or.inr h
    left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inr.injEq,reduceCtorEq,ite_false]
    refine ⟨by omega,by omega,?_⟩
    intro j
    split_ifs with h'
    · subst j;omega
    · omega
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
namespace Motor
variable {M : Motor} {i : ℕ} {y : Polynomial L}
theorem succ_ne72 (h : i+1 ≤ 136576) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct72 {x : Fin 5 → BaseField} (hx : x 0 = ι y) (hM : M.Regular)
    (he : M.Exact x) (hb : eval x M.B ≠ 0) (hi : i ≤ 136576) :
    eval x (M.num i) = eval x M.B ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x M.loss = dX (eval x M.B) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,←show M.turn M.B = _ from hM,he]
  induction i with
  | zero => rw [num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,hasse_step]
    apply mul_left_cancel₀ (succ_ne72 hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne72 hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Motor
end Iris71.Geo.Ruling
end
end

/- IrisRulingImplicit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable {g : Decoders} {s z : K} {Γ : Finset K} {H : Raw}
theorem Motor.sample72 (M : Motor) (hm : M.Regular)
    (he : M.Exact (physicalPoint g s z))
    (hb : eval (point g s z) (includeRaw M.B) ≠ 0) {i : ℕ} (hi : i ≤ 136576) :
    eval (point g s z) (includeRaw (M.num i)) = eval (point g s z) (includeRaw M.B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  rw [←aeval_eq_eval,raw_eval] at hb
  rw [←aeval_eq_eval,raw_eval,raw_eval]
  have hn : eval (physicalPoint g s z) M.B ≠ 0 := fun h => hb (by rw [h,map_zero])
  rw [M.correct72 (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem implicit_reads72 (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0) :
    Tuned.Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
      (fun i => includeRaw ((implicitMotor H).num i)) 136576 := by
  intro z hm i hi
  refine Motor.sample72 _ (implicit_regular _) ?_ (hb z hm) hi
  apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
  have he := hz z hm
  rw [raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  exact he
end Iris71.Geo.Ruling
end
end

/- IrisRulingJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
theorem jets_inj (hg : Agreement g s t h) (hs : Γ ⊆ t) : Set.InjOn (jets g s) ↑Γ := by
  obtain ⟨r,B,V,F,a,q,_⟩ := hg
  intro x hx y hy he
  apply q.inj (hs hx) (hs hy)
  exact embed_injective (congrFun he 0)
theorem jet_price (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136576)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65838^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
  obtain ⟨A,hA,ha⟩ := pull_jet q.tile_B
  choose G hG hg' using fun i => pull_jet (q.tile_G i)
  have he : Coverage J threeSlots d w (fun _ => 0) :=
    Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i => Fin.elim0 i)
  refine he.price q.range hA (fun i _ => hG i) hg hh hs ?_ ?_
    (jets_inj hg hs) hp le_rfl hn hon
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact hb z hz
theorem static_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65838^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact jet_price hq hp hn hg hh hs hon (implicit_reads72 hz he) he
theorem jet_mass (hw : 1 ≤ w) (hd : w ≤ d) (hF : Bound H d w ![0,0])
    (hp : J.IsPrime) (hn : dim J = 1) (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    mass (jets g s) Γ 1 J ≤ 65838 * mixed J [stage d w] := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hc := implicit_reads72 hz he
  have hq := implicit_speed hF hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  obtain ⟨A,hA,ha⟩ := pull_jet hq.tile_B
  choose G hG hg' using fun i => pull_jet (hq.tile_G i)
  have hh' : Coverage J threeSlots (2*d) (2*w) (fun _ => 0) :=
    Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i => Fin.elim0 i)
  have hu := hh'.ladder hq.range hA (fun i _ => hG i)
  rw [←pow_one (65838:ℚ)]
  refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact he z hz
end Iris71.Geo.Ruling.Tuned
end
end
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w h : ℕ} {J : Ideal JetRing}
variable {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
theorem first_partial (hf : f ∈ J) {y : Fin 3 → Ω} (hy : y ∈ zeroLocus Ω J)
    (hv : visible f y) : ∃ i, partials f i ∈ J ∧ partials f (i+1) ∉ J := by
  by_contra! hn
  have he (i : ℕ) : partials f i ∈ J := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hn i ih
  obtain ⟨i,hi⟩ := hv
  exact hi (hy _ (he i))
theorem visible_curve (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 1) (hm : f ∈ J)
    (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hv : ∀ z ∈ Γ, visible f (jets g s z)) :
    mass (jets g s) Γ 1 J ≤ 65839 * mixed J [stage d w] := by
  let U := Γ.filter fun z => jets g s z ∈ zeroLocus Ω J
  have hu : U ⊆ Γ := filter_subset _ _
  have hu' (z : K) (hz : z ∈ U) : jets g s z ∈ zeroLocus Ω J := (mem_filter.mp hz).2
  rw [mass_filter]
  change mass _ U _ _ ≤ _
  have hd' : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,mass,sum_empty]
    exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
  obtain ⟨i,hi,hi'⟩ := first_partial hm (hu' z hz) (hv z (hu hz))
  let p z := aeval (jets g s z) (partials f (i+1)) = 0
  let V := U.filter p
  let W := U.filter fun z => ¬p z
  have h₀ : V ⊆ U := filter_subset _ _
  have h₁ : W ⊆ U := filter_subset _ _
  have h₂ : mass (jets g s) V 1 J ≤ mixed J [stage d w] :=
    mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
      (partials_mem hf hq (i+1)) hi' (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨F,hF,hb⟩ := partials_raw hf hq i
  have h₃ : mass (jets g s) W 1 J ≤ 65838 * mixed J [stage d w] := by
    refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
    · intro z hz
      rw [hF,partials_eval];exact hu' z (h₁ hz) _ hi
    intro z hz
    rw [hF,partials_from,partials_eval];exact (mem_filter.mp hz).2
  rw [mass_subdivide J _ U 1 p]
  change mass (jets g s) V 1 J + mass (jets g s) W 1 J ≤ _
  linarith only [h₂,h₃]
theorem visible_singular (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2) (hm : f ∈ J)
    (hu : pderiv 2 f ∉ J) (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hv : ∀ z ∈ Γ, visible f (jets g s z))
    (he : ∀ z ∈ Γ, aeval (jets g s z) (pderiv 2 f) = 0) :
    (Γ.card:ℚ) ≤ 65839 / 4 * mixed J [stage d w,stage d w] := by
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hp hu hn
  have hl : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  have hc : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65839 * mixed I [stage d w] := by
    intro I hi
    obtain ⟨hi',hj,_,hd'⟩ := hL.has I hi
    exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
  obtain ⟨H₁,he₁,hb₁⟩ := partials_raw hf hq 1
  have h₁ := bound_raw.mp hb₁
  rw [he₁,fromJet_mem] at h₁
  have ha := box_good Atlas71.Physical.threeSlots Ω d w (fun _ => 0)
  have hi : (boxSpace Atlas71.Physical.threeSlots Ω d w (fun _ => 0))^4 ≤ stage d w := by
    unfold stage tile
    rw [show 2*(2*d) = 4*d by omega,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow Atlas71.Physical.threeSlots h
  have hu' := mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
  rw [mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
  have ht := mass_cut hL hl rfl ha h₁ hc (by norm_num)
    (fun z hz => thick_one.mpr (he z hz))
  rw [Nat.cast_one,one_mul] at ht
  linarith only [hu',ht,mass_card hp hn hz]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {h : ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
theorem invisible_count (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hs : Γ ⊆ t) (hv : ∀ z ∈ Γ, ¬visible f (jets g s z)) :
    (Γ.card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨L,hl⟩ := proper_cut (n:=1) hp hu hn
  have hi : Γ.card ≤ L.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => vertical (jets g s z))
    · exact fun z hz => List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
    obtain ⟨r,A,B,F,a,q,_⟩ := hg
    intro z hz z' hz' h
    exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
  have hv' : ProperList [std] := by simpa [ProperList] using standard_good (Fin 3) Ω
  have hs' : (L.length:ℚ) ≤ (L.map (fun I => mixed I [std])).sum := by
    have hh := hl.has
    clear hi hl
    induction L with
    | nil => simp
    | cons I L ih =>
      obtain ⟨hI,_,_,hd'⟩ := hh I (List.mem_cons_self ..)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [jet_line_pos hI hd',ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree]
    exact (partial_smaller (fun h => hu (h.symm ▸ J.zero_mem))).le
  have ht := hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
  have hf : f ≠ 0 := fun h => hu (by rw [h,map_zero];exact J.zero_mem)
  have h₁ := ordinary_deg J
  rw [deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
    affineDegree_span_singleton hf] at h₁
  rw [mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
  exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingSingular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
theorem singular_price (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2)
    (he : J = Ideal.span {f}) (hu : pderiv 2 f ∉ J) (hc : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (h₀ : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0) :
    (Γ.card:ℚ) ≤ 65839 / 4 * mixed J [stage d w,stage d w] + (f.totalDegree:ℚ)^2 := by
  let p z := visible f (jets g s z)
  let U := Γ.filter p
  let W := Γ.filter fun z => ¬p z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hF : f ∈ J := by rw [he];exact Ideal.mem_span_singleton_self _
  have hu' : ∀ z ∈ U, aeval (jets g s z) (pderiv 2 f) = 0 := by
    intro z hz
    have hm := h₀ z (hU hz)
    rw [hf,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval] at hm
    exact hm
  have h₁ := visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
    (fun z h => hz z (hU h)) (fun z h => (mem_filter.mp h).2) hu'
  have h₂ := invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h => (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  exact_mod_cast (card_filter_add_card_filter_not p).symm
end Iris71.Geo.Ruling.Tuned
end
end
end

section
set_option autoImplicit false
/- AtlasQuillSeries71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (chain)
def den (M : Raw) := M ^ 2
def force (M N : Raw) := M * N
def loss (M N : Raw) := 2*(M*pderivX M -
  N * pderiv 0 M)
def turn (M N F : Raw) := den M * pderivX F - force M N * pderiv 0 F
def num (M N : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn M N (num M N i) - (i:Raw)*loss M N*num M N i)
theorem regular (M N : Raw) : turn M N (den M) = den M * loss M N := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0) (F : Raw) :
    eval x (turn M N F) = eval x (den M)*dX (eval x F) := by
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem succ_ne (h : i+1 ≤ 136576) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0)
    (hy : x 0 = ι y) (hb : eval x (den M) ≠ 0) (hi : i ≤ 136576) :
    eval x (num M N i) = eval x (den M) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss M N) = dX (eval x (den M)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (u_bound x_bound pair_bound)
variable {d : ℕ} {a : Fin 2 → ℕ}
theorem den_bound (h : Bound M d 0 a) :
    Bound (den M) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound h h
theorem loss_bound (h : Bound M d 0 a) (k : Bound N d 0 a) :
    Bound (loss M N) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound h (x_bound h)).sub
    (pair_bound k (u_bound h))).two_mul
theorem num_bound (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num M N n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force M N) (2*d) 0 (fun i => 2*a i) :=
      pair_bound h k
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound M d 0 a) :
    includeRaw (den M) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num M N n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h k hd n)
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good coord_moves panel_coord pair short short_zero short_eval)
variable {d a : ℕ}
variable {U B : R} {G : ℕ → R}
theorem descend_fit (q : Fits (tile slots (2*d) 0
    (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2) U B G) :
    Fits (panel d a) (down U) (down B) (fun i => down (G i)) := by
  intro f k hf
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : down.comp (aeval (R:=Ω) (inputs U B G)) =
      aeval (R:=Ω) (inputs (down U) (down B) (fun i => down (G i))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases i with _|(_|i) <;> rfl
  change _ ∈ (D.map down.toLinearMap)^k
  rw [←he,AlgHom.comp_apply,←Submodule.map_pow]
  exact ⟨_,q hf,map_pow down _ _⟩
theorem ladder (h : Bound M d 0 ![a,0]) (k : Bound N d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den M)))
      (fun i => down (includeRaw (num M N i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h k hd i))
theorem senses (hz : ∀ z ∈ Γ, eval (short g s z) N + eval (short g s z) M * dX (short g s z 0) = 0)
    (hb : ∀ z ∈ Γ, eval (Still.pair g s z) (down (includeRaw (den M))) ≠ 0) :
    Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i => down (includeRaw (num M N i))) 136576 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost :
    mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325] ≤ 52000 := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hp := panel_good 5 325
  have hc := cube_good Ω ![4*325,4*5]
  refine (mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
  rw [mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
    (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
  refine (mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
  rw [Radial.mixed_cube]
  norm_num
theorem cost (pk : Agreement g s Γ h) (hh : h ≤ 5505) (hs : Δ ⊆ Γ)
    (hm : Bound M 5 0 ![325,0]) (hn : Bound N 5 0 ![325,0])
    (hz : ∀ z ∈ Δ, eval (short g 0 z) N + eval (short g 0 z) M * dX (short g 0 z 0) = 0)
    (hb : ∀ z ∈ Δ, eval (short g 0 z) M ≠ 0) :
    Δ.card ≤ 225401396688000 := by
  have hd : ∀ z ∈ Δ, eval (Still.pair g 0 z) (down (includeRaw (den M))) ≠ 0 := by
    intro z he
    rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
    exact pow_ne_zero _ (hb z he)
  have h₁ := (ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
    hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
    (by simp) (fun z _ => by simp)
  change (Δ.card:ℚ) ≤ 65838^2 * mixed ⊥ [panel 5 325,panel 5 325] at h₁
  have hu : (Δ.card:ℚ) ≤ 225401396688000 := by linarith only [h₁,panel_cost]
  exact_mod_cast hu
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def bring (G : Law) : Raw :=
  rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw (G : Law) : includeRaw (bring G) = Slope.embed G := by
  rw [bring,includeRaw,map_rename,MvPolynomial.map_map]
  rfl
theorem bring_eval (g : Decoders) (z : K) (G : Law) :
    eval (physicalPoint g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  have h : Slope.moveSeeds 0 = 0 := by
    funext i
    fin_cases i <;> simp [Slope.moveSeeds,Quartz71.seed]
  apply (algebraMap BaseField Ω).injective
  rw [←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
    aeval_eq_eval,eval_map,←eval₂_comp]
  rfl
theorem bring_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (bring G) = degreeOf i G := by
  rw [bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free (G : Law) : degreeOf 2 (bring G) = 0 := by
  unfold bring
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem bring_bound (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) :
    Bound (bring G) 5 0 ![325,0] := by
  apply bound_iff.mpr
  intro e he
  have h₀ : e 0 ≤ 5 := (le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
  have h₁ : e 1 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
  have h₂ : e 2 ≤ 0 := (le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
  have h₃ : e 3 ≤ 325 := (le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
  have h₄ : e 4 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem bring_at (x : Fin 5 → BaseField) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval ![x 0,0,0,x 3,0] (bring G) = eval x (bring G) := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have h := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (h ((bring_degree G 1).trans hv)).elim
  · exact (h (bring_free G)).elim
  · rfl
  · exact (h ((bring_degree G 3).trans hb)).elim
theorem bring_short (g : Decoders) (z : K) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval (short g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  rw [←bring_eval]
  exact bring_at (physicalPoint g 0 z) hv hb
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSlope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def slopeQ (G : Law) := pderiv 1 G
def biasQ (G : Law) := G - v 1 * slopeQ G
theorem slope_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (slopeQ G) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne (hv : degreeOf 1 G = 1) : slopeQ G ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem slope_cap (j : Fin 4) (G : Law) : degreeOf j (slopeQ G) ≤ degreeOf j G :=
  degreeOf_pderiv_le ..
theorem bias_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (biasQ G) = 0 := by
  have he : degreeOf 1 (biasQ G) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
    rw [slope_low hv,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (biasQ G) = 1 by omega)
  rw [slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slopeQ]
theorem bias_cap (hj : j ≠ 1) (G : Law) : degreeOf j (biasQ G) ≤ degreeOf j G := by
  refine (degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_of_ne hj,zero_add]
  exact degreeOf_pderiv_le ..
theorem speed (g : Decoders) (z : K) :
    dX (short g 0 z 0) = Slope.coeffEquiv (Quartz72.point g z 1) := by
  apply (algebraMap BaseField Ω).injective
  have h₁ := congrFun (Slope.embed_at g 0 z) 1
  change point g 0 z 1 = Slope.coeffIn (Quartz72.point g z 1 - 0) at h₁
  rw [sub_zero] at h₁
  change algebraMap BaseField Ω (dX (ι (liftPoly (g z)))) = Slope.coeffIn (Quartz72.point g z 1)
  rw [dX_algebraMap]
  exact h₁
theorem solve (hv : degreeOf 1 G = 1) (hb : degreeOf 3 G = 0)
    (hz : eval (Quartz72.point g z) G = 0) :
    eval (short g 0 z) (bring (biasQ G)) + eval (short g 0 z) (bring (slopeQ G)) *
      dX (short g 0 z 0) = 0 := by
  rw [bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
      ((bias_cap (show (3:Fin 4) ≠ 1 by decide) G).trans hb.le)),
    bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
    speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
  ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem capture (hv : degreeOf 1 G = 1) :
    ∃ H : Law, H ∣ G ∧ Irreducible H ∧ degreeOf 1 H = 1 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hv
  | h₂ c hc =>
    obtain ⟨q,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hc
    rw [he,degreeOf_C] at hv
    contradiction
  | h₃ f q hf hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hf] at hv
    by_cases he : degreeOf 1 q = 1
    · exact ⟨q,dvd_mul_right ..,hq.irreducible,he⟩
    obtain ⟨H,hd,hi,hv⟩ := ih (by omega)
    exact ⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar (q : Input r g Γ B₁ V₁ J a s) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7) (hc : Counts g Δ G) :
    Δ.card ≤ 550000000000 := by
  have he : Quartz72.seedDegree G ≤ 14914945356 := by
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  have ht := q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
  omega
theorem active (q : Input r g Γ B₁ V₁ J a s) (pk : Agreement g s Γ h) (hh : h ≤ 5505)
    (hs : Δ ⊆ Γ) (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 1)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) (hc : Counts g Δ G) :
    Δ.card ≤ 225951396688000 := by
  let A := Δ.filter (fun z => eval (Quartz72.point g z) (slopeQ G) = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) (slopeQ G) = 0)
  have hm : degreeOf 3 (slopeQ G) = 0 := Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
  have ht : A.card ≤ 550000000000 :=
    scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
      ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz => (mem_filter.mp hz).2)
  have hU : U.card ≤ 225401396688000 := by
    refine cost pk hh ((filter_subset ..).trans hs)
      (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
      (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
        (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
      (fun z hz => solve hv hb (hc z (mem_filter.mp hz).1)) ?_
    intro z hz
    rw [bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
    exact (mem_filter.mp hz).2
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
end
