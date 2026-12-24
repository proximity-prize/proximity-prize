-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart209

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def fastSpace (M E d H n m b s w a w' : ℕ) := toll M H n m 0 +
  (feeFast M H b s w + feeFast M H a s w') < supply M E d H
variable {P Q : Post F}
def Post.exam (P : Post F) (M E d H s w : ℕ) :=
  latch M E d H s w P.D P.α P.β
theorem kernel_fast (h : fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w') (U : F[X]) :
    ∃ v : Source F M E d H, v ≠ 0 ∧ slots S U M E d H m v = 0 ∧
      P.exam M E d H s w v = 0 ∧ Q.exam M E d H s w' v = 0 := by
  let φ := (slots S U M E d H m).prod
    ((P.exam M E d H s w).prod (Q.exam M E d H s w'))
  have hlt := LinearMap.ker_ne_bot_of_finrank_lt (f:=φ) (by
    rw [finrank_prod,finrank_prod,source_dim,target_dim,pocket_dim,pocket_dim,nodes_deg]
    exact h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt
  refine ⟨v,hne,?_⟩
  change (slots S U M E d H m v,(P.exam M E d H s w v,Q.exam M E d H s w' v)) = 0 at hv
  rwa [Prod.mk_eq_zero,Prod.mk_eq_zero] at hv
theorem Works.prove_fast {v : Source F M E d H} {z : F}
    (hp : Works P w S t g) (hf : Fast P.D P.α P.β w) (h : P.exam M E d H s w v = 0) (hz : z ∈ t) :
    P.D^s ∣ (specialize (relation v) z).eval (g z) :=
  latch_contact hp.nonzero hp.first hp.second hf h dvd_rfl (hp.clean z hz) (hp.residue z hz)
theorem forces_fast {v : Source F M E d H} {z : F} {T : Finset F}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hf : Fast P.D P.α P.β w) (hfa : Fast Q.D Q.α Q.β w')
    (hz : z ∈ t) (hT : T ⊆ S) (hu : ∀ x ∈ T, (g z).eval x = U.eval x)
    (h₁ : slots S U M E d H m v = 0)
    (h₂ : P.exam M E d H s w v = 0) (h₃ : Q.exam M E d H s w' v = 0) :
    (nodes T)^m*(P.D^s*Q.D^s) ∣ (specialize (relation v) z).eval (g z) := by
  have hd : nodes T ∣ nodes S := prod_dvd_prod_of_subset _ _ _ hT
  have hb : IsCoprime (nodes T) P.D := hp.free.symm.of_isCoprime_of_dvd_left hd
  have ha : IsCoprime (nodes T) Q.D := hq.free.symm.of_isCoprime_of_dvd_left hd
  exact (hb.pow.mul_right ha.pow).mul_dvd (all_hits hT hu h₁ z)
    (hc.pow.mul_dvd (hp.prove_fast hf h₂ hz) (hq.prove_fast hfa h₃ hz))
theorem generate_fast (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w')
    (he : E ≤ m*A+(s*P.D.natDegree+s*Q.D.natDegree)) (he' : 0 < E) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ Rooted q t g := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hh⟩ := relation_small (v:=v)
  refine ⟨relation v,relation_ne hv,hM,fun i hi =>
    (hf i hi).trans (Nat.sub_le _ _),hh,?_⟩
  intro z hz
  obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz
  have hd := forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
  have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
  have hj := hw.eval_le (ht.deg z hz)
  by_contra hn
  have hk := (natDegree_le_of_dvd hd hn).trans hj
  rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
      (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
  have := Nat.mul_le_mul_left m hA
  omega
structure FastProfile (p N L n b A d m s M E H e : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  expression : M*(n+E)+M*E ≤ e
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  tight : priceTag M e (A-d)*H + M*(A-d) < L*(A-d)
theorem fast_impossible [Fintype F] [CharP F p] [Fact p.Prime]
    (ht : Instance S U g t A d) (hp : Works P 1 S t g)
    (hq : Works Q p S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β 1) (hG : Fast Q.D Q.α Q.β p)
    (hh : Q.D.natDegree = P.D.natDegree)
    (h : FastProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e) : False := by
  have hcap : Cap F p M S.card E e :=
    ⟨h.degree,h.expression,h.char,h.field⟩
  obtain ⟨q,hn,hm,hf,hz,hr⟩ := generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
    (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate) h.live
  exact h.tight.not_ge (surface_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
theorem fast_formula {M b H w : ℕ} (h : M*w ≤ H) :
    feeFast M H b M w+(∑ i : Fin M, (M-i.val)*i.val)*b*w=toll M H b M w := by
  rw [feeFast,toll,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h₁ := (Nat.mul_le_mul_right w i.isLt.le).trans h
  have he : i.val*w*((M-i.val)*b)=(M-i.val)*i.val*b*w := by ring
  rw [← he,← add_mul,Nat.sub_add_cancel (by omega)]
theorem fast_exact {M b H w c r t : ℕ} (h : M*w ≤ H)
    (hc : (∑ i : Fin M, (M-i.val)) = c)
    (hr : (∑ i : Fin M, (M-i.val)*(M-i.val)) = r + t)
    (ht : (∑ i : Fin M, (M-i.val)*i.val) = t) :
    feeFast M H b M w = c*b*(H+1)+r*b*w := by
  have he := fast_formula (b:=b) h
  rw [ht,toll_formula,hc,hr,add_mul,add_mul,← add_assoc] at he
  exact add_right_cancel he
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Pocket19
def fieldSize73 := (2130706433 : ℕ)^6
def listSize73 := 132973481616967378
def limitX (b : ℕ) := 13*176547+38*b
def limitR (b : ℕ) := 19*(262144+limitX b)+19*limitX b
theorem toll_c (n H : ℕ) : toll 19 H n 13 0 = 91*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 13, (13-i.val)) = 91 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 19*p ≤ H) : feeFast 19 H b 19 p = 190*b*(H+1)+1330*b*p := by
  exact fast_exact (t:=1140) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    20*E*(H+1) ≤ supply 19 E d H+190*d*(H+1) :=
  supply_floor (M:=19) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 19*2130706433 ≤ H)
    (hc : 91*262144*(H+1)+(190*b*(H+1)+1330*b*1+
       (190*b*(H+1)+1330*b*2130706433))+190*(131071+b-a)*(H+1)<20*limitX b*(H+1)) :
    fastSpace 19 (limitX b) (131071+b-a) H 262144 13 b 19 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers (b a H : ℕ) :=
    FastProfile 2130706433 fieldSize73 listSize73 262144 b 176547
      (131071+b-a) 13 19 19 (limitX b) H (limitR b)
theorem range_checks {b a : ℕ} (hl : 15542 ≤ b+a) (hu : b ≤ 21100) (ha : a ≤ b+3464) :
    ∃ H, Covers b a H := by
  by_cases h15581 : b ≤ 15581
  · refine ⟨455908891769,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h17144 : b ≤ 17144
  · refine ⟨423746118079,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  refine ⟨121109386425,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
    simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
end Pocket19
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
def arena := Finset.univ.image (P1.node : I → K)
theorem size_arena : arena.card = 262144 := by
  rw [arena,card_image_of_injective _ P1.node.injective,card_univ]
  exact IRSProfile.card_index
theorem clear_arena (hi : NoSites B) : ∀ x ∈ arena, B.eval x ≠ 0 := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact hi j
def primary (B V : Polynomial K) (F : Decoders) (w : K) :=
  post 1 B V (F 0) (F 1 - F 0) w
def secondary (B V : Polynomial K) (F : Decoders) (w : K) :=
  post p (turn B) (turn V) (turn (F 0)) (turn (F 1 - F 0)) (σ w)
theorem turnC (x : K) : turn (Polynomial.C x) = Polynomial.C (σ x) :=
  Polynomial.map_C σ
include h
theorem packets (hs : s ⊆ t) : ∃ u : Polynomial K,
    Instance arena u g s 176547 (131071+B.natDegree) := by
  let u := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨u,h.inj.mono hs,fun z hz => (h.degree z (hs hz)).trans (Nat.sub_le _ _),?_⟩
  intro z hz
  let T := marks r (g z)
  refine ⟨T.image (P1.node : I → K),image_mono _ (subset_univ T),?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact h.mass z (hs hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hj).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem primary_works (hs : s ⊆ t) : Works (primary B V F w) 1 arena s g := by
  apply post_works (W:=F) h.nonzero (clear_arena h.sites)
  · intro z
    rw [pow_one]
    exact h.affine z
  · exact fun z hz => h.clean z (hs hz)
  intro z hz
  rw [pow_one]
  exact h.residue z (hs hz)
theorem secondary_works (hs : s ⊆ t) : Works (secondary B V F w) p arena s g := by
  have hn : turn B ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
  have hi : NoSites (turn B) := by
    intro j
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites j)
  apply post_works (W:=fun z => turn (F z)) hn (clear_arena hi)
  · intro z
    rw [h.affine z,map_add,map_mul,turnC]
    rfl
  · exact fun z hz => (h.clean z (hs hz)).map turn
  intro z hz
  have hu := map_dvd turn (h.residue z (hs hz))
  rw [map_add,map_mul,map_mul,turnC,map_sub,h.fixed z (hs hz)] at hu
  exact hu
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
include h
theorem sharp_packets (hs : s ⊆ t) : ∃ u : Polynomial K,
    Instance arena u g s 176547 (131071+B.natDegree-a) := by
  obtain ⟨u,hu⟩ := h.packets hs
  exact ⟨u,hu.diff,fun z hz => h.degree z (hs hz),hu.rich⟩
theorem primary_fast : Fast B (primary B V F w).α (primary B V F w).β 1 := by
  apply fast_wire Nat.one_pos h.slope
  rw [← h.affine w]
  exact h.clean w h.anchor
theorem secondary_fast : Fast (turn B) (secondary B V F w).α (secondary B V F w).β p := by
  apply fast_wire (show 0 < p by decide) (h.slope.map turn)
  have hu := (h.clean w h.anchor).map turn
  rw [h.affine w,map_add,map_mul,turnC] at hu
  exact hu
theorem pocket_limit : B.natDegree + a ≤ 15541 := by
  by_contra! hb
  obtain ⟨H,hc⟩ := Pocket19.range_checks hb h.cap h.price
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq h.large
  obtain ⟨U,ht⟩ := h.sharp_packets hu
  have hv : Fintype.card K = fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : FastProfile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 13 19 19
      (Pocket19.limitX B.natDegree) H (Pocket19.limitR B.natDegree) := by
    rw [size_arena,hv,he]
    exact hc
  exact fast_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev J := Fin 3
abbrev Space (E : Type) [CommRing E] := MvPolynomial J E
abbrev Series := Space (Polynomial K)
abbrev Forms := Space Generic
abbrev gen := MvPolynomial.map (σ := J) toGeneric
def jet (g : Decoders) (z : K) (j : J) := Polynomial.hasseDeriv j.val (g z)
def atJet (g : Decoders) (z : K) := toGeneric ∘ jet g z
theorem jet0 (g : Decoders) (z : K) : jet g z 0 = g z := by
  change Polynomial.hasseDeriv 0 _ = _
  simp
theorem to_curve (g : Decoders) (z : K) (p : Series) :
    eval (atJet g z) (gen p) = toGeneric (eval (jet g z) p) := by
  rw [atJet,gen,eval_map,eval₂_comp]
def wt : J → ℕ := ![77,242,484]
def group (j : J) : Fin 2 := if j = 0 then 0 else 1
def cost (k : Fin 2) : J → ℕ := fun j => wt j * colour group k j
def Bound {E : Type} [CommRing E] (n : ℕ) (p : Space E) : Prop :=
  ∀ k : Fin 2, WeightCap (cost k) n p
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
attribute [local irreducible] source
theorem injective (h : Packet r g t a) : Set.InjOn (atJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem wpos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wsz (i : J) : wt i ≤ 484 := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 := by
  have hk : (wt i : K) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt (wpos i)
    ((wsz i).trans_lt (by decide : 484 < 2130706433))
    ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
  simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
    (toGeneric.comp Polynomial.C).injective).mpr hk
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Seg := Blocks group
abbrev ProductRing := MvPolynomial Seg Generic
abbrev budget : ℕ := 247900 * 18634
def rateD (j : ℕ) := if j = 3 then 18636 else budget
theorem min_rate (j : ℕ) : 18636 ≤ rateD j := by
  rw [rateD];split <;> decide
theorem axis_size : Nat.card J = 3 := by simp [J]
theorem bill : GraphBill group 3 := by
  intro n
  let b : Fin 2 → ℕ := fun i => if i=0 then 1 else 2
  have he : (∏ i, (n + Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
      ∏ i, (n + b i).choose (b i) := by
    apply prod_congr rfl
    intro i _
    have h : Fintype.card (Block group i) = b i := by fin_cases i <;> decide +kernel
    rw [h]
  rw [axis_size]
  refine le_trans (le_of_eq ?_) (show (∏ i, (n + b i).choose (b i)) ≤ _ from ?_)
  · convert he using 1
    simp only [←Nat.card_eq_fintype_card]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  norm_num [b]
  have ht := Nat.add_one_mul_choose_eq (n+2) 2
  rw [show n+3=n+2+1 by omega,mul_comm 3]
  exact (Nat.mul_le_mul_right _ (show n+1 ≤ n+2+1 by omega)).trans_eq ht
theorem lift_cost {p : Forms} (h : Bound n p) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ seg group Q = pull wt c p := by
  exact seg_lift (b := group) (fun i => WeightCap.power (h i) c)
structure Grid (g : Decoders) (t : Finset K) (L : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated L (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z
theorem price (h : Packet r g t a) :
    allowance rateD (Nat.card J) * 3 < t.card * ∏ i, wt i := by
  rw [axis_size]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.large)
  rw [show (∏ i : J, wt i) = 77*242*484 by norm_num [wt,Fin.prod_univ_succ,J]]
  decide +kernel
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
theorem Grid.lower_dimension (V : Grid g t (18636)) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 18634 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    dim V.P ≤ 2 := by
  obtain ⟨Q,hQ,heq⟩ := lift_cost hp V.c
  have hc : 1 < ((18636 : ℕ) : ℚ) := by exact_mod_cast (show 1 < 18636 by omega)
  have hd : (Fintype.card (Fin 2) : ℚ) < ((18636 : ℕ) : ℚ) := by
    rw [Fintype.card_fin]; exact_mod_cast (show 2 < 18636 by omega)
  have hm : Q ∈ V.P := by
    refine V.dense.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',hproj⟩ := V.projected y hy
      rw [thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast (hQ.trans_lt (show 18634 < 18636 by omega))
  have hP : (graph group Generic).IsPrime := RingHom.ker_isPrime _
  have hn : Q ∉ graph group Generic := by
    rw [graph,RingHom.mem_ker,heq]
    exact (map_ne_zero_iff _ (pull_injective _ wpos _)).mpr hne
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hn le_rfl).1
  have hr : dim V.P ≤ dim (graph group Generic ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud (g : Decoders) (t : Finset K) := Grid g t budget
theorem choose (h : Packet r g t a) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 18634 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    Nonempty (Cloud g t) := by
  have hcard := price h
  rw [← Finset.card_image_of_injOn (injective h)] at hcard
  obtain ⟨c,T,hT,hproj⟩ := full_fibres wpos wchar (t.image (atJet g))
  rw [← hT] at hcard
  let R' := rateD
  let y : ℕ → ℚ := fun i => (allowance R' i : ℚ)
  have hpos (i : ℕ) : 0 < y i := by
    unfold y
    exact_mod_cast (allowance_pos R' (fun j => lt_of_lt_of_le (by decide) (min_rate j)) i)
  obtain ⟨P,hcl,hu⟩ := bill.choose (T := T) (p := y) (by simp [y,allowance]) hpos
    (by unfold y; exact_mod_cast hcard)
  have hv : Concentrated (R' (dim P)) (T.image (segPoint group)) P := by
    refine ⟨y,hpos,?_,hcl⟩
    change (allowance R' (dim P - 1) : ℚ) * R' (dim P) ≤ allowance R' (dim P)
    suffices hh : allowance R' (dim P - 1) * R' (dim P) = allowance R' (dim P) by
      exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  have hm : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z := by
    intro x hx
    obtain ⟨z,hz,hv⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,hv.symm⟩
  by_cases hd : dim P = 3
  · have hr : R' (dim P) = 18636 := by simp [R',rateD,hd]
    rw [hr] at hv
    let V : Grid g t (18636) := ⟨c,T,P,hv,hm⟩
    have hh : dim P ≤ 2 := V.lower_dimension hne hp hz
    omega
  · have hr : R' (dim P) = budget := by simp [R',rateD,hd]
    rw [hr] at hv
    exact ⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.mapped {p : Series} (hp : Bound n p) (φ : Polynomial K →+* Generic) :
    Bound n (MvPolynomial.map φ p) := fun k => (hp k).mapped _
theorem sample (h : Packet r g t a) {p : Series} (hn : p ≠ 0) (hc : Bound 18634 p)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : Nonempty (Cloud g t) := by
  refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    (hc.mapped toGeneric) (fun z hz => ?_)
  rw [to_curve,hv z hz,map_zero]
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
namespace Grid
variable (V : Cloud g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < budget := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (budget : ℚ) := by
  exact_mod_cast (show 1 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (budget : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
theorem prime : V.locus.IsPrime := prime_down (V.dense.prime.comap _)
variable {p : Forms}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet g z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show lineLift group (pull wt V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity (h : Bound n p) (he : n < budget) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
structure Regular (V : Cloud g t) (i : J) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cap : Bound 18634 p
  last : ∀ j ∈ p.vars, j.val ≤ i.val
  diff : gen (pderiv i p) ∉ V.locus
theorem low_total {q : Forms} (hp : Bound 18634 q) : q.totalDegree ≤ 37268 := by
  apply Finset.sup_le
  intro e he
  have h₀ := hp 0 e he
  have h₁ := hp 1 e he
  change Finsupp.degree e ≤ 37268
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ (Nat.add_le_add h₀ h₁)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [smul_eq_mul,← mul_add]
  apply Nat.mul_le_mul_left
  have hh := wpos j
  unfold cost colour
  rcases show group j = 0 ∨ group j = 1 from by omega with h | h <;> simp [h] <;> omega
theorem reduce (V : Cloud g t) (hn : gen p ≠ 0) (hv : gen p ∈ V.locus)
    (hp : Bound 18634 p) (m : ℕ) (hm : (gen p).totalDegree ≤ m) :
    ∃ i q, Regular V i q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hu : (gen p).vars.Nonempty := by
      by_contra hx
      have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
      have hc : (gen p).coeff 0 ≠ 0 := fun hz => hn (by rw [he,hz,map_zero])
      have hunit : IsUnit (gen p) := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
    let i := (gen p).vars.max' hu
    have hi : i ∈ (gen p).vars := max'_mem _ _
    let q := pderiv i p
    by_cases hq : gen q ∈ V.locus
    · have hd : (gen p).totalDegree < 2130706433 := (low_total (hp.mapped toGeneric)).trans_lt (by decide : 37268 < 2130706433)
      have he : gen q = pderiv i (gen p) := by rw [gen,←pderiv_map]
      have ha := active_partial hd hi
      have hb := partial_degree _ ha
      exact ih (gen q).totalDegree (by rw [he]; omega) (by rwa [he]) hq
        (fun k => ((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
    refine ⟨i,p,hv,hp,fun j hj => ?_,hq⟩
    have hh : j ∈ (gen p).vars := by rwa [gen,vars_map_of_injective _ injGeneric]
    exact show j ≤ i from le_max' _ _ hh
end Koala73.Slices.Orbit.Sail
end
end
