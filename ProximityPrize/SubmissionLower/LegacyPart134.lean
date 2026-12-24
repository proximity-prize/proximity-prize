-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart133

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
namespace Grid
variable (V : Cloud g t)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ wpos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
end Grid
def live (V : Cloud g t) (i : J) (p : Series) :=
  V.labels.filter (fun z => factor i p g z ≠ 0)
def shared (V : Cloud g t) (i : J) (p : Series) (r : I → K) := univ.filter fun k : I =>
  ∀ z ∈ live V i p, Polynomial.eval (P1.node k) (g z) = r k
theorem has_live (h : Regular V i p) : (live V i p).Nonempty := by
  by_contra hn
  refine gate_active h (V.identity (gate_cost h) (by decide) (fun z hz => ?_))
  by_contra he
  exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied (h : Regular V i p) (a₀ : K) :
    ∃ y ∈ live V i p, g y ≠ g a₀ := by
  by_contra! hn
  have hp (j : J) : MvPolynomial.X j - C (atJet g a₀ j) ∈ V.locus := by
    let q : Forms := MvPolynomial.X j - C (atJet g a₀ j)
    have hc : Bound 356 q := fun k =>
      ((WeightCap.var _).mono (by unfold cost colour;split <;> simp [wsz])).sub ((WeightCap.const _).mono (by decide))
    have he : gate i p * q ∈ V.locus := by
      apply V.identity (n := 19580+356) (fun k => (gate_cost h k).mul (hc k)) (by decide)
      intro y hy
      rw [map_mul]
      by_cases hf : factor i p g y = 0
      · exact mul_eq_zero_of_left hf _
      have hh := hn y (mem_filter.mpr ⟨hy,hf⟩)
      have hx : atJet g y = atJet g a₀ := by funext l;simp [atJet,jet,hh]
      unfold q
      rw [map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
    exact (V.prime.mem_or_mem he).resolve_left (gate_active h)
  have hs : zeroLocus Generic V.locus ⊆ {atJet g a₀} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext j
    simpa [sub_eq_zero] using hx _ (hp j)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
    ((Set.finite_singleton _).subset hs)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
theorem shared_lt (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606) :
    (shared V i p r).card < 127607 := by
  obtain ⟨x,hx⟩ := has_live h
  obtain ⟨y,hy,hn⟩ := varied h x
  have hq : (shared V i p r).card ≤ (g y - g x).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
      P1.node.injective.injOn
    intro k hk
    rw [Polynomial.eval_sub,(mem_filter.mp hk).2 y hy,(mem_filter.mp hk).2 x hx,sub_self]
  exact Nat.lt_succ_of_le (hq.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree y (V.sub (mem_filter.mp hy).1))
      (hg.degree x (V.sub (mem_filter.mp hx).1))).trans hd)))
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
abbrev baseK : K →+* Generic := toGeneric.comp Polynomial.C
abbrev window (J : Finset I) := 127607 - J.card
theorem side_data (J : Finset I) (t : I) :
    ∃ (α : Fin (window J) → Generic) (β : ↥J → Generic),
      ∀ q : Polynomial K, q.natDegree ≤ 127606 →
        baseK (q.eval (P1.node t)) =
          (∑ j, α j * toGeneric (Polynomial.hasseDeriv j.val q)) +
            ∑ j, β j * baseK (q.eval (P1.node j.val)) := by
  let x : ↥J → Generic := fun j => baseK (P1.node j.val)
  have hi : Function.Injective x := fun i j he =>
    Subtype.ext (P1.node.injective (baseK.injective he))
  have hd (j : ↥J) : x j ≠ toGeneric Polynomial.X := fun he =>
    Polynomial.X_ne_C (P1.node j.val) (injGeneric he.symm)
  have hm : 127606 < window J + Fintype.card ↥J := by
    rw [Fintype.card_coe]; unfold window; omega
  obtain ⟨α,β,he⟩ := mixed_read hi hd hm (baseK (P1.node t))
  refine ⟨α,β,fun q hq => ?_⟩
  have h := he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
  simp only [x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
  simp only [baseK,centre_eval] at h
  exact h
theorem tests (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606)
    (k : I) (hk : k ∉ shared V i p r) :
    ∃ q : Forms, Bound (9790+window (shared V i p r)*19580) q ∧ q ∉ V.locus ∧
      ∀ z ∈ V.labels, k ∈ marks r (g z) → eval (atJet g z) q = 0 := by
  let S := shared V i p r
  let m := window S
  have hm : m < 2130706433 := by unfold m window; omega
  have hn : m ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (shared_lt h hg hd))
  obtain ⟨α,β,he⟩ := side_data S k
  let c := (∑ j : ↥S, β j * baseK (r j.val)) - baseK (r k)
  let q₁ := ∑ j : Fin m, C (α j) * reader h m j.val
  let q := q₁ + C c * gate i p ^ m
  have hc : Bound (9790 + m*19580) q₁ := fun l => WeightCap.sum fun j _ =>
    (reader_cost h j.isLt.le l).scal _
  have hx (z : K) (hz : z ∈ V.labels) : eval (atJet g z) q =
      factor i p g z ^ m * baseK (Polynomial.eval (P1.node k) (g z) - r k) := by
    have hf : eval (atJet g z) q₁ =
        factor i p g z ^ m * (∑ j : Fin m, α j *
          toGeneric (Polynomial.hasseDeriv j.val (g z))) := by
      unfold q₁
      rw [map_sum,Finset.mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [map_mul,eval_C,reader_apply h j.isLt.le hm hz,mul_left_comm]
    unfold q
    rw [map_add,hf,map_mul,eval_C,map_pow]
    change _ + c * factor i p g z ^ m = _
    by_cases hn' : factor i p g z = 0
    · rw [hn',zero_pow hn,zero_mul,mul_zero,zero_mul,add_zero]
    have hs : z ∈ live V i p := mem_filter.mpr ⟨hz,hn'⟩
    have hβ (j : ↥S) : Polynomial.eval (P1.node j.val) (g z) = r j.val :=
      (mem_filter.mp j.property).2 z hs
    rw [map_sub,he (g z) ((hg.degree z (V.sub hz)).trans hd)]
    simp_rw [hβ]
    unfold c
    rw [mul_comm _ (factor i p g z ^ m),←mul_add,add_sub_assoc]
  refine ⟨q,(fun l => (hc l).add ((((gate_cost h l).pow m).scal _).mono (Nat.le_add_left ..))),?_,?_⟩
  · intro hq
    apply hk
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    obtain ⟨hz',hne⟩ := mem_filter.mp hz
    have hz₁ := V.on hq hz'
    rw [hx z hz'] at hz₁
    exact sub_eq_zero.mp ((map_eq_zero_iff baseK baseK.injective).mp
      ((mul_eq_zero.mp hz₁).resolve_left (pow_ne_zero _ hne)))
  intro z hz hz'
  rw [hx z hz,(mem_filter.mp hz').2,sub_self,map_zero,mul_zero]
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
theorem contact {J₀ H : Finset I} {Q : I → ProductRing} {x : Seg → Generic} (hh : 176547 ≤ H.card)
    (hv : ∀ k ∉ J₀, k ∈ H → eval x (Q k) = 0) :
    ∏ k ∈ univ \ J₀, Q k ∈ thick x (176547-J₀.card) := by
  let hitSet := H \ J₀
  have hs : hitSet ⊆ univ \ J₀ := sdiff_subset_sdiff (subset_univ _) le_rfl
  have ha : 176547-J₀.card ≤ hitSet.card :=
    (Nat.sub_le_sub_right hh _).trans (le_card_sdiff ..)
  have hi : ∏ k ∈ hitSet, Q k ∈ ∏ _k ∈ hitSet, thick x 1 := by
    apply Ideal.prod_mem_prod
    intro k hk
    rw [thick_one,aeval_eq_eval]
    exact hv k (mem_sdiff.mp hk).2 (mem_sdiff.mp hk).1
  rw [prod_const] at hi
  rw [thick_eq_pow,←prod_sdiff hs]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem across (S : Finset I) (Q : I → ProductRing)
    (hg : Packet r g t a) (V : Cloud g t)
    (hv : ∀ k ∉ S, ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z → k ∈ marks r (g z) → eval (segPoint group y) (Q k) = 0) :
    ∀ x ∈ V.sample, ∏ k ∈ univ \ S, Q k ∈ thick x (176547-S.card) := by
  intro x hx
  obtain ⟨z,hz,y,rfl,he⟩ := V.labelled x hx
  exact contact (Q:=Q) (J₀:=S) (hg.mass z (V.sub hz)) (fun k hk => hv k hk z hz y he)
theorem test_price (c : ℕ) (hc : c < 127607) :
    (262144-c) * (9790+(127607-c)*19580) < budget * (176547-c) := by
  have h₁ : c ≤ 262144 := by omega
  have h₂ : c ≤ 176547 := by omega
  unfold budget
  zify [h₁,h₂,hc.le]
  nlinarith [mul_nonneg (Int.natCast_nonneg c)
    (show 0 ≤ 127607 - (c : ℤ) by omega)]
theorem finish (S : Finset I) (q : I → ProductRing) (hg : Packet r g t a) (V : Cloud g t)
    (hc : S.card < 127607)
    (hx : (∏ k ∈ univ \ S, q k).totalDegree < budget * (176547-S.card))
    (hn : ∀ k ∉ S, q k ∉ V.P)
    (hv : ∀ k ∉ S, ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z → k ∈ marks r (g z) → eval (segPoint group y) (q k) = 0) :
    False := by
  have hs := across S q hg V hv
  have he := V.dense.impose V.pay_pos (by omega : 0 < 176547-S.card) hs
    (by exact_mod_cast hx)
  have := V.dense.prime
  obtain ⟨k,hk,hk'⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn k (mem_sdiff.mp hk).2 hk'
theorem proper (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606)
    (k : I) (hk : k ∉ shared V i p r) :
    ∃ Q : ProductRing, Q.totalDegree ≤ 9790 + window (shared V i p r) * 19580 ∧
      Q ∉ V.P ∧ ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z →
        k ∈ marks r (g z) → eval (segPoint group y) Q = 0 := by
  obtain ⟨q,hq,hn,hv⟩ := tests h hg hd k hk
  obtain ⟨Q,hQ,he⟩ := lift_cost hq V.c
  refine ⟨Q,hQ,fun hm => hn ?_, fun z hz y hy hk => ?_⟩
  · have hh := V.dense.graph_mod V.one_lt V.large Q
    rw [he] at hh
    change lineLift group (pull wt V.c q) ∈ V.P
    simpa only [sub_sub_cancel] using V.P.sub_mem hm hh
  rw [seg_eval,he,eval_pull,hy,hv z hz hk]
theorem exclude (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606) : False := by
  let S := shared V i p r
  have hc : S.card < 127607 := shared_lt h hg hd
  choose! Q hq hn hv using proper h hg hd
  have hx : (∏ k ∈ univ \ S, Q k).totalDegree < budget * (176547-S.card) := by
    refine (totalDegree_finsetProd _ _).trans_lt ?_
    refine (sum_le_sum fun k hk => (hq k (mem_sdiff.mp hk).2)).trans_lt ?_
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    exact test_price S.card hc
  exact finish S Q hg V hc hx hn hv
theorem cutoff2 (hg : Packet r g t a) : 127607 ≤ a := by
  by_contra! hn
  obtain ⟨V,i,p,h⟩ := regular hg (Nat.le_of_lt_succ hn)
  exact exclude h hg (by omega)
end Koala73.Slices.Orbit.Rect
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
def factor := C.H * G.M
theorem factor_ne : G.factor ≠ 0 := mul_ne_zero C.h_ne G.m_ne
theorem factor_times : value w P = G.factor * G.B := by
  rw [C.nr,G.prod,factor,mul_assoc]
def ratio := C.U * turn G.M
theorem ratio_ne : G.ratio ≠ 0 := mul_ne_zero C.u_ne (Polynomial.map_ne_zero G.m_ne)
theorem ratio_degree : G.ratio.natDegree = G.fee := by
  rw [ratio,Polynomial.natDegree_mul C.u_ne (show turn G.M ≠ 0 from Polynomial.map_ne_zero G.m_ne),
    turn_degree,fee]
theorem ratio_prime : IsCoprime G.B G.ratio := by
  have hd : G.B ∣ C.L := ⟨G.M,G.prod.trans (mul_comm ..)⟩
  have hm : G.M ∣ C.L := ⟨G.B,G.prod⟩
  exact (C.rel.of_isCoprime_of_dvd_left hd).mul_right
    ((C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hm))
theorem ratio_eq : turn G.B * (C.H * G.ratio) = -value w Q * turn C.U := by
  rw [←C.eqn,G.prod,map_mul,ratio]
  ring
theorem adjust (c : K) : value w Q ∣ value c Q * G.ratio := by
  obtain ⟨d,hd⟩ := G.fixed c
  obtain ⟨v,hv⟩ := C.h_dvd
  have ha := G.ratio_eq
  rw [hv] at ha
  refine ⟨-(d*v),mul_left_cancel₀ C.h_ne ?_⟩
  rw [hd]
  linear_combination d * ha
def scale (c : K) := (G.adjust c).choose
theorem scale_eq (c : K) : value c Q * G.ratio = value w Q * G.scale c := (G.adjust c).choose_spec
theorem scale_degree (hz : z ∈ t) : (G.scale z).natDegree = G.fee := by
  have hx := congrArg Polynomial.natDegree (G.scale_eq z)
  have hn : G.scale z ≠ 0 := right_ne_zero_of_mul
    ((G.scale_eq z) ▸ mul_ne_zero (T.good z hz).right.1 G.ratio_ne : value w Q * G.scale z ≠ 0)
  rw [Polynomial.natDegree_mul (T.good z hz).right.1 G.ratio_ne,
    Polynomial.natDegree_mul (T.good w T.center).right.1 hn,
    (T.good z hz).right.2,(T.good w T.center).right.2,G.ratio_degree] at hx
  omega
end Kernel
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem clean_gap (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) (c : K) :
    (T.W z hz).read c - (T.W y hy).read c = G.factor * (G.scale c * L) := by
  apply mul_left_cancel₀ (T.good w T.center).right.1
  rw [T.gap hz hy c,hl,C.dr,loss,factor]
  have hs := G.scale_eq c
  rw [ratio] at hs
  linear_combination (C.H*G.M*L) * hs
theorem divides_read (hy : y ∈ t) (hz : z ∈ t) :
    G.factor ∣ (T.W y hy).read z := by
  obtain ⟨a,ha⟩ := G.loss_gap hy
  obtain ⟨b,hb⟩ := G.loss_gap hz
  have hc : T.g y - T.g z = G.loss * (a-b) := by
    rw [mul_sub,←ha,←hb,sub_sub_sub_cancel_right]
  have hd := G.clean_gap hy hz hc z
  rw [(T.W z hz).self T.h.family (T.sub hz) (smallP T.h w)] at hd
  exact ⟨G.scale z * (a-b) + G.B * f z,by linear_combination hd + f z * G.factor_times⟩
theorem divides_pair (hy : y ∈ t) :
    G.factor ∣ (T.W y hy).U ∧ G.factor ∣ (T.W y hy).V := by
  obtain ⟨c,hc,d,hd,hne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) T.mass)
  have ha := G.divides_read hy hc
  have hb := G.divides_read hy hd
  rw [Lift.read] at ha hb
  have hV : G.factor ∣ (T.W y hy).V := by
    have hx := dvd_sub ha hb
    rw [add_sub_add_left_eq_sub,←sub_mul,←map_sub] at hx
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
    obtain ⟨j,hj⟩ := (hu.dvd : Polynomial.C (c-d) ∣ 1)
    have hv := dvd_mul_of_dvd_left hx j
    rwa [mul_right_comm,←hj,one_mul] at hv
  refine ⟨?_,hV⟩
  have hv := dvd_sub ha (dvd_mul_of_dvd_right hV (Polynomial.C c))
  rwa [add_sub_cancel_right] at hv
end Kernel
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem factor_sites : NoSites G.factor := by
  intro i
  have hi := ((T.good w T.center).nonvanishing i).1
  rw [G.factor_times,Polynomial.eval_mul] at hi
  exact left_ne_zero_of_mul hi
theorem left_cancel {L D : Polynomial K} (v : I → K)
    (hd : D.natDegree ≤ 131071 + (value w P).natDegree)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) D =
      Polynomial.eval (P1.node i) (value w P) * v i)
    (heq : D = G.factor * L) : L.natDegree ≤ 131071 + G.B.natDegree ∧
      ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L =
        Polynomial.eval (P1.node i) G.B * v i := by
  constructor
  · by_cases hL : L = 0
    · simp [hL]
    rw [heq,G.factor_times,Polynomial.natDegree_mul G.factor_ne G.b_ne,
      Polynomial.natDegree_mul G.factor_ne hL] at hd
    omega
  intro i hi
  apply mul_left_cancel₀ (G.factor_sites i)
  rw [←Polynomial.eval_mul,←heq,he i hi,G.factor_times,Polynomial.eval_mul,mul_assoc]
theorem reduced_lift (hz : z ∈ t) :
    ∃ V : Lift u f z G.B, ∀ c, (T.W z hz).read c = G.factor * V.read c := by
  obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩ := G.divides_pair hz
  obtain ⟨hU,hx⟩ := G.left_cancel (u 0) (T.W z hz).left (T.W z hz).x hu
  obtain ⟨hV,hy⟩ := G.left_cancel (u 1) (T.W z hz).right (T.W z hz).y hv
  refine ⟨⟨U,V,hU,hV,hx,hy⟩,fun c => ?_⟩
  change (T.W z hz).U + Polynomial.C c * (T.W z hz).V = G.factor * (U + Polynomial.C c * V)
  rw [hu,hv,mul_add,mul_left_comm (Polynomial.C c)]
def reduced (z : K) (hz : z ∈ t) := (G.reduced_lift hz).choose
theorem restore (hz : z ∈ t) (c : K) :
    (T.W z hz).read c = G.factor * (G.reduced z hz).read c :=
  (G.reduced_lift hz).choose_spec c
theorem compare_read (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) (c : K) :
    (G.reduced z hz).read c - (G.reduced y hy).read c = G.scale c * L := by
  apply mul_left_cancel₀ G.factor_ne
  rw [mul_sub,←G.restore hz,←G.restore hy,G.clean_gap hz hy hl c]
end Kernel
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem read_residue (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) :
    G.B ∣ Polynomial.C (z-y) * (G.reduced y hy).V + G.scale z * L := by
  have ha := G.compare_read hz hy hl z
  have hv := (G.reduced y hy).self T.h.family (T.sub hy) G.bdegree
  rw [(G.reduced z hz).self T.h.family (T.sub hz) G.bdegree,Lift.read] at ha
  rw [Lift.read] at hv
  refine ⟨f z - f y,?_⟩
  rw [map_sub]
  linear_combination -ha - hv
theorem scale_prime (hz : z ∈ t) (hb : G.B ∣ value z P) :
    IsCoprime G.B (G.scale z) := by
  have ha := (T.good z hz).rel.of_isCoprime_of_dvd_left hb
  have hh := ha.mul_right G.ratio_prime
  rw [G.scale_eq] at hh
  exact hh.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
theorem ratio_sites : NoSites G.ratio := by
  intro i
  have h := T.initial.sites i
  rw [C.dr,Polynomial.eval_mul] at h
  rw [ratio,Polynomial.eval_mul,eval_turn]
  exact mul_ne_zero (right_ne_zero_of_mul h) ((map_ne_zero σ).mpr (G.sites i))
theorem scale_sites (hz : z ∈ t) : NoSites (G.scale z) := by
  intro i
  have hc := (T.good z hz).nonvanishing i
  have hh := mul_ne_zero hc.2 (G.ratio_sites i)
  rw [←Polynomial.eval_mul,G.scale_eq,Polynomial.eval_mul] at hh
  exact right_ne_zero_of_mul hh
end Kernel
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
structure Minimal : Prop where
  common : ∀ c : K, G.B ∣ value c P
  minimal : ∀ J : Kernel C, (∀ c : K, J.B ∣ value c P) → G.B.natDegree ≤ J.B.natDegree
theorem minimum (C : Conductor T) : ∃ G : Kernel C, Minimal G := by
  have hx : ∃ n : ℕ, ∃ J : Kernel C,
      (∀ c : K, J.B ∣ value c P) ∧ J.B.natDegree = n := by
    obtain ⟨J,h⟩ := C.both
    exact ⟨_,J,h,rfl⟩
  obtain ⟨J,h,hj⟩ := Nat.find_spec hx
  exact ⟨J,h,fun V hv => hj.le.trans (Nat.find_min' hx ⟨V,hv,rfl⟩)⟩
variable {G : Kernel C}
theorem Minimal.unit (H : Minimal G) {N : Polynomial K} (hd : N ∣ G.B)
    (hg : ∀ z ∈ t, G.M * N ∣ T.g z - T.g w) : IsUnit N := by
  obtain ⟨V,hv⟩ := hd
  have hm : V ∣ G.B := ⟨N,hv.trans (mul_comm ..)⟩
  have hx : N * V ≠ 0 := hv ▸ G.b_ne
  let J : Kernel C := ⟨G.M * N,V,by rw [G.prod,hv,mul_assoc],hg,
    fun c => (map_dvd turn hm).trans (G.fixed c)⟩
  have hh : G.B.natDegree ≤ V.natDegree :=
    H.minimal J (fun c => hm.trans (H.common c))
  rw [hv,Polynomial.natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)] at hh
  rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree (left_ne_zero_of_mul hx),
    show N.natDegree = 0 by omega]
  rfl
theorem Minimal.coprime (H : Minimal G) (hz : z ∈ t) :
    IsCoprime G.B (G.scale z) :=
  G.scale_prime hz (H.common z)
theorem Minimal.remove (H : Minimal G) {N : Polynomial K} (hd : N ∣ G.B)
    (hz : z ∈ t) {L : Polynomial K} (hl : T.g z - T.g w = G.loss * L)
    (hv : N ∣ (G.reduced w T.center).V) : N ∣ L := by
  have hx := hd.trans (G.read_residue hz T.center hl)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-w)))
  rw [add_sub_cancel_left] at ha
  exact ((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
theorem Minimal.slope (H : Minimal G) :
    IsCoprime G.B (G.reduced w T.center).V := by
  apply EuclideanDomain.gcd_isUnit_iff.mp
  refine H.unit (EuclideanDomain.gcd_dvd_left _ _) (fun z hz => ?_)
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hh := H.remove (EuclideanDomain.gcd_dvd_left _ _) hz hq
    (EuclideanDomain.gcd_dvd_right _ _)
  rw [hq,loss,mul_assoc]
  exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
end Kernel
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
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem delta (hz : z ∈ t) (hy : y ∈ t) : G.loss ∣ T.g z - T.g y := by
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
  exact dvd_sub (G.loss_gap hz) (G.loss_gap hy)
variable {G : Kernel C} {N L : Polynomial K}
namespace Minimal
theorem vary (H : Minimal G) (hd : N ∣ G.B)
    (hy : y ∈ t) (hv : N ∣ (G.reduced y hy).V)
    (hz : z ∈ t) : G.M * N ∣ T.g z - T.g y := by
  obtain ⟨q,hq⟩ := G.delta hz hy
  have hx := hd.trans (G.read_residue hz hy hq)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-y)))
  rw [add_sub_cancel_left] at ha
  have hh := ((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
  rw [hq,loss,mul_assoc]
  exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
theorem vary_unit (H : Minimal G) (hd : N ∣ G.B)
    (hy : y ∈ t) (hv : N ∣ (G.reduced y hy).V) : IsUnit N := by
  refine H.unit hd (fun z hz => ?_)
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g w) (T.g y)]
  exact dvd_sub (H.vary hd hy hv hz) (H.vary hd hy hv T.center)
theorem residue_unit (H : Minimal G) (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y)
    (hl : T.g z - T.g y = G.loss * L) (hd : N ∣ G.B) (hn : N ∣ L) : IsUnit N := by
  have hx := hd.trans (G.read_residue hz hy hl)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hn (G.scale z))
  rw [add_sub_cancel_right] at ha
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
  obtain ⟨j,hj⟩ := (hu.dvd : Polynomial.C (z-y) ∣ 1)
  have hv := dvd_mul_of_dvd_left ha j
  rw [mul_right_comm,←hj,one_mul] at hv
  exact H.vary_unit hd hy hv
theorem residue_prime (H : Minimal G) (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y)
    (hl : T.g z - T.g y = G.loss * L) : IsCoprime G.B L := by
  apply EuclideanDomain.gcd_isUnit_iff.mp
  exact H.residue_unit hz hy hne hl (EuclideanDomain.gcd_dvd_left _ _)
    (EuclideanDomain.gcd_dvd_right _ _)
end Minimal
end Kernel
end Koala73.Slices.Orbit
end
end
