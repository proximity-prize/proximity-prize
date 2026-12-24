-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary026

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- ChallisCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {P Q R : Form3} {z w : K} {J : Finset I}
namespace Challis71
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
theorem restore (h : Marked u f t P Q R) (hf : Family u f s)
    (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J)
    (hj : J.card + widthPair P Q ≤ 33699) : describes f s P Q R := by
  intro z hz
  by_contra hn
  let L := value z P * f z + value z Q * primeMap f z - value z R
  have hd : L.natDegree ≤ 131071 + widthPair P Q := by
    have h₁ := (value_degree z P).trans (le_max_left (degreeOf 0 P) (degreeOf 0 Q))
    have h₂ := (value_degree z Q).trans (le_max_right (degreeOf 0 P) (degreeOf 0 Q))
    have hu := Soft.poly_bound hf z hz
    have hv : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hu
    refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ((value_degree z R).trans h.height))
    rw [add_comm 131071]
    exact (Polynomial.natDegree_add_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ hu))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₂ hv)))
  have hr : (zeros u f z \ J).card ≤ L.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (show L ≠ 0 from sub_ne_zero.mpr hn) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    have ht : defect u P Q R i = 0 := by
      by_contra h'
      exact hout (hJ i h')
    have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) -
      (u 0 i + z * u 1 i) = 0 from (mem_filter.mp hi).2)
    have he := mix_site h ht z z
    rw [mix_self] at he
    unfold L primeMap
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Soft.Twist.conjugate,ha,← he,sub_self]
  have hm : 176547 ≤ (zeros u f z).card := hf.mass z hz
  have hs := card_le_card_sdiff_add_card (s := zeros u f z) (t := J)
  omega
theorem restore_marked (h : Marked u f t P Q R) (hf : Family u f s)
    (hsize : 173495193024837437 ≤ s.card)
    (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J) (hj : J.card + widthPair P Q ≤ 33699) :
    ∃ S ⊆ s, s.card ≤ S.card + J.card*(1+p*1) ∧ Marked u f S P Q R := by
  have hd := restore h hf hJ hj
  let E (i : I) := s.filter fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0
  have hc : (J.biUnion E).card ≤ J.card*(1+p*1) :=
    card_biUnion_le_card_mul J E _ (fun i _ => precise_cost h i s)
  have hs : s.card ≤ (s \ J.biUnion E).card + J.card*(1+p*1) :=
    (card_le_card_sdiff_add_card (s := s) (t := J.biUnion E)).trans (Nat.add_le_add_left hc _)
  refine ⟨s \ J.biUnion E,sdiff_subset,hs,hf.sub sdiff_subset,?_,h.red,?_,
    fun z hz => hd z (mem_sdiff.mp hz).1⟩
  · rw [show 1+p*1 = 2130706434 by decide +kernel] at hs
    omega
  intro z hz i hi
  by_contra hbad
  have he : z ∈ E i := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi
    (hd z (mem_sdiff.mp hz).1),hbad⟩
  exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hJ i hbad,he⟩)
variable {T : Descent u f s t P Q R w} {C₀ : Conductor T}
theorem q_line (G : Kernel C₀) (z : K) :
    value z Q = value 0 Q + Polynomial.C z * (value 1 Q - value 0 Q) := by
  apply mul_right_cancel₀ G.ratio_ne
  rw [add_mul,mul_assoc (Polynomial.C z),sub_mul,G.scale_eq z,G.scale_eq 0,G.scale_eq 1,
    G.scale_linear z]
  ring
theorem p_line (G : Kernel C₀) (z : K) :
    value z P = value 0 P + Polynomial.C (σ z) * (value 1 P - value 0 P) := by
  have hC : turn (Polynomial.C z) = Polynomial.C (σ z) := Polynomial.map_C ..
  apply mul_right_cancel₀ (show turn (value w Q) ≠ 0 from
    Polynomial.map_ne_zero (T.good w T.center).right.1)
  rw [add_mul,mul_assoc (Polynomial.C (σ z)),sub_mul,aligned T.h z w,aligned T.h 0 w,
    aligned T.h 1 w,q_line G z,map_add turn,map_mul turn,map_sub turn,hC]
  ring
def linePoly (A B : Polynomial K) : Polynomial Form2 :=
  A.map MvPolynomial.C + Polynomial.C (MvPolynomial.X 0) * B.map MvPolynomial.C
theorem line_degree (A B : Polynomial K) (j : Fin 2) (l : ℕ) :
    degreeOf j ((linePoly A B).coeff l) ≤ if j = 0 then 1 else 0 := by
  rw [linePoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,
    Polynomial.coeff_map]
  exact (degreeOf_add_le ..).trans (max_le (by simp)
    ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem constant_map (A : Polynomial K) (z : K) :
    (A.map (MvPolynomial.C : K →+* Form2)).map (Twin.point z) = A := by
  rw [Polynomial.map_map,show (Twin.point z).comp MvPolynomial.C = RingHom.id K by
    ext c
    simp [Twin.point],Polynomial.map_id]
theorem read_line (A B : Polynomial K) (z : K) :
    (linePoly A B).map (Twin.point z) = A + Polynomial.C z * B := by
  rw [linePoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    constant_map,constant_map]
  simp [Twin.point]
theorem clear_of_tests (h : Marked u f s P Q R)
    {D Y₁ : Polynomial K} (hD : D ≠ 0) (hq : value z Q = D * Y₁)
    (h₀ : Polynomial.resultant (value z P) D (degreeOf 0 P) D.natDegree ≠ 0)
    (h₁ : Polynomial.resultant (value z P) Y₁ (degreeOf 0 P)
      (degreeOf 0 P-D.natDegree) ≠ 0) : Clear P Q z := by
  have hh := norm_identity h z
  have hpos := positive h
  have hy : Y₁ ≠ 0 := by
    intro hz
    apply h₁
    rw [hz,Polynomial.resultant_zero_right,zero_pow (by omega : degreeOf 0 P ≠ 0),zero_mul]
  have hn : value z Q ≠ 0 := hq.trans_ne (mul_ne_zero hD hy)
  have hp : value z P ≠ 0 := by
    intro hz
    apply (cycle_height (neg_ne_zero.mpr hn) 6).1
    rw [← hh,hz,cycleProd,zero_mul]
  have he := (cycle_height hp 6).2
  rw [hh,(cycle_height (neg_ne_zero.mpr hn) 6).2,Polynomial.natDegree_neg] at he
  have hm : (value z Q).natDegree = D.natDegree + Y₁.natDegree := by
    rw [hq,Polynomial.natDegree_mul hD hy]
  have htop : (value z P).natDegree = degreeOf 0 P := by
    apply le_antisymm (value_degree z P)
    by_contra! hlt
    exact h₁ (Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega))
  have hy' : Y₁.natDegree = degreeOf 0 P - D.natDegree := by omega
  have hq' : (value z Q).natDegree = degreeOf 0 Q := by
    rw [← equal_degree h]
    omega
  refine ⟨⟨⟨hp,htop⟩,⟨hn,hq'⟩,hh⟩,?_⟩
  rw [hq]
  apply IsCoprime.mul_right
  · by_contra hbad
    apply h₀
    rw [← htop]
    exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
  by_contra hbad
  apply h₁
  rw [← hy',← htop]
  exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
theorem roots_bound (H : Form2) (φ : K → K) (hi : Function.Injective φ)
    (hn : Twin.point (φ w) H ≠ 0) (S : Finset K) :
    (S.filter fun z => Twin.point (φ z) H = 0).card ≤ degreeOf 0 H + p * degreeOf 1 H := by
  have he : encode H ≠ 0 := by
    intro hz
    apply hn
    rw [← Twin.point_eq,RingHom.comp_apply,hz,map_zero]
  refine le_trans ?_ (encode_degree H)
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he hi.injOn
  intro z hz
  change ((Polynomial.evalRingHom (φ z)).comp encode) H = 0
  rw [Twin.point_eq]
  exact (mem_filter.mp hz).2
theorem clear_cost (G : Kernel C₀) (S : Finset K) :
    ∃ U ⊆ S, S.card ≤ U.card +
      ((degreeOf 0 P - G.B.natDegree)*(1+p*1) + 2*G.B.natDegree) ∧
      ∀ z ∈ U, Clear P Q z := by
  let D := turn G.B
  have hD : D ≠ 0 := Polynomial.map_ne_zero G.b_ne
  have hb : D.natDegree = G.B.natDegree := turn_degree _
  let e := degreeOf 0 P
  let m := e-D.natDegree
  let A := value 0 P
  let B := value 1 P - A
  obtain ⟨U,hU⟩ := G.fixed 0
  obtain ⟨V,hV⟩ := G.fixed 1
  let Y₁ := fun z : K => U + Polynomial.C z * (V-U)
  have hq (z : K) : value z Q = D*Y₁ z := by
    rw [q_line G z,hU,hV]
    unfold D Y₁
    ring
  let H₀ := (linePoly A B).resultant (D.map MvPolynomial.C) e D.natDegree
  let H₁ := (layers P).resultant (linePoly U (V-U)) e m
  have he₀ (z : K) :
      Twin.point (σ z) H₀ = Polynomial.resultant (value z P) D e D.natDegree := by
    unfold H₀
    rw [← Polynomial.resultant_map_map,constant_map,read_line]
    exact congrArg (fun X₁ => Polynomial.resultant X₁ D e D.natDegree) (p_line G z).symm
  have he₁ (z : K) : Twin.point z H₁ = Polynomial.resultant (value z P) (Y₁ z) e m := by
    unfold H₁
    rw [← Polynomial.resultant_map_map,read_line,value_apply]
  have hw := T.good w T.center
  have htop : (value w P).natDegree = e := hw.left.2
  have hy : Y₁ w ≠ 0 := right_ne_zero_of_mul ((hq w).symm.trans_ne hw.right.1)
  have hy' : (Y₁ w).natDegree = m := by
    have hh := hw.right.2
    rw [hq,Polynomial.natDegree_mul hD hy,← equal_degree T.h] at hh
    unfold m e
    omega
  have hr : IsCoprime (value w P) (D * Y₁ w) := by rw [← hq]; exact hw.rel
  have hn₀ : Twin.point (σ w) H₀ ≠ 0 := by
    rw [he₀,← htop]
    exact fun hn => (Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_left
  have hn₁ : Twin.point (id w) H₁ ≠ 0 := by
    rw [id_eq,he₁,← htop,← hy']
    exact fun hn => (Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_right
  obtain ⟨ha,hb',_⟩ := affine T.h
  have h₀ (j : Fin 2) : degreeOf j H₀ ≤ D.natDegree * (if j=0 then 1 else 0) := by
    refine (bound_result j (linePoly A B) (D.map MvPolynomial.C) e D.natDegree
      (if j=0 then 1 else 0) 0 (line_degree A B j)
      (fun l => by rw [Polynomial.coeff_map]; simp)).trans ?_
    rw [mul_zero,zero_add]
  have h₁ : degreeOf 0 H₁ ≤ e := by
    refine (bound_result 0 (layers P) (linePoly U (V-U)) e m 0 1
      (fun l => (degreeOf_coeff_finSuccEquiv P 0 l).trans ha.le)
      (line_degree U (V-U) 0)).trans ?_
    simp
  have h₂ : degreeOf 1 H₁ ≤ m := by
    refine (bound_result 1 (layers P) (linePoly U (V-U)) e m 1 0
      (fun l => (degreeOf_coeff_finSuccEquiv P 1 l).trans hb')
      (line_degree U (V-U) 1)).trans ?_
    simp
  let bad₀ := S.filter fun z => Twin.point (σ z) H₀ = 0
  let bad₁ := S.filter fun z => Twin.point z H₁ = 0
  have hd₀ : bad₀.card ≤ D.natDegree := by
    refine (roots_bound H₀ σ σ.injective hn₀ S).trans ?_
    have h₃ : degreeOf 0 H₀ ≤ D.natDegree := by simpa using h₀ 0
    have h₄ : degreeOf 1 H₀ = 0 := by simpa using h₀ 1
    rw [h₄,mul_zero,add_zero]
    exact h₃
  have hd₁ : bad₁.card ≤ e+p*m :=
    (roots_bound H₁ id Function.injective_id hn₁ S).trans
      (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂))
  refine ⟨S \ (bad₀ ∪ bad₁),sdiff_subset,?_,?_⟩
  · have hsize := card_le_card_sdiff_add_card (s := S) (t := bad₀ ∪ bad₁)
    have hbound := (card_union_le bad₀ bad₁).trans (Nat.add_le_add hd₀ hd₁)
    have hdeg : D.natDegree ≤ e := by
      have hval := hw.right.2
      rw [hq,Polynomial.natDegree_mul hD hy,← equal_degree T.h] at hval
      unfold e
      omega
    have hz : e = m + G.B.natDegree := by unfold m; omega
    have htotal : D.natDegree + (e + p*m) =
        (e - G.B.natDegree) * (1+p*1) + 2*G.B.natDegree := by
      rw [hb,hz,Nat.add_sub_cancel]
      ring
    exact hsize.trans (Nat.add_le_add_left (hbound.trans_eq htotal) _)
  intro z hz
  have hn := (mem_sdiff.mp hz).2
  have hs := (mem_sdiff.mp hz).1
  refine clear_of_tests T.h hD (hq z) ?_ ?_
  · have hz' : Twin.point (σ z) H₀ ≠ 0 :=
      fun he => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩)))
    rw [he₀] at hz'
    exact hz'
  · have hz' : Twin.point z H₁ ≠ 0 :=
      fun he => hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he⟩)))
    rw [he₁] at hz'
    exact hz'
end Challis71
end Koala73.Slices.Orbit
end
end

/- ChallisGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid71
open Finset Koala73.Trim
end Koala73.Slices.Orbit.Sail.ChallisGrid71
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
def Present (r : I → K) (g : Decoders) (t : Finset K) (S : Finset I) : Prop :=
  ∀ z ∈ t, 178469 ≤ (S ∩ marks r (g z)).card
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
variable {J : Type} {x : K → J → Generic} {B : Screen.Forms J} {G : ℕ → Screen.Forms J}
def level (d : ℕ) := (178469-d)*(178469-d)
def price (e m n : ℕ) := 178469*(e*m + spanCost e*n)
def priced (d e m n : ℕ) := price e m n + level d*(m+n)
theorem error_eq (h : OnCurve x g u B G d) {z : K} (hz : z ∈ sees x B u)
    (hd : (g z).natDegree ≤ d) :
    errors S (readErrors d r B G) (x z) = S \ marks r (g z) := by
  obtain ⟨hu,hb⟩ := mem_filter.mp hz
  ext i
  simp only [errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
    Screen.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ baseF.injective),
    sub_eq_zero,not_false_eq_true]
theorem separate (hg : Packet r g t d) {y z : K} (hz : z ∈ t) (hy : y ∈ t)
    (hne : g z ≠ g y) {H : Finset I} (hs : H ⊆ S ∩ marks r (g y)) (hc : H.card = 178469) :
    178469-d ≤ (H ∩ (S \ marks r (g z))).card := by
  have hp : (H ∩ marks r (g z)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
      P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).2).2,
      (mem_filter.mp (mem_inter.mp (hs (mem_inter.mp hi).1)).2).2,sub_self]
  have hh := hp.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hg.degree _ hz) (hg.degree _ hy)))
  have he : H ∩ (S \ marks r (g z)) = H \ marks r (g z) := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_inter.mp (hs h.1)).1,h.2⟩⟩
  rw [he]
  have := card_sdiff_add_card_inter H (marks r (g z))
  omega
theorem active (hg : Packet r g t d) (hp : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty) :
    ∃ e, e+178469 ≤ S.card ∧ ∃ z ∈ sees x B u, ∃ q : Screen.Forms J, eval (x z) q ≠ 0 ∧
      (∀ (w : J → ℕ) m n, WeightCap w n B → (∀ l ≤ d, WeightCap w (m+l*n) (G l)) →
        WeightCap w (price e m n) q) ∧
      ∀ y ∈ sees x B u, g y ≠ g z → q ∈ thick (x y) (level d) := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (sees x B u) (fun y => (S \ marks r (g y)).card) hn
  have ht : ∀ y ∈ sees x B u, y ∈ t := fun _ hy => hs (mem_filter.mp hy).1
  have hh : ∀ y ∈ sees x B u, errors S (readErrors d r B G) (x y) = S \ marks r (g y) :=
    fun y hy => error_eq h hy (hg.degree y (ht y hy))
  have hmass := hp _ (ht _ hz)
  obtain ⟨H,hH,hc⟩ := exists_subset_card_eq hmass
  have he : (S \ marks r (g z)).card + 178469 ≤ S.card := by
    have := card_sdiff_add_card_inter S (marks r (g z))
    omega
  have hcount : (S \ marks r (g z)).card + d + (178469-d) ≤ S.card := by omega
  have hsep : Disjoint H (errors S (readErrors d r B G) (x z)) := by
    rw [hh _ hz]
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
  obtain ⟨q,hq,hq',hq''⟩ := Window.cycle (c:=baseF ∘ r) (G:=G) (B:=B)
    shift_inj (fun i _ => shift_ne i)
    (congrArg Finset.card (hh z hz) : (errors S (readErrors d r B G) (x z)).card =
      (S \ marks r (g z)).card)
    (mem_filter.mp hz).2 (by decide : 0 < 178469) (Nat.sub_le 178469 d) hcount hc
    (hH.trans inter_subset_left) hsep
  refine ⟨_,he,z,hz,q,hq,hq',?_⟩
  intro y hy hne
  unfold readErrors at hh
  refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
  · rw [hh y hy]
    exact hm y hy
  rw [hh y hy]
  exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem capture (hg : Packet r g t d) (hpres : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty)
    (hv : ∀ z, ∃ y ∈ sees x B u, g y ≠ g z)
    (j : J) (hx : ∀ z, x z j = toGeneric (g z))
    (P : Ideal (Screen.Forms J)) (hp : P.IsPrime)
    (hon : ∀ {q}, q ∈ P → ∀ {z}, z ∈ u → eval (x z) q = 0) :
    ∃ e, e+178469 ≤ S.card ∧ ∃ q : Screen.Forms J, q ∉ P ∧ (∀ z ∈ u, q ∈ thick (x z) (level d)) ∧
      ∀ (w : J → ℕ) m n, w j ≤ m → WeightCap w n B →
      (∀ l ≤ d, WeightCap w (m+l*n) (G l)) → WeightCap w (priced d e m n) q := by
  obtain ⟨e,he,z,hz,q,hq,hw,hm⟩ := ChallisGrid71.active hg hpres hd hs h hn
  let f := (MvPolynomial.X j - C (x z j)) * B
  refine ⟨e,he,q * f ^ (level d), ?_, ?_, ?_⟩
  · intro ht'
    have hf := hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
      (fun hh => hq (hon hh (mem_filter.mp hz).1)))
    obtain ⟨y,hy,hy'⟩ := hv z
    have hyz := hon hf (mem_filter.mp hy).1
    unfold f at hyz
    rw [map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
    exact hy' (injGeneric (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
  · intro y hy
    by_cases hf : eval (x y) f = 0
    · have hu : f ∈ thick (x y) 1 := by rw [thick_one,aeval_eq_eval,hf]
      exact Ideal.mul_mem_left _ _ (thick_pow (x y) _ (Ideal.pow_mem_pow hu _))
    have ht' : eval (x y) B ≠ 0 :=
      fun hb => hf (by unfold f;rw [map_mul,hb,mul_zero])
    have hne : g y ≠ g z :=
      fun hh => hf (by unfold f;rw [map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
    exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
  intro w m n hj hb hG
  have hl : WeightCap w m (MvPolynomial.X j - C (x z j)) :=
    ((WeightCap.var (w:=w) _).mono hj).sub ((WeightCap.const _).mono (Nat.zero_le _))
  exact (hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
end
end Koala73.Slices.Orbit.Sail.ChallisGrid71
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Sail.ChallisGrid71
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
end Sail.ChallisGrid71
end Koala73.Slices.Orbit
end
end

/- HemlockGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock71
open Finset Koala73.Trim
theorem load_cost : width 77 242 (count 77 185) = 18068114 := by
  have hh := charged (W:=77) (B:=242) (m:=185)
  rw [show tally 77 (debit 77 242 185) = 36136228 by decide +kernel] at hh
  omega
theorem zero_degree : width 77 242 (supply (185*178469) 0) = 10533024288020 := by
  have hh := earned (E:=185*178469) (d:=0) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178469) 0) = 21066048576040 by decide +kernel] at hh
  omega
theorem one_degree : width 77 242 (supply (185*178469) 1) = 10532979748200 := by
  have hh := earned (E:=185*178469) (d:=1) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178469) 1) = 21065959496400 by decide +kernel] at hh
  omega
theorem slope_cost (d : ℕ) :
    10533024288020 ≤ width 77 242 (supply (185*178469) d) + d*44539820 := by
  have hstep (i b c : ℕ) (hi : i+b+c ≤ 185*178469) :
      supply (185*178469) 0 i b c + d*supply (185*178469) 1 i b c ≤
        supply (185*178469) d i b c + d*supply (185*178469) 0 i b c := by
    unfold supply
    rw [zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left d (by omega : i+b+c ≤ 185*178469+(b+2*c))
    omega
  have hh : width 77 242 (supply (185*178469) 0) + d*width 77 242 (supply (185*178469) 1) ≤
      width 77 242 (supply (185*178469) d) + d*width 77 242 (supply (185*178469) 0) := by
    simp only [width,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro c hc
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hc
    have := mem_range.mp hb
    have := mem_range.mp hi
    exact hstep i b c (by omega)
  rw [zero_degree,one_degree] at hh
  omega
theorem site_price {n d : ℕ} (hd : d ≤ 135438) (hs : n+d ≤ 384530) :
    n * width 77 242 (count 77 185) < width 77 242 (supply (185*178469) d) := by
  rw [load_cost]
  have := slope_cost d
  omega
end Koala73.Slices.Orbit.Sail.Hemlock71
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
open ChallisGrid71 (Present)
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
theorem shortened (h : Packet r g t d) (hm : Present r g t S)
    (hd : 131248 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 384530) :
    ∃ (V : Cloud g t), ∃ i p, Regular V i p := by
  let x : ↥S → K := fun i => P1.node i.val
  let y : ↥S → K := fun i => r i.val
  have hx : Function.Injective x := fun i j h => Subtype.ext (P1.node.injective h)
  obtain ⟨p,hp,hc,hv⟩ := Trim.equation (m:=185) (n:=178469) (d:=d) (W:=77) (B:=242)
    x y hx (by omega) (by decide) (by decide)
    (by rw [Fintype.card_coe]; exact site_price hu hs)
  have hh := fee_simple hc
  have ht (z : K) (hz : z ∈ t) : eval (jet g z) p = 0 := by
    let H : Finset ↥S := univ.filter fun i => i.val ∈ marks r (g z)
    apply hv _ (h.degree z hz) H
    · have ha : S ∩ marks r (g z) ⊆ H.image Subtype.val := by
        intro i hi
        obtain ⟨hi,hj⟩ := mem_inter.mp hi
        exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
      exact (hm z hz).trans ((card_le_card ha).trans card_image_le)
    intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  obtain ⟨V⟩ := sample h hp hh ht
  have he : gen p ∈ V.locus := by
    apply V.identity (hh.mapped toGeneric) (by decide)
    intro z hz
    rw [to_curve,ht z (V.sub hz),map_zero]
  exact ⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hp)
    he hh _ le_rfl⟩
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
theorem quote_ok {e : ℕ} (he : e+178469 ≤ S.card)
    (hd : 131248 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 384530) :
    ChallisGrid71.priced d e 18634 37268 < Sail.budget * ChallisGrid71.level d := by
  have hr : 3*(e+1) ≤ 5*(178469-d) := by omega
  have ht : 9*(e*e)+18*e+9 ≤ 25*ChallisGrid71.level d := by
    calc
      _ = 3*(e+1)*(3*(e+1)) := by ring
      _ ≤ 5*(178469-d)*(5*(178469-d)) := Nat.mul_le_mul hr hr
      _ = 25*ChallisGrid71.level d := by unfold ChallisGrid71.level; ring
  have hh := span_le e
  have hp : 0 < ChallisGrid71.level d := by
    unfold ChallisGrid71.level
    exact Nat.mul_pos (by omega) (by omega)
  unfold ChallisGrid71.priced ChallisGrid71.price Sail.budget
  omega
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
theorem exclude (h : Regular V i p) (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 131248 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 384530) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G d :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by omega)) hz
  have hx (z : K) : atJet g z 0 = toGeneric (g z) := by
    change toGeneric (jet g z 0) = _
    rw [jet0]
  obtain ⟨e,he,q,hn,hq,hw⟩ := ChallisGrid71.capture hg hp (by omega) V.sub
    hv (has_live h) (varied h) 0 hx V.locus V.prime (fun hy _ hz => V.on hy hz)
  have hc : Bound (ChallisGrid71.priced d e 18634 37268) q := by
    intro k
    exact hw (cost k) 18634 37268 (by unfold cost colour; split <;> simp [wt]) (gate_cost h k)
      (fun _ _ => reader_cost h le_rfl k)
  obtain ⟨Q,hQ,hgQ⟩ := lift_cost hc V.c
  have hm := V.dense.graph_mod V.one_lt V.large Q
  rw [hgQ] at hm
  have hpos : 0 < ChallisGrid71.level d := by
    unfold ChallisGrid71.level
    exact Nat.mul_pos (by omega) (by omega)
  apply hn
  have hr : Q ∈ V.P := by
    refine V.dense.impose_relative V.pay_pos hpos hm ?_ ?_
    · intro x hu'
      obtain ⟨z,hz,y,rfl,hh⟩ := V.labelled x hu'
      change pull wt V.c q ∈ (thick (segPoint group y) (ChallisGrid71.level d)).comap (lineLift group)
      refine seg_back_thick (b:=group) (x:=y) (n:=ChallisGrid71.level d) (thick_pull wt V.c y ?_)
      rw [hh]
      exact hq z hz
    · exact_mod_cast hQ.trans_lt (quote_ok he hd hu hs)
  change lineLift group (pull wt V.c q) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hr hm
theorem grid (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 131248 ≤ d) (hu : d ≤ 135438) : 384530 < S.card+d := by
  by_contra! hs
  obtain ⟨V,i,p,h⟩ := shortened hg hp hd hu hs
  exact Hemlock71.exclude h hg hp hd hu hs
end
end Koala73.Slices.Orbit.Sail.Hemlock71
end
end

/- HemlockTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock71
open Koala73.Polar
def scan (b u q : ℕ) : Bool :=
  (List.range 55).all fun k => (List.range (55-k)).all fun j =>
    decide (k*(k*(249092+(u-4368)) + 2*b*k + 2*k*(39*178469-j*(131071-u))
      - k*k*(131071-u) - 249092*Quota71.loss k (39-j)) ≤ q)
theorem below {b a e v u q : ℕ} (hl : 4368 ≤ b) (hb : b ≤ v)
    (ht : b+a+e ≤ u) (h : scan v u q = true) :
    Pin71.Quota 54 39 (249092+a+e) b 178469 (131071+b-a-2*b) q := by
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
  apply Nat.mul_le_mul_left
  have hz := Nat.mul_le_mul_left k (show 249092+a+e ≤ 249092+(u-4368) by omega)
  have hx := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have hy := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178469))
  have hw := Nat.mul_le_mul_left (k*k) hd
  have hn := Nat.mul_le_mul_right (Quota71.loss k (39-j)) (show 249092 ≤ 249092+a+e by omega)
  omega
theorem first : scan 4368 4368 2672869600 = true := by decide +kernel
theorem second : scan 4380 4380 2674232800 = true := by decide +kernel
theorem third : scan 4600 4600 2699224800 = true := by decide +kernel
theorem fourth : scan 5296 10416 3354349277 = true := by decide +kernel
end Koala73.Slices.Orbit.Hemlock71
end
end

/- HemlockRate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock71
open Finset Koala73.Polar
theorem toll_c (n H : ℕ) : toll 54 H n 39 0 = 780*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 39, (39-i.val)) = 780 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 54*p ≤ H) :
    feeFast 54 H b 54 p = 1485*b*(H+1)+27720*b*p :=
  fast_exact (t:=26235) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    55*E*(H+1) ≤ supply 54 E d H+1485*d*(H+1) :=
  supply_floor (M:=54) (by decide +kernel) E d H
theorem room_enough (b a e H : ℕ)
    (hh : 54*2130706433 ≤ H)
    (hc : 780*(249092+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
       (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
        55*(39*178469+108*b)*(H+1)) :
    fastSpace 54 (39*178469+108*b) (131071+b-a) H (249092+a+e) 39 b 54 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
abbrev Covers (b a e H q : ℕ) := Pin71.Profile 2130706433 Box71.fieldSize73
  173268438984718289 (249092+a+e) b 178469 (131071+b-a) 39 54
  (39*178469+108*b) H 500000000 q
theorem profile {b a e : ℕ} (hb : 4368 ≤ b) (hu : b ≤ 5296)
    (hd : 131248 ≤ 131071+b-a) (he : e ≤ 1) (hz : e=0 ∨ 5234 ≤ b) : ∃ H q, Covers b a e H q := by
  have ht : b+a+e ≤ 10416 := by omega
  by_cases h₃ : 4601 ≤ b+a
  · refine ⟨540000000000,3354349277,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb hu ht fourth,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  have he₀ : e=0 := by omega
  subst e
  by_cases h₂ : 4381 ≤ b+a
  · refine ⟨685000000000,2699224800,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) third,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases h₁ : 4369 ≤ b+a
  · refine ⟨695500000000,2674232800,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) second,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨696730000000,2672869600,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) first,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Slices.Orbit.Hemlock71
end
end

/- HemlockLarge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock71
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {S : Finset I}
theorem restrict_works {P : Post K} {c : ℕ} {Y₀ : Finset K}
    (h : Works P c arena t g) (hy : Y₀ ⊆ arena) : Works P c Y₀ t g := by
  have hw : nodes Y₀ ∣ nodes arena := prod_dvd_prod_of_subset _ _ _ hy
  exact ⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem on_grid (h : Chord r g t B V F a w)
    (hp : ∀ z ∈ t, 178469 ≤ (S ∩ marks r (g z)).card)
    {Y₀ L : Finset K} (hy : S.image (P1.node : I → K) ⊆ Y₀) (hl : L ⊆ t) :
    ∃ U : Polynomial K, Instance Y₀ U g L 178469 (131071+B.natDegree-a) := by
  let U := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨U,h.inj.mono hl,fun z hz => h.degree z (hl hz),?_⟩
  intro z hz
  let T := S ∩ marks r (g z)
  refine ⟨T.image (P1.node : I → K),(image_mono _ (show T ⊆ S from inter_subset_left)).trans hy,?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact hp z (hl hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (mem_inter.mp hj).2).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem large_pole {e : ℕ} (h : Chord r g t B V F a w)
    (ht : 173268438984718289 ≤ t.card)
    (hp : ∀ z ∈ t, 178469 ≤ (S ∩ marks r (g z)).card)
    (hb : 4368 ≤ B.natDegree) (hb' : B.natDegree ≤ 5296)
    (hd : 131248 ≤ 131071+B.natDegree-a)
    (he : e ≤ 1) (hz : e=0 ∨ 5234 ≤ B.natDegree)
    (hs : S.card ≤ 249092+a+e) : False := by
  have hi : S.image (P1.node : I → K) ⊆ arena := image_mono _ (subset_univ S)
  have hn : 249092+a+e ≤ arena.card := by rw [size_arena]; omega
  obtain ⟨Y₀,hy,hy',hc⟩ := exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  obtain ⟨U,hU⟩ := on_grid h hp hy hl
  obtain ⟨H,q,hq⟩ := profile hb hb' hd he hz
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hq' : Pin71.Profile p (Fintype.card K) L.card Y₀.card
      (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a)
      39 54 (39*178469+108*B.natDegree) H 500000000 q := by
    rw [hv,hcard,hc]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (restrict_works (h.primary_works hl) hy')
    (restrict_works (h.secondary_works hl) hy') h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 54) hT hq'
end Koala73.Slices.Orbit.Hemlock71
end
end

/- HemlockFinal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock71
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
theorem joint {r : I → K} {F : Decoders} {B V : Polynomial K} {a : ℕ}
    (h : Chord r g t B V F a w) (ht : 173268438984718289 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (zeros u f z).card)
    (hx : ∀ z ∈ t, zeros u f z ⊆ marks r (g z))
    (ho : ∀ z ∈ t, zeros u f z ⊆ univ \ J) :
    J.card + a ≤ 13051 ∧ B.natDegree ≤ 5296 ∧ (B.natDegree ≤ 5233 ∨ J.card + a ≤ 13050) := by
  have hmass (z : K) (hz : z ∈ t) : 178469 ≤ (marks r (g z)).card :=
    (hm z hz).trans (card_le_card (hx z hz))
  have hb := h.pole_slack71 (by omega) hmass
  have hd := Dune71.floor h.toPacket ht hmass
  have hp : Sail.ChallisGrid71.Present r g t (univ \ J) := by
    intro z hz
    exact (hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
  let e := if B.natDegree ≤ 5233 then 0 else 1
  have he : (e=0 ∧ B.natDegree ≤ 5233) ∨ (e=1 ∧ 5234 ≤ B.natDegree) := by
    unfold e
    split <;> omega
  suffices J.card + a + e ≤ 13051 by omega
  by_contra! hj
  have hlen : (univ \ J).card ≤ 249092+a+e := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    omega
  by_cases hbig : 4368 ≤ B.natDegree
  · exact large_pole (S:=univ \ J) h ht hp hbig hb hd (by omega) (by omega) hlen
  have ht' := Sail.Hemlock71.grid h.toPacket hp hd (by omega)
  omega
end Hemlock71
end Koala73.Slices.Orbit
end
end

/- TarnTest71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Tarn
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Window Inlet71
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem missing_test {T : Finset ι} {x : σ → k} {e : ℕ}
    (hv : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (ht : e+9800+d ≤ T.card) (hb : eval x B ≠ 0)
    (H : Finset ι) (he : ∀ i ∈ T, eval x (tests d v r B G i) = 0 ↔ i ∈ H) :
    (mat d e (min e 9800) T v r B G).det ∈ thick x (e - (T \ H).card) ∧
    ((T \ H).card = e → eval x (mat d e (min e 9800) T v r B G).det ≠ 0) := by
  have he' : T.filter (fun i => eval x (tests d v r B G i) ≠ 0) = T \ H := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    exact and_congr_right fun hi => not_congr (he i hi)
  constructor
  · by_cases heq : (T \ H).card ≤ e
    · apply local_order hv hn (min_le_left ..) (by omega) hb
      rw [he']
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact in_thick.mpr fun _ h => by omega
  · intro heq
    have hs := congrArg (eval x)
      (Inlet71.scale (e:=e) (k:=min e 9800) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
    rw [map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
    intro h
    rw [h,mul_zero] at hs
    refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
    rw [←heq,←he']
    congr 1
    exact filter_congr fun i hi => by simp [twist,pow_ne_zero _ (hn i hi)]
theorem test_weight (v r : ι → k) (hv : Function.Injective v)
    (hn : ∀ i ∈ S, v i ≠ 0) (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    {T : Finset ι} (ht : T ⊆ S)
    {e : ℕ} (hsize : e+9800+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
    ∃ g : R, g ∉ P ∧ WeightCap w (e*m+spanCost (e-min e 9800)*n) g ∧
      ∀ y ∈ c, g ∈ thick (j y) (e - (T \ A y).card) := by
  have hi (y : «Z») (hy : y ∈ c) :=
    missing_test hv (fun i h => hn i (ht h)) hsize (hb y hy)
      (A y) (v := v) (r := r) (G := G) (fun i h => he y hy i (ht h))
  exact ⟨_,fun hh => (hi z hz).2 hmiss (hon _ hh z hz),Inlet71.price (min_le_left ..) hc hg,fun y hy => (hi y hy).1⟩
end Koala73.Geometry.Tarn
end
end

/- TarnMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit (p : ℚ) :=
  if p ≤ μ then ρ*(p-μ) else if p ≤ Λ then ρ*(p-μ)/(1-p) else p-μ
def debit (p : ℚ) := η₀ * max (p - Λ) 0
def loss (p : ℚ) := max (μ-p) 0
theorem average {p : ℚ} (hl : 0 ≤ p) (hp : p ≤ 1) :
    ρ*(p-μ) ≤ (1-p)*credit p + p*debit p := by
  unfold credit debit
  split_ifs with h h'
  · rw [max_eq_right (by linarith : p-Λ ≤ 0)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : p-Λ ≤ 0),mul_div_cancel₀ _ (by linarith : 1-p ≠ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ p-Λ)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-Λ) (by linarith : 0 ≤ η₀*p-(p-μ))]
theorem credit_low {p : ℚ} (h : p ≤ μ) : credit p = -ρ * loss p := by
  rw [credit,ite_eq_left h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
  ring
theorem credit_bound (p : ℚ) : credit p ≤ p-μ+Λ*loss p := by
  by_cases h : p ≤ μ
  · rw [credit_low h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
    linarith
  rw [loss,max_eq_right (by linarith : μ-p ≤ 0),mul_zero,add_zero,credit,ite_eq_right h]
  split_ifs with h'
  · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-μ) (by linarith : 0 ≤ Λ-p)]
  · exact le_rfl
theorem credit_l {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : p ≤ t) :
    (1-t)*credit p ≤ ρ*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t)
      (by linarith : ρ*(p-μ) ≤ 0)
    linarith
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    linarith
  · linarith
theorem credit_r {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : t ≤ p) :
    (1-t)*credit p ≤ α₀*(p-μ)-(Λ-μ)*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have : p = μ := by linarith
    have : t = μ := by linarith
    subst p t
    norm_num
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Λ-p) (by linarith : 0 ≤ p-t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t-μ) (by linarith : 0 ≤ p-Λ)]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 72/1000)
    (hl : 0 ≤ l) (hl' : l ≤ 15/100)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-9800/N₀)^2+ε₀) :
    r+u < 402/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hl,mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 15/100)
    (hv : (141300/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+202/1000*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 402/1000*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 72/1000) (hy : 0 ≤ y)
    (hr : r < 402/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((141300/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+202/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (141300/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def frac (s : Finset ι) : ℚ := s.card / N₀
def part (s : Finset ι) (f : ι → ℚ) : ℚ := (∑ i ∈ s, f i) / N₀
theorem frac_nonneg (s : Finset ι) : 0 ≤ frac s := by unfold frac; positivity
theorem frac_sdiff (h : s ⊆ b) : frac (b \ s) = frac b - frac s := by
  unfold frac
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff (h : s ⊆ b) (f : ι → ℚ) : part (b \ s) f = part b f - part s f := by
  unfold part
  rw [sum_sdiff_eq_sub h,sub_div]
theorem part_const (s : Finset ι) (q : ℚ) : part s (fun _ => q) = frac s * q := by
  unfold part frac
  rw [sum_const,nsmul_eq_mul]
  ring
theorem part_add (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i + g i) = part s f + part s g := by
  unfold part
  rw [sum_add_distrib,add_div]
theorem part_sub (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i - g i) = part s f - part s g := by
  unfold part
  rw [sum_sub_distrib,sub_div]
theorem part_mul (s : Finset ι) (q : ℚ) (f : ι → ℚ) :
    part s (fun i => q * f i) = q * part s f := by
  unfold part
  rw [← mul_sum,mul_div_assoc]
theorem part_mono (h : ∀ i ∈ s, f i ≤ g i) : part s f ≤ part s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset (h : s ⊆ b) (hf : ∀ i ∈ b, 0 ≤ f i) : part s f ≤ part b f :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _ => hf i hi) (by norm_num)
theorem part_pos (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ part s f :=
  div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr (h : ∀ i ∈ s, f i = g i) : part s f = part s g := by
  unfold part
  rw [sum_congr rfl h]
theorem pick_bottom (p : ι → ℚ) {k : ℕ} (hk : 0 < k) (h : k ≤ b.card) :
    ∃ s ⊆ b, s.card = k ∧ ∃ t : ℚ, (∀ i ∈ s, p i ≤ t) ∧ (∀ i ∈ b \ s, t ≤ p i) := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image (b.powersetCard k) (fun r => ∑ i ∈ r, p i)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hs,hk'⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p (card_pos.mp (by omega))
  refine ⟨s,hs,hk',p j,hmax,fun i hi => ?_⟩
  obtain ⟨hib,his⟩ := mem_sdiff.mp hi
  have hi' : i ∉ s.erase j := fun ht => his (mem_of_mem_erase ht)
  have ht : insert i (s.erase j) ∈ b.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
    rw [card_insert_of_notMem hi',card_erase_of_mem hj]
    omega
  specialize hmin _ ht
  rw [sum_insert hi'] at hmin
  linarith [sum_erase_add s p hj]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 22/100) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ η₀ * part b f ≤ part s f := by
  by_cases hb : b.card = 0
  · rw [card_eq_zero.mp hb] at *
    exact ⟨∅,Subset.rfl,by norm_num [frac],by simp [part]⟩
  let k := (681*b.card + 999)/1000
  have hk : 0 < k := by unfold k; omega
  obtain ⟨s,hs,hc,t,hs',ho'⟩ := pick_bottom (fun i => -f i) hk (b := b) (by unfold k; omega)
  have hs1 : 681*b.card ≤ 1000*s.card := by unfold k at hc; omega
  have hs2 : 1000*s.card ≤ 681*b.card + 999 := by unfold k at hc; omega
  have hs3 : 681*(b.card : ℚ) ≤ 1000*s.card := by exact_mod_cast hs1
  have hs4 : 1000*(s.card : ℚ) ≤ 681*b.card + 999 := by exact_mod_cast hs2
  have hq : η₀ * frac b ≤ frac s := by unfold frac; linarith
  refine ⟨s,hs,by unfold frac at *; linarith,?_⟩
  let r := max (-t) 0
  have h1 : part s (fun _ => r) ≤ part s f := part_mono fun i hi =>
    max_le (by linarith [hs' i hi]) (hf i (hs hi))
  have h2 : part (b \ s) f ≤ part (b \ s) (fun _ => r) := part_mono fun i hi =>
    le_max_of_le_left (by linarith [ho' i hi])
  rw [part_const] at h1
  rw [part_const,part_sdiff hs,frac_sdiff hs] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _ : 0 ≤ r)]
def hot (p : ι → ℚ) (b : Finset ι) := b.filter fun i => Λ < p i
theorem remove_hot (h : frac (hot p b) ≤ 22/100) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
  let f (i : ι) := p i - Λ
  have hh : ∀ i ∈ hot p b, 0 ≤ f i :=
    fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le
  obtain ⟨s,hs,hs',hf⟩ := pick_top h hh
  refine ⟨s,hs.trans (filter_subset _ _),hs',?_⟩
  have he : part (hot p b) f = part b (fun i => max (p i-Λ) 0) := by
    unfold part hot f
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs with h'
    · exact (max_eq_left (by linarith : 0 ≤ p i - Λ)).symm
    · exact (max_eq_right (by linarith : p i - Λ ≤ 0)).symm
  rw [he] at hf
  unfold f at hf
  rw [part_sub,part_const] at hf
  unfold debit
  rw [part_mul]
  linarith
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (141300/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 72/1000) (hy : 0 ≤ y) (hr' : r < 402/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 15/100) :
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
  let L i := loss (p i)
  let C i := credit (p i)
  have h1 : part s (fun _ => μ-t) ≤ part s L :=
    part_mono fun i hi => le_max_of_le_left (by linarith [hl i hi])
  have h2 : part (b \ s) L ≤ part (b \ s) (fun _ => μ-t) :=
    part_mono fun i hi => max_le (by linarith [hh i hi]) (by linarith)
  rw [part_const,hc] at h1
  rw [part_const,ho] at h2
  have he : part s C = part s (fun i => -ρ * L i) :=
    part_congr fun i hi => credit_low ((hl i hi).trans ht)
  rw [part_mul] at he
  have hg : part (b \ s) C ≤ part (b \ s) (fun i => p i-μ+Λ*L i) :=
    part_mono fun i _ => credit_bound _
  rw [part_add,hr,part_mul,part_sdiff hs C] at hg
  apply extra_low (a := part b L) (v := part (b \ s) L) hx
    (part_pos fun _ _ => le_max_right _ _) ha
  · linarith only [part_sdiff hs L, h2,mul_le_mul_of_nonneg_left h1
      (by linarith : 0 ≤ γ₀+x),congrArg (fun q => (γ₀+x)*q) (part_sdiff hs L)]
  · change part b C ≤ _
    linarith only [he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit (ht : μ ≤ t) :
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
  have hm : part (b \ s) (fun _ => t-μ) ≤ part (b \ s) (fun i => p i-μ) :=
    part_mono fun i hi => sub_le_sub (hh i hi) le_rfl
  rw [part_const,ho,hr] at hm
  have h := threshold_small hx hy hr' hm
  have h1 : part s (fun i => (1-t)*credit (p i)) ≤ part s (fun _ => ρ*(t-μ)) :=
    part_mono fun i hi => credit_l ht h (hl i hi)
  have h2 : part (b \ s) (fun i => (1-t)*credit (p i)) ≤
      part (b \ s) (fun i => α₀*(p i-μ)-(Λ-μ)*(t-μ)) :=
    part_mono fun i hi => credit_r ht h (hh i hi)
  rw [part_mul,part_const,hc] at h1
  rw [part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
  apply extra_high hx hx' hy hr' ht hm
  linarith only [h1,h2]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 141300 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-9800/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178469 ≤ b.card) (hmax : b.card ≤ 197000)
    (ha : part w (fun i => loss (p i)) ≤ 15/100)
    (hh : frac (hot p w) ≤ 22/100)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 141300) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (141300/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178469 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 72/1000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 197000 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 15/100)
      (u : ℚ) (hu : Λ*frac d+u ≤ part d p) :
      r+u < 402/1000*x-y+2*κ₀*frac d*x := by
    have hm := htest s hs hs' _ (sdiff_subset (t := d))
    rw [frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
    rw [part_sdiff hs] at hr
    apply test_bound hx hx' (frac_nonneg _) hd'
    rw [show μ-x = frac (w \ b) by unfold x; ring, show μ-y = part w p by unfold y; ring]
    linarith only [hm,hr,hu]
  have hr' : r < 402/1000*x-y := by
    have hr0 := he ∅ (empty_subset _) (by norm_num [frac]) 0 (by simp [part,frac])
    simpa [frac] using hr0
  have hc' : part b (fun i => credit (p i)) ≤ r+202/1000*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 22/100 := by
    apply le_trans _ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨d,hd,hd',hu⟩ := remove_hot hhot
  have hr2 := he d hd hd' _ hu
  change part b _ + part (w \ b) _ < Λ*x-y
  linarith only [hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 4978/10000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-4978/10000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 4978/10000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 15/100 ∧ frac (hot p w) ≤ 22/100 := by
  constructor
  · have h : part w (fun i => (8/10)*loss (p i)) ≤ part w (fun i => (p i-(μ+1/5))^2) := by
      apply part_mono
      intro i _
      unfold loss
      rcases le_total 0 (μ-p i) with hi|hi
      · rw [max_eq_left hi]
        linarith only [sq_nonneg (p i - μ + 1/5)]
      · rw [max_eq_right hi,mul_zero]
        exact sq_nonneg _
    rw [part_mul] at h
    linarith only [hy,h,second hw h2 (μ+1/5)]
  · have h : part (hot p w) (fun _ => (Λ-21/100)^2) ≤ part w (fun i => (p i-21/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (21/100)]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/1000
  mass : ∑ z ∈ c, wt z = 1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const (a : ℚ) : d.expect (fun _ => a) = a := by
  rw [expect,← sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
  simp only [expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
  simp only [expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
  rw [expect,expect,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem mono (h : ∀ z ∈ c, f z ≤ g z) : d.expect f ≤ d.expect g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict (h : ∀ z ∈ c, f z < g z) : d.expect f < d.expect g := by
  have he : ∃ z ∈ c, 0 < d.wt z := by
    by_contra! hn
    have : (∑ z ∈ c, d.wt z) ≤ 0 := sum_nonpos hn
    linarith [d.mass]
  obtain ⟨z,hz,hp⟩ := he
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
    ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
    d.expect (fun z => part s (F z)) = part s (fun i => d.expect (fun z => F z i)) := by
  unfold part expect
  simp only [div_eq_mul_inv,←mul_assoc,mul_sum]
  rw [←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss (i : ι) := d.expect (fun z => if i ∈ b z then 0 else 1)
theorem domain (i : ι) : 0 ≤ d.miss b i ∧ d.miss b i ≤ 1 := by
  unfold miss
  constructor
  · conv_lhs => rw [← d.const 0]
    apply d.mono
    intro z _
    split <;> simp
  · conv_rhs => rw [← d.const 1]
    apply d.mono
    intro z _
    split <;> simp
theorem missing (s : Finset ι) (f : ι → ℚ) :
    d.expect (fun z => part (s \ b z) f) = part s (fun i => d.miss b i * f i) := by
  let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
  have he (z : «Z») : part (s \ b z) f = part s (F z) := by
    have he' : s \ b z = s.filter (fun i => i ∉ b z) := by ext; simp
    unfold part F
    rw [he',sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b z <;> simp [h]
  simp_rw [he]
  rw [d.exchange]
  apply part_congr
  intro i _
  unfold F miss
  rw [d.mul,mul_comm]
theorem count (s : Finset ι) :
    d.expect (fun z => frac (s \ b z)) = part s (d.miss b) := by
  simpa only [part_const,mul_one] using d.missing b s (fun _ => 1)
theorem hitting (s : Finset ι) (h : ∀ z ∈ c, b z ⊆ s) (f : ι → ℚ) :
    d.expect (fun z => part (b z) f) = part s (fun i => (1-d.miss b i)*f i) := by
  have he : d.expect (fun z => part (b z) f) =
      d.expect (fun z => part s f-part (s \ b z) f) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [part_sdiff (h i hi)]
    ring
  rw [he,d.sub,d.const,d.missing,←part_sub]
  apply part_congr
  intro i _
  ring
end Law
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178469 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 197000
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 131500
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83675 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83675 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    4978/10000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (130644/262144)-(if y = z then (130644/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 130644 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (130644 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (130644/262144) else 0) = d.wt z * ((130644/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 4978/10000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 4978/10000) ≤
      d.expect (fun z => frac (w \ b z)+part (b z) (d.miss b)) :=
    d.mono fun _ hz => h.row d hz
  rw [d.const,d.add,d.count,d.hitting b w h.contained,← part_add] at he
  apply he.trans
  apply part_mono
  intro i _
  exact le_of_eq (by ring)
end Codes
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible (h : Codes c w b) (d : Law c) (test : ∀ z ∈ c, Pass w (b z) (d.miss b)) : False := by
  obtain ⟨ha,hh⟩ := moments h.size (h.mean d) (h.union_bound d)
  have he : d.expect (fun z => score w (b z) (d.miss b)) <
      d.expect (fun z => Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))) :=
    d.strict fun z hz => label_bound h.size (h.contained z hz) (h.many z hz)
      (h.few z hz) ha hh (h.mean d) (test z hz)
  unfold score at he
  rw [d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
    d.count,←part_add] at he
  have hl : part w (fun i => ρ*(d.miss b i-μ)) ≤
      part w (fun i => (1-d.miss b i)*credit (d.miss b i) + d.miss b i*debit (d.miss b i)) :=
    part_mono fun i _ => average (d.domain b i).1 (d.domain b i).2
  rw [part_mul,part_sub,part_const,show frac w = 1 by norm_num [frac,h.size]] at hl
  linarith only [he,hl]
end Koala73.Tarn71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tarn71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5692 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 141300 ≤ T.card → (T \ b z).card = e →
      d.expect (fun y => ((e - (T \ b y).card : ℕ) : ℚ))/N₀ ≤ κ₀ * ((e : ℚ)/N₀-9800/N₀)^2 + ε₀) :
    False := by
  apply impossible h d
  intro z hz s hs hc m hm
  have hd : Disjoint s m := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hm hj)).2 (hs hi)
  have ht : s ∪ m ⊆ w := union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
  have hm' : (s ∪ m) \ b z = m := by
    ext i
    rw [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi|hi,hh⟩
      · exact (hh (hs hi)).elim
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
  refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw [card_union_of_disjoint hd,hc];omega)
    (by rw [hm']))
  have hu := d.mono (f := fun y => (m.card : ℚ) - ((s ∪ m) \ b y).card)
    (g := fun y => ((m.card - ((s ∪ m) \ b y).card : ℕ) : ℚ)) (by
      intro y _
      by_cases hi : ((s ∪ m) \ b y).card ≤ m.card
      · rw [Nat.cast_sub hi]
      · exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
  rw [d.sub,d.const] at hu
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  have he' := d.count b (s ∪ m)
  unfold frac at he'
  simp only [div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
  have hpart : part (s ∪ m) (d.miss b) = part s (d.miss b) + part m (d.miss b) := by
    unfold part
    rw [sum_union hd,add_div]
  rw [sub_div,←hpart,←he']
  unfold frac
  exact le_of_eq (by ring)
end Koala73.Tarn71
end
end

/- TarnForce71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Tarn71
namespace Weights
variable (W : Weights c j w P L)
def law_tarn71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_tarn71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_tarn71 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_tarn71 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 262144) (ht : 230300*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 9800)*n)+1) :
    u/262144 ≤ 5692/10000 * ((q : ℚ)/262144-9800/262144)^2 + 5/100000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 9800)*n) ≤ 4*(262144*(10*a))+ (q-min q 9800)*(q-min q 9800)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 9800)),mul_comm 4 (Window.spanCost (q-min q 9800))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 9800)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 9800)*(n : ℚ)) ≤
      4*(262144*(10*(a : ℚ)))+ ((q-min q 9800 : ℕ) : ℚ)*↑(q-min q 9800 : ℕ)*(2*a) := by exact_mod_cast hh
  have lower : ((q-min q 9800 : ℕ) : ℚ)*↑(q-min q 9800 : ℕ) ≤ ((q:ℚ)-9800)^2 := by
    rcases le_total q 9800 with h|h
    · rw [min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
      exact sq_nonneg _
    · rw [min_eq_right h,Nat.cast_sub h,pow_two]
      norm_num
  have lm := mul_le_mul_of_nonneg_right lower (by positivity : (0:ℚ) ≤ 2*a)
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg ((q : ℚ)-9800))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Tarn71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_tarn71 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 230300*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 131500 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 131500, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_tarn71 hp ha'
  apply Tarn71.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Tarn.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  have hq : e ≤ 262144 := by have := (card_le_card ht).trans_eq h.size; omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_tarn71 ha hm hn hq htot hd (W.expect_cut_tarn71 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans hq) ho)
end Koala73.Geometry
end
end
