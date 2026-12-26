import ProximityPrize.SubmissionLower.LegacyPart184
set_option linter.all false

/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- Carry71 -/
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
theorem fixed_list_full {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∃ r' g', Scalar r' g' t (131071 + G.B.natDegree - G.toll D) ∧
      (∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g' z) ∧
      ∀ z ∈ t, zeros u f z ⊆ marks r' (g' z) := by
  have hn := mul_ne_zero G.loss_ne hD.nonzero
  have hi : NoSites (G.loss*D) := by
    intro i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.loss_sites i) (hD.sites i)
  have hf : turn (G.loss*D) = G.loss*D := (map_mul turn _ _).trans hD.acts.symm
  choose! g' hg using G.length hD
  let r' := fun i => (T.word i - Polynomial.eval (P1.node i) (T.g w)) /
    Polynomial.eval (P1.node i) (G.loss*D)
  refine ⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg,?_⟩
  · intro z hz y hy he
    apply T.inj hz hy
    suffices T.g z - T.g w = T.g y - T.g w from sub_left_inj.mp this
    rw [hg z hz,hg y hy,he]
  · intro z hz
    by_cases ha : g' z = 0
    · simp [ha]
    have hx := (Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
      (max_le (T.degree hz) (T.degree T.center))
    rw [hg z hz,Polynomial.natDegree_mul hn ha,
      Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
    obtain ⟨ha',hb'⟩ := C.size
    have hc := G.splitL
    unfold toll fee
    omega
  · intro z hz
    apply (T.scalar.mass z hz).trans
    apply card_le_card
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
  · intro i
    dsimp only [r']
    rw [map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
  · intro z hz
    apply mul_left_cancel₀ hn
    have hx := congrArg turn (hg z hz)
    rw [map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
    exact hx.symm.trans (hg z hz)
  · intro z hz i hi₀
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end Koala73.Slices.Orbit
end
end
/- SlopeIdentity71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem reduce71 {t : Finset K} (h : Critical u f t) (hs : Family u f s) :
    ∃ G P Q R : Form3, G ≠ 0 ∧ thin 8 G ∧ Reduced P Q R ∧
      ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R := by
  obtain ⟨T,ht⟩ := join h
  have hl : short T := ht
  obtain ⟨ha,hb⟩ := hl.live h
  obtain ⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩ := extract ha T.B T.R
  have hpn : P ≠ 0 := right_ne_zero_of_mul (hp ▸ ha : G*P ≠ 0)
  have hqn : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ hb : G*Q ≠ 0)
  have hthin : thin 8 G := ⟨(deg_le hpn hp 1).trans hl.thinA.1,(deg_le hpn hp 2).trans hl.thinA.2⟩
  refine ⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i => (small_factor hg hp i).trans (ht.1 i),
    fun i => (small_factor hg hq i).trans (ht.2.1 i),
    fun i => (small_factor hg hr i).trans (ht.2.2 i)⟩,?_⟩
  intro z hz hn
  have hL := hl.allowed.compare hs z hz
  rw [hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
  exact mul_left_cancel₀ hn hL
end Koala73.Slices.Twin
end
end

/- SlopeMark71 -/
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
open Koala73.Square
private theorem take_union71 (U : Finset I) (B : I → Finset K) (i : I) (z : K)
    (hi : i ∈ U) (hz : z ∈ B i) : z ∈ U.biUnion B :=
  mem_biUnion.mpr ⟨i,hi,hz⟩
theorem remark71 (h : Family u f s) {G : Form3} (hg : G ≠ 0) (hg' : thin 8 G)
    (hr : Reduced P Q R)
    (he : ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R)
    (J : Finset I) (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J)
    (hcost : 8+p*8+J.card*n ≤ s.card-b) (hb : 133021931750570104 ≤ b)
    (hcst : ∀ i, (s.filter (fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0)).card ≤ n) :
    ∃ t ⊆ s, b ≤ t.card ∧ Marked u f t P Q R := by
  let B (i : I) := s.filter fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0
  let E := s.filter fun z => value z G = 0
  let L := E ∪ J.biUnion B
  have hc : L.card ≤ 8+p*8+J.card*n := by
    refine (card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => hcst i)
  have hn (z : K) (hz : z ∈ s \ L) : value z G ≠ 0 := by
    intro hv
    exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
  have hd : describes f (s \ L) P Q R :=
    fun z hz => he z (mem_sdiff.mp hz).1 (hn z hz)
  have hmass : b ≤ (s \ L).card := by
    clear hd hn hcst hJ he hr hg' hg h
    have hl := le_card_sdiff L s
    have hp : 0 < 8+p*8+J.card*n := by omega
    omega
  refine ⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L ⊆ s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
  intro z hz i hi
  by_contra hbad
  have hi' : z ∈ B i := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi (hd z hz),hbad⟩
  have hiu : i ∈ J := hJ i hbad
  have hbi : z ∈ J.biUnion B := take_union71 J B i z hiu hi'
  exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end Koala73.Slices.Orbit
end
end

/- SlopeCost71 -/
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
open Koala73.Square
theorem transfer_cost71 {m : ℕ} (hs : 142007246494427711 ≤ m) :
    8+p*8+(univ : Finset I).card*(8+p*8) ≤ m-133021931750570104 := by
  have hc : (univ : Finset I).card = 262144 := card_univ.trans IRSProfile.card_index
  rw [hc]
  exact (show 8+p*8+262144*(8+p*8) ≤ 142007246494427711-133021931750570104 by decide +kernel).trans
    (Nat.sub_le_sub_right hs 133021931750570104)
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
theorem glen_coherent_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173316884856908147 ≤ t.card ∧ ∀ z ∈ t, Clean P Q z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := affine h
  let D := drops s P ∪ drops s Q
  have hb := drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
  have hc := drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
  have hd : D.card ≤ (1+p*1)+(1+p*1) :=
    (card_union_le ..).trans (Nat.add_le_add hb hc)
  refine ⟨s \ D,sdiff_subset,?_,?_⟩
  · refine le_trans ?_ (le_card_sdiff _ _)
    exact (show 173316884856908147 ≤ 173316889118321015 - ((1+p*1)+(1+p*1))
      by decide +kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  unfold D at hn
  simp only [mem_union,drops,mem_filter,hs,true_and,not_or,not_not] at hn
  exact ⟨hn.1,hn.2,norm_identity h z⟩
theorem glen_clear_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173268438984718289 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  obtain ⟨t,hs,ht,hc⟩ := glen_coherent_many71 h hs
  let D := t.filter (fun z => Twin.point z (deltaSeed P Q) = 0)
  obtain ⟨ha,hb⟩ := delta_cap h
  have he : encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd : D.card ≤ 22737+p*22737 := by
    refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q) = 0
    rw [point_eq]
    exact (mem_filter.mp hz).2
  refine ⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
  · exact (show 173268438984718289 ≤ 173316884856908147 - (22737+p*22737)
      by decide +kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  exact ⟨hc z hm,at_delta (hc z hm) (fun he => hn (mem_filter.mpr ⟨hm,he⟩))⟩
end Koala73.Slices.Orbit
end
end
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
