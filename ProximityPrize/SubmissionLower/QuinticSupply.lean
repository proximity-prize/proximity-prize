import ProximityPrize.SubmissionLower.QuinticCurve
set_option linter.all false
set_option Elab.async false
section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift.Mixed7112
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow (P : Polynomial L) (hp : P ≠ 0) (n : ℕ) : Clears (P^n) P := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih.first
    obtain ⟨b,hb⟩ := ih.second
    rw [pow_succ]
    refine ⟨mul_ne_zero ih.regular hp, ⟨a + P.derivative,?_⟩, ⟨b + a*P.derivative + P*hasse2 P,?_⟩⟩
    · rw [derivative_mul]
      linear_combination P*ha
    · rw [hasse2_mul]
      linear_combination P*hb + P*P.derivative*ha

private theorem clear_join {P Q R T : Polynomial L} (p : Clears P R) (q : Clears Q T) :
    Clears (P*Q) (R*T) := by
  obtain ⟨a,ha⟩ := p.first
  obtain ⟨b,hb⟩ := p.second
  obtain ⟨c,hc⟩ := q.first
  obtain ⟨d,hd⟩ := q.second
  refine ⟨mul_ne_zero p.regular q.regular, ⟨T*a+R*c,?_⟩, ⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
  · rw [derivative_mul]
    linear_combination T*Q*ha+R*P*hc
  · rw [hasse2_mul]
    linear_combination T^2*Q*hb + R^2*P*hd + R*T^2*Q.derivative*ha + R*T*P*a*hc

private theorem clear_prod (S : Finset L) (f : L → L) (e : L → ℕ) :
    Clears (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))^e x) (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x))) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨one_ne_zero,one_dvd _,one_dvd _⟩
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots (s : Finset L) (e : L → ℕ) (f : L → L)
    (hf : Function.Injective f) {b C₀ : ℕ} {H : Polynomial L}
    (hprod : H = ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))^e x)
    (hc : H.natDegree+2*s.card ≤ C₀)
    (hb : H.natDegree ≤ b + (s.filter fun x => e x = 1).card) : SplitAt H C₀ b := by
  let s₁ := s.filter fun x => e x = 1
  let s₂ := s.filter fun x => ¬e x = 1
  let K₀ := ∏ x ∈ s₂, (Polynomial.X - Polynomial.C (f x))^e x
  have hK : H = K₀ * ∏ y ∈ s₁.image f, (Polynomial.X - Polynomial.C y) := by
    rw [prod_image hf.injOn,mul_comm,hprod]
    symm
    refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x => e x = 1)
      (fun x => (Polynomial.X - Polynomial.C (f x))^e x))
    apply congrArg (· * K₀)
    refine prod_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2,pow_one]
  have hclr : Clears H (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))) := hprod.symm ▸ clear_prod s f e
  refine ⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C (f x))]
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
  · have hne : K₀ ≠ 0 := by
      intro h
      exact hclr.regular (by rw [hK,h,zero_mul])
    have ht := congrArg natDegree hK
    rw [natDegree_mul hne (monic_prod_X_sub_C (fun y : L => y) (s₁.image f)).ne_zero,
        natDegree_prod_of_monic (s₁.image f) (fun y => Polynomial.X - Polynomial.C y) (fun y _ => monic_X_sub_C y)] at ht
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
    change H.natDegree ≤ b + s₁.card at hb
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold K₀
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    have hne : x ≠ z := fun he => (mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))

private theorem both_splits (H : Polynomial L) (hm : H.Monic) :
    ∃ m ≤ H.natDegree, ∀ φ : L →+* L, SplitAt (H.map φ)
      (2*H.natDegree+m) (H.natDegree-m) := by
  let s := H.roots.toFinset
  let e := fun x => H.roots.count x
  let t := s.filter fun x => e x = 1
  have hd : ∑ x ∈ s, e x = H.natDegree :=
    (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
  have hP : ∀ (φ : L →+* L), H.map φ = ∏ x ∈ s, (Polynomial.X - Polynomial.C (φ x))^e x := by
    intro φ
    have h := (IsAlgClosed.splits H).eq_prod_roots
    rw [hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
    conv_lhs => rw [h]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  have he (x : L) (hx : x ∈ s) : 0 < e x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have hsmall : s.card ≤ H.natDegree := by
    rw [←hd]
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _ => (1:ℕ)) he)
  have hlow : 2*s.card ≤ H.natDegree + t.card := by
    have he' : ∑ _x ∈ s, (2:ℕ) ≤ ∑ x ∈ s, (e x + if e x = 1 then 1 else 0) := by
      exact sum_le_sum fun x hx => by have := he x hx; split <;> omega
    rw [sum_add_distrib,←sum_filter,hd] at he'
    simpa [t,mul_comm] using he'
  have ht : t.card ≤ H.natDegree := (Finset.card_filter_le ..).trans hsmall
  refine ⟨t.card,ht,fun φ => split_from_roots s e φ φ.injective (hP φ) ?_ ?_⟩
  · rw [natDegree_map_eq_of_injective φ.injective]; omega
  rw [natDegree_map_eq_of_injective φ.injective]
  change H.natDegree ≤ H.natDegree-t.card + t.card
  omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 210000
def splitMap (i : Fin 2) : L →+* L := if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq : (frobenius L K1.p).comp (algebraMap K L) =
    (algebraMap K L).comp σ := by
  apply RingHom.ext
  intro z
  change (algebraMap K L z)^K1.p = algebraMap K L (z^K1.p)
  exact (_root_.map_pow _ _ _).symm

theorem extAt_lift (i : Fin 2) : (extAt 0 B).map (splitMap i) = extAt i B := by
  fin_cases i
  · exact Polynomial.map_id
  · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
      (B.map σ).map (algebraMap K L)
    rw [Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts (c : Chord r g t B V F a w) (hc : h ≤ B.natDegree) :
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      (∃ m ≤ h, ∀ i, SplitAt (D.block i) (2*h+m) (h-m)) := by
  let D := poles c
  obtain ⟨H,hm,hd,hv⟩ := K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
  let φ := splitMap
  let T : Fin 2 → Polynomial L := fun i => H.map (φ i)
  have hv' (i) : T i ∣ D.block i := by
    change H.map (φ i) ∣ normalize (extAt i B)
    rw [dvd_normalize_iff,←extAt_lift i]
    exact Polynomial.map_dvd (φ i) hv
  let Q : PoleData h := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := fun i => hm.map (φ i)
    degree := fun i => (natDegree_map_eq_of_injective (φ i).injective H).trans hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
  · exact fun j i ht => nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
  · intro z hz j
    obtain ⟨ha,hb⟩ := pair c hz j
    exact ⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
  · have hs := both_splits H hm
    rw [hd] at hs
    obtain ⟨m,hl,ht⟩ := hs
    exact ⟨m,hl,fun i => ht (φ i)⟩

set_option maxHeartbeats 2200000 in
theorem simultaneous (c : Chord r g t B V F a w)
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h ∧ a ≤ B.natDegree) (cap : h ≤ 5526) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  let nh := min h B.natDegree
  have hd : nh ≤ h := min_le_left _ _
  have hh : h ≤ 2*nh := by unfold nh; omega
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c (show nh ≤ B.natDegree from min_le_right _ _)
  have hdeg : ∀ z ∈ t, (g z).natDegree ≤ 131071+(2*nh-h) := by
    intro z hz
    have hg := c.degree z hz
    unfold nh
    omega
  refine ⟨m,hm.trans hd,fun C τ hl hu ht =>
    ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩

end Atlas71.Lift.Mixed7112
end

end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
private theorem extendCols (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n → 60 * f (m+k) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+n) = b := by
  suffices he : 60 * tally f (m+n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [Nat.add_succ, tally, mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs (f : ℕ → ℤ) (m n : ℕ) (p : ℕ → ℤ)
    (a b : ℤ) (ha : tally f m = a)
    (hd : ∀ k : ℕ, k < n →
      60 * (f (m+2*k) + f (m+2*k+1)) = p (k+1) - p k)
    (hb : 60*b = 60*a + (p n - p 0)) : tally f (m+2*n) = b := by
  suffices he : 60 * tally f (m+2*n) = 60 * tally f m + (p n - p 0) by
    rw [ha, ← hb] at he
    omega
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    rw [show m+2*n.succ = m+2*n+1+1 by omega, tally, tally, add_assoc,
      mul_add, h₀, hd n (Nat.lt_succ_self _)]
    ring

private theorem tableParts {a b c d x y z v : ℤ}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = v) :
    Table.mk a b c d = Table.mk x y z v := by rw [ha, hb, hc, hd]

private theorem stat37000_0_0 : tally (fun a => (atoms 37000 12145 a : ℤ)) 6073 = 607775279053 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)) 0 6073
    (fun i => let x := (i:ℤ); -20*x^3+1110030*x^2+1110050*x)
    0 607775279053 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_0_1 : tally (fun a => (atoms 37000 12145 a : ℤ)) 12146 = 1140872012757 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)) 6073 6073
    (fun i => let x := (i:ℤ); 20*x^3-1110060*x^2+11270654680*x)
    607775279053 1140872012757 stat37000_0_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_1_0 : tally (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 6073 = 24910162978108244 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 0 6073
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+41071110015*x^2+41071109970*x)
    0 24910162978108244 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_1_1 : tally (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 12146 = 48913429701498232 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(37000+a)) 6073 6073
    (fun i => let x := (i:ℤ); 15*x^4+121410*x^3-42177732015*x^2+485455273889310*x)
    24910162978108244 48913429701498232 stat37000_1_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_2_0 : tally (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 6073 = 7267432959441732 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 0 6073
    (fun i => let x := (i:ℤ); -45*x^4+2220090*x^3+45*x^2-2220090*x)
    0 7267432959441732 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_2_1 : tally (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 12146 = 18020580366618800 := by
  refine extendCols (fun a => (atoms 37000 12145 a : ℤ)*(2*a+radius 12145 a)) 6073 6073
    (fun i => let x := (i:ℤ); 15*x^4-375690*x^3-14587190715*x^2+205323151817910*x)
    7267432959441732 18020580366618800 stat37000_2_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat37000_3_0 : tally (spread 37000 12145) 6073 = 2796128577978523570896 := by
  refine extendCols (spread 37000 12145) 0 6073
    (fun i => let x := (i:ℤ); -960*x^5+59772540*x^4-903243831480*x^3+8043457766704260*x^2+8044361070309240*x)
    0 2796128577978523570896 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat37000_3_1 : tally (spread 37000 12145) 12146 = 4857088495859617909152 := by
  refine extendCols (spread 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); 384*x^5-20014740*x^4+310889567400*x^3-5257917859640940*x^2+44787756357941372376*x)
    2796128577978523570896 4857088495859617909152 stat37000_3_0 ?_ (by decide)
  intro k hk
  have ht : (6073+k) ≤ 37000+1 := by omega
  have hr : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (6073+k) ≤ 12145 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats37000 : table 37000 12145 = ⟨1140872012757,48913429701498232,18020580366618800,4857088495859617909152⟩ :=
  tableParts stat37000_0_1 stat37000_1_1 stat37000_2_1 stat37000_3_1

private theorem score37000_27107_0 : tally (columnRank 27107 37000 12145) 751 = 2192181461721504 := by
  refine extendCols (columnRank 27107 37000 12145) 0 751
    (fun i => let x := (i:ℤ); 240*x^4-22808880*x^3+249871739880*x^2+249894549000*x)
    0 2192181461721504 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (0+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 12145 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27107_1 : tally (columnRank 27107 37000 12145) 2251 = 16912048674419004 := by
  refine extendPairs (columnRank 27107 37000 12145) 751 750
    (fun i => let x := (i:ℤ); 10320*x^4-176699040*x^3+797181978360*x^2+674742353245800*x)
    2192181461721504 16912048674419004 score37000_27107_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (751+2*k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k):ℕ)+radius 12145 (751+2*k)-1)+1).toNat/2) = 750-k := by
    unfold radius; omega
  have hr0 : radius 12145 (751+2*k) = (751+2*k) := by unfold radius; omega
  have hc1 : min (radius 12145 (751+2*k+1)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k+1):ℕ)+radius 12145 (751+2*k+1)-1)+1).toNat/2) = 750-k := by
    unfold radius; omega
  have hr1 : radius 12145 (751+2*k+1) = (751+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 750 by omega)]
  ring

private theorem score37000_27107_2 : tally (columnRank 27107 37000 12145) 6073 = 79277101885237908 := by
  refine extendCols (columnRank 27107 37000 12145) 2251 3822
    (fun i => let x := (i:ℤ); 630*x^4-18217260*x^3+108609784290*x^2+794875345393140*x)
    16912048674419004 79277101885237908 score37000_27107_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (2251+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2251+k):ℕ)+radius 12145 (2251+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (2251+k) = (2251+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27107_3 : tally (columnRank 27107 37000 12145) 12146 = 106089467917499400 := by
  refine extendCols (columnRank 27107 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); -810*x^4+21704580*x^3-217621378350*x^2+967445628640740*x)
    79277101885237908 106089467917499400 score37000_27107_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (6073+k)+1)
      (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (6073+k) ≤ 12145 by omega)]
  ring

theorem score37000_27107 : nodeFee 37000 12145 27107 = 106089467917499400 := score37000_27107_3

private theorem score37000_27115_0 : tally (columnRank 27115 37000 12145) 753 = 2204435160970068 := by
  refine extendCols (columnRank 27115 37000 12145) 0 753
    (fun i => let x := (i:ℤ); 240*x^4-22810800*x^3+249978302760*x^2+250001113800*x)
    0 2204435160970068 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (0+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 12145 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27115_1 : tally (columnRank 27115 37000 12145) 2259 = 17026599768234588 := by
  refine extendPairs (columnRank 27115 37000 12145) 753 753
    (fun i => let x := (i:ℤ); 10320*x^4-176707680*x^3+797060793720*x^2+676650835689720*x)
    2204435160970068 17026599768234588 score37000_27115_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (753+2*k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k):ℕ)+radius 12145 (753+2*k)-1)+1).toNat/2) = 753-k := by
    unfold radius; omega
  have hr0 : radius 12145 (753+2*k) = (753+2*k) := by unfold radius; omega
  have hc1 : min (radius 12145 (753+2*k+1)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k+1):ℕ)+radius 12145 (753+2*k+1)-1)+1).toNat/2) = 753-k := by
    unfold radius; omega
  have hr1 : radius 12145 (753+2*k+1) = (753+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 753 by omega)]
  ring

private theorem score37000_27115_2 : tally (columnRank 27115 37000 12145) 6073 = 79325045790519948 := by
  refine extendCols (columnRank 27115 37000 12145) 2259 3814
    (fun i => let x := (i:ℤ); 630*x^4-18202860*x^3+108246835170*x^2+797032336639860*x)
    17026599768234588 79325045790519948 score37000_27115_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (2259+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2259+k):ℕ)+radius 12145 (2259+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (2259+k) = (2259+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score37000_27115_3 : tally (columnRank 27115 37000 12145) 12146 = 106163909666683728 := by
  refine extendCols (columnRank 27115 37000 12145) 6073 6073
    (fun i => let x := (i:ℤ); -810*x^4+21710340*x^3-217734445710*x^2+968181643550340*x)
    79325045790519948 106163909666683728 score37000_27115_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 12145 (6073+k)+1)
      (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 12145 (6073+k) = (12145-(6073+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (6073+k) ≤ 12145 by omega)]
  ring

theorem score37000_27115 : nodeFee 37000 12145 27115 = 106163909666683728 := score37000_27115_3

private theorem stat52000_0_0 : tally (fun a => (atoms 52000 17068 a : ℤ)) 8535 = 1687012680100 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)) 0 8535
    (fun i => let x := (i:ℤ); -20*x^3+1560030*x^2+1560050*x)
    0 1687012680100 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_0_1 : tally (fun a => (atoms 52000 17068 a : ℤ)) 17069 = 3166406862075 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)) 8535 8534
    (fun i => let x := (i:ℤ); 20*x^3-1560030*x^2+22257890650*x)
    1687012680100 3166406862075 stat52000_0_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_1_0 : tally (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 8535 = 97175197509044820 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 0 8535
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+81121560015*x^2+81121559970*x)
    0 97175197509044820 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_1_1 : tally (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 17069 = 190790844251530650 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(52000+a)) 8535 8534
    (fun i => let x := (i:ℤ); 15*x^4+170670*x^3-83306690715*x^2+1347370281812430*x)
    97175197509044820 190790844251530650 stat52000_1_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_2_0 : tally (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 8535 = 28351614431534460 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 0 8535
    (fun i => let x := (i:ℤ); -45*x^4+3120090*x^3+45*x^2-3120090*x)
    0 28351614431534460 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_2_1 : tally (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 17069 = 70289063609269590 := by
  refine extendCols (fun a => (atoms 52000 17068 a : ℤ)*(2*a+radius 17068 a)) 8535 8534
    (fun i => let x := (i:ℤ); 15*x^4-527970*x^3-28811722755*x^2+569857645626630*x)
    28351614431534460 70289063609269590 stat52000_2_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat52000_3_0 : tally (spread 52000 17068) 8535 = 15329190292904050479840 := by
  refine extendCols (spread 52000 17068) 0 8535
    (fun i => let x := (i:ℤ); -960*x^5+84003240*x^4-1783983255120*x^3+22327165924636920*x^2+22328949991896240*x)
    0 15329190292904050479840 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat52000_3_1 : tally (spread 52000 17068) 17069 = 26625647151426873586656 := by
  refine extendCols (spread 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); 384*x^5-28127640*x^4+613987476240*x^3-14594172964235880*x^2+174697724629847433456*x)
    15329190292904050479840 26625647151426873586656 stat52000_3_0 ?_ (by decide)
  intro k hk
  have ht : (8535+k) ≤ 52000+1 := by omega
  have hr : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (8535+k) ≤ 17068 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats52000 : table 52000 17068 = ⟨3166406862075,190790844251530650,70289063609269590,26625647151426873586656⟩ :=
  tableParts stat52000_0_1 stat52000_1_1 stat52000_2_1 stat52000_3_1

private theorem score52000_38096_0 : tally (columnRank 38096 52000 17068) 1055 = 8541296922132480 := by
  refine extendCols (columnRank 38096 52000 17068) 0 1055
    (fun i => let x := (i:ℤ); 240*x^4-32055480*x^3+493520514240*x^2+493552569960*x)
    0 8541296922132480 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38096_1 : tally (columnRank 38096 52000 17068) 3163 = 65944453984826388 := by
  refine extendPairs (columnRank 38096 52000 17068) 1055 1054
    (fun i => let x := (i:ℤ); 10320*x^4-248337120*x^3+1574670703800*x^2+1871826914910360*x)
    8541296922132480 65944453984826388 score52000_38096_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1055+2*k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1055+2*k) = (1055+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1055+2*k+1)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1055+2*k+1) = (1055+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1054 by omega)]
  ring

private theorem score52000_38096_2 : tally (columnRank 38096 52000 17068) 8535 = 309237077919199320 := by
  refine extendCols (columnRank 38096 52000 17068) 3163 5372
    (fun i => let x := (i:ℤ); 630*x^4-25603380*x^3+214554161970*x^2+2205961348034700*x)
    65944453984826388 309237077919199320 score52000_38096_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3163+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3163+k):ℕ)+radius 17068 (3163+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3163+k) = (3163+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38096_3 : tally (columnRank 38096 52000 17068) 17069 = 413802693640575540 := by
  refine extendCols (columnRank 38096 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30501180*x^3-429764912190*x^2+2684842568661420*x)
    309237077919199320 413802693640575540 score52000_38096_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38096 : nodeFee 52000 17068 38096 = 413802693640575540 := score52000_38096_3

private theorem score52000_38097_0 : tally (columnRank 38097 52000 17068) 1055 = 8541639824815680 := by
  refine extendCols (columnRank 38097 52000 17068) 0 1055
    (fun i => let x := (i:ℤ); 240*x^4-32055720*x^3+493539234600*x^2+493571290560*x)
    0 8541639824815680 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38097_1 : tally (columnRank 38097 52000 17068) 3165 = 66020915368297440 := by
  refine extendPairs (columnRank 38097 52000 17068) 1055 1055
    (fun i => let x := (i:ℤ); 10320*x^4-248343360*x^3+1574742545760*x^2+1871904349515120*x)
    8541639824815680 66020915368297440 score52000_38097_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1055+2*k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2) = 1055-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1055+2*k) = (1055+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1055+2*k+1)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2) = 1054-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1055+2*k+1) = (1055+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1055 by omega), Nat.cast_sub (show k ≤ 1054 by omega)]
  ring

private theorem score52000_38097_2 : tally (columnRank 38097 52000 17068) 8535 = 309253710049570440 := by
  refine extendCols (columnRank 38097 52000 17068) 3165 5370
    (fun i => let x := (i:ℤ); 630*x^4-25599060*x^3+214413579810*x^2+2206923350118300*x)
    66020915368297440 309253710049570440 score52000_38097_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3165+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3165+k):ℕ)+radius 17068 (3165+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3165+k) = (3165+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38097_3 : tally (columnRank 38097 52000 17068) 17069 = 413828515119592440 := by
  refine extendCols (columnRank 38097 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30501900*x^3-429784771590*x^2+2685024219348900*x)
    309253710049570440 413828515119592440 score52000_38097_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38097 : nodeFee 52000 17068 38097 = 413828515119592440 := score52000_38097_3

private theorem score52000_38107_0 : tally (columnRank 38107 52000 17068) 1058 = 8591944884853248 := by
  refine extendCols (columnRank 38107 52000 17068) 0 1058
    (fun i => let x := (i:ℤ); 240*x^4-32058120*x^3+493726438200*x^2+493758496560*x)
    0 8591944884853248 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (0+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 17068 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38107_1 : tally (columnRank 38107 52000 17068) 3174 = 66381551936816868 := by
  refine extendPairs (columnRank 38107 52000 17068) 1058 1058
    (fun i => let x := (i:ℤ); 10320*x^4-248343840*x^3+1574343397560*x^2+1877403402096840*x)
    8591944884853248 66381551936816868 score52000_38107_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (1058+2*k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k):ℕ)+radius 17068 (1058+2*k)-1)+1).toNat/2) = 1058-k := by
    unfold radius; omega
  have hr0 : radius 17068 (1058+2*k) = (1058+2*k) := by unfold radius; omega
  have hc1 : min (radius 17068 (1058+2*k+1)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k+1):ℕ)+radius 17068 (1058+2*k+1)-1)+1).toNat/2) = 1058-k := by
    unfold radius; omega
  have hr1 : radius 17068 (1058+2*k+1) = (1058+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1058 by omega)]
  ring

private theorem score52000_38107_2 : tally (columnRank 38107 52000 17068) 8535 = 309420054290321568 := by
  refine extendCols (columnRank 38107 52000 17068) 3174 5361
    (fun i => let x := (i:ℤ); 630*x^4-25583580*x^3+213852766770*x^2+2211819970482180*x)
    66381551936816868 309420054290321568 score52000_38107_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (3174+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3174+k):ℕ)+radius 17068 (3174+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (3174+k) = (3174+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score52000_38107_3 : tally (columnRank 38107 52000 17068) 17069 = 414086776883239068 := by
  refine extendCols (columnRank 38107 52000 17068) 8535 8534
    (fun i => let x := (i:ℤ); -810*x^4+30509100*x^3-429983385390*x^2+2686841064189900*x)
    309420054290321568 414086776883239068 score52000_38107_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 17068 (8535+k)+1)
      (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 17068 (8535+k) = (17068-(8535+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (8535+k) ≤ 17068 by omega)]
  ring

theorem score52000_38107 : nodeFee 52000 17068 38107 = 414086776883239068 := score52000_38107_3

private theorem stat75000_0_0 : tally (fun a => (atoms 75000 24618 a : ℤ)) 12310 = 5061338022975 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)) 0 12310
    (fun i => let x := (i:ℤ); -20*x^3+2250030*x^2+2250050*x)
    0 5061338022975 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_0_1 : tally (fun a => (atoms 75000 24618 a : ℤ)) 24619 = 9500101181200 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)) 12310 12309
    (fun i => let x := (i:ℤ); 20*x^3-2250030*x^2+46302061150*x)
    5061338022975 9500101181200 stat75000_0_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_1_0 : tally (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 12310 = 420495721532145870 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 0 12310
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+168752250015*x^2+168752249970*x)
    0 420495721532145870 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_1_1 : tally (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 24619 = 825617135787445150 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(75000+a)) 12310 12309
    (fun i => let x := (i:ℤ); 15*x^4+246170*x^3-173297963715*x^2+4042609808350930*x)
    420495721532145870 825617135787445150 stat75000_1_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_2_0 : tally (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 12310 = 122686109427062610 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 0 12310
    (fun i => let x := (i:ℤ); -45*x^4+4500090*x^3+45*x^2-4500090*x)
    0 122686109427062610 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_2_1 : tally (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 24619 = 304173758244669940 := by
  refine extendCols (fun a => (atoms 75000 24618 a : ℤ)*(2*a+radius 24618 a)) 12310 12309
    (fun i => let x := (i:ℤ); 15*x^4-761470*x^3-59936952255*x^2+1709819363491630*x)
    122686109427062610 304173758244669940 stat75000_2_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat75000_3_0 : tally (spread 75000 24618) 12310 = 95669520702656828458440 := by
  refine extendCols (spread 75000 24618) 0 12310
    (fun i => let x := (i:ℤ); -960*x^5+121158240*x^4-3711163425120*x^3+66989818326511920*x^2+66993529611096240*x)
    0 95669520702656828458440 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat75000_3_1 : tally (spread 75000 24618) 24619 = 166175507773391827827696 := by
  refine extendCols (spread 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); 384*x^5-40568640*x^4+1277253534240*x^3-43787061278096880*x^2+755980214444442897456*x)
    95669520702656828458440 166175507773391827827696 stat75000_3_0 ?_ (by decide)
  intro k hk
  have ht : (12310+k) ≤ 75000+1 := by omega
  have hr : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (12310+k) ≤ 24618 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats75000 : table 75000 24618 = ⟨9500101181200,825617135787445150,304173758244669940,166175507773391827827696⟩ :=
  tableParts stat75000_0_1 stat75000_1_1 stat75000_2_1 stat75000_3_1

private theorem score75000_54946_0 : tally (columnRank 54946 75000 24618) 1521 = 36920959187639436 := by
  refine extendCols (columnRank 54946 75000 24618) 0 1521
    (fun i => let x := (i:ℤ); 240*x^4-46233480*x^3+1026650445240*x^2+1026696678960*x)
    0 36920959187639436 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54946_1 : tally (columnRank 54946 75000 24618) 4563 = 285446483637817788 := by
  refine extendPairs (columnRank 54946 75000 24618) 1521 1521
    (fun i => let x := (i:ℤ); 10320*x^4-358190880*x^3+3276073723800*x^2+5613200120991480*x)
    36920959187639436 285446483637817788 score75000_54946_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1521+2*k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k):ℕ)+radius 24618 (1521+2*k)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1521+2*k) = (1521+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1521+2*k+1)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k+1):ℕ)+radius 24618 (1521+2*k+1)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1521+2*k+1) = (1521+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1521 by omega)]
  ring

private theorem score75000_54946_2 : tally (columnRank 54946 75000 24618) 12310 = 1338115936240639920 := by
  refine extendCols (columnRank 54946 75000 24618) 4563 7747
    (fun i => let x := (i:ℤ); 630*x^4-36925380*x^3+446224250970*x^2+6619154864195700*x)
    285446483637817788 1338115936240639920 score75000_54946_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4563+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4563+k):ℕ)+radius 24618 (4563+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4563+k) = (4563+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54946_3 : tally (columnRank 54946 75000 24618) 24619 = 1790622868545499440 := by
  refine extendCols (columnRank 54946 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+43992180*x^3-894023198190*x^2+8055561541638420*x)
    1338115936240639920 1790622868545499440 score75000_54946_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54946 : nodeFee 75000 24618 54946 = 1790622868545499440 := score75000_54946_3

private theorem score75000_54947_0 : tally (columnRank 54947 75000 24618) 1522 = 36968778518734860 := by
  refine extendCols (columnRank 54947 75000 24618) 0 1522
    (fun i => let x := (i:ℤ); 240*x^4-46233720*x^3+1026677445600*x^2+1026723679560*x)
    0 36968778518734860 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54947_1 : tally (columnRank 54947 75000 24618) 4564 = 285565552295317728 := by
  refine extendPairs (columnRank 54947 75000 24618) 1522 1521
    (fun i => let x := (i:ℤ); 10320*x^4-358176480*x^3+3275640067800*x^2+5616637022532840*x)
    36968778518734860 285565552295317728 score75000_54947_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1522+2*k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k):ℕ)+radius 24618 (1522+2*k)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1522+2*k) = (1522+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1522+2*k+1)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k+1):ℕ)+radius 24618 (1522+2*k+1)-1)+1).toNat/2) = 1521-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1522+2*k+1) = (1522+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1521 by omega)]
  ring

private theorem score75000_54947_2 : tally (columnRank 54947 75000 24618) 12310 = 1338165835561159008 := by
  refine extendCols (columnRank 54947 75000 24618) 4564 7746
    (fun i => let x := (i:ℤ); 630*x^4-36923580*x^3+446132263770*x^2+6620263694515980*x)
    285565552295317728 1338165835561159008 score75000_54947_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4564+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4564+k):ℕ)+radius 24618 (4564+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4564+k) = (4564+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54947_3 : tally (columnRank 54947 75000 24618) 24619 = 1790700339437894508 := by
  refine extendCols (columnRank 54947 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+43992900*x^3-894051841590*x^2+8055939422115900*x)
    1338165835561159008 1790700339437894508 score75000_54947_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54947 : nodeFee 75000 24618 54947 = 1790700339437894508 := score75000_54947_3

private theorem score75000_54962_0 : tally (columnRank 54962 75000 24618) 1527 = 37218682235647440 := by
  refine extendCols (columnRank 54962 75000 24618) 0 1527
    (fun i => let x := (i:ℤ); 240*x^4-46237320*x^3+1027082451000*x^2+1027128688560*x)
    0 37218682235647440 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (0+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 24618 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54962_1 : tally (columnRank 54962 75000 24618) 4579 = 287354241726184188 := by
  refine extendPairs (columnRank 54962 75000 24618) 1527 1526
    (fun i => let x := (i:ℤ); 10320*x^4-358166880*x^3+3274507911000*x^2+5635432724878440*x)
    37218682235647440 287354241726184188 score75000_54962_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (1527+2*k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k):ℕ)+radius 24618 (1527+2*k)-1)+1).toNat/2) = 1526-k := by
    unfold radius; omega
  have hr0 : radius 24618 (1527+2*k) = (1527+2*k) := by unfold radius; omega
  have hc1 : min (radius 24618 (1527+2*k+1)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k+1):ℕ)+radius 24618 (1527+2*k+1)-1)+1).toNat/2) = 1526-k := by
    unfold radius; omega
  have hr1 : radius 24618 (1527+2*k+1) = (1527+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1526 by omega)]
  ring

private theorem score75000_54962_2 : tally (columnRank 54962 75000 24618) 12310 = 1338914429468862048 := by
  refine extendCols (columnRank 54962 75000 24618) 4579 7731
    (fun i => let x := (i:ℤ); 630*x^4-36896580*x^3+444752887770*x^2+6636878978097780*x)
    287354241726184188 1338914429468862048 score75000_54962_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (4579+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4579+k):ℕ)+radius 24618 (4579+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (4579+k) = (4579+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score75000_54962_3 : tally (columnRank 54962 75000 24618) 24619 = 1791862616020866048 := by
  refine extendCols (columnRank 54962 75000 24618) 12310 12309
    (fun i => let x := (i:ℤ); -810*x^4+44003700*x^3-894481535790*x^2+8061608692818900*x)
    1338914429468862048 1791862616020866048 score75000_54962_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 24618 (12310+k)+1)
      (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 24618 (12310+k) = (24618-(12310+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (12310+k) ≤ 24618 by omega)]
  ring

theorem score75000_54962 : nodeFee 75000 24618 54962 = 1791862616020866048 := score75000_54962_3

private theorem stat88021_0_0 : tally (fun a => (atoms 88021 28892 a : ℤ)) 14447 = 8181321537424 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 0 14447
    (fun i => let x := (i:ℤ); -20*x^3+2640660*x^2+2640680*x)
    0 8181321537424 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_0_1 : tally (fun a => (atoms 88021 28892 a : ℤ)) 28893 = 15356474362984 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)) 14447 14446
    (fun i => let x := (i:ℤ); 20*x^3-2640660*x^2+63774507640*x)
    8181321537424 15356474362984 stat88021_0_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_1_0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 = 797709452572228056 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 0 14447
    (fun i => let x := (i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
    0 797709452572228056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_1_1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 28893 = 1566271477098913416 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(88021+a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
    797709452572228056 1566271477098913416 stat88021_1_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_2_0 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 = 232744048579890456 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 0 14447
    (fun i => let x := (i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
    0 232744048579890456 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_2_1 : tally (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 28893 = 577046461684038576 := by
  refine extendCols (fun a => (atoms 88021 28892 a : ℤ)*(2*a+radius 28892 a)) 14447 14446
    (fun i => let x := (i:ℤ); 15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
    232744048579890456 577046461684038576 stat88021_2_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

private theorem stat88021_3_0 : tally (spread 88021 28892) 14447 = 212999931019363424629056 := by
  refine extendCols (spread 88021 28892) 0 14447
    (fun i => let x := (i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
    0 212999931019363424629056 (by rfl) ?_ (by decide)
  intro k hk
  have ht : (0+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (0+k) = (0+k) := by unfold radius;omega
  simp only [spread, atoms,hr]
  push_cast [Nat.cast_sub ht]
  ring

private theorem stat88021_3_1 : tally (spread 88021 28892) 28893 = 369979375806035561475168 := by
  refine extendCols (spread 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); 384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
    212999931019363424629056 369979375806035561475168 stat88021_3_0 ?_ (by decide)
  intro k hk
  have ht : (14447+k) ≤ 88021+1 := by omega
  have hr : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius;omega
  simp only [spread, atoms,hr]
  have hw : (14447+k) ≤ 28892 := by omega
  push_cast [Nat.cast_sub ht, Nat.cast_sub hw]
  ring

theorem stats88021 : table 88021 28892 = ⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩ :=
  tableParts stat88021_0_1 stat88021_1_1 stat88021_2_1 stat88021_3_1

private theorem score88021_64486_0 : tally (columnRank 64486 88021 28892) 1786 = 70108637786523264 := by
  refine extendCols (columnRank 64486 88021 28892) 0 1786
    (fun i => let x := (i:ℤ); 240*x^4-54260280*x^3+1414093610280*x^2+1414147870800*x)
    0 70108637786523264 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64486_1 : tally (columnRank 64486 88021 28892) 5356 = 541662222285458664 := by
  refine extendPairs (columnRank 64486 88021 28892) 1786 1785
    (fun i => let x := (i:ℤ); 10320*x^4-420361440*x^3+4511841344760*x^2+9077575896223800*x)
    70108637786523264 541662222285458664 score88021_64486_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1786+2*k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1786+2*k) = (1786+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1786+2*k+1)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1786+2*k+1) = (1786+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1785 by omega)]
  ring

private theorem score88021_64486_2 : tally (columnRank 64486 88021 28892) 14447 = 2538547947162475404 := by
  refine extendCols (columnRank 64486 88021 28892) 5356 9091
    (fun i => let x := (i:ℤ); 630*x^4-43334460*x^3+614524221090*x^2+10700763730702740*x)
    541662222285458664 2538547947162475404 score88021_64486_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5356+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5356+k):ℕ)+radius 28892 (5356+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5356+k) = (5356+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64486_3 : tally (columnRank 64486 88021 28892) 28893 = 3397047304200218700 := by
  refine extendCols (columnRank 64486 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51630300*x^3-1231421759910*x^2+13022140782117780*x)
    2538547947162475404 3397047304200218700 score88021_64486_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64486 : nodeFee 88021 28892 64486 = 3397047304200218700 := score88021_64486_3

private theorem score88021_64492_0 : tally (columnRank 64492 88021 28892) 1788 = 70270004837630448 := by
  refine extendCols (columnRank 64492 88021 28892) 0 1788
    (fun i => let x := (i:ℤ); 240*x^4-54261720*x^3+1414283737800*x^2+1414337999760*x)
    0 70270004837630448 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64492:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64492_1 : tally (columnRank 64492 88021 28892) 5362 = 542817622382149548 := by
  refine extendPairs (columnRank 64492 88021 28892) 1788 1787
    (fun i => let x := (i:ℤ); 10320*x^4-420357600*x^3+4511309883960*x^2+9087930868516920*x)
    70270004837630448 542817622382149548 score88021_64492_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1788+2*k)+1)
      (((((64492:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1788+2*k):ℕ)+radius 28892 (1788+2*k)-1)+1).toNat/2) = 1787-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1788+2*k) = (1788+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1788+2*k+1)+1)
      (((((64492:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1788+2*k+1):ℕ)+radius 28892 (1788+2*k+1)-1)+1).toNat/2) = 1787-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1788+2*k+1) = (1788+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1787 by omega)]
  ring

private theorem score88021_64492_2 : tally (columnRank 64492 88021 28892) 14447 = 2539031923436845788 := by
  refine extendCols (columnRank 64492 88021 28892) 5362 9085
    (fun i => let x := (i:ℤ); 630*x^4-43323660*x^3+613876549410*x^2+10709924004081540*x)
    542817622382149548 2539031923436845788 score88021_64492_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5362+k)+1)
      (((((64492:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5362+k):ℕ)+radius 28892 (5362+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5362+k) = (5362+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64492_3 : tally (columnRank 64492 88021 28892) 28893 = 3397798718330507640 := by
  refine extendCols (columnRank 64492 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51634620*x^3-1231623463950*x^2+13025263847289660*x)
    2539031923436845788 3397798718330507640 score88021_64492_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64492:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64492 : nodeFee 88021 28892 64492 = 3397798718330507640 := score88021_64492_3

private theorem score88021_64452_0 : tally (columnRank 64452 88021 28892) 1774 = 69147805803771600 := by
  refine extendCols (columnRank 64452 88021 28892) 0 1774
    (fun i => let x := (i:ℤ); 240*x^4-54252120*x^3+1413016221000*x^2+1413070473360*x)
    0 69147805803771600 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64452:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64452_1 : tally (columnRank 64452 88021 28892) 5322 = 535135733190730428 := by
  refine extendPairs (columnRank 64452 88021 28892) 1774 1774
    (fun i => let x := (i:ℤ); 10320*x^4-420396960*x^3+4515272910840*x^2+9015895168978440*x)
    69147805803771600 535135733190730428 score88021_64452_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1774+2*k)+1)
      (((((64452:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1774+2*k):ℕ)+radius 28892 (1774+2*k)-1)+1).toNat/2) = 1774-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1774+2*k) = (1774+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1774+2*k+1)+1)
      (((((64452:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1774+2*k+1):ℕ)+radius 28892 (1774+2*k+1)-1)+1).toNat/2) = 1774-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1774+2*k+1) = (1774+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1774 by omega)]
  ring

private theorem score88021_64452_2 : tally (columnRank 64452 88021 28892) 14447 = 2535806227645909428 := by
  refine extendCols (columnRank 64452 88021 28892) 5322 9125
    (fun i => let x := (i:ℤ); 630*x^4-43395660*x^3+618196808610*x^2+10648741274073540*x)
    535135733190730428 2535806227645909428 score88021_64452_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5322+k)+1)
      (((((64452:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5322+k):ℕ)+radius 28892 (5322+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5322+k) = (5322+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64452_3 : tally (columnRank 64452 88021 28892) 28893 = 3392790955001671200 := by
  refine extendCols (columnRank 64452 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51605820*x^3-1230279015150*x^2+13004450485816860*x)
    2535806227645909428 3392790955001671200 score88021_64452_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64452:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64452 : nodeFee 88021 28892 64452 = 3392790955001671200 := score88021_64452_3

private theorem score88021_64474_0 : tally (columnRank 64474 88021 28892) 1782 = 69786487946655216 := by
  refine extendCols (columnRank 64474 88021 28892) 0 1782
    (fun i => let x := (i:ℤ); 240*x^4-54257400*x^3+1413713355240*x^2+1413767612880*x)
    0 69786487946655216 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64474_1 : tally (columnRank 64474 88021 28892) 5344 = 539354720595958848 := by
  refine extendPairs (columnRank 64474 88021 28892) 1782 1781
    (fun i => let x := (i:ℤ); 10320*x^4-420369120*x^3+4512904197240*x^2+9056867140945080*x)
    69786487946655216 539354720595958848 score88021_64474_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1782+2*k)+1)
      (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1782+2*k):ℕ)+radius 28892 (1782+2*k)-1)+1).toNat/2) = 1781-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1782+2*k) = (1782+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1782+2*k+1)+1)
      (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1782+2*k+1):ℕ)+radius 28892 (1782+2*k+1)-1)+1).toNat/2) = 1781-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1782+2*k+1) = (1782+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1781 by omega)]
  ring

private theorem score88021_64474_2 : tally (columnRank 64474 88021 28892) 14447 = 2537580123673445808 := by
  refine extendCols (columnRank 64474 88021 28892) 5344 9103
    (fun i => let x := (i:ℤ); 630*x^4-43356060*x^3+615819953250*x^2+10682425043236980*x)
    539354720595958848 2537580123673445808 score88021_64474_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5344+k)+1)
      (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5344+k):ℕ)+radius 28892 (5344+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5344+k) = (5344+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64474_3 : tally (columnRank 64474 88021 28892) 28893 = 3395544740237834568 := by
  refine extendCols (columnRank 64474 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51621660*x^3-1231018390710*x^2+13015895775133860*x)
    2537580123673445808 3395544740237834568 score88021_64474_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64474 : nodeFee 88021 28892 64474 = 3395544740237834568 := score88021_64474_3

private theorem score88021_64487_0 : tally (columnRank 64487 88021 28892) 1786 = 70110300575212608 := by
  refine extendCols (columnRank 64487 88021 28892) 0 1786
    (fun i => let x := (i:ℤ); 240*x^4-54260520*x^3+1414125298200*x^2+1414179558960*x)
    0 70110300575212608 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64487_1 : tally (columnRank 64487 88021 28892) 5358 = 542033094389117712 := by
  refine extendPairs (columnRank 64487 88021 28892) 1786 1786
    (fun i => let x := (i:ℤ); 10320*x^4-420367680*x^3+4511962951680*x^2+9077797744794720*x)
    70110300575212608 542033094389117712 score88021_64487_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1786+2*k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2) = 1786-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1786+2*k) = (1786+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1786+2*k+1)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2) = 1785-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1786+2*k+1) = (1786+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1786 by omega), Nat.cast_sub (show k ≤ 1785 by omega)]
  ring

private theorem score88021_64487_2 : tally (columnRank 64487 88021 28892) 14447 = 2538628606887609300 := by
  refine extendCols (columnRank 64487 88021 28892) 5358 9089
    (fun i => let x := (i:ℤ); 630*x^4-43330140*x^3+614286272610*x^2+10703519565347700*x)
    542033094389117712 2538628606887609300 score88021_64487_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5358+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5358+k):ℕ)+radius 28892 (5358+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5358+k) = (5358+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64487_3 : tally (columnRank 64487 88021 28892) 28893 = 3397172533770818592 := by
  refine extendCols (columnRank 64487 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51631020*x^3-1231455376350*x^2+13022661266976060*x)
    2538628606887609300 3397172533770818592 score88021_64487_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64487 : nodeFee 88021 28892 64487 = 3397172533770818592 := score88021_64487_3

private theorem score88021_64504_0 : tally (columnRank 64504 88021 28892) 1792 = 70593323356824576 := by
  refine extendCols (columnRank 64504 88021 28892) 0 1792
    (fun i => let x := (i:ℤ); 240*x^4-54264600*x^3+1414663992840*x^2+1414718257680*x)
    0 70593323356824576 (by rfl) ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (0+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2) = (0+k)+1 := by
    unfold radius; omega
  have hr0 : radius 28892 (0+k) = (0+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64504_1 : tally (columnRank 64504 88021 28892) 5374 = 545131718965615668 := by
  refine extendPairs (columnRank 64504 88021 28892) 1792 1791
    (fun i => let x := (i:ℤ); 10320*x^4-420349920*x^3+4510246893240*x^2+9108642001834680*x)
    70593323356824576 545131718965615668 score88021_64504_0 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (1792+2*k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1792+2*k):ℕ)+radius 28892 (1792+2*k)-1)+1).toNat/2) = 1791-k := by
    unfold radius; omega
  have hr0 : radius 28892 (1792+2*k) = (1792+2*k) := by unfold radius; omega
  have hc1 : min (radius 28892 (1792+2*k+1)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1792+2*k+1):ℕ)+radius 28892 (1792+2*k+1)-1)+1).toNat/2) = 1791-k := by
    unfold radius; omega
  have hr1 : radius 28892 (1792+2*k+1) = (1792+2*k+1) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hc1, hr0, hr1]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show k ≤ 1791 by omega)]
  ring

private theorem score88021_64504_2 : tally (columnRank 64504 88021 28892) 14447 = 2540000005022136048 := by
  refine extendCols (columnRank 64504 88021 28892) 5374 9073
    (fun i => let x := (i:ℤ); 630*x^4-43302060*x^3+612581594850*x^2+10728226414796580*x)
    545131718965615668 2540000005022136048 score88021_64504_1 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (5374+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5374+k):ℕ)+radius 28892 (5374+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (5374+k) = (5374+k) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast
  ring

private theorem score88021_64504_3 : tally (columnRank 64504 88021 28892) 28893 = 3399301810866117588 := by
  refine extendCols (columnRank 64504 88021 28892) 14447 14446
    (fun i => let x := (i:ℤ); -810*x^4+51643260*x^3-1232026910910*x^2+13031511100993260*x)
    2540000005022136048 3399301810866117588 score88021_64504_2 ?_ (by decide)
  intro k hk
  have hc0 : min (radius 28892 (14447+k)+1)
      (((((64504:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2) = 0 := by
    unfold radius; omega
  have hr0 : radius 28892 (14447+k) = (28892-(14447+k)) := by unfold radius; omega
  simp only [columnRank]
  rw [hc0, hr0]
  simp only [quadratic]
  push_cast [Nat.cast_sub (show (14447+k) ≤ 28892 by omega)]
  ring

theorem score88021_64504 : nodeFee 88021 28892 64504 = 3399301810866117588 := score88021_64504_3

end Atlas71.Physical.Mixed.Numeric
end
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

structure Stock where
  D : ℕ
  W : ℕ
  S : ℕ
  C : ℕ
  deg : ℕ
  idx : ℕ
  g : ℕ
  nodes : ℕ
  z : ℕ

structure Stock.Verified (x : Stock) : Prop where
  count : (triCount x.D x.W x.W (x.W/2):ℤ) = x.C
  degree : (triDegreeSum x.D x.W x.W (x.W/2):ℤ) = x.deg
  index : (triIndexSum x.D x.W x.W (x.W/2):ℤ) = x.idx
  loss : (pluckerG x.D x.W x.W (x.W/2) (x.D+x.W) 0:ℤ) ≤ x.g
  rank : (triRank x.S x.D x.W x.W (x.W/2):ℤ) = x.nodes
  thin : (thinLoss x.D x.W:ℤ) = x.z

theorem Stock.verify (x : Stock) (G : ℤ) (j : ℕ)
    (ht : table x.D x.W = ⟨x.C,2*(x.deg:ℤ),2*(x.idx:ℤ),G⟩)
    (hs : nodeFee x.D x.W x.S = 12*(x.nodes:ℤ))
    (h : x.W ≤ x.D ∧ 2*j ≤ x.W ∧ x.W+j ≤ x.D ∧ 2*x.W ≤ x.S ∧
      (x.z:ℤ) = x.idx-2*(x.deg:ℤ)+x.D*(x.C:ℤ) ∧
      30*G ≤ 720*(x.g:ℤ)+360*j*(4*(x.deg:ℤ)+2*x.idx+
        (1-(j:ℤ)-2*x.D-2*x.W)*x.C) + ((x.W+j-1:ℕ):ℤ)^5) : x.Verified := by
  obtain ⟨hw,hj,hd,hw',hz,hl⟩ := h
  have hc := table_count x.D x.W
  have hdeg := table_degree hw
  have hidx := table_income x.D x.W
  have hg := Offset.trimmed hw hj hd
  have hr := table_rank hw hw'
  rw [hs] at hr
  rw [ht] at hc hdeg hidx hg
  dsimp only at hc hdeg hidx hg
  have hd' : (triDegreeSum x.D x.W x.W (x.W/2):ℤ) = x.deg := by omega
  have hi' : (triIndexSum x.D x.W x.W (x.W/2):ℤ) = x.idx := by omega
  refine ⟨hc.symm,hd',hi',?_,by omega,?_⟩
  · linarith only [hl,hg]
  rw [thinLoss_eq hw,hd',hi',← hc,hz]

/-- The gain is affine in h. Keep the intercept and derivative explicit. -/
def Stock.bank (x : Stock) (J A B : ℕ) (h : ℤ) : ℤ :=
  36*((A:ℤ)*B*(x.S*178305*(x.C:ℤ)-(131071-h)*x.deg+x.idx-262144*x.nodes) -
       ((A:ℤ)+B)*h*x.g - B*h*((A:ℤ)+x.D)*x.z) +
    (A:ℤ)*B*J*(J+1)*(J+2)*
      (4*262144*((x.S:ℤ)+x.W-x.D)+2*262144-12*(x.S*178305+(x.W:ℤ))+
        12*(131071-h)*x.D-6*(131071-h)*J)

theorem Stock.bank_le {x : Stock} (hx : x.Verified) (J A B h : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hh : 2*h ≤ 131071+h) :
    x.bank J A B h ≤ Mixed.income x.S x.D x.W J (A-1) (B-1) h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold bank Mixed.income balance rebate locBase ambBase
  rw [units,hx.count,hx.degree,hx.index,hx.rank,hx.thin,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left hx.loss (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  linarith only [hl]

end Atlas71.Physical.Mixed.Numeric
end

namespace Atlas71.Physical.Mixed.Numeric
def x37000_27107 : Stock := ⟨37000,12145,27107,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8840788993124950,2309124953820168⟩
theorem valid37000_27107 : x37000_27107.Verified := by
  apply Stock.verify x37000_27107 4857088495859617909152 1861
  · exact (stats37000).trans (by decide)
  · exact (score37000_27107).trans (by decide)
  · decide
def x37000_27115 : Stock := ⟨37000,12145,27115,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8846992472223644,2309124953820168⟩
theorem valid37000_27115 : x37000_27115.Verified := by
  apply Stock.verify x37000_27115 4857088495859617909152 1861
  · exact (stats37000).trans (by decide)
  · exact (score37000_27115).trans (by decide)
  · decide
def x52000_38096 : Stock := ⟨52000,17068,38096,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34483557803381295,9006844381004145⟩
theorem valid52000_38096 : x52000_38096.Verified := by
  apply Stock.verify x52000_38096 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38096).trans (by decide)
  · decide
def x52000_38097 : Stock := ⟨52000,17068,38097,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34485709593299370,9006844381004145⟩
theorem valid52000_38097 : x52000_38097.Verified := by
  apply Stock.verify x52000_38097 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38097).trans (by decide)
  · decide
def x52000_38107 : Stock := ⟨52000,17068,38107,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34507231406936589,9006844381004145⟩
theorem valid52000_38107 : x52000_38107.Verified := by
  apply Stock.verify x52000_38107 26625647151426873586656 2616
  · exact (stats52000).trans (by decide)
  · exact (score52000_38107).trans (by decide)
  · decide
def x75000_54946 : Stock := ⟨75000,24618,54946,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149218572378791620,38977331924889820⟩
theorem valid75000_54946 : x75000_54946.Verified := by
  apply Stock.verify x75000_54946 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54946).trans (by decide)
  · decide
def x75000_54947 : Stock := ⟨75000,24618,54947,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149225028286491209,38977331924889820⟩
theorem valid75000_54947 : x75000_54947.Verified := by
  apply Stock.verify x75000_54947 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54947).trans (by decide)
  · decide
def x75000_54962 : Stock := ⟨75000,24618,54962,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149321884668405504,38977331924889820⟩
theorem valid75000_54962 : x75000_54962.Verified := by
  apply Stock.verify x75000_54962 166175507773391827827696 3772
  · exact (stats75000).trans (by decide)
  · exact (score75000_54962).trans (by decide)
  · decide
def x88021_64486 : Stock := ⟨88021,28892,64486,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283087275350018225,73943983647320536⟩
theorem valid88021_64486 : x88021_64486.Verified := by
  apply Stock.verify x88021_64486 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64486).trans (by decide)
  · decide
def x88021_64492 : Stock := ⟨88021,28892,64492,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283149893194208970,73943983647320536⟩
theorem valid88021_64492 : x88021_64492.Verified := by
  apply Stock.verify x88021_64492 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64492).trans (by decide)
  · decide
def x88021_64452 : Stock := ⟨88021,28892,64452,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,282732579583472600,73943983647320536⟩
theorem valid88021_64452 : x88021_64452.Verified := by
  apply Stock.verify x88021_64452 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64452).trans (by decide)
  · decide
def x88021_64474 : Stock := ⟨88021,28892,64474,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,282962061686486214,73943983647320536⟩
theorem valid88021_64474 : x88021_64474.Verified := by
  apply Stock.verify x88021_64474 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64474).trans (by decide)
  · decide
def x88021_64487 : Stock := ⟨88021,28892,64487,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283097711147568216,73943983647320536⟩
theorem valid88021_64487 : x88021_64487.Verified := by
  apply Stock.verify x88021_64487 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64487).trans (by decide)
  · decide
def x88021_64504 : Stock := ⟨88021,28892,64504,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283275150905509799,73943983647320536⟩
theorem valid88021_64504 : x88021_64504.Verified := by
  apply Stock.verify x88021_64504 369979375806035561475168 4427
  · exact (stats88021).trans (by decide)
  · exact (score88021_64504).trans (by decide)
  · decide
end Atlas71.Physical.Mixed.Numeric

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
namespace Iris71.Geo.Radial.Quintic
open Finset
def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n+f n
def blocks (f : ℕ → ℕ) (n : ℕ) :=
  loop (fun j => loop (fun i => f (256*j+i)) 256) (n/256) +
    loop (fun i => f (256*(n/256)+i)) (n%256)
theorem loop_eq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n h => rw [loop,h,sum_range_succ]
theorem blocks_eq (f : ℕ → ℕ) (n : ℕ) : blocks f n = ∑ i ∈ range n, f i := by
  have ht (j : ℕ) :
      loop (fun j => loop (fun i => f (256*j+i)) 256) j = ∑ i ∈ range (256*j), f i := by
    induction j with
    | zero => simp [loop]
    | succ j h => rw [loop,h,loop_eq,Nat.mul_succ,sum_range_add]
  rw [blocks,ht,loop_eq,← sum_range_add,Nat.div_add_mod]
def drift (D W A B x a b n : ℕ) :=
  blocks (fun i => jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) n
def depthTail (D W : ℕ) :=
  blocks (fun j => jets6 (D+1-(j+1)) (W+1-2*(j+1))) (min D (W/2))

/-- All tables with the same jet parameters share two partial sums.
The last factor in the fee is affine until it vanishes. -/
def driftCore (D W A x a i : ℕ) :=
  jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))

def DriftSums (D W A x a n u v : ℕ) : Prop :=
  blocks (driftCore D W A x a) n = u ∧
  blocks (fun i => driftCore D W A x a i*(i+1)) n = v

namespace DriftSums
variable {D W A x a n u v : ℕ}

theorem zero (D W A x a : ℕ) : DriftSums D W A x a 0 0 0 := by
  simp only [DriftSums,blocks_eq,Finset.range_zero,Finset.sum_empty,and_self]

theorem extend (h : DriftSums D W A x a n u v) (m s t : ℕ)
    (hs : blocks (fun i => driftCore D W A x a (n+i)) m = s)
    (ht : blocks (fun i => driftCore D W A x a (n+i)*(n+i+1)) m = t) :
    DriftSums D W A x a (n+m) (u+s) (v+t) := by
  simp only [DriftSums,blocks_eq] at h hs ht ⊢
  rw [Finset.sum_range_add,Finset.sum_range_add,h.1,h.2,hs,ht]
  trivial

theorem close (h : DriftSums D W A x a n u v) {B b m F : ℕ}
    (hc : n ≤ m ∧ b*n ≤ B ∧ (m=n ∨ B ≤ b*(n+1)) ∧ F + b*v = B*u) :
    drift D W A B x a b m = F := by
  obtain ⟨hn,hb,he,hval⟩ := hc
  simp only [DriftSums,blocks_eq] at h
  rw [drift,blocks_eq]
  let g := driftCore D W A x a
  change (∑ i ∈ range m, g i*(B-b*(i+1))) = F
  have aux : (∑ i ∈ range n, g i*(B-b*(i+1))) = ∑ i ∈ range m, g i*(B-b*(i+1)) := by
    apply Finset.sum_subset (Finset.range_mono hn)
    intro i hi hnot
    simp only [Finset.mem_range] at hi hnot
    have hle : B ≤ b*(i+1) := by
      rcases he with he | he
      · omega
      exact he.trans (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.sub_eq_zero_of_le hle,Nat.mul_zero]
  rw [← aux]
  apply Nat.add_right_cancel (m:=b*v)
  rw [hval,← h.1,← h.2,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : b*(i+1) ≤ B := (Nat.mul_le_mul_left _ (Finset.mem_range.mp hi)).trans hb
  change g i * (B-b*(i+1)) + b*(g i*(i+1)) = B*g i
  rw [show b*(g i*(i+1)) = g i*(b*(i+1)) by ac_rfl,← Nat.mul_add,
    Nat.sub_add_cancel hle,Nat.mul_comm]

end DriftSums

end Iris71.Geo.Radial.Quintic
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*r.x.bank r.J r.A r.p.B h -
    36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 5*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+2900*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) : ℕ) ∧ 0 < r.margin r.p.top ∧ (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) < r.p.top
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩ := ok.ready
  have hl : ((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Quintic
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1687 else 1049) ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Quintic.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact ok.audit.receipt hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Quintic.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Quintic.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'

def Column (l t s k f g A B : ℕ) : Prop :=
  Row l t s k f A B 1 80 ∧ Row l t s k g A B 81 100

def charge (peak : Bool) (a b : ℕ) : ℕ :=
  if 80 < b then (if peak then 980 else 1050) else
  if a ≤ 900 then (if peak then 730 else 785) else
  if a ≤ 3000 then (if peak then 770 else 830) else
  if a ≤ 6000 then (if peak then 830 else 870) else
  (if peak then 919 else 960)

def Lane (l t s k : ℕ) (peak : Bool) : Prop :=
  Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
  Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
  Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
  Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000

theorem Column.find {g : ℕ} (c : Column l t s k f g A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then g else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  split
  · exact c.2 a b ha ha' (by omega) hb'
  · exact c.1 a b ha ha' hb (by omega)

theorem Lane.find {peak : Bool} (u : Lane l t s k peak) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=charge peak a b ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold charge
  by_cases h : a ≤ 900
  · simp only [if_pos h]
    exact Column.find u.1 ha h hb hb'
  simp only [if_neg h]
  by_cases j : a ≤ 3000
  · simp only [if_pos j]
    exact Column.find u.2.1 (by omega) j hb hb'
  simp only [if_neg j]
  by_cases k' : a ≤ 6000
  · simp only [if_pos k']
    exact Column.find u.2.2.1 (by omega) k' hb hb'
  simp only [if_neg k']
  exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ} {peak : Bool}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (u : Lane l t j k peak) (cutoff : (if l = 1000 then 1209 else if l = 1468 then 1687 else 1049) ≤ h)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge peak (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by rw [h₀]; exact cutoff,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr

/-- Both bands use the same lift for all exceptional components. -/
structure Schedule : Prop where
  up : Lane 1000 1686 0 0 false
  top : Lane 1468 5526 0 0 false

def priorBand (h m : ℕ) : Bool := decide (h ≤ 1208 ∧ 883 ≤ m)

theorem Schedule.price (u : Schedule)
    (hl : 1209 ≤ h) (hu : h ≤ 5526) (hm : m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge (priorBand h m) (planeA F) (planeB F)*100000000000000 := by
  have aux {l t j k : ℕ} {p : Bool} (v : Lane l t j k p) (e : priorBand h m = p)
      (hlcut : (if l = 1000 then 1209 else if l = 1468 then 1687 else 1049) ≤ h) (hl' : l ≤ h) (hu' : h ≤ t) (hm' : j ≤ m) (hk : 3*k+m ≤ h) :
      Γ.card < charge (priorBand h m) (planeA F) (planeB F)*100000000000000 := by
    rw [e]
    exact v.price hlcut hl' hu' hm' hm hk hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
  unfold priorBand at aux ⊢
  by_cases h₃ : h ≤ 1686
  · apply aux u.up <;> (try simp only [decide_eq_false_iff_not]) <;> (try norm_num) <;> omega
  apply aux u.top <;> (try simp only [decide_eq_false_iff_not]) <;> (try norm_num) <;> omega
end Iris71.Geo.Radial.Quintic.Catalog
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem weight_rate (h : ℕ) : weight72 h = rate p7000 h := by
  unfold weight72 rate
  norm_num [p7000]
  <;> ring

theorem weight_ceiling (hu : h ≤ 5526) : weight72 h * 35 ≤ 1/100 := by
  have hx : (quoteHeight71 h:ℚ) ≤ 5517 := by exact_mod_cast (quoteMono71 hu).trans (show quoteHeight71 5526 ≤ 5517 by decide)
  unfold weight72
  norm_num [p7000]
  linarith

def Prior5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (priorBand h m) (planeA F) (planeB F)*100000000000000

theorem Schedule.components (u : Schedule)
    (hl : 1209 ≤ h) (hu : h ≤ 5526) (hm : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Prior5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  exact u.price hl hu hm hx hy ha ha' hb hb' on₀ (samples72 ch agree he (by omega) hu hs)
    (weight_nn72 h) (weight_ceiling hu) hs ch agree he lif law graph light (weight_rate h).le

/-- A common motion index governs the prices of all components of the chord. -/
theorem Schedule.refined (u : Schedule)
    (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Prior5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,lif⟩ := Mixed7112.simultaneous ch (show 951 ≤ h by omega) (by omega) hu
  exact ⟨m,hm,u.components hl hu hm ch agree he lif,lif⟩

def mainBand (h m : ℕ) : Bool := decide (h ≤ 1208 ∧ 908 ≤ m)

def Price5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000

theorem Prior5.relax (u : Prior5 g s U₀ h m) : Price5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  refine lt_of_lt_of_le (u hs hx hy ha ha' hb hb' on₀ law graph light) (Nat.mul_le_mul_right _ ?_)
  unfold mainBand priorBand charge
  by_cases peak : h ≤ 1208 ∧ 883 ≤ m
  · rw [decide_eq_true peak]
    cases decide (h ≤ 1208 ∧ 908 ≤ m) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega
  have off : ¬(h ≤ 1208 ∧ 908 ≤ m) := by omega
  rw [decide_eq_false peak, decide_eq_false off]

theorem Schedule.chord (u : Schedule)
    (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,prices,lift⟩ := u.refined hl hu ch agree he
  exact ⟨m,hm,prices.relax,lift⟩
def tightBand (h m : ℕ) : Bool := decide (h ≤ 1208 ∧ 0 ≤ m)

def Tight5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (tightBand h m) (planeA F) (planeB F)*100000000000000

theorem Tight5.relax (u : Tight5 g s U₀ h m) : Price5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  refine lt_of_lt_of_le (u hs hx hy ha ha' hb hb' on₀ law graph light) (Nat.mul_le_mul_right _ ?_)
  unfold mainBand tightBand charge
  by_cases peak : h ≤ 1208 ∧ 0 ≤ m
  · rw [decide_eq_true peak]
    cases decide (h ≤ 1208 ∧ 908 ≤ m) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega
  have off : ¬(h ≤ 1208 ∧ 908 ≤ m) := by omega
  rw [decide_eq_false peak, decide_eq_false off]

end Iris71.Geo.Radial.Quintic.Catalog
end
end

-- Uniform estimates for the first price band
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker
def principal (S D w P A B h : ℕ) : ℤ :=
  36 * balance h S 178305 (131071+h) D w w (w/2) 0 0 A B +
    ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178305) 0
theorem obtain_uniform (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) (hlift : HasMixedLift g w t h τ C)
    {S D W P : ℕ} (fit : Fits S D W P h) (hsplitC : 2*h ≤ C) :
    ∃ nh U, Donor D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ C C (principal S D W P A₀ B₀ h) U := by
  obtain ⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  have hshift : 131071+(2*nh-h)-2*nh = 131071+h-2*h := by omega
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := (altitude_le S D W hd).trans fit.high
  refine ⟨nh,impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : nh < K1.p := by change nh < 2130706433; omega
    have hr := Diag.physical_rank_up (by omega : 0 < nh) hp Dpole Crt word S 178305 (131071+(2*nh-h))
      D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size
        (by rw [hshift]; exact fit.start) (by omega)
    rw [hshift] at hr
    refine le_trans ?_ hr
    unfold principal
    exact add_le_add (mul_le_mul_of_nonneg_left (balance_trim hd hh S 178305 D W A₀ B₀)
      (by decide : (0:ℤ) ≤ 36)) le_rfl
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+(2*nh-h) := by
    rw [liftPoly,Polynomial.natDegree_map]
    exact hdegAll z hz
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize (low.trans hsplitC) hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,← add_assoc]; exact hm)


end Atlas71.Physical.Mixed
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

def gross (x : Stock) (J A B : ℕ) (h : ℤ) :=
  x.bank J A B h + 36*B*h*((A:ℤ)+x.D)*x.z

theorem gross_le {x : Stock} (hx : x.Verified) (J A B h : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hh : 2*h ≤ 131071+h) :
    gross x J A B h ≤ Mixed.principal x.S x.D x.W J (A-1) (B-1) h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold gross Stock.bank Mixed.principal balance rebate locBase ambBase
  rw [units,hx.count,hx.degree,hx.index,hx.rank,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left hx.loss (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  linarith only [hl]

end Atlas71.Physical.Mixed.Numeric
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Uniform
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed

structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 5*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 2900*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * principal S q.capD q.capW J (q.A-1) (q.B-1) h

variable {a : Page} {q : Tray} {h J S τ c fee I₀ v : ℕ}
theorem fromAudit (ok : a.Audit 0 a.stop v) (hv : v < Page.reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ c c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h) :
    ∃ b, Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ c c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ c c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Uniform
end
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Uniform
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*gross r.x r.J r.A r.p.B h -
    36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def altMargin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo-2*((r.lo:ℤ)-30)
  let z : ℤ := 3*h
  6*1024^2*gross r.x r.J r.A r.p.B h -
    36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 5*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+2900*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo 1043 : ℕ) ∧ 0 < r.margin r.p.top ∧ 1043 < r.p.top ∧
  (r.save ≠ 10 ∨ 0 < r.altMargin r.lo ∧ 0 < r.altMargin r.p.top)
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin gross Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : 1043 ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop,_⟩ := ok.ready
  have hl : ((max r.lo 1043 : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo 1043 : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo 1043 : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo 1043 : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem altInterpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.altMargin h=(t-h)*r.altMargin l+(h-l)*r.altMargin t := by
  unfold altMargin gross Stock.bank
  ring

theorem altProfit (ok : r.Checked) (low : r.lo ≤ h) (save : r.save = 10) (high : h ≤ r.p.top) : 0 < r.altMargin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,_,_,_,hopt⟩ := ok.ready
  obtain ⟨h₀,h₁⟩ := hopt.resolve_left (not_not.mpr save)
  have hl : (r.lo:ℤ) ≤ h := by exact_mod_cast low
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : (r.lo:ℤ) < r.p.top := by omega
  have hm := altInterpolate r r.lo r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-(r.lo:ℤ))*r.altMargin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Quintic.Uniform
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : 1043 ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Quintic.Uniform.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    have h₅ : 0 ≤ (r.p.c:ℤ)+3*((h:ℤ)-r.lo) := by omega
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact fromAudit ok.audit hv (within ok w) (cash ok w)

def coupled (r : Book) (h m : ℕ) := if m+30 ≤ h then r.breadth h else 3*h

theorem coupled_lift (ok : r.Checked) (w : r.Window a b h m) (save : r.save = 10) :
    2*h+m ≤ r.coupled h m ∧ r.coupled h m ≤ tangent h m ∧
    47275+h ≤ tangent h m+2*m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := ok.ready
  have hm := w.cap
  have hi := w.high
  unfold coupled breadth tangent
  split <;> omega

theorem coupled_within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.coupled h m) (r.rail b) r.fee := by
  have h₀ := within ok w
  have hb : r.breadth h ≤ r.coupled h m := by unfold coupled breadth; split <;> omega
  exact { h₀ with
    motion := lt_of_lt_of_le h₀.motion hb
    ceiling := h₀.ceiling.trans (Nat.mul_le_mul_left _ hb) }

theorem coupled_cash (ok : r.Checked) (w : r.Window a b h m) (base : r.simple = 0) (save : r.save = 10) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (r.coupled h m) (r.coupled h m) (r.rail b) r.V : ℤ) <
      6*1024^2*gross r.x r.J r.A r.p.B h := by
  obtain ⟨hd,hw,_,_,_,_,_,_,_,ht,_⟩ := ok.ready
  have hy := height ok w
  have low := w.low
  have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
  have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
  rw [Page.totalSix,h₄,tail_eq ok]
  push_cast
  by_cases hm : m+30 ≤ h
  · rw [coupled,if_pos hm]
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₅ : 0 ≤ (r.p.c:ℤ)+3*((h:ℤ)-r.lo) := by omega
    have hx := profit ok w.low w.cutoff w.high
    unfold margin at hx
    dsimp only at hx
    apply lt_of_le_of_lt _ (sub_pos.mp hx)
    rw [h₂]
    gcongr
    all_goals norm_num [p7000] <;> omega
  · rw [coupled,if_neg hm]
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ)-2*((r.lo:ℤ)-30) := by unfold tangent; omega
    have hx := altProfit ok w.low save w.high
    unfold altMargin at hx
    dsimp only at hx
    apply lt_of_le_of_lt _ (sub_pos.mp hx)
    push_cast
    gcongr
    all_goals norm_num [p7000] <;> omega

theorem coupled_produce (ok : r.Checked) (w : r.Window a b h m) (base : r.simple = 0) (save : r.save = 10) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (r.coupled h m) (r.coupled h m) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  have hs := gross_le ok.stock r.J r.A r.p.B h ok.ready.2.2.1 ok.ready.2.2.2.1 (fits ok w).stop
  rw [ok.ready.1,ok.ready.2.1] at hs
  exact fromAudit ok.audit hv (coupled_within ok w) ((coupled_cash ok w base save).trans_le
    (mul_le_mul_of_nonneg_left hs (by decide)))

end Iris71.Geo.Radial.Quintic.Uniform.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'

def Column (l t s k f g A B : ℕ) : Prop :=
  Row l t s k f A B 17 80 ∧ Row l t s k g A B 81 100

def Lane (l t s k : ℕ) : Prop :=
  Column l t s k 730 980 1 900 ∧
  Column l t s k 770 980 901 3000 ∧
  Column l t s k 830 980 3001 6000 ∧
  Column l t s k 919 980 6001 11000

theorem Column.find {g : ℕ} (c : Column l t s k f g A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 17 ≤ b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then g else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  split
  · exact c.2 a b ha ha' (by omega) hb'
  · exact c.1 a b ha ha' hb (by omega)

theorem Lane.find (u : Lane l t s k) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 17 ≤ b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=Quintic.Catalog.charge true a b ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold Quintic.Catalog.charge
  by_cases h : a ≤ 900
  · simp only [if_pos h]
    exact Column.find u.1 ha h hb hb'
  simp only [if_neg h]
  by_cases j : a ≤ 3000
  · simp only [if_pos j]
    exact Column.find u.2.1 (by omega) j hb hb'
  simp only [if_neg j]
  by_cases k' : a ≤ 6000
  · simp only [if_pos k']
    exact Column.find u.2.2.1 (by omega) k' hb hb'
  simp only [if_neg k']
  exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Uniform.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
      (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
    (bundle g s U₀ A B d₀ w₀ τ c c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Quintic.Uniform
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c
end Iris71.Geo.Radial.Quintic.Uniform
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'

theorem Book.coupled_label_bound (ok : book.Checked) (base : book.simple = 0) (save : book.save = 10) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.coupled h m))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.coupled_produce ok win base save
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) ((Nat.le_add_right (2*h) m).trans (Book.coupled_lift ok win save).1) b hprice' hb'
end Iris71.Geo.Radial.Quintic.Uniform
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (u : Lane 1043 1208 0 10)
    (hl : 1043 ≤ h) (hu : h ≤ 1208) (hm' : m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 17 ≤ planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,hl,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.coupled h m) := by
    obtain ⟨hx₁,hx₂,hx₃⟩ := Book.coupled_lift hc win h₃
    exact lif _ _ hx₁ hx₂ hx₃
  rw [← h₄]
  apply Book.coupled_label_bound hc h₂ h₃ win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr
end Iris71.Geo.Radial.Quintic.Uniform.Catalog
end
end
