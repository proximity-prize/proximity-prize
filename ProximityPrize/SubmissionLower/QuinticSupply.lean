-- O(1) exact parity-split Faulhaber closed forms for Quintic.drift and Quintic.depthTail over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); preserves all statements.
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
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree) (cap : h ≤ 5460) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c hi
  refine ⟨m,hm,fun C τ hl hu ht => ⟨by omega,hu,D,hc,hn,hr,h-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans hl,h₃,h₄,h₅⟩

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
  36*((A:ℤ)*B*(x.S*178353*(x.C:ℤ)-(131071-h)*x.deg+x.idx-262144*x.nodes) -
       ((A:ℤ)+B)*h*x.g - B*h*((A:ℤ)+x.D)*x.z) +
    (A:ℤ)*B*J*(J+1)*(J+2)*
      (4*262144*((x.S:ℤ)+x.W-x.D)+2*262144-12*(x.S*178353+(x.W:ℤ))+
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

def evalPoly5 (c0 c1 c2 c3 c4 c5 x : ℤ) : ℤ :=
  c0 + x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * c5))))

def sumPoly5 (c0 c1 c2 c3 c4 c5 : ℤ) (m : ℕ) : ℤ :=
  let M : ℤ := m
  let s := M * (M - 1)
  let t := s * (2 * M - 1)
  let s2 := s * s
  (60 * M * c0 + 30 * s * c1 + 10 * t * c2 + 15 * s2 * c3 +
    2 * t * (3 * s - 1) * c4 + 5 * s2 * (2 * s - 1) * c5) / 60

theorem sumPoly5_eq (c0 c1 c2 c3 c4 c5 : ℤ) (m : ℕ) :
    sumPoly5 c0 c1 c2 c3 c4 c5 m = ∑ k ∈ range m, evalPoly5 c0 c1 c2 c3 c4 c5 k := by
  have h : 60 * (∑ k ∈ range m, evalPoly5 c0 c1 c2 c3 c4 c5 k) =
      60 * (m : ℤ) * c0 + 30 * ((m : ℤ) * ((m : ℤ) - 1)) * c1 +
      10 * (((m : ℤ) * ((m : ℤ) - 1)) * (2 * (m : ℤ) - 1)) * c2 +
      15 * (((m : ℤ) * ((m : ℤ) - 1)) * ((m : ℤ) * ((m : ℤ) - 1))) * c3 +
      2 * ((((m : ℤ) * ((m : ℤ) - 1)) * (2 * (m : ℤ) - 1)) * (3 * ((m : ℤ) * ((m : ℤ) - 1)) - 1)) * c4 +
      5 * ((((m : ℤ) * ((m : ℤ) - 1)) * ((m : ℤ) * ((m : ℤ) - 1))) * (2 * ((m : ℤ) * ((m : ℤ) - 1)) - 1)) * c5 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      unfold evalPoly5
      ring
  unfold sumPoly5
  dsimp only
  have h2 : 60 * (m : ℤ) * c0 + 30 * ((m : ℤ) * ((m : ℤ) - 1)) * c1 +
      10 * ((m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1)) * c2 +
      15 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) * ((m : ℤ) - 1))) * c3 +
      2 * ((m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1)) * (3 * ((m : ℤ) * ((m : ℤ) - 1)) - 1) * c4 +
      5 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) * ((m : ℤ) - 1))) * (2 * ((m : ℤ) * ((m : ℤ) - 1)) - 1) * c5 =
      60 * ∑ k ∈ range m, evalPoly5 c0 c1 c2 c3 c4 c5 k := by
    rw [h]; ring
  rw [h2, Int.mul_ediv_cancel_left _ (by decide : (60 : ℤ) ≠ 0)]

def sumMul32 (p0 p1 p2 p3 q0 q1 q2 : ℤ) (m : ℕ) : ℤ :=
  sumPoly5
    (p0 * q0)
    (p0 * q1 + p1 * q0)
    (p0 * q2 + p1 * q1 + p2 * q0)
    (p1 * q2 + p2 * q1 + p3 * q0)
    (p2 * q2 + p3 * q1)
    (p3 * q2) m

theorem sumMul32_eq (p0 p1 p2 p3 q0 q1 q2 : ℤ) (m : ℕ) :
    sumMul32 p0 p1 p2 p3 q0 q1 q2 m =
    ∑ k ∈ range m, (p0 + p1 * k + p2 * (k : ℤ) ^ 2 + p3 * (k : ℤ) ^ 3) * (q0 + q1 * k + q2 * (k : ℤ) ^ 2) := by
  rw [sumMul32, sumPoly5_eq]
  refine sum_congr rfl fun k _ => ?_
  unfold evalPoly5; ring

theorem sum_Ico_parity (f : ℕ → ℤ) (lo hi : ℕ) (h : lo ≤ hi) :
    (∑ i ∈ Ico lo hi, f i) =
    (∑ k ∈ range ((hi - lo + 1) / 2), f (lo + 2 * k)) +
    (∑ k ∈ range ((hi - lo) / 2), f (lo + 1 + 2 * k)) := by
  obtain ⟨n, rfl⟩ : ∃ n, hi = lo + n := ⟨hi - lo, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show lo + (n + 1) = (lo + n) + 1 by omega, sum_Ico_succ_top (by omega)]
    by_cases hp : n % 2 = 0
    · have h1 : (n + 1) / 2 = n / 2 := by omega
      have h2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [h1] at ih
      rw [ih (by omega), h2, h1, sum_range_succ (fun k => f (lo + 2 * k)), show lo + 2 * (n / 2) = lo + n by omega]
      ring
    · have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
      have h2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [h1] at ih
      rw [ih (by omega), h2, h1, sum_range_succ (fun k => f (lo + 1 + 2 * k)), show lo + 1 + 2 * (n / 2) = lo + n by omega]
      ring

def sumLine (d0 dx w0 A0 a B0 b : ℕ) (i0 m mode : ℕ) : ℤ :=
  if m = 0 then 0 else
  let di0 : ℤ := (d0 - dx * i0 : ℕ)
  let di1 : ℤ := -2 * (dx : ℤ)
  let wi0 : ℕ := w0 - i0
  let ai0 : ℤ := (A0 - a * i0 : ℕ)
  let ai1 : ℤ := -2 * (a : ℤ)
  let bi0 : ℤ := (B0 - b * i0 : ℕ)
  let bi1 : ℤ := -2 * (b : ℤ)
  let q0 := ai0 * bi0
  let q1 := ai0 * bi1 + ai1 * bi0
  let q2 := ai1 * bi1
  if mode = 2 then
    sumMul32
      (di0 * (di0 + 1) * (di0 + 2))
      (di1 * (3 * di0 * di0 + 6 * di0 + 2))
      (di1 * di1 * (3 * di0 + 3))
      (di1 * di1 * di1)
      q0 q1 q2 m
  else
    let u0 : ℤ := ((wi0 + 1) / 2 : ℕ)
    let v0 : ℤ := ((wi0 + 2) / 2 : ℕ)
    let c0 : ℤ := 2 * di0 + 1 - (wi0 : ℤ)
    let c1 : ℤ := 2 * di1 + 2
    let b0 := 3 * u0 * v0
    let b1 := -3 * (u0 + v0)
    let b2 : ℤ := 3
    let bp0 := b0 * c0
    let bp1 := b0 * c1 + b1 * c0
    let bp2 := b1 * c1 + b2 * c0
    let bp3 := b2 * c1
    if mode = 0 then
      sumMul32 bp0 bp1 bp2 bp3 q0 q1 q2 m
    else
      let r0 : ℤ := (wi0 : ℤ) - di0 - 1
      let r1 : ℤ := -2 - di1
      sumMul32
        (bp0 + r0 * (r0 + 1) * (r0 + 2))
        (bp1 + r1 * (3 * r0 * r0 + 6 * r0 + 2))
        (bp2 + r1 * r1 * (3 * r0 + 3))
        (bp3 + r1 * r1 * r1)
        q0 q1 q2 m

theorem sumLine_eq (D W A B x a b i0 m mode : ℕ) (hm2 : mode ≤ 2)
    (hbd : ∀ k < m,
      x * (i0 + 2 * k + 1) ≤ D + 1 ∧ i0 + 2 * k ≤ W ∧
      a * (i0 + 2 * k + 1) ≤ A ∧ b * (i0 + 2 * k + 1) ≤ B ∧
      (mode = 2 → 2 * (D + 1 - x * (i0 + 2 * k + 1)) ≤ W - (i0 + 2 * k)) ∧
      (mode ≠ 2 → W - (i0 + 2 * k) < 2 * (D + 1 - x * (i0 + 2 * k + 1))) ∧
      (mode = 0 → W - (i0 + 2 * k) ≤ D + 1 - x * (i0 + 2 * k + 1) + 1) ∧
      (mode = 1 → D + 1 - x * (i0 + 2 * k + 1) + 1 ≤ W - (i0 + 2 * k))) :
    sumLine (D + 1 - x) x W (A - a) a (B - b) b i0 m mode =
    ∑ k ∈ range m, ((jets6 (D + 1 - x * (i0 + 2 * k + 1)) (W + 1 - (i0 + 2 * k + 1)) *
      (A - a * (i0 + 2 * k + 1)) * (B - b * (i0 + 2 * k + 1)) : ℕ) : ℤ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [sumLine]
  unfold sumLine
  rw [if_neg hm0]
  dsimp only
  have hterm (k : ℕ) (hk : k < m) :
      ((D + 1 - x * (i0 + 2 * k + 1) : ℕ) : ℤ) = ((D + 1 - x - x * i0 : ℕ) : ℤ) + (-2 * (x : ℤ)) * k ∧
      ((W + 1 - (i0 + 2 * k + 1) : ℕ) : ℤ) = ((W - i0 : ℕ) : ℤ) - 2 * k ∧
      ((A - a * (i0 + 2 * k + 1) : ℕ) : ℤ) = ((A - a - a * i0 : ℕ) : ℤ) + (-2 * (a : ℤ)) * k ∧
      ((B - b * (i0 + 2 * k + 1) : ℕ) : ℤ) = ((B - b - b * i0 : ℕ) : ℤ) + (-2 * (b : ℤ)) * k ∧
      (((W + 1 - (i0 + 2 * k + 1) + 1) / 2 : ℕ) : ℤ) = (((W - i0 + 1) / 2 : ℕ) : ℤ) - k ∧
      (((W + 1 - (i0 + 2 * k + 1) + 2) / 2 : ℕ) : ℤ) = (((W - i0 + 2) / 2 : ℕ) : ℤ) - k := by
    obtain ⟨h1, h2, h3, h4, _⟩ := hbd k hk
    have hmul : ∀ u, u * (i0 + 2 * k + 1) = u + u * i0 + 2 * u * k := fun u => by ring
    have hlin : ∀ P u, u * (i0 + 2 * k + 1) ≤ P →
        ((P - u * (i0 + 2 * k + 1) : ℕ) : ℤ) = ((P - u - u * i0 : ℕ) : ℤ) + (-2 * (u : ℤ)) * k := by
      intro P u hle
      rw [hmul u] at hle ⊢
      have hs : P - (u + u * i0 + 2 * u * k) + 2 * u * k = P - u - u * i0 := by omega
      have hsz : ((P - (u + u * i0 + 2 * u * k) : ℕ) : ℤ) + ((2 * u * k : ℕ) : ℤ) = ((P - u - u * i0 : ℕ) : ℤ) := by
        exact_mod_cast hs
      have hc : ((2 * u * k : ℕ) : ℤ) = 2 * (u : ℤ) * k := by push_cast; ring
      linarith
    refine ⟨hlin (D + 1) x h1, by omega, hlin A a h3, hlin B b h4, ?_, ?_⟩
    · have hw : W + 1 - (i0 + 2 * k + 1) = W - i0 - 2 * k := by omega
      rw [hw]
      have : (W - i0 - 2 * k + 1) / 2 + k = (W - i0 + 1) / 2 := by omega
      omega
    · have hw : W + 1 - (i0 + 2 * k + 1) = W - i0 - 2 * k := by omega
      rw [hw]
      have : (W - i0 - 2 * k + 2) / 2 + k = (W - i0 + 2) / 2 := by omega
      omega
  split_ifs with hmode2 hmode0
  · rw [sumMul32_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, _, _, h5, _, _, _⟩ := hbd k hk'
    obtain ⟨ed, _, eA, eB, _, _⟩ := hterm k hk'
    have hj : jets6 (D + 1 - x * (i0 + 2 * k + 1)) (W + 1 - (i0 + 2 * k + 1)) =
        three (D + 1 - x * (i0 + 2 * k + 1)) := by
      unfold jets6; rw [if_pos (by have := h5 hmode2; omega)]
    rw [hj, three]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [ed, eA, eB]; ring
  · rw [sumMul32_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, _, _, _, h6, h7, _⟩ := hbd k hk'
    obtain ⟨ed, ew, eA, eB, eu, ev⟩ := hterm k hk'
    have hlt := h6 hmode2
    have hle := h7 hmode0
    have hj : jets6 (D + 1 - x * (i0 + 2 * k + 1)) (W + 1 - (i0 + 2 * k + 1)) =
        3 * ((W + 1 - (i0 + 2 * k + 1) + 1) / 2) * ((W + 1 - (i0 + 2 * k + 1) + 2) / 2) *
          (2 * (D + 1 - x * (i0 + 2 * k + 1)) + 1 - (W + 1 - (i0 + 2 * k + 1))) := by
      unfold jets6
      rw [if_neg (by omega), show W + 1 - (i0 + 2 * k + 1) - (D + 1 - x * (i0 + 2 * k + 1)) - 1 = 0 by omega,
        show three 0 = 0 from rfl, add_zero]
    rw [hj]
    have hsub : ((2 * (D + 1 - x * (i0 + 2 * k + 1)) + 1 - (W + 1 - (i0 + 2 * k + 1)) : ℕ) : ℤ) =
        2 * ((D + 1 - x * (i0 + 2 * k + 1) : ℕ) : ℤ) + 1 - ((W + 1 - (i0 + 2 * k + 1) : ℕ) : ℤ) := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hsub, ed, ew, eA, eB, eu, ev]; ring
  · rw [sumMul32_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, _, _, _, h6, _, h8⟩ := hbd k hk'
    obtain ⟨ed, ew, eA, eB, eu, ev⟩ := hterm k hk'
    have hlt := h6 hmode2
    have hge := h8 (by omega)
    have hj : jets6 (D + 1 - x * (i0 + 2 * k + 1)) (W + 1 - (i0 + 2 * k + 1)) =
        3 * ((W + 1 - (i0 + 2 * k + 1) + 1) / 2) * ((W + 1 - (i0 + 2 * k + 1) + 2) / 2) *
          (2 * (D + 1 - x * (i0 + 2 * k + 1)) + 1 - (W + 1 - (i0 + 2 * k + 1))) +
        three (W + 1 - (i0 + 2 * k + 1) - (D + 1 - x * (i0 + 2 * k + 1)) - 1) := by
      unfold jets6; rw [if_neg (by omega)]
    rw [hj, three]
    have hsub1 : ((2 * (D + 1 - x * (i0 + 2 * k + 1)) + 1 - (W + 1 - (i0 + 2 * k + 1)) : ℕ) : ℤ) =
        2 * ((D + 1 - x * (i0 + 2 * k + 1) : ℕ) : ℤ) + 1 - ((W + 1 - (i0 + 2 * k + 1) : ℕ) : ℤ) := by omega
    have hsub2 : ((W + 1 - (i0 + 2 * k + 1) - (D + 1 - x * (i0 + 2 * k + 1)) - 1 : ℕ) : ℤ) =
        ((W + 1 - (i0 + 2 * k + 1) : ℕ) : ℤ) - ((D + 1 - x * (i0 + 2 * k + 1) : ℕ) : ℤ) - 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hsub1, hsub2, ed, ew, eA, eB, eu, ev]; ring

def sumInterval (d0 dx w0 A0 a B0 b lo hi mode : ℕ) : ℤ :=
  if hi ≤ lo then 0 else
  sumLine d0 dx w0 A0 a B0 b lo ((hi - lo + 1) / 2) mode +
  sumLine d0 dx w0 A0 a B0 b (lo + 1) ((hi - lo) / 2) mode

theorem sumInterval_eq (D W A B x a b lo hi mode : ℕ) (hm2 : mode ≤ 2) (hlo : lo ≤ hi)
    (hbd : ∀ i, lo ≤ i → i < hi →
      x * (i + 1) ≤ D + 1 ∧ i ≤ W ∧ a * (i + 1) ≤ A ∧ b * (i + 1) ≤ B ∧
      (mode = 2 → 2 * (D + 1 - x * (i + 1)) ≤ W - i) ∧
      (mode ≠ 2 → W - i < 2 * (D + 1 - x * (i + 1))) ∧
      (mode = 0 → W - i ≤ D + 1 - x * (i + 1) + 1) ∧
      (mode = 1 → D + 1 - x * (i + 1) + 1 ≤ W - i)) :
    sumInterval (D + 1 - x) x W (A - a) a (B - b) b lo hi mode =
    ∑ i ∈ Ico lo hi, ((jets6 (D + 1 - x * (i + 1)) (W + 1 - (i + 1)) *
      (A - a * (i + 1)) * (B - b * (i + 1)) : ℕ) : ℤ) := by
  by_cases he : hi ≤ lo
  · have hEq : lo = hi := by omega
    subst hEq; simp [sumInterval]
  unfold sumInterval
  rw [if_neg he, sum_Ico_parity _ lo hi hlo]
  congr 1
  · exact sumLine_eq D W A B x a b lo _ mode hm2 (fun k hk => hbd (lo + 2 * k) (by omega) (by omega))
  · exact sumLine_eq D W A B x a b (lo + 1) _ mode hm2 (fun k hk => hbd (lo + 1 + 2 * k) (by omega) (by omega))

def drift (D W A B x a b n : ℕ) : ℕ :=
  if 2 ≤ x then
    let m1 := min n (min (D / x) W)
    let m2 := if a = 0 then (if A = 0 then 0 else m1) else min m1 ((A - 1) / a)
    let m := if b = 0 then (if B = 0 then 0 else m2) else min m2 ((B - 1) / b)
    if m = 0 then 0 else
    let d0 := D + 1 - x
    let i1 := if 2 * d0 ≤ W then 0 else (2 * d0 - W + 2 * x - 2) / (2 * x - 1)
    let i0 := if d0 + 1 ≤ W then 0 else (d0 + 1 - W + x - 2) / (x - 1)
    let c0 := min m i0
    let c1 := min m (max c0 i1)
    (sumInterval d0 x W (A - a) a (B - b) b 0 c0 0 +
     sumInterval d0 x W (A - a) a (B - b) b c0 c1 1 +
     sumInterval d0 x W (A - a) a (B - b) b c1 m 2).toNat
  else
    blocks (fun i => jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) n

theorem jets6_zero_left (w : ℕ) : jets6 0 w = 0 := by
  simp [jets6, three]

theorem jets6_zero_right (d : ℕ) : jets6 d 0 = 0 := by
  unfold jets6
  split_ifs with h
  · have hd : d = 0 := by omega
    subst hd; rfl
  · simp [three]

theorem lt_ceilDiv_iff {A k i : ℕ} (hk : 0 < k) :
    i < (A + k - 1) / k ↔ k * i < A := by
  have hdm := Nat.div_add_mod (A + k - 1) k
  have hml := Nat.mod_lt (A + k - 1) hk
  constructor <;> intro h
  · have hm : k * (i + 1) ≤ k * ((A + k - 1) / k) := Nat.mul_le_mul_left k h
    rw [Nat.mul_succ] at hm
    omega
  · by_contra hge
    have hm : k * ((A + k - 1) / k) ≤ k * i := Nat.mul_le_mul_left k (Nat.le_of_not_lt hge)
    omega

theorem drift_eq_sum (D W A B x a b n : ℕ) :
    drift D W A B x a b n =
    ∑ i ∈ range n, jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1)) := by
  unfold drift
  by_cases hx : 2 ≤ x
  · rw [if_pos hx]
    dsimp only
    let m1 := min n (min (D / x) W)
    let m2 := if a = 0 then (if A = 0 then 0 else m1) else min m1 ((A - 1) / a)
    let m := if b = 0 then (if B = 0 then 0 else m2) else min m2 ((B - 1) / b)
    change (if m = 0 then 0 else _) = _
    have hm_le_n : m ≤ n := by
      dsimp only [m, m2, m1]; split_ifs <;> omega
    have hzero : ∀ i < n, m ≤ i →
        jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1)) = 0 := by
      intro i hin hi
      by_cases h1 : D / x ≤ i
      · have hdx : D + 1 ≤ x * (i + 1) := by
          have : D < x * (D / x + 1) := by
            have := Nat.div_add_mod D x
            have := Nat.mod_lt D (by omega : 0 < x)
            nlinarith
          have : x * (D / x + 1) ≤ x * (i + 1) := Nat.mul_le_mul_left x (by omega)
          omega
        rw [show D + 1 - x * (i + 1) = 0 by omega, jets6_zero_left, zero_mul, zero_mul]
      · by_cases h2 : W ≤ i
        · rw [show W + 1 - (i + 1) = 0 by omega, jets6_zero_right, zero_mul, zero_mul]
        · by_cases hA0 : A = 0
          · simp [hA0]
          · by_cases h3 : a ≠ 0 ∧ (A - 1) / a ≤ i
            · have haa : A ≤ a * (i + 1) := by
                have hpos : 0 < a := Nat.pos_of_ne_zero h3.1
                have : A - 1 < a * ((A - 1) / a + 1) := by
                  have := Nat.div_add_mod (A - 1) a
                  have := Nat.mod_lt (A - 1) hpos
                  nlinarith
                have : a * ((A - 1) / a + 1) ≤ a * (i + 1) := Nat.mul_le_mul_left a (by omega)
                omega
              rw [show A - a * (i + 1) = 0 by omega, mul_zero, zero_mul]
            · by_cases hB0 : B = 0
              · simp [hB0]
              · by_cases h4 : b ≠ 0 ∧ (B - 1) / b ≤ i
                · have hbb : B ≤ b * (i + 1) := by
                    have hpos : 0 < b := Nat.pos_of_ne_zero h4.1
                    have : B - 1 < b * ((B - 1) / b + 1) := by
                      have := Nat.div_add_mod (B - 1) b
                      have := Nat.mod_lt (B - 1) hpos
                      nlinarith
                    have : b * ((B - 1) / b + 1) ≤ b * (i + 1) := Nat.mul_le_mul_left b (by omega)
                    omega
                  rw [show B - b * (i + 1) = 0 by omega, mul_zero]
                · exfalso
                  dsimp only [m, m2, m1] at hi
                  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
                    simp [ha0, hb0, hA0, hB0] at hi h3 h4 <;> omega
    have htrunc : (∑ i ∈ range n, jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) =
        ∑ i ∈ range m, jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1)) := by
      symm
      refine sum_subset (range_mono hm_le_n) fun i hi hni => ?_
      rw [mem_range] at hi hni
      exact hzero i hi (by omega)
    rw [htrunc]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]; simp [hm0]
    · rw [if_neg hm0]
      have hlt_bounds : ∀ i < m, x * (i + 1) ≤ D + 1 ∧ i ≤ W ∧ a * (i + 1) ≤ A ∧ b * (i + 1) ≤ B := by
        intro i hi
        have hi1 : i < D / x := by dsimp only [m, m2, m1] at hi; split_ifs at hi <;> omega
        have hi2 : i < W := by dsimp only [m, m2, m1] at hi; split_ifs at hi <;> omega
        have h1 : x * (i + 1) ≤ D + 1 := by
          have : x * (D / x) ≤ D := Nat.mul_div_le D x
          have : x * (i + 1) ≤ x * (D / x) := Nat.mul_le_mul_left x (by omega)
          omega
        have h3 : a * (i + 1) ≤ A := by
          by_cases ha0 : a = 0
          · simp [ha0]
          · have hiA : i < (A - 1) / a := by
              dsimp only [m, m2, m1] at hi; split_ifs at hi <;> omega
            have hApos : 0 < A := by
              by_contra h0
              have hA0 : A = 0 := by omega
              rw [hA0] at hiA; simp at hiA
            have : a * ((A - 1) / a) ≤ A - 1 := Nat.mul_div_le (A - 1) a
            have : a * (i + 1) ≤ a * ((A - 1) / a) := Nat.mul_le_mul_left a (by omega)
            omega
        have h4 : b * (i + 1) ≤ B := by
          by_cases hb0 : b = 0
          · simp [hb0]
          · have hiB : i < (B - 1) / b := by
              dsimp only [m, m2, m1] at hi; split_ifs at hi <;> omega
            have hBpos : 0 < B := by
              by_contra h0
              have hB0 : B = 0 := by omega
              rw [hB0] at hiB; simp at hiB
            have : b * ((B - 1) / b) ≤ B - 1 := Nat.mul_div_le (B - 1) b
            have : b * (i + 1) ≤ b * ((B - 1) / b) := Nat.mul_le_mul_left b (by omega)
            omega
        exact ⟨h1, by omega, h3, h4⟩
      let d0 := D + 1 - x
      let i1 := if 2 * d0 ≤ W then 0 else (2 * d0 - W + 2 * x - 2) / (2 * x - 1)
      let i0 := if d0 + 1 ≤ W then 0 else (d0 + 1 - W + x - 2) / (x - 1)
      let c0 := min m i0
      let c1 := min m (max c0 i1)
      have hc01 : c0 ≤ c1 := by dsimp only [c0, c1]; omega
      have hc1m : c1 ≤ m := by dsimp only [c1]; omega
      have h0_le : ∀ i < m, i < i0 ↔ W - i < D + 1 - x * (i + 1) + 1 := by
        intro i hi
        have h1 := (hlt_bounds i hi).1
        have h2 := (hlt_bounds i hi).2.1
        have hdx : D + 1 - x * (i + 1) = d0 - x * i := by
          dsimp only [d0]; rw [Nat.mul_succ]; omega
        have hxi_le : x * i ≤ d0 := by
          dsimp only [d0]; rw [Nat.mul_succ] at h1; omega
        have hxi_ge : i ≤ x * i := Nat.le_mul_of_pos_left i (by omega)
        rw [hdx]
        dsimp only [i0]
        split_ifs with hw
        · constructor <;> intro h <;> omega
        · have hxmul : (x - 1) * i + i = x * i := by
            have : (x - 1) * i + 1 * i = x * i := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            simpa using this
          rw [show d0 + 1 - W + x - 2 = (d0 + 1 - W) + (x - 1) - 1 by omega,
              lt_ceilDiv_iff (by omega : 0 < x - 1)]
          omega
      have h1_le : ∀ i < m, i < i1 ↔ W - i < 2 * (D + 1 - x * (i + 1)) := by
        intro i hi
        have h1 := (hlt_bounds i hi).1
        have h2 := (hlt_bounds i hi).2.1
        have hdx : D + 1 - x * (i + 1) = d0 - x * i := by
          dsimp only [d0]; rw [Nat.mul_succ]; omega
        have hxi_le : x * i ≤ d0 := by
          dsimp only [d0]; rw [Nat.mul_succ] at h1; omega
        have hxi_ge : i ≤ x * i := Nat.le_mul_of_pos_left i (by omega)
        rw [hdx]
        dsimp only [i1]
        split_ifs with hw
        · constructor <;> intro h <;> omega
        · have hxmul : (2 * x - 1) * i + i = 2 * (x * i) := by
            have : (2 * x - 1) * i + 1 * i = (2 * x) * i := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [Nat.mul_assoc] at this; simpa using this
          rw [show 2 * d0 - W + 2 * x - 2 = (2 * d0 - W) + (2 * x - 1) - 1 by omega,
              lt_ceilDiv_iff (by omega : 0 < 2 * x - 1)]
          omega
      have hs0 := sumInterval_eq D W A B x a b 0 c0 0 (by decide) (Nat.zero_le c0) (by
        intro i _ hi
        have him : i < m := by dsimp only [c0] at hi; omega
        obtain ⟨h1, h2, h3, h4⟩ := hlt_bounds i him
        have h0' : W - i < D + 1 - x * (i + 1) + 1 := (h0_le i him).mp (by dsimp only [c0] at hi; omega)
        refine ⟨h1, h2, h3, h4, fun h => by omega, fun _ => ?_, fun _ => by omega, fun h => by omega⟩
        have h1' : x * (i + 1) ≤ D := by
          have hi1 : i < D / x := by dsimp only [m, m2, m1] at him; split_ifs at him <;> omega
          have : x * (D / x) ≤ D := Nat.mul_div_le D x
          have : x * (i + 1) ≤ x * (D / x) := Nat.mul_le_mul_left x (by omega)
          omega
        omega)
      have hs1 := sumInterval_eq D W A B x a b c0 c1 1 (by decide) hc01 (by
        intro i hlo hi
        have him : i < m := by omega
        obtain ⟨h1, h2, h3, h4⟩ := hlt_bounds i him
        have hge0 : D + 1 - x * (i + 1) + 1 ≤ W - i := by
          have : ¬ i < i0 := by dsimp only [c0] at hlo; omega
          have := (h0_le i him).not.mp this; omega
        have hlt1 : W - i < 2 * (D + 1 - x * (i + 1)) := by
          have : i < i1 := by dsimp only [c1] at hi; omega
          exact (h1_le i him).mp this
        exact ⟨h1, h2, h3, h4, fun h => by omega, fun _ => hlt1, fun h => by omega, fun _ => hge0⟩)
      have hs2 := sumInterval_eq D W A B x a b c1 m 2 (by decide) hc1m (by
        intro i hlo hi
        obtain ⟨h1, h2, h3, h4⟩ := hlt_bounds i hi
        have hge1 : 2 * (D + 1 - x * (i + 1)) ≤ W - i := by
          have : ¬ i < i1 := by dsimp only [c1] at hlo; omega
          have := (h1_le i hi).not.mp this; omega
        exact ⟨h1, h2, h3, h4, fun _ => hge1, fun h => by omega, fun h => by omega, fun h => by omega⟩)
      have htot :
          sumInterval d0 x W (A - a) a (B - b) b 0 c0 0 +
          sumInterval d0 x W (A - a) a (B - b) b c0 c1 1 +
          sumInterval d0 x W (A - a) a (B - b) b c1 m 2 =
          ((∑ i ∈ range m, jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1)) : ℕ) : ℤ) := by
        rw [hs0, hs1, hs2, sum_Ico_consecutive _ (Nat.zero_le c0) hc01,
          sum_Ico_consecutive _ (Nat.zero_le c1) hc1m, Nat.Ico_zero_eq_range, Nat.cast_sum]
      rw [htot, Int.toNat_natCast]
  · rw [if_neg hx, blocks_eq]

def sumTailCubic (d0 w0 m mode : ℕ) : ℤ :=
  if m = 0 then 0 else
  let di0 : ℤ := d0
  if mode = 2 then
    sumPoly5
      (di0 * (di0 + 1) * (di0 + 2))
      (-(3 * di0 * di0 + 6 * di0 + 2))
      (3 * di0 + 3)
      (-1) 0 0 m
  else
    let u0 : ℤ := ((w0 + 1) / 2 : ℕ)
    let v0 : ℤ := ((w0 + 2) / 2 : ℕ)
    let c0 : ℤ := 2 * di0 + 1 - (w0 : ℤ)
    let b0 := 3 * u0 * v0
    let b1 := -3 * (u0 + v0)
    let b2 : ℤ := 3
    if mode = 0 then
      sumPoly5 (b0 * c0) (b1 * c0) (b2 * c0) 0 0 0 m
    else
      let r0 : ℤ := (w0 : ℤ) - di0 - 1
      sumPoly5
        (b0 * c0 + r0 * (r0 + 1) * (r0 + 2))
        (b1 * c0 - (3 * r0 * r0 + 6 * r0 + 2))
        (b2 * c0 + (3 * r0 + 3))
        (-1) 0 0 m

theorem sumTailCubic_eq (D W j0 m mode : ℕ) (hm2 : mode ≤ 2)
    (hbd : ∀ k < m,
      j0 + k ≤ D ∧ 2 * (j0 + k) + 1 ≤ W ∧
      (mode = 2 → 2 * (D - (j0 + k)) ≤ W - 1 - 2 * (j0 + k)) ∧
      (mode ≠ 2 → W - 1 - 2 * (j0 + k) < 2 * (D - (j0 + k))) ∧
      (mode = 0 → W - 1 - 2 * (j0 + k) ≤ D - (j0 + k) + 1) ∧
      (mode = 1 → D - (j0 + k) + 1 ≤ W - 1 - 2 * (j0 + k))) :
    sumTailCubic (D - j0) (W - 1 - 2 * j0) m mode =
    ∑ k ∈ range m, ((jets6 (D + 1 - (j0 + k + 1)) (W + 1 - 2 * (j0 + k + 1)) : ℕ) : ℤ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [sumTailCubic]
  unfold sumTailCubic
  rw [if_neg hm0]
  dsimp only
  have hterm (k : ℕ) (hk : k < m) :
      ((D + 1 - (j0 + k + 1) : ℕ) : ℤ) = ((D - j0 : ℕ) : ℤ) - k ∧
      ((W + 1 - 2 * (j0 + k + 1) : ℕ) : ℤ) = ((W - 1 - 2 * j0 : ℕ) : ℤ) - 2 * k ∧
      (((W + 1 - 2 * (j0 + k + 1) + 1) / 2 : ℕ) : ℤ) = (((W - 1 - 2 * j0 + 1) / 2 : ℕ) : ℤ) - k ∧
      (((W + 1 - 2 * (j0 + k + 1) + 2) / 2 : ℕ) : ℤ) = (((W - 1 - 2 * j0 + 2) / 2 : ℕ) : ℤ) - k := by
    obtain ⟨h1, h2, _⟩ := hbd k hk
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hw : W + 1 - 2 * (j0 + k + 1) = W - 1 - 2 * j0 - 2 * k := by omega
      rw [hw]
      have : (W - 1 - 2 * j0 - 2 * k + 1) / 2 + k = (W - 1 - 2 * j0 + 1) / 2 := by omega
      omega
    · have hw : W + 1 - 2 * (j0 + k + 1) = W - 1 - 2 * j0 - 2 * k := by omega
      rw [hw]
      have : (W - 1 - 2 * j0 - 2 * k + 2) / 2 + k = (W - 1 - 2 * j0 + 2) / 2 := by omega
      omega
  split_ifs with hmode2 hmode0
  · rw [sumPoly5_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, h5, _, _, _⟩ := hbd k hk'
    obtain ⟨ed, _, _, _⟩ := hterm k hk'
    have hj : jets6 (D + 1 - (j0 + k + 1)) (W + 1 - 2 * (j0 + k + 1)) = three (D + 1 - (j0 + k + 1)) := by
      unfold jets6; rw [if_pos (by have := h5 hmode2; omega)]
    rw [hj, three]; simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; rw [ed]; unfold evalPoly5; ring
  · rw [sumPoly5_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, _, h6, h7, _⟩ := hbd k hk'
    obtain ⟨ed, ew, eu, ev⟩ := hterm k hk'
    have hlt := h6 hmode2
    have hle := h7 hmode0
    have hj : jets6 (D + 1 - (j0 + k + 1)) (W + 1 - 2 * (j0 + k + 1)) =
        3 * ((W + 1 - 2 * (j0 + k + 1) + 1) / 2) * ((W + 1 - 2 * (j0 + k + 1) + 2) / 2) *
          (2 * (D + 1 - (j0 + k + 1)) + 1 - (W + 1 - 2 * (j0 + k + 1))) := by
      unfold jets6
      rw [if_neg (by omega), show W + 1 - 2 * (j0 + k + 1) - (D + 1 - (j0 + k + 1)) - 1 = 0 by omega,
        show three 0 = 0 from rfl, add_zero]
    rw [hj]
    have hsub : ((2 * (D + 1 - (j0 + k + 1)) + 1 - (W + 1 - 2 * (j0 + k + 1)) : ℕ) : ℤ) =
        2 * ((D + 1 - (j0 + k + 1) : ℕ) : ℤ) + 1 - ((W + 1 - 2 * (j0 + k + 1) : ℕ) : ℤ) := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat]; rw [hsub, ed, ew, eu, ev]; unfold evalPoly5; ring
  · rw [sumPoly5_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    obtain ⟨_, _, _, h6, _, h8⟩ := hbd k hk'
    obtain ⟨ed, ew, eu, ev⟩ := hterm k hk'
    have hlt := h6 hmode2
    have hge := h8 (by omega)
    have hj : jets6 (D + 1 - (j0 + k + 1)) (W + 1 - 2 * (j0 + k + 1)) =
        3 * ((W + 1 - 2 * (j0 + k + 1) + 1) / 2) * ((W + 1 - 2 * (j0 + k + 1) + 2) / 2) *
          (2 * (D + 1 - (j0 + k + 1)) + 1 - (W + 1 - 2 * (j0 + k + 1))) +
        three (W + 1 - 2 * (j0 + k + 1) - (D + 1 - (j0 + k + 1)) - 1) := by
      unfold jets6; rw [if_neg (by omega)]
    rw [hj, three]
    have hsub1 : ((2 * (D + 1 - (j0 + k + 1)) + 1 - (W + 1 - 2 * (j0 + k + 1)) : ℕ) : ℤ) =
        2 * ((D + 1 - (j0 + k + 1) : ℕ) : ℤ) + 1 - ((W + 1 - 2 * (j0 + k + 1) : ℕ) : ℤ) := by omega
    have hsub2 : ((W + 1 - 2 * (j0 + k + 1) - (D + 1 - (j0 + k + 1)) - 1 : ℕ) : ℤ) =
        ((W + 1 - 2 * (j0 + k + 1) : ℕ) : ℤ) - ((D + 1 - (j0 + k + 1) : ℕ) : ℤ) - 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; rw [hsub1, hsub2, ed, ew, eu, ev]; unfold evalPoly5; ring

def depthTail (D W : ℕ) : ℕ :=
  let m := min D (W / 2)
  if m = 0 then 0 else
  if 2 * D + 1 ≤ W then
    (sumTailCubic D (W - 1) m 2).toNat
  else
    let j0 := if W < D + 2 then 0 else min m (W - D - 1)
    (sumTailCubic D (W - 1) j0 1 +
     sumTailCubic (D - j0) (W - 1 - 2 * j0) (m - j0) 0).toNat

theorem depthTail_eq_sum (D W : ℕ) :
    depthTail D W = ∑ j ∈ range (min D (W / 2)), jets6 (D + 1 - (j + 1)) (W + 1 - 2 * (j + 1)) := by
  unfold depthTail
  dsimp only
  set m := min D (W / 2)
  by_cases hm0 : m = 0
  · simp [hm0]
  rw [if_neg hm0]
  by_cases h2d : 2 * D + 1 ≤ W
  · rw [if_pos h2d]
    have h := sumTailCubic_eq D W 0 m 2 (by decide) (by
      intro k hk; refine ⟨by omega, by omega, fun _ => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩)
    simp only [Nat.sub_zero, mul_zero, zero_add] at h
    rw [h, ← Nat.cast_sum, Int.toNat_natCast]
  · rw [if_neg h2d]
    set j0 := if W < D + 2 then 0 else min m (W - D - 1)
    have hj0_le : j0 ≤ m := by dsimp only [j0]; split_ifs <;> omega
    have h1 := sumTailCubic_eq D W 0 j0 1 (by decide) (by
      intro k hk
      have hwd : D + 2 ≤ W ∧ k < W - D - 1 := by dsimp only [j0] at hk; split_ifs at hk <;> omega
      exact ⟨by omega, by omega, fun h => by omega, fun _ => by omega, fun h => by omega, fun _ => by omega⟩)
    have h2 := sumTailCubic_eq D W j0 (m - j0) 0 (by decide) (by
      intro k hk
      have hwd : W ≤ D + 1 + (j0 + k) := by dsimp only [j0]; split_ifs <;> omega
      exact ⟨by omega, by omega, fun h => by omega, fun _ => by omega, fun _ => by omega, fun h => by omega⟩)
    simp only [Nat.sub_zero, mul_zero, zero_add] at h1
    have htot :
        sumTailCubic D (W - 1) j0 1 + sumTailCubic (D - j0) (W - 1 - 2 * j0) (m - j0) 0 =
        ((∑ j ∈ range m, jets6 (D + 1 - (j + 1)) (W + 1 - 2 * (j + 1)) : ℕ) : ℤ) := by
      rw [h1, h2, ← sum_range_add, Nat.add_sub_cancel' hj0_le, Nat.cast_sum]
    rw [htot, Int.toNat_natCast]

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
def tangent (h m : ℕ) := 47284+h-2*m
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
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47284+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+2900*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5460 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178353+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin r.lo ∧ 0 < r.margin r.p.top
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

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁⟩ := ok.ready
  have hl : (r.lo:ℤ) ≤ h := by exact_mod_cast low
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : (r.lo:ℤ) < r.p.top := by exact_mod_cast hlt
  have hm := interpolate r r.lo r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-r.lo)*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift_eq_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail_eq_sum]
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
  have hx := profit ok w.low w.high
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

def Column (l t s k f A B : ℕ) : Prop :=
  Row l t s k f A B 1 80 ∧ Row l t s k 1050 A B 81 100

def charge (peak : Bool) (a b : ℕ) : ℕ :=
  if 80 < b then 1050 else
  if a ≤ 900 then (if peak then 805 else 785) else
  if a ≤ 3000 then (if peak then 840 else 830) else
  if a ≤ 6000 then (if peak then 889 else 870) else
  (if peak then 970 else 960)

def Lane (l t s k : ℕ) (peak : Bool) : Prop :=
  Column l t s k (if peak then 805 else 785) 1 900 ∧
  Column l t s k (if peak then 840 else 830) 901 3000 ∧
  Column l t s k (if peak then 889 else 870) 3001 6000 ∧
  Column l t s k (if peak then 970 else 960) 6001 11000

theorem Column.find (c : Column l t s k f A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then 1050 else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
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
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ h) ?_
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
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h τ c)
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
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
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

theorem Lane.price (u : Lane l t j k peak)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge peak (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  unfold rate
  gcongr

/-- All five bands use the same lift for all exceptional components. -/
structure Schedule : Prop where
  high : Lane 970 999 908 0 true
  mid : Lane 970 999 820 21 false
  low : Lane 970 999 0 50 false
  up : Lane 1000 1467 0 0 false
  top : Lane 1468 5460 0 0 false

def mainBand (h m : ℕ) : Bool := decide (h ≤ 999 ∧ 908 ≤ m)

theorem Schedule.price (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460) (hm : m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000 := by
  have aux {l t j k : ℕ} {p : Bool} (v : Lane l t j k p) (e : mainBand h m = p)
      (hl' : l ≤ h) (hu' : h ≤ t) (hm' : j ≤ m) (hk : 3*k+m ≤ h) :
      Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000 := by
    rw [e]
    exact v.price hl' hu' hm' hm hk hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
  unfold mainBand at aux ⊢
  by_cases h₀ : h ≤ 999
  · by_cases h₁ : 908 ≤ m
    · apply aux u.high <;> (try simp only [decide_eq_true_eq]) <;> omega
    by_cases h₂ : 820 ≤ m
    · apply aux u.mid <;> (try simp only [decide_eq_false_iff_not]) <;> omega
    apply aux u.low <;> (try simp only [decide_eq_false_iff_not]) <;> omega
  by_cases h₃ : h ≤ 1467
  · apply aux u.up <;> (try simp only [decide_eq_false_iff_not]) <;> omega
  apply aux u.top <;> (try simp only [decide_eq_false_iff_not]) <;> omega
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

theorem weight_ceiling (hu : h ≤ 5460) : weight72 h * 35 ≤ 1/100 := by
  have hx : (h:ℚ) ≤ 5460 := by exact_mod_cast hu
  unfold weight72
  norm_num [p7000]
  linarith

def Price5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (mainBand h m) (planeA F) (planeB F)*100000000000000

theorem Schedule.components (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460) (hm : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Price5 g s U₀ h m := by
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  exact u.price hl hu hm hx hy ha ha' hb hb' on₀ (samples72 ch agree he hl hu hs)
    (weight_nn72 h) (weight_ceiling hu) hs ch agree he lif law graph light (weight_rate h).le

/-- A common motion index governs the prices of all components of the chord. -/
theorem Schedule.chord (u : Schedule)
    (hl : 970 ≤ h) (hu : h ≤ 5460)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178353 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,lif⟩ := Mixed7112.simultaneous ch (show 951 ≤ h by omega) (by omega) hu
  exact ⟨m,hm,u.components hl hu hm ch agree he lif,lif⟩
end Iris71.Geo.Radial.Quintic.Catalog
end
end
